//! The instrumentation table and the instrumentation report.
//!
//! - MIR construction (`passes::mir_build`) inserts the *full* instrumentation and records one [`InstrInfo`] per
//!   runtime operation.
//! - Hybrid borrow checking (`passes::hbc`) classifies every operation ([`Verdict`]) and erases the proven ones.
//! - The report pass (`passes::report`) turns the classified table plus the `unsafe` contexts of the program into a
//!   [`Report`] (book: `hbc/report.md`).

use std::collections::{BTreeMap, HashMap, HashSet};

use serde::Serialize;

use crate::datastructures::ir::mir::{InstrId, Origin, RtKind};
use crate::datastructures::span::Span;
use crate::datastructures::stack::StackUse;
use crate::datastructures::types::def::{DefId, ModuleId};

/// One entry of the instrumentation table: a runtime operation (or the lifetime check of a destruction group,
/// or the relocation check of a `push`).
#[derive(Debug, Clone)]
pub struct InstrInfo {
    pub id: InstrId,
    pub origin: Origin,
    pub description: String,
    /// the category of the report entry: [`category`] of the kind, except for assumptions (`S`), whose category
    /// is that of the memory predicate they assume (or `condition`)
    pub category: &'static str,
    pub role: SiteRole,
    /// other locations of the item's module that explain the operation (the declaration of a destroyed variable),
    /// with a message each
    pub related: Vec<(Span, String)>,
    /// the variables the operation is about, which the hints of the checks it causes name: the in-place bindings of
    /// a match arm's view
    pub subjects: Vec<String>,
}

/// What an instrumentation site is for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum SiteRole {
    /// a runtime operation the compiler inserted (or the check of an `assume`)
    #[default]
    Operation,
    /// the test of a memory predicate in an expression (`if unlinked(x) { .. }`): it cannot fail
    Test,
    /// the test of a memory predicate in the condition of an `assume`: part of the assumption's check (the `S`
    /// site it names), which the report lists instead
    AssumedTest(InstrId),
    /// an operation the program writes explicitly (D141): acquiring and releasing the locks and views of a `lock`
    /// block, and the views of a match arm with in-place bindings. The report lists it only on request
    /// (`--report=all`); the checks such an operation causes elsewhere stay reported
    Explicit,
}

/// How much of the instrumentation is removed statically.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum HbcMode {
    /// keep the full instrumentation (`--hbc=full`): every operation inserted by MIR construction stays
    Full,
    /// run the static analyses and erase what they prove (default)
    #[default]
    Optimized,
}

/// Runtime lowering of the ownership checks (`O`) and their bookkeeping (`o`) (book: `hbc/ownership-forest.md`,
/// "Representations"). All lowerings use the same instrumentation sites and decide every check the same way; they
/// differ in what is stored per object and in what a check and a move of an owner cost.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum OwnershipRepr {
    /// every object stores its ownership parent (`--ownership-repr=parent`): moving an owner costs O(1), a check
    /// walks the parent chain from the destination, O(depth)
    Parent,
    /// every object stores its ownership root (`--ownership-repr=label`): a check compares one label, O(1); moving
    /// an owner relabels the moved subtree, O(size of the subtree), unless its root does not change
    Label,
    /// nothing is stored (`--ownership-repr=descent`, default since the metadata lives in a table, D191): a check
    /// descends the subtree of the moved value and looks for the destination, O(size of the moved subtree); moving
    /// an owner costs nothing. Checks that would have to read shared-mutable storage fall back to ownership parents
    /// (`passes::hbc::ownership::descent`).
    #[default]
    Descent,
    /// ownership parents as in `parent`, and a check runs the walk up from the destination and the descent of the
    /// moved value in turn (`--ownership-repr=interleaved`): O(min(depth of the destination, size of the moved
    /// subtree))
    Interleaved,
}

impl OwnershipRepr {
    /// The lowerings with their names on the command line.
    const NAMED: [(&'static str, OwnershipRepr); 4] = [
        ("parent", OwnershipRepr::Parent),
        ("label", OwnershipRepr::Label),
        ("descent", OwnershipRepr::Descent),
        ("interleaved", OwnershipRepr::Interleaved),
    ];

    /// The names accepted on the command line (`--ownership-repr=<name>`).
    pub fn names() -> impl Iterator<Item = &'static str> {
        Self::NAMED.iter().map(|(name, _)| *name)
    }

    /// The representation named on the command line (one of [`Self::names`]).
    pub fn from_name(name: &str) -> Option<OwnershipRepr> {
        Self::NAMED.iter().find(|(n, _)| *n == name).map(|(_, repr)| *repr)
    }

    /// The name of the representation on the command line.
    pub fn name(self) -> &'static str {
        Self::NAMED.iter().find(|(_, repr)| *repr == self).map_or("parent", |(name, _)| *name)
    }

    /// Whether the header word of the ownership forest holds the root label of the object (otherwise its parent).
    pub fn labels(self) -> bool {
        self == OwnershipRepr::Label
    }

    /// Whether ownership checks descend the moved value, alone or in turn with the walk up from the destination.
    pub fn descends(self) -> bool {
        matches!(self, OwnershipRepr::Descent | OwnershipRepr::Interleaved)
    }
}

/// How code states that runtime checks are not acceptable in it (book: `hbc/static-mode.md`): the checks of the
/// [`CheckCategory`]s it names are compile errors where they remain. Ordered by strictness: where several declarations
/// request a category, the stricter one applies.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum StaticMode {
    /// `@strict` / `--strict` (D104): the checks the compiler inserts are errors, the checks of `assume` statements
    /// are allowed (every runtime check is written in the source)
    Strict,
    /// `@static` / `--static`: the checks of `assume` statements are errors, too
    Checks,
}

impl StaticMode {
    /// Every mode, the strictest last.
    pub const ALL: [StaticMode; 2] = [StaticMode::Strict, StaticMode::Checks];

    /// The name of the mode in diagnostics.
    pub fn name(self) -> &'static str {
        match self {
            StaticMode::Strict => "strict mode",
            StaticMode::Checks => "static mode",
        }
    }

    /// The name of the attribute and of the flag that request the mode (`strict`: `@strict`, `--strict`).
    pub fn keyword(self) -> &'static str {
        match self {
            StaticMode::Strict => "strict",
            StaticMode::Checks => "static",
        }
    }
}

/// The solver tier of the conditions (D216, `passes::hbc::conditions::solver`): whether the obligations that the
/// fact engine cannot decide go to z3, and with which deterministic resource limit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SolverSettings {
    /// `--solver=z3` (the default) or `--solver=none`
    pub enabled: bool,
    /// z3's resource limit (`rlimit`) of each check of a query (`--solver-rlimit=N`): counted in z3's own steps, so
    /// that a verdict never depends on the load of the machine; an exhausted limit means "not known to hold"
    pub rlimit: u32,
    /// whether z3 can be asked now. Where it is not loaded yet (the language server on the website loads it with the
    /// first run of a program), what it would decide stays undecided, and so do the diagnostics that rest on it
    /// ([`crate::utils::diag::Diag::undecided`]).
    pub available: bool,
}

impl SolverSettings {
    /// The default resource limit: a fraction of a second for the hardest queries on current machines, far more
    /// than the queries of conditions that z3 decides at all usually need.
    pub const DEFAULT_RLIMIT: u32 = 1_000_000;

    /// The solver tier turned off (`--solver=none`).
    pub fn off() -> SolverSettings {
        SolverSettings { enabled: false, ..SolverSettings::default() }
    }
}

impl Default for SolverSettings {
    fn default() -> SolverSettings {
        SolverSettings { enabled: true, rlimit: SolverSettings::DEFAULT_RLIMIT, available: true }
    }
}

/// A condition or a runtime check that the solver tier proved (D216): its subject and where it is. Listed by the
/// report as its own class, since the proof relies on the solver.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SolverProof {
    /// the function whose body holds the obligation or the check
    pub item: DefId,
    pub span: Span,
    /// what was proven: `the precondition `x * y <= 100` of `f``, `the overflow check of `w * h``
    pub subject: String,
    pub kind: SolverProofKind,
}

/// What the solver proved: an obligation the program must meet (a condition), or a runtime check that it removed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum SolverProofKind {
    Condition,
    Check,
}

/// An `ensure` in a test that the compiler did not prove (book: `items/functions.md`, "Parameterized tests"): in a
/// test it is no compile error but makes the test fail, since a test passes only if its `ensure` holds for every
/// input the preconditions admit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnprovenClaim {
    pub test: DefId,
    pub span: Span,
    /// the condition as written
    pub text: String,
    /// whether it is false whenever the statement is reached (otherwise just not proven)
    pub refuted: bool,
}

/// A category of runtime checks, which static and strict mode forbid where it is requested: by an argument of `@static`
/// or `@strict`, `--static=` or `--strict=` (D-2026-12-25y). `all`, or no argument, requests every category, also those
/// added later. Every kind of check belongs to exactly one category, except the check of an `assume`: the program wrote
/// it, and only the mode decides about it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CheckCategory {
    /// memory safety and deadlock freedom: links into destroyed or relocated storage, conflicting views, ownership
    /// cycles, isolation, waiting under a lock (`L`, `R`, `A`, `O`, `T`, `D`)
    Memory,
    /// the bounds checks of indexing (`B`) and of slices
    Bounds,
    /// the integer operations that may panic: overflows (`V`) and divisions by zero (`Z`) of the report
    Arith,
    /// the stack checks (`P`) of recursions whose depth is not proven
    Stack,
    /// the claims of the program that are not proven: preconditions at calls (`C`), measures (`M`) and `unreachable`
    /// (`N`)
    Contract,
}

impl CheckCategory {
    /// Every category, in the order of their names in messages.
    pub const ALL: [CheckCategory; 5] = [
        CheckCategory::Memory,
        CheckCategory::Bounds,
        CheckCategory::Arith,
        CheckCategory::Stack,
        CheckCategory::Contract,
    ];

    /// The argument that requests the category (`@static(arith)`, `--strict=arith`).
    pub fn name(self) -> &'static str {
        match self {
            CheckCategory::Memory => "memory",
            CheckCategory::Bounds => "bounds",
            CheckCategory::Arith => "arith",
            CheckCategory::Stack => "stack",
            CheckCategory::Contract => "contract",
        }
    }

    /// The category requested by the argument `name`.
    pub fn from_name(name: &str) -> Option<CheckCategory> {
        CheckCategory::ALL.into_iter().find(|c| c.name() == name)
    }

    /// The checks of the category, for messages ("bounds checks").
    pub fn checks(self) -> &'static str {
        match self {
            CheckCategory::Memory => "memory-safety checks",
            CheckCategory::Bounds => "bounds checks",
            CheckCategory::Arith => "arithmetic checks",
            CheckCategory::Stack => "stack checks",
            CheckCategory::Contract => "contract checks",
        }
    }

    /// The category of the residual operations of kind `kind`; `None` for the check of an `assume`, which belongs to
    /// none, and for operations that are no checks: bookkeeping only remains while some check observes it, and waiting
    /// for a lock cannot fail.
    pub fn of_kind(kind: RtKind) -> Option<CheckCategory> {
        match kind {
            RtKind::LifetimeCheck
            | RtKind::RelocationCheck
            | RtKind::AccessCheck
            | RtKind::OwnershipCheck
            | RtKind::IsolationCheck
            | RtKind::DeadlockCheck
            | RtKind::FrozenCheck => Some(CheckCategory::Memory),
            RtKind::BoundsCheck => Some(CheckCategory::Bounds),
            RtKind::Unreachable | RtKind::MeasureCheck | RtKind::PreconditionCheck => Some(CheckCategory::Contract),
            RtKind::Assumption
            | RtKind::LinkCount
            | RtKind::ViewRegistration
            | RtKind::ParentUpdate
            | RtKind::LockAcquire => None,
        }
    }

    fn bit(self) -> u8 {
        1 << self as u8
    }
}

/// A set of [`CheckCategory`]s.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct CheckCategories(u8);

impl CheckCategories {
    /// What a list of categories may be, for messages.
    pub const EXPECTED: &'static str =
        "`all` or a comma-separated list of `memory`, `bounds`, `arith`, `stack` and `contract`";

    /// Every category (`all`).
    pub fn all() -> CheckCategories {
        CheckCategory::ALL.into_iter().fold(CheckCategories::default(), CheckCategories::with)
    }

    /// The set with `category` added.
    pub fn with(self, category: CheckCategory) -> CheckCategories {
        CheckCategories(self.0 | category.bit())
    }

    /// The set without `category`.
    pub fn without(self, category: CheckCategory) -> CheckCategories {
        CheckCategories(self.0 & !category.bit())
    }

    /// The categories of both sets.
    pub fn union(self, other: CheckCategories) -> CheckCategories {
        CheckCategories(self.0 | other.0)
    }

    pub fn contains(self, category: CheckCategory) -> bool {
        self.0 & category.bit() != 0
    }

    /// The names of the categories, in the order of [`CheckCategory::ALL`].
    pub fn names(self) -> Vec<&'static str> {
        CheckCategory::ALL.into_iter().filter(|c| self.contains(*c)).map(CheckCategory::name).collect()
    }

    /// The categories named by `list`: `all`, or a comma-separated list of category names ([`Self::EXPECTED`]);
    /// `None` if a name is unknown.
    pub fn parse(list: &str) -> Option<CheckCategories> {
        list.split(',').map(str::trim).try_fold(CheckCategories::default(), |set, name| match name {
            "all" => Some(CheckCategories::all()),
            _ => CheckCategory::from_name(name).map(|c| set.with(c)),
        })
    }
}

/// Where a static mode of an item is requested.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StaticOrigin {
    /// an attribute (`@static`, `@strict`) on the item, its `impl` block or its module
    Attribute(ModuleId, Span),
    /// a flag for the whole program (`--static`, `--strict`, with or without categories)
    Program,
    /// the rule that the standard library (`std`, `sal`, `cix`) is compiled in `@static(all)` mode
    Library,
}

/// A declaration of a mode: which one, for which categories, and where.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ModeRequest {
    pub mode: StaticMode,
    /// the categories it names; `None` for the form without arguments, which covers all
    pub named: Option<CheckCategories>,
    pub origin: StaticOrigin,
}

impl ModeRequest {
    /// The categories the declaration covers.
    pub fn categories(self) -> CheckCategories {
        self.named.unwrap_or_else(CheckCategories::all)
    }

    /// The flag that makes this request of `category` for the whole program: `--strict=bounds`, or `--strict` if the
    /// request names no categories.
    pub fn flag(self, category: CheckCategory) -> String {
        match self.named {
            Some(_) => format!("--{}={}", self.mode.keyword(), category.name()),
            None => format!("--{}", self.mode.keyword()),
        }
    }
}

/// What the declarations of an item (or the flags for the whole program) require: per category the strictest mode that
/// any of them requests for it, with that declaration.
///
/// The categories are independent: a `@static(memory)` function of a module declared `@!strict(bounds)` is static for
/// memory safety and strict for bounds checks. Only `assume` belongs to no category: static code has none, so one static
/// declaration, whatever it covers, forbids it in the whole item ([`Self::strictest`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct StaticDecl([Option<ModeRequest>; CheckCategory::ALL.len()]);

impl StaticDecl {
    /// The declaration of `mode` (`@static`, `@strict`) at `origin` for the categories `named`, or for all of them if
    /// it names none.
    pub fn new(mode: StaticMode, named: Option<CheckCategories>, origin: StaticOrigin) -> StaticDecl {
        let request = ModeRequest { mode, named, origin };
        StaticDecl(CheckCategory::ALL.map(|c| request.categories().contains(c).then_some(request)))
    }

    /// The declaration with the requests of both: for each category the stricter one (`self`'s if they are equally
    /// strict).
    pub fn max(self, other: StaticDecl) -> StaticDecl {
        let mut requests = self.0;
        for (mine, theirs) in requests.iter_mut().zip(other.0) {
            if theirs.map(|r| r.mode) > mine.map(|r| r.mode) {
                *mine = theirs;
            }
        }
        StaticDecl(requests)
    }

    /// The declaration that requests `category`, if there is one.
    pub fn category(&self, category: CheckCategory) -> Option<ModeRequest> {
        self.0[category as usize]
    }

    /// The strictest declaration, whatever it covers, if there is one.
    pub fn strictest(&self) -> Option<ModeRequest> {
        self.0.into_iter().flatten().reduce(|a, b| if b.mode > a.mode { b } else { a })
    }

    /// Whether the item is static for some category, so that it may not contain `assume`.
    pub fn forbids_assume(&self) -> bool {
        self.strictest().is_some_and(|r| r.mode == StaticMode::Checks)
    }
}

/// A source of uncertainty that prevented a proof (book: `hbc/report.md`, "Reasons").
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ReasonKind {
    /// a call through a function pointer, to an `extern` function, or to a function whose effects are not known
    UnknownCallee,
    /// no link points into the destroyed value but those that variables of calling functions hold, and the call in between
    /// is one of [`ReasonKind::UnknownCallee`]: the compiler does not know that it does not lead here. The detail names
    /// the call
    UnknownCaller,
    /// a link is loaded from or stored into a heap object (or another place whose lifetime is not bounded by a scope)
    StoredLink,
    /// the fact holds on some control-flow paths but not on others
    PathJoin,
    /// the fact holds in the first iteration of a loop but cannot be shown to hold in later ones
    Loop,
    /// a link variable links into the checked storage on every path to the check, and the check stays because the
    /// variable is not used afterwards on every path or the storage may not exist yet (a slice of a possibly empty
    /// array); the detail says which. Unlike [`ReasonKind::PathJoin`], no path rules the link out (D236)
    HeldLink,
    /// the accessed element depends on a value computed at run time
    DynamicIndex,
    /// the fact depends on the arguments passed by the callers
    Parameter,
    /// a view the function itself holds (a `lock` block, a match arm that binds in place, a context it started) may
    /// be held on the accessed storage; the detail says which and why the access conflicts with it
    HeldView,
    /// the storage may be used by several threads (contexts, shared-mutable storage)
    Threads,
    /// links may point into a heap object that lies in no tracked region (`passes::hbc::lifetime::regions`): such
    /// links are only tracked at run time
    HeapTarget,
    /// the program assumes the condition of an `assume` statement, which the analysis does not prove
    Assumed,
    /// another runtime operation (access or ownership checks and their bookkeeping) reads the
    /// metadata of a local variable, so the variable keeps its header and links into it stay counted
    MetadataUse,
    /// no link points into the destroyed value before the destruction, but one of its destructors, which run before the
    /// check, may leave one (or move something linked into the value); the detail and [`Reason::about`] name them
    Destructor,
    /// an optional place is destroyed or overwritten where the analysis cannot show that it is `none` (D132); the
    /// detail names the place. A missing fact rather than a cause: the report lists it as the reason the check is
    /// not proven
    MaybeSome,
    /// the destroyed value was removed from a structure that stays alive (moved out of a part of another value, or
    /// popped from an array), and only links stored in objects may point into it: whether such links are left
    /// depends on the contents of the structure, not on the code around the removal. Marks the check as an
    /// invariant of the data structure (D187) rather than a gap of the analysis; the detail names the structure
    Removal,
    /// the order of a lock relative to the locks the thread may hold is only known at run time (D142): it is
    /// reached through a link, or a lock on unnamed storage (ordered by address) may be held on some paths or by
    /// the callers
    LockOrder,
    /// two elements of one array are locked together, and more is locked inside one of them, which must have the greater
    /// index: the facts the analysis knows about the indices don't show that
    ElementOrder,
    /// an `unreachable` expression: the analysis of integer ranges and conditions finds a path to it on which nothing
    /// it knows rules the path out; the detail says which values it could not exclude
    MaybeReached,
    /// something in a guard (the detail names it) may change the value the `match` tested before
    GuardMayChange,
    /// the facts the analysis knows where a measure (`decreases e`) is checked do not show that it is smaller than
    /// where it was taken; the detail says what the compiler compared
    MaybeNotDecreasing,
    /// the facts the analysis knows at a call do not show the precondition of the called function (D-2026-12-22l);
    /// the detail names the precondition and, where the solver found one, inputs for which it fails
    UnprovenPrecondition,
    /// a destructor may run the code while a destruction walks storage that the operation may change (frozen check
    /// `F`); the detail names a destructor that reaches the function
    RunByDestructor,
}

/// Why a runtime operation could not be removed, with what would let the analysis remove it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Reason {
    pub kind: ReasonKind,
    /// what exactly failed, e.g. "the field `Node.prev` can hold links into a `Node`"
    pub detail: String,
    /// a change to the program after which the analysis proves the check, where the analysis knows one; the
    /// report states it instead of the generic advice of the kind (D87)
    pub remedy: Option<Remedy>,
    /// the condition that proves the check where it holds right before the checked operation, as written in the source
    /// (`i < xs.len`), where the analysis can name it: strict mode offers to `assume` it
    pub condition: Option<String>,
    /// the declarations the reason is about (e.g. the field `Node.prev`), shown as locations by static-mode errors
    pub about: Vec<DefId>,
    /// for access checks: the views the access may conflict with, by what holds them, with the registration of each
    /// view of the running function (`None`: a view of a caller), whose locations the report labels
    pub views: Vec<(ViewHolder, Option<InstrId>)>,
    /// for checks on heap storage: the link creations of the program that may point into the checked storage (for
    /// a relocation check: into the elements of the growable array), which the report shows in the user's code
    pub origins: Vec<LinkOrigin>,
}

/// A link creation (`&place`, a slice) of the program that may point into the storage a check inspects.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LinkOrigin {
    /// the function that creates the link
    pub owner: DefId,
    /// the link creation, in the module of `owner`
    pub span: Span,
}

/// What holds a view that an access may conflict with (book: `hbc/links-views.md`, "Held views"). The report words
/// an access check after it: the conflict, why it matters and how to avoid it differ between them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ViewHolder {
    /// a `lock` block on ordinary storage, until the block ends
    Lock,
    /// a match arm (or the pattern of an `if` or `while`) that binds a payload in place (D121), until the arm ends:
    /// the matched value must keep its variant and payload while the bindings point into it
    Arm,
    /// the guard of a `match` arm that links to a part of the matched value, until the use of the link ends. It holds
    /// the matched place only: writes beside it do not conflict
    Guard,
    /// a running task that uses the storage by link, until its future is joined
    Context,
}

impl Reason {
    /// The reason of kind `kind` with the detail `detail` and nothing else.
    pub fn new(kind: ReasonKind, detail: impl Into<String>) -> Reason {
        Reason {
            kind,
            detail: detail.into(),
            remedy: None,
            condition: None,
            about: Vec::new(),
            views: Vec::new(),
            origins: Vec::new(),
        }
    }

    /// The reason with a change that removes the check (see [`Reason::remedy`]).
    pub fn remedy(mut self, remedy: Option<Remedy>) -> Reason {
        self.remedy = remedy;
        self
    }

    /// The reason with the condition that proves the check (see [`Reason::condition`]).
    pub fn condition(mut self, condition: Option<String>) -> Reason {
        self.condition = condition;
        self
    }

    /// The reason with the views it is about (see [`Reason::views`]).
    pub fn views(mut self, views: Vec<(ViewHolder, Option<InstrId>)>) -> Reason {
        self.views = views;
        self
    }

    /// The reason with the declarations it is about.
    pub fn about(mut self, defs: Vec<DefId>) -> Reason {
        self.about = defs;
        self
    }

    /// The reason with the link creations that may point into the checked storage (see [`Reason::origins`]).
    pub fn origins(mut self, origins: Vec<LinkOrigin>) -> Reason {
        self.origins = origins;
        self
    }
}

/// A change to the program after which a check is proven: the advice, and the edit that makes it if it is one
/// insertion or replacement (a quick fix of the editor).
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Remedy {
    /// the advice as a sentence: "add the precondition `src < verts.len` to the parameter `src` of `bfs`"
    pub hint: String,
    pub insertion: Option<Insertion>,
}

/// An insertion of text into the source of the module of the check's item, which may replace the source text that
/// starts there (`replaced` bytes: a statement wrapped in a test).
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Insertion {
    /// the title of the quick fix: "add the precondition `src < verts.len`"
    pub title: String,
    /// the byte offset the text is inserted at
    pub at: usize,
    pub text: String,
    /// the number of bytes from `at` that the text replaces (0 for a plain insertion)
    pub replaced: usize,
}

impl Insertion {
    /// The insertion of `text` at the byte offset `at`, replacing nothing.
    pub fn new(title: String, at: usize, text: String) -> Insertion {
        Insertion { title, at, text, replaced: 0 }
    }

    /// The source range the text replaces (empty for a plain insertion).
    pub fn span(&self) -> crate::datastructures::span::Span {
        crate::datastructures::span::Span::new(self.at, self.at + self.replaced)
    }
}

/// A quick fix of a report entry: an insertion into the source of the module of the entry's site.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EntryFix {
    /// what the fix does: "add the precondition `players.len > 0`"
    pub title: String,
    /// where the text is inserted, `file:line:col`
    pub location: String,
    /// the byte offset the text is inserted at (not part of the JSON form)
    #[serde(skip)]
    pub at: usize,
    /// the inserted text
    pub insert: String,
    /// the number of bytes from the location that the text replaces (left out of the JSON form for a plain
    /// insertion)
    #[serde(skip_serializing_if = "is_zero")]
    pub replaced: usize,
}

impl EntryFix {
    /// The source range the text replaces (empty for a plain insertion).
    pub fn span(&self) -> crate::datastructures::span::Span {
        crate::datastructures::span::Span::new(self.at, self.at + self.replaced)
    }
}

fn is_zero(n: &usize) -> bool {
    *n == 0
}

/// The reason detail of a bookkeeping operation that the checks named `names` ("L0003 in `main`", at least one)
/// need: "the check L0003 in `main` needs it".
pub fn needed_by(names: &[String]) -> String {
    match names {
        [one] => format!("the check {one} needs it"),
        _ => format!("the checks {} need it", names.join(", ")),
    }
}

/// Result of the static analysis for one runtime operation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Verdict {
    /// the check cannot fail / the bookkeeping cannot be observed: the operation is erased
    Proven,
    /// the check fails whenever it is executed: a compile error (in optimized mode)
    Refuted(String),
    /// the operation stays; the reasons explain why
    Residual(Vec<Reason>),
}

impl Verdict {
    /// Whether the operation remains for a reason of kind `kind`.
    pub fn remains_for(&self, kind: ReasonKind) -> bool {
        matches!(self, Verdict::Residual(reasons) if reasons.iter().any(|r| r.kind == kind))
    }
}

/// An instrumentation site with its verdict.
#[derive(Debug, Clone)]
pub struct Classified {
    pub info: InstrInfo,
    pub verdict: Verdict,
    /// the `assume` that the program could write instead of the check, if its kind has a memory predicate
    pub assumable: Option<Assumable>,
    /// for a kept bookkeeping operation: the checks (and tests) that may observe it, which it exists for (D133)
    pub observers: Vec<InstrId>,
}

/// The condition of an `assume` that states what a check tests (`unlinked(node)`, `i < xs.len`), and where the program
/// can write it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Assumable {
    pub condition: String,
    pub place: AssumePlace,
}

/// Where the program can write the `assume` of a check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AssumePlace {
    /// before the operation at the span, as a statement of its own if the operation starts its line
    Before(Span),
    /// before the operation, which is a part of a statement that has no place in front of it
    Operation,
    /// at the end of the scope whose end runs the check
    ScopeEnd,
}

impl Classified {
    /// Whether the analysis removed the operation (it is proven).
    pub fn erased(&self) -> bool {
        self.verdict == Verdict::Proven
    }
}

/// All instrumentation sites of a program after hybrid borrow checking, sorted by id.
#[derive(Debug, Clone, Default)]
pub struct InstrTable {
    pub mode: HbcMode,
    pub entries: Vec<Classified>,
    /// checks removed by an option although not proven (`--no-cycle-checks`); their verdict is `Proven`
    pub disabled: HashSet<InstrId>,
    /// proven checks erased because an earlier check that dominates them subsumes them, with that check
    pub subsumed: HashMap<InstrId, InstrId>,
    /// how the `lock` blocks on shared-mutable storage are lowered: counted, and block by block
    pub locks: LockSummary,
    pub lock_blocks: Vec<LockBlock>,
}

/// How one target of a `lock` block on shared-mutable storage is lowered (`passes::hbc::concurrency::locks`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum LockCost {
    /// nothing is acquired: no other thread can be inside a conflicting block
    None,
    /// one atomic access instead of the lock (by default; not with `--no-atomic-locks`)
    Atomic,
    /// the reader-writer lock is acquired
    Lock,
}

/// The lowering of one `lock` block on shared-mutable storage.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LockBlock {
    /// the acquisition of the block
    pub id: InstrId,
    /// what each target names (`` `total` ``) and how it is lowered, in the order of the block
    pub targets: Vec<(String, LockCost)>,
}

impl LockBlock {
    /// The cost of the whole block: a lock if one of its targets is acquired, nothing if none needs anything.
    pub fn cost(&self) -> LockCost {
        let costs = || self.targets.iter().map(|(_, c)| *c);
        if costs().any(|c| c == LockCost::Lock) {
            LockCost::Lock
        } else if costs().any(|c| c == LockCost::Atomic) {
            LockCost::Atomic
        } else {
            LockCost::None
        }
    }
}

/// How the `lock` blocks of a program on shared-mutable storage are lowered (`passes::hbc::concurrency::locks`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize)]
pub struct LockSummary {
    /// `lock` blocks on shared-mutable storage
    pub blocks: usize,
    /// blocks without any synchronisation left: no other thread can be inside a conflicting block
    pub erased: usize,
    /// blocks lowered to one atomic access
    pub atomic: usize,
    /// blocks that acquire at least one lock
    pub kept: usize,
    /// the lock targets of all blocks, and how many of them are still acquired
    pub targets: usize,
    pub kept_targets: usize,
}

impl InstrTable {
    /// The number of runtime operations MIR construction inserted.
    pub fn total(&self) -> usize {
        self.entries.len()
    }
}

// ------------------------------------------------------------------------------------------------
// REPORT
// ------------------------------------------------------------------------------------------------

/// What a report entry is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum EntryKind {
    Check,
    /// the check of an `assume` statement (`S`)
    #[serde(rename = "check (assumed)")]
    AssumedCheck,
    /// a check that states an invariant of the program's data structure rather than a gap of the analysis
    /// (D187): see [`ReasonKind::Removal`]
    #[serde(rename = "check (invariant)")]
    InvariantCheck,
    Bookkeeping,
    /// an `unsafe` context (`U`): memory safety is assumed there, not checked
    Unsafe,
    /// an operation that may wait for another thread (`K`)
    Blocking,
    /// the test of a memory predicate (`if unlinked(x)`): it reads the metadata of a check, but cannot fail
    Test,
}

impl EntryKind {
    /// The name of the kind in the text report.
    pub fn name(self) -> &'static str {
        match self {
            EntryKind::Check => "check",
            EntryKind::AssumedCheck => "check (assumed)",
            EntryKind::InvariantCheck => "check (invariant)",
            EntryKind::Bookkeeping => "bookkeeping",
            EntryKind::Unsafe => "unsafe",
            EntryKind::Blocking => "blocking",
            EntryKind::Test => "test",
        }
    }
}

/// The operation of the isolation check (`T`) of a value that moves into shared-mutable storage, as the description of
/// its site says it: `value` names the value, `into` the storage (`passes::hbc::sync_moves`).
pub fn sync_move_operation(value: &str, into: &str) -> String {
    format!("{SYNC_MOVE}{value} into {into}")
}

/// Whether `operation` is the operation of an isolation check built by [`sync_move_operation`] (the other isolation
/// checks are those of task starts).
pub fn is_sync_move(operation: &str) -> bool {
    operation.starts_with(SYNC_MOVE)
}

const SYNC_MOVE: &str = "moving ";

/// The operation of the access check (`A`) that targets of a `lock` block are different storage, as the description
/// of its site says it: `pairs` names the pairs of targets ("`*a` and `*b`").
pub fn distinct_locks_operation(pairs: &[String]) -> String {
    format!("{DISTINCT_LOCKS}{} in one block", pairs.join(", "))
}

/// Whether `operation` is the operation of an access check built by [`distinct_locks_operation`] (the other access
/// checks are those of accesses while a view may be held).
pub fn is_distinct_locks(operation: &str) -> bool {
    operation.starts_with(DISTINCT_LOCKS)
}

const DISTINCT_LOCKS: &str = "locking ";

/// The end of the operation of an `N` check behind a guard, which tells it from that of an `unreachable`.
pub const GUARD_CLAIM: &str = "must leave the matched value as it is";

/// Whether `operation` is the operation of the check behind a guard ([`GUARD_CLAIM`]).
pub fn is_guard_claim(operation: &str) -> bool {
    operation.ends_with(GUARD_CLAIM)
}

/// The end of the operation of a measure check (`M`) before a recursive call, which tells it from that of a loop.
pub const RECURSIVE_CALL: &str = "in every recursive call";

/// Category of a report entry: the property that is checked (or assumed).
pub fn category(kind: RtKind) -> &'static str {
    match kind {
        RtKind::LifetimeCheck | RtKind::LinkCount => "lifetime",
        RtKind::RelocationCheck => "relocation",
        RtKind::AccessCheck | RtKind::ViewRegistration => "access",
        RtKind::OwnershipCheck | RtKind::ParentUpdate => "ownership",
        RtKind::BoundsCheck => "bounds",
        RtKind::IsolationCheck => "isolation",
        RtKind::LockAcquire => "blocking",
        RtKind::DeadlockCheck => "deadlock",
        RtKind::Assumption => "condition",
        RtKind::Unreachable => "reachability",
        RtKind::MeasureCheck => "termination",
        RtKind::PreconditionCheck => "precondition",
        RtKind::FrozenCheck => "destruction",
    }
}

/// A check of the report, named by its item and id (`List::push_back`, `L0002`).
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct CheckRef {
    pub item: String,
    pub check: String,
}

/// One entry of the instrumentation report.
#[derive(Debug, Clone, Serialize)]
pub struct ReportEntry {
    /// e.g. `L0003`
    pub id: String,
    pub kind: EntryKind,
    pub category: String,
    /// `file:line:col`
    pub location: String,
    pub operation: String,
    /// the headline as a sentence: what happens and why it needs a runtime operation, e.g. "overwriting `prev.next`
    /// destroys the `Node` it holds, and the compiler cannot prove that no link still points into it"
    pub message: String,
    /// the explanation as complete sentences: what is checked, why it cannot be proven, why an old value may not be
    /// `none` (the prose form of `checks`, `reasons` and `unproven`)
    pub explanation: Vec<String>,
    /// for checks and tests: what is checked at run time, in plain words
    pub checks: Option<String>,
    /// why the operation is needed here
    pub reasons: Vec<String>,
    /// for checks: what the compiler does not know, so that it could not prove the check
    pub unproven: Vec<String>,
    pub hints: Vec<String>,
    /// for bookkeeping: the checks (and tests) it exists for, which read what it maintains (D133)
    pub observed_by: Vec<CheckRef>,
    /// the kind of runtime operation (`None` for unsafe contexts; not part of the JSON form)
    #[serde(skip)]
    pub rt: Option<RtKind>,
    /// the module and span of the operation, for showing it in the source (not part of the JSON form)
    #[serde(skip)]
    pub site: (ModuleId, Span),
    /// related locations in the module of the site, with messages (not part of the JSON form)
    #[serde(skip)]
    pub related: Vec<(Span, String)>,
    /// the insertions that apply the hints, in the module of the site (quick fixes, D242)
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub fixes: Vec<EntryFix>,
    /// for an entry of a library function that the program's own code reaches: where the operation is in the
    /// library. The entry is then listed in the program's function with the first call that reaches it, at that
    /// call (`location`, `site`)
    #[serde(skip_serializing_if = "Option::is_none")]
    pub inside: Option<LibrarySite>,
    /// with `inside`: the calls in the program's own code that reach the operation (the outermost calls into the
    /// library), the first one being the entry's location
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub called_at: Vec<SourceSite>,
    /// for relocation checks: where the links that may point into the elements come from in the program's own code
    /// (a link creation, or a call of a library function that returns such a link)
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub links_from: Vec<SourceSite>,
    /// whether an earlier entry of the function is the same operation: loop versioning compiles a loop twice, so its
    /// operations are checked in either version. Both are listed and counted; an editor marks the operation once
    #[serde(skip)]
    pub in_loop_copy: bool,
}

impl ReportEntry {
    /// The key that identifies the entry's operation in the report: the item that contains it (the library
    /// function for an entry listed at a call into the library) and its id. `item` is the item listing the entry.
    pub fn key<'e>(&'e self, item: &'e str) -> (&'e str, &'e str) {
        (self.inside.as_ref().map_or(item, |l| l.item.as_str()), self.id.as_str())
    }
}

/// Where the operation of an entry listed at a call into the library is in the library.
#[derive(Debug, Clone, Serialize)]
pub struct LibrarySite {
    /// the library function, e.g. `collections::Map[usize, usize]::insert`
    pub item: String,
    /// `file:line:col`
    pub location: String,
    /// the module and span of the operation (not part of the JSON form)
    #[serde(skip)]
    pub site: (ModuleId, Span),
}

/// A place in the program's own code that an entry refers to: a call that reaches it, or where a link comes from.
#[derive(Debug, Clone, Serialize)]
pub struct SourceSite {
    /// the function that contains it
    pub item: String,
    /// `file:line:col`
    pub location: String,
    /// its source text, e.g. `m.get(&n)`
    pub code: String,
    /// what happens there, as the label of the location: "returns a link that may point into the elements"
    pub what: String,
    /// the module and span (not part of the JSON form)
    #[serde(skip)]
    pub site: (ModuleId, Span),
}

/// The entries of one item.
#[derive(Debug, Clone, Serialize)]
pub struct ItemReport {
    /// item path, e.g. `List::push_back`
    pub item: String,
    /// `file:line` of the item
    pub location: String,
    pub entries: Vec<ReportEntry>,
}

/// The totals of the report.
#[derive(Debug, Clone, Default, Serialize)]
pub struct ReportSummary {
    pub mode: String,
    /// checks, including the assumed ones and the arithmetic ones (integer operations that may panic, D-2026-12-17a),
    /// which are no instrumentation sites and therefore not among `instrumented`
    pub checks: usize,
    /// checks of `assume` statements
    pub assumed: usize,
    /// checks that state an invariant of a data structure ([`EntryKind::InvariantCheck`])
    pub invariant: usize,
    pub bookkeeping: usize,
    /// remaining bookkeeping of the operations the program writes itself (`lock` blocks, match arms that bind in
    /// place, `assume`), which only `--report=all` lists: counted apart from `bookkeeping`, outside of
    /// `instrumented`, so that its run-time cost stays visible
    #[serde(skip_serializing_if = "is_zero")]
    pub explicit_bookkeeping: usize,
    /// `unsafe` contexts (`U` entries)
    #[serde(rename = "unsafe")]
    pub unsafe_contexts: usize,
    /// `unsafe` contexts of the runtime written in oof (the layer `rt`, D-2026-12-22j) that the program compiles:
    /// trusted like the rest of liboof, so not listed as entries, but counted
    #[serde(skip_serializing_if = "is_zero")]
    pub runtime_unsafe: usize,
    /// the functions of the runtime written in oof that the program compiles
    #[serde(skip_serializing_if = "is_zero")]
    pub runtime_functions: usize,
    /// operations that may wait for another thread
    pub blocking: usize,
    /// tests of memory predicates (outside of `assume` statements)
    pub tests: usize,
    pub functions: usize,
    /// runtime operations of the full instrumentation, including one stack check per function of a recursion
    pub instrumented: usize,
    /// runtime operations erased by the static analysis (stack checks: recursions proven bounded)
    pub eliminated: usize,
    /// checks among `eliminated` that an earlier check subsumes ([`Report::subsumed`])
    pub subsumed: usize,
    /// ownership cycle checks removed by `--no-cycle-checks` (not proven: cycles they would catch leak)
    pub disabled_cycle_checks: usize,
    /// stack checks (`P`), counted among the checks
    pub stack_checks: usize,
    /// conditions and checks proven by the solver (D216; [`Report::solver_proven`]): no runtime operations, counted
    /// apart
    #[serde(skip_serializing_if = "is_zero")]
    pub solver_proven: usize,
    /// the runtime checks among `solver_proven` (overflow, division and bounds checks), the rest are conditions
    #[serde(skip_serializing_if = "is_zero")]
    pub solver_proven_checks: usize,
    /// the checks by category (`lifetime`, `relocation`, `bounds`, `stack`, `arithmetic`, ...), adding up to `checks`
    pub by_category: BTreeMap<String, usize>,
    /// the lowering of the `lock` blocks on shared-mutable storage (only with the operations the program writes
    /// itself, `--report=all`, and if there are such blocks)
    #[serde(skip_serializing_if = "Option::is_none")]
    pub locks: Option<LockSummary>,
}

/// The instrumentation report of a program (book: `hbc/report.md`).
#[derive(Debug, Clone, Default, Serialize)]
pub struct Report {
    pub items: Vec<ItemReport>,
    pub summary: ReportSummary,
    /// whether the text forms show the arithmetic checks of a function as one group (the default report; with
    /// `--report=all` each has a group of its own; not part of the JSON form, which lists every entry)
    #[serde(skip)]
    pub group_arithmetic: bool,
    /// the stack bounds of the built program (none without an executable)
    #[serde(skip_serializing_if = "Option::is_none")]
    pub stack: Option<StackUse>,
    /// every `lock` block on shared-mutable storage with its lowering (only in the JSON form: the text report counts
    /// them, with `--report=all`)
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub locks: Vec<ReportLock>,
    /// the checks erased because an earlier check subsumes them, by item and position
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub subsumed: Vec<SubsumedCheck>,
    /// the conditions and checks proven by the solver (D216), by item and position: a class of their own, since
    /// their proofs rely on z3
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub solver_proven: Vec<ReportSolverProof>,
    /// the values given up by error-path destructors where error exits leave their functions (only in the JSON form:
    /// they are no runtime checks; the language server shows them at the exits)
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub error_releases: Vec<ReportErrorRelease>,
}

/// A value given up by the error-path destructor of its type (`@implicit(on_error)`) at an error exit, in the JSON
/// report.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ReportErrorRelease {
    /// item path of the function the exit is in
    pub item: String,
    /// `file:line:col` of the error exit (the forwarded call or the `oof`)
    pub location: String,
    /// the value given up, e.g. `` `f` ``
    pub value: String,
    /// the method that gives it up, e.g. `File::drop` or `Tx::abort`
    pub destructor: String,
    /// the call the exit makes, e.g. `f->drop()`
    pub call: String,
}

/// A check erased because an earlier check that dominates it passed, and nothing since could have made it fail: its
/// status in the report (erased) with that check as the reason.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SubsumedCheck {
    /// item path of the function the check is in
    pub item: String,
    /// e.g. `A0004`
    pub id: String,
    /// `file:line:col` of the check
    pub location: String,
    /// the subsuming check (in the same function), e.g. `A0002`
    pub by: String,
    /// `file:line:col` of the subsuming check
    pub by_location: String,
}

/// A condition or a runtime check proven by the solver (D216) in the report.
#[derive(Debug, Clone, Serialize)]
pub struct ReportSolverProof {
    /// item path of the function whose code must satisfy the condition
    pub item: String,
    /// `file:line:col` of the obligation (the call, the assignment, the construction or the return)
    pub location: String,
    /// what was proven: `the precondition `x * y <= 100` of `f``, `the overflow check of `w * h``
    pub condition: String,
    /// whether it is a condition or a runtime check
    pub kind: SolverProofKind,
}

/// A `lock` block on shared-mutable storage in the JSON report: what it costs at run time (D186).
#[derive(Debug, Clone, Serialize)]
pub struct ReportLock {
    /// item path of the function the block is in
    pub item: String,
    /// `file:line:col` of the block
    pub location: String,
    /// `none`, `atomic` or `lock` (see [`LockBlock::cost`])
    pub lowering: LockCost,
    pub targets: Vec<ReportLockTarget>,
}

/// A target of a `lock` block in the JSON report.
#[derive(Debug, Clone, Serialize)]
pub struct ReportLockTarget {
    /// the locked place, e.g. `` `total` ``
    pub target: String,
    pub lowering: LockCost,
}
