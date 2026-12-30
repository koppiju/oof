//! Mid-level IR: a control-flow graph of basic blocks over places.
//!
//! MIR is where memory safety is analysed and instrumented. Compared to HIR it
//!
//! - has explicit control flow (basic blocks and terminators),
//! - evaluates every expression into a temporary local, so operands are places or constants,
//! - makes storage explicit (`StorageLive`/`StorageDead`), and distinguishes moves from copies,
//! - makes destruction explicit (`Drop`, refined into groups by drop elaboration),
//! - contains runtime operations (`Rt`) inserted by instrumentation lowering, each with a stable id.

use crate::datastructures::instrumentation::ViewHolder;
use crate::datastructures::ir::hir::{CaptureMode, Intrinsic};
use crate::datastructures::types::conditions::{CondExpr, PartStep, TermStep, VarCond};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::TyId;
use crate::datastructures::ir::ast::{BinOp, NodeId, UnOp};
use crate::datastructures::span::Span;
use crate::utils::fx_hash::FxHashSet;

/// A local of a MIR body (the return place, a parameter, a variable or a temporary): an index into [`Body::locals`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Local(pub u32);

/// A basic block of a MIR body: an index into [`Body::blocks`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(pub u32);

/// The return place of every body. In a fallible function (`T f(..) !E`) it has the type `Result { ok: T, .. }`:
/// it holds a success until a `Failure` is assigned to it, and the returned value is stored into its `Payload`.
pub const RETURN_PLACE: Local = Local(0);

/// The message of the [`TerminatorKind::Panic`] of `x?!` when `x` is `none`.
pub const UNWRAPPED_NONE: &str = "unwrapped none";

/// A value given up by the error-path destructor of its type (the method marked `@implicit(on_error)`, book:
/// `errors.md`, "Error-path destructors") where an error exit (`!`, `oof`) leaves a function. Not a runtime check: the
/// language server shows it as a hint at the exit, and `--report=json` lists it under `error_releases`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ErrorRelease {
    /// the function the exit is in
    pub item: DefId,
    /// the error exit: the forwarded call (`f()!`) or the `oof`
    pub module: ModuleId,
    pub span: Span,
    /// the value given up, e.g. `` `f` `` or "a temporary value"
    pub value: String,
    /// the method that gives it up, e.g. `File::drop` or `Tx::abort`
    pub destructor: String,
    /// the name of that method, e.g. `drop` or `abort`
    pub method: String,
}

impl ErrorRelease {
    /// The call the exit makes, as the program would write it: `f->drop()` for a named value, `File::drop(a temporary
    /// value)` otherwise.
    pub fn call(&self) -> String {
        match self.value.strip_prefix('`').and_then(|v| v.strip_suffix('`')).filter(|v| !v.contains('`')) {
            Some(place) => format!("{place}->{}()", self.method),
            None => format!("{}({})", self.destructor, self.value),
        }
    }
}

/// The MIR of a function: its locals and its control-flow graph of basic blocks (the entry is block 0), with what
/// hybrid borrow checking decided about it.
#[derive(Debug, Clone)]
pub struct Body {
    pub owner: DefId,
    /// `locals[0]` is the return place, followed by the parameters
    pub locals: Vec<LocalDecl>,
    pub arg_count: usize,
    pub blocks: Vec<BasicBlock>,
    pub span: Span,
    /// Locals into which no link is counted (decided by hybrid borrow checking, `passes::hbc`): they carry no
    /// metadata header, so links into them are created with a null root and their `l` bookkeeping is a no-op.
    pub uncounted_roots: std::collections::BTreeSet<Local>,
    /// Link holders (locals of link type) whose links are not counted (decided by hybrid borrow checking,
    /// `passes::hbc::uncounted`): their retains are erased, and destroying or overwriting them releases nothing.
    pub uncounted_links: std::collections::BTreeSet<Local>,
    /// Temporaries that receive a value *unpacked* as a whole (an unpacking statement, a `match` arm binding an enum's
    /// payload by value, a `for` loop moving the elements out of an inline array, or a result whose value or error is
    /// moved out): every part is moved out of them or destroyed by the lowering, which consumes the value without
    /// running its destructor. So moves of their parts are never partial moves, and they are not destroyed as a whole.
    pub unpacked: std::collections::BTreeSet<Local>,
    /// The bindings of payload parts matched through a link, bound in place (D121): links derived from them must not
    /// outlive their arms (`passes::hbc::in_place`).
    pub in_place: std::collections::BTreeSet<Local>,
    /// The bindings among [`Self::in_place`] that a guard has for a variable of its pattern, with the expressions in
    /// the guard that link to the variable: while the guard runs, the variable names the matched part itself.
    pub guard_links: std::collections::BTreeMap<Local, Vec<Span>>,
    /// The temporaries that hold the sequence of a `for` loop (a link to it, or a slice), with the sequence as it is
    /// written (`rows[1]`): messages about such a link name the loop.
    pub loop_sequences: std::collections::BTreeMap<Local, String>,
    /// The bindings of `lock` blocks on shared-mutable storage, with the place each one locks: links derived from
    /// them must not outlive their blocks (`passes::hbc::lock_links`), since afterwards other threads may write the
    /// storage.
    pub sync_bindings: std::collections::BTreeMap<Local, Place>,
    /// The temporary links that `lock` blocks lock their shared-mutable targets through where the way to a target may
    /// change before the block ends, with the target as the program writes it.
    pub lock_links: std::collections::BTreeMap<Local, Place>,
    /// The bindings through which a held view is used (in-place bindings of match arms, bindings of `lock` blocks on
    /// ordinary storage), with the registration (`enter_view`) of their view: links derived from them are *lent*
    /// by the view's holder (D193, `passes::hbc::access::lending`).
    pub lenders: std::collections::BTreeMap<Local, InstrId>,
    /// The link parameters that take a hidden *lending flag* (D193): some calls pass a lent link for them, others
    /// do not; the flag tells the accesses through the parameter which one it is (`Lent::IfLent`).
    pub lending_flags: Vec<Local>,
    /// How the `lock` blocks of the body on shared-mutable storage are lowered where they do not acquire locks
    /// (decided by hybrid borrow checking, `passes::hbc::concurrency::locks`).
    pub locks: LockLowering,
    /// The pinned windows of the body (decided by hybrid borrow checking, `passes::hbc::pins`): chains of calls during
    /// which the count updates of the root a link points to are netted and applied once at the end.
    pub pinned: Vec<PinWindow>,
    /// The operations computed by assignments (`s = s + x`): the span of the assignment, the origin of its
    /// statement, mapped to the span of the operation (`s + x`), which the notes of its check mark. The statement
    /// keeps the span of the assignment, since the checks of the write to its place belong there.
    pub operation_spans: std::collections::BTreeMap<Span, Span>,
    /// The heads of the loops: the span of each loop, mapped to that of its part before the body (`while i < n`,
    /// `for x in xs`, `loop`), which the diagnostics about the loop mark.
    pub loop_heads: std::collections::BTreeMap<Span, Span>,
    /// The evaluations of the measures (`decreases e`) of the body: where all their checks are proven, hybrid
    /// borrow checking removes the temporaries that compute them (`passes::hbc::measures`).
    pub measures: Vec<MeasureEval>,
    /// The spans of the measures of the body's loops: the jump from each loop's latch, where its measure is checked,
    /// back to the loop's head carries the span of its measure, which marks the loop as measured for the
    /// termination inference (also after the check is erased, and in copies of the loop).
    pub measured_loops: Vec<Span>,
    /// The spans of the calls of the function itself by name that check its measure (`decreases e`) before the
    /// call: the termination inference counts the recursion as proven by the measure only if every call of the
    /// function itself in the final body is one of them (a call through a function pointer that hybrid borrow
    /// checking resolves to the function itself checks nothing).
    pub measured_calls: Vec<Span>,
}

/// The evaluation of a measure (`decreases e`; book: `items/capabilities.md`, "Measures"): the temporaries computing
/// what the checks `checks` compare. The temporaries are read by nothing else.
#[derive(Debug, Clone, PartialEq)]
pub struct MeasureEval {
    pub checks: Vec<InstrId>,
    pub temps: Vec<Local>,
}

/// A pinned window (`passes::hbc::pins`): from the call that ends the block `first` to the call that ends the block
/// `last`, the runtime adds the count updates of links to the address held in `pin` (when the window starts) to a
/// delta, and applies the delta when the call of `last` returns. Every block of the window after `first` has
/// exactly one predecessor, so control that reaches the end has passed the start.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PinWindow {
    pub pin: Local,
    pub first: BlockId,
    pub last: BlockId,
}

/// The lowering of the `lock` blocks of a body whose targets hybrid borrow checking removed.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct LockLowering {
    /// the link bindings of the blocks that are one atomic access to a shared-mutable global
    pub atomic: std::collections::BTreeMap<Local, AtomicLock>,
    /// whether a block without targets still counts as a held lock (a deadlock check of the program reads the
    /// count)
    pub count_erased: bool,
    /// with `count_erased`, the targets erased from the acquisitions of the blocks: they keep their place in the
    /// lock order, so that a lock-order check fails exactly where it failed before
    pub erased: std::collections::BTreeMap<InstrId, Vec<Place>>,
    /// the lock order of the program (the same in every body)
    pub order: std::sync::Arc<LockOrder>,
}

/// The lock order of a program (D142 ordered nesting, `passes::hbc::concurrency::order`): a thread acquires locks
/// only in increasing order of their keys `(level, address)`, which rules out deadlocks between `lock` blocks.
/// Shared-mutable globals have distinct levels, inferred from how the program nests their `lock` blocks; all other
/// shared-mutable storage has the level `u32::MAX` and is ordered by address, including the thread-local globals that
/// links lead to.
#[derive(Debug, Clone, Default, PartialEq)]
pub struct LockOrder {
    /// the level of every shared-mutable global
    pub levels: std::collections::BTreeMap<DefId, u32>,
    /// the globals of which the program takes a `&sync` link: a `lock` through a link may lock one of them
    pub linked: std::collections::BTreeSet<DefId>,
    /// the thread-local globals that links lead to (they have no level): a task may lock the variable of another one
    /// through a link, so its own must be ordered by address as well
    pub linked_tls: std::collections::BTreeSet<DefId>,
}

/// The mode in which a `lock` block holds the reader-writer lock of a shared-mutable root.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum LockMode {
    /// shared with other readers: the block reads the storage
    Read,
    /// exclusively: the block reads and writes the storage
    Write,
    /// shared with other frames (D142): the block writes parts of the storage only through inner locks
    /// ([`RtOpKind::InnerLock`]), so it excludes readers and writers, but not other frames
    Frame,
}

impl LockMode {
    pub fn of(mutable: bool) -> LockMode {
        if mutable { LockMode::Write } else { LockMode::Read }
    }

    /// Whether the block may write the storage (itself or through inner locks): it contends with every other
    /// block on the same storage.
    pub fn writes(self) -> bool {
        self != LockMode::Read
    }
}

/// The mode of an inner lock (D142) on a place inside a shared-mutable root.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum InnerMode {
    /// the block reads the place
    Read,
    /// the block writes the place
    Write,
    /// the block locks places inside the place further (an intention mark): for reading only, or (`true`) also
    /// for writing
    Intention(bool),
}

/// A target of an [`RtOpKind::InnerLock`]: a place inside the root at the depth `depth` of its ownership tree.
#[derive(Debug, Clone, PartialEq)]
pub struct InnerTarget {
    pub place: Place,
    pub depth: u32,
    pub mode: InnerMode,
}

/// A `lock` block lowered to one atomic access: the block works on a private copy of the global.
#[derive(Debug, Clone, PartialEq)]
pub struct AtomicLock {
    pub global: DefId,
    /// a write block: its assignment through the binding is a compare-and-swap loop; a read block loads the copy
    /// once, at the binding
    pub write: bool,
}

impl Body {
    /// The target of a `lock` block at `place` as the program writes it: `s.l` for the target of the temporary link
    /// that the block locks it through ([`Body::lock_links`]), else `place`. Only for messages and for what the type
    /// of the way there tells: the storage at the written place may be another by now.
    pub fn as_locked<'p>(&'p self, place: &'p Place) -> &'p Place {
        let written = self.lock_links.get(&place.local);
        written.filter(|_| place.global.is_none() && place.projection == [Projection::Deref]).unwrap_or(place)
    }

    /// The local that messages name for the holder `link` of a link: the binding of the `lock` block that locks its
    /// target through the temporary `link` ([`Body::lock_links`]), else `link`.
    pub fn named_holder(&self, link: Local) -> Local {
        let bound = |(_, p): &(&Local, &Place)| p.local == link && p.global.is_none();
        let binding = self.lock_links.get(&link).and_then(|_| self.sync_bindings.iter().find(bound));
        binding.map_or(link, |(b, _)| *b)
    }

    /// The registrations of the views that guards of the body hold.
    pub fn guard_views(&self) -> impl Iterator<Item = InstrId> {
        self.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
            StatementKind::Rt(RtOp { id, kind: RtOpKind::EnterView { holder: ViewHolder::Guard, .. }, .. }) => Some(*id),
            _ => None,
        })
    }

    /// Whether a frozen check (`F`) remains in the body.
    pub fn has_frozen_checks(&self) -> bool {
        let mut statements = self.blocks.iter().flat_map(|bb| &bb.statements);
        statements.any(|st| {
            matches!(&st.kind, StatementKind::Rt(op) if matches!(op.kind, RtOpKind::CheckNotFrozen { .. }))
        })
    }

    /// The body of `owner` with the locals `locals` (the return place, then `arg_count` parameters) and the blocks
    /// `blocks`, before hybrid borrow checking has decided anything about it.
    pub fn new(owner: DefId, locals: Vec<LocalDecl>, arg_count: usize, blocks: Vec<BasicBlock>, span: Span) -> Body {
        Body {
            owner,
            locals,
            arg_count,
            blocks,
            span,
            uncounted_roots: Default::default(),
            uncounted_links: Default::default(),
            unpacked: Default::default(),
            in_place: Default::default(),
            guard_links: Default::default(),
            loop_sequences: Default::default(),
            sync_bindings: Default::default(),
            lock_links: Default::default(),
            lenders: Default::default(),
            lending_flags: Default::default(),
            locks: Default::default(),
            pinned: Vec::new(),
            operation_spans: Default::default(),
            loop_heads: Default::default(),
            measures: Vec::new(),
            measured_loops: Vec::new(),
            measured_calls: Vec::new(),
        }
    }

    /// The block `id`.
    pub fn block(&self, id: BlockId) -> &BasicBlock {
        &self.blocks[id.0 as usize]
    }

    /// The declaration of the local `local`.
    pub fn local(&self, local: Local) -> &LocalDecl {
        &self.locals[local.0 as usize]
    }

    /// The parameters, in order.
    pub fn args(&self) -> impl Iterator<Item = Local> {
        (1..=self.arg_count as u32).map(Local)
    }

    /// The locals whose address is taken (by a link, a raw address or a slice of the local or of a part of it):
    /// they may change through the link, without an assignment naming them. A slice of an array stored in a local
    /// (`a[..]`) points into the local's own storage; a slice of a growable array points into its element storage
    /// (`(*v)[..]`). A link to a place reached through a dereference (`&(*l).f`) is not one to a part of `l`: it does
    /// not make `l` addressed.
    pub fn addressed_locals(&self) -> FxHashSet<Local> {
        self.locals_addressed_by(|_| true)
    }

    /// The locals that may change through a link, without an assignment naming them: those of
    /// [`Self::addressed_locals`] that a `mut` link, a `mut` slice or a raw address is taken of. Safe code cannot
    /// write through a shared link or slice, so a local that only shared ones are taken of keeps its value (and the
    /// facts about it) across the calls they are passed to, unless unsafe code writes through them: the
    /// analyses ask `TypeRel::writable_through_links` (pass 7, `shared_writes`), which counts those too. Raw
    /// addresses count whether `mut` or not: unsafe code may write through either.
    pub fn writable_through_links(&self) -> FxHashSet<Local> {
        self.locals_addressed_by(|rv| rv.mutably_linked_place().is_some() || matches!(rv, Rvalue::RawAddr { .. }))
    }

    /// The locals (or parts of locals, but not places reached through a dereference) that a link, raw address or
    /// slice accepted by `taken` is taken of.
    fn locals_addressed_by(&self, taken: impl Fn(&Rvalue) -> bool) -> FxHashSet<Local> {
        let statements = self.blocks.iter().flat_map(|bb| &bb.statements);
        statements
            .filter_map(|st| match &st.kind {
                StatementKind::Assign(
                    _,
                    rv @ (Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. }),
                ) if place.global.is_none() && !place.has_explicit_deref() && taken(rv) =>
                {
                    Some(place.local)
                }
                _ => None,
            })
            .collect()
    }
}

/// The declaration of a local of a MIR body.
#[derive(Debug, Clone)]
pub struct LocalDecl {
    pub ty: TyId,
    pub mutable: bool,
    /// a shared-mutable (`sync`) variable: its storage is a root with a reader-writer lock
    pub sync: bool,
    /// `None` for temporaries
    pub name: Option<String>,
    /// for a temporary that holds a copy of a pointer on the path to an assigned place: that pointer as the program
    /// names it (`h.back?!`), for messages
    pub path: Option<String>,
    pub span: Span,
    /// the condition of the variable (D148): every write to it (or, for a link that carries the condition of its
    /// target, through it) is followed by a [`CondObligation`]
    pub cond: Option<Box<VarCond>>,
}

impl LocalDecl {
    /// A temporary of the type `ty`.
    pub fn temporary(ty: TyId, span: Span) -> LocalDecl {
        LocalDecl { ty, mutable: true, sync: false, name: None, path: None, span, cond: None }
    }

    /// The name of the local as the program writes it: that of a variable, or the text of what the compiler's own
    /// local holds (`b?`); `None` for temporaries and for the other locals of the compiler (`<error>`, `<arg>`).
    pub fn written_name(&self) -> Option<&str> {
        self.name.as_deref().filter(|n| !n.starts_with('<'))
    }

    /// How messages name the local: by its written name, a copied pointer by its path; `None` for other temporaries.
    pub fn shown_name(&self) -> Option<&str> {
        self.written_name().or(self.path.as_deref())
    }
}

/// A basic block: statements executed in order, then the terminator that leaves the block.
#[derive(Debug, Clone)]
pub struct BasicBlock {
    pub statements: Vec<Statement>,
    pub terminator: Terminator,
}

impl BasicBlock {
    /// The instrumentation ids of the block: runtime operations, lifetime checks of destruction groups and the
    /// sites of its call (checks performed by intrinsics, the operations of context starts).
    pub fn instr_ids(&self) -> Vec<InstrId> {
        let statements = self.statements.iter().filter_map(|st| match &st.kind {
            StatementKind::Rt(op) => Some(op.id),
            StatementKind::DestroyGroup { check, .. } => *check,
            _ => None,
        });
        let call = match &self.terminator.kind {
            TerminatorKind::Call { callee, .. } => callee.sites(),
            _ => Vec::new(),
        };
        statements.chain(call).collect()
    }
}

/// Source information attached to statements and terminators.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Origin {
    pub span: Span,
    /// the AST node the operation was created for
    pub node: NodeId,
    /// whether it belongs to the writes of a joint assignment (`p.x, p.y = a, b`), with the bounds checks after the
    /// first of them: from there to the last write a declared condition over the written places may be false. What
    /// passes derive from a statement (the moves that detach an old value, blocks for drop flags) keeps it, since they
    /// take over the origin.
    pub joint_assignment: bool,
}

impl Origin {
    pub fn new(span: Span, node: NodeId) -> Origin {
        Origin { span, node, joint_assignment: false }
    }
}

// ------------------------------------------------------------------------------------------------
// PLACES AND OPERANDS
// ------------------------------------------------------------------------------------------------

/// A place: a local or a global with a path of projections (fields, elements, dereferences) into it.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Place {
    pub local: Local,
    pub projection: Vec<Projection>,
    /// `Some(def)` if the place is (inside) the global variable `def`; `local` is then ignored
    pub global: Option<DefId>,
}

impl Projection {
    /// The step as conditions tell the parts of a value apart ([`CondExpr::reads`]); `None` for a dereference.
    pub fn part_step(&self) -> Option<PartStep> {
        match self {
            Projection::Field(i) => Some(PartStep::Field(*i)),
            Projection::Deref => None,
            _ => Some(PartStep::Inside),
        }
    }
}

impl Place {
    /// The local `local` itself.
    pub fn local(local: Local) -> Place {
        Place { local, projection: Vec::new(), global: None }
    }

    /// The global variable `def` itself.
    pub fn global(def: DefId) -> Place {
        Place { local: RETURN_PLACE, projection: Vec::new(), global: Some(def) }
    }

    /// This place extended by the projection `p`.
    pub fn project(&self, p: Projection) -> Place {
        let mut projection = self.projection.clone();
        projection.push(p);
        Place { local: self.local, projection, global: self.global }
    }

    /// Whether the place may be the storage of the payload of an optional: it is named as the payload, or it is the
    /// target of a pointer, which can point to one (`if some(mut x) = &mut opt { f(&mut x) }`). A value stored there
    /// must keep the optional `some`.
    pub fn may_be_payload(&self) -> bool {
        matches!(self.projection.last(), Some(Projection::Payload | Projection::Deref))
    }

    /// The place extended by the projections `ps`.
    pub fn project_all(&self, ps: &[Projection]) -> Place {
        let mut projection = self.projection.clone();
        projection.extend_from_slice(ps);
        Place { local: self.local, projection, global: self.global }
    }

    /// The place of a term of a condition that starts at this place: its fields and dereferences (the final `.len`
    /// of a length term is not a projection).
    pub fn with_steps(&self, path: &[TermStep]) -> Place {
        let projections: Vec<Projection> = path
            .iter()
            .filter_map(|s| match s {
                TermStep::Field { index, .. } => Some(Projection::Field(*index)),
                TermStep::Deref => Some(Projection::Deref),
                TermStep::Len => None,
            })
            .collect();
        self.project_all(&projections)
    }

    /// Whether `prefix` is this place or a place containing it (same base, leading projections).
    pub fn starts_with(&self, prefix: &Place) -> bool {
        self.local == prefix.local && self.global == prefix.global && self.projection.starts_with(&prefix.projection)
    }

    /// The part of the value at `whole` that this place is, as conditions tell parts apart (empty: all of it); `None`
    /// if the place does not lie in it.
    pub fn part_of(&self, whole: &Place) -> Option<Vec<PartStep>> {
        let steps = || self.projection[whole.projection.len()..].iter().filter_map(Projection::part_step);
        self.starts_with(whole).then(|| steps().collect())
    }

    /// Whether the two places may overlap: they have the same base and the projections of one are a prefix of the
    /// other's (indices may be equal). Meaningful for places that are not reached through links. (Inlined: the move
    /// paths of elaboration ask it for every pair of places of a body.)
    #[inline]
    pub fn may_overlap(&self, other: &Place) -> bool {
        let is_index = |x: &Projection| matches!(x, Projection::Index(_) | Projection::ConstIndex(_));
        let same = |x: &Projection, y: &Projection| match (x, y) {
            (Projection::ConstIndex(i), Projection::ConstIndex(j)) => i == j,
            _ if is_index(x) && is_index(y) => true,
            _ => x == y,
        };
        self.local == other.local
            && self.global == other.global
            && self.projection.iter().zip(&other.projection).all(|(x, y)| same(x, y))
    }

    /// Whether the path of the place names a dereference. It does not see the implicit ones: an element of a slice
    /// or growable array (`s[i]`) lies behind the sequence's pointer without a `Deref`. Whether a place lies behind
    /// a pointer is a question of types: `TyCx::through_pointer`. Places that `TyCx::explicit_derefs` made are
    /// asked here.
    pub fn has_explicit_deref(&self) -> bool {
        self.projection.iter().any(|p| matches!(p, Projection::Deref))
    }

    /// The locals whose values decide which storage the place names: the one it starts at (unless it is a global's)
    /// and those it indexes with. What is known about a place holds only as long as none of them changes, through a
    /// statement that names it or through a link to it.
    pub fn locals(&self) -> impl Iterator<Item = Local> + '_ {
        let indices = self.projection.iter().filter_map(|p| match p {
            Projection::Index(l) => Some(*l),
            _ => None,
        });
        self.global.is_none().then_some(self.local).into_iter().chain(indices)
    }

    /// Whether the place depends on the value of the local `l`: it lies in `l`, or indexes with `l`.
    pub fn uses_local(&self, l: Local) -> bool {
        self.locals().any(|x| x == l)
    }

    /// Whether the place is a whole storage root: a whole local or global, or the whole target of an owner, link or
    /// raw pointer (its last projection is a dereference). A field, element or payload is only a part of its root.
    pub fn is_whole_root(&self) -> bool {
        matches!(self.projection.last(), None | Some(Projection::Deref))
    }

    /// Whether destroying the value at the place would also end the storage root it lies in, so that `unlinked` asks
    /// about links to the place itself: a whole root ([`Self::is_whole_root`]), except the storage of a global, which
    /// stays when its value is destroyed.
    pub fn ends_with_its_value(&self) -> bool {
        self.is_whole_root() && (self.global.is_none() || !self.projection.is_empty())
    }

    /// The local if the place is a whole local (no projection, not a global).
    pub fn whole_local(&self) -> Option<Local> {
        (self.global.is_none() && self.projection.is_empty()).then_some(self.local)
    }
}

/// One step of a place's path.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Projection {
    /// field by index
    Field(u32),
    /// array/slice/buffer element; the index is a local of type `usize`. In the places of a body it is a temporary
    /// that nothing links to; an analysis that renames indices (to a variable with the same value) has to look at
    /// all locals of a place ([`Place::locals`])
    Index(Local),
    /// array element with a constant index
    ConstIndex(u64),
    /// target of an owner, link or raw pointer
    Deref,
    /// the payload of an optional known to be `some`, or the success value of a `Result` result known to be a
    /// success
    Payload,
    /// view an enum place as the given variant (by index); followed by `Field` for the payload fields
    Downcast(u32),
    /// the error value of a failed call's outcome whose error type is neither an enum set nor an enum without payloads
    /// (D228): its error word is not 0
    ErrorValue,
}

/// An operand of an rvalue or a call: a copy or a move out of a place, or a constant.
#[derive(Debug, Clone, PartialEq)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    Const(Const),
}

impl Operand {
    /// The place a `Copy` or `Move` operand reads.
    pub fn place(&self) -> Option<&Place> {
        match self {
            Operand::Copy(p) | Operand::Move(p) => Some(p),
            Operand::Const(_) => None,
        }
    }
}

/// A constant operand.
#[derive(Debug, Clone, PartialEq)]
pub enum Const {
    Int { value: u128, ty: TyId },
    /// a value of the type `ty`: that of an `f32` is rounded already
    Float { value: f64, ty: TyId },
    Bool(bool),
    Char(u8),
    Unit,
    /// a string literal in static storage: a link `&[char; N]` to it, or the slice `[]char` of it (`ty`, D136)
    Str { bytes: Vec<u8>, ty: TyId },
    Fn(DefId),
    /// a value of a payload-free enum: one of its variants
    Def(DefId),
    /// the variant id (a `u32`, D228) of a variant of an enum without payloads: a value of an enum
    /// set type, or the error of a failed call
    VariantId(DefId),
    None { ty: TyId },
    /// the empty list `[]` without storage (`hir::ExprKind::EmptySequence`): the empty slice `[]T` / `[]mut T` (no
    /// elements, no root), or the uncounted link `&[T]` to the static empty growable array of the runtime
    EmptySequence { ty: TyId },
}

// ------------------------------------------------------------------------------------------------
// STATEMENTS
// ------------------------------------------------------------------------------------------------

/// A statement of a basic block, with the source it was lowered from.
#[derive(Debug, Clone)]
pub struct Statement {
    pub kind: StatementKind,
    pub origin: Origin,
}

/// The kinds of statements.
#[derive(Debug, Clone)]
pub enum StatementKind {
    Assign(Place, Rvalue),
    /// marks the start of a local's lifetime
    StorageLive(Local),
    /// marks the end of a local's lifetime (after its value has been dropped or moved)
    StorageDead(Local),
    /// sets an optional place to `none` without dropping (used after moving out of it)
    SetNone(Place),
    /// destroys the value in the place (if initialized); refined by drop elaboration. A `Drop` that releases the old
    /// value of an assignment is followed by an [`StatementKind::OverwriteEnd`] in the same block
    Drop(Place),
    /// the end of an assignment (single or joint, book: `ownership/lifecycle.md`, "Overwriting") that released the
    /// old values of the places listed (each by the last `Drop` of the place before this marker, in the same block),
    /// after its last write and the runtime operations of the writes. Drop elaboration destroys here the old values
    /// it moved out of these places, in the order of the list, and removes the marker
    OverwriteEnd(Vec<Place>),
    /// destroys the values of several places as one destruction group (book: hbc/destruction.md):
    /// 1. user destructors of all members, 2. release of all links stored in the group,
    /// 3. lifetime check (`L`, if `check` is `Some`) on every root of the group, 4. free
    ///
    /// `partial` lists the members (by index) whose value has been partially moved out and that take part only in
    /// some steps (see [`PartialMember`]); all other members are whole values. Analyses that only ask which
    /// storage dies treat a partial member like the destruction of its whole place (a conservative
    /// approximation).
    DestroyGroup { places: Vec<Place>, partial: Vec<(usize, PartialMember)>, check: Option<InstrId> },
    /// a runtime operation inserted by instrumentation lowering
    Rt(RtOp),
    /// a static obligation (D100): the growable array at the place, whose elements are linear, is about to be
    /// destroyed and must be empty. Hybrid borrow checking proves it (`hbc::emptiness`) or reports a compile error,
    /// and then removes the statement; it never generates code.
    EmptyObligation(Place),
    /// a static obligation (D86, D148): the condition must hold here — the precondition of a parameter of the call
    /// that follows, or the condition of a variable just written. Hybrid borrow checking proves it
    /// (`hbc::conditions`) or reports a compile error, and then removes the statement; it never generates code.
    CondObligation(Box<CondObligation>),
    /// releases the reader-writer locks of shared-mutable roots acquired by an `AcquireLocks` with the same targets
    /// (at the exit of a `lock` block); not instrumentation. Hybrid borrow checking removes the targets whose lock
    /// is not needed, here and in the acquisition (`passes::hbc::concurrency::locks`)
    ReleaseLocks { targets: Vec<(Place, LockMode)> },
    /// releases the inner locks and intention marks of a `lock` block on places inside the shared-mutable root
    /// `root` (D142), taken by its [`RtOpKind::InnerMark`]s and its [`RtOpKind::InnerLock`] (at the exit of the
    /// block); `frame` is the acquisition of the root's frame lock they are nested in, `places` the targets of the
    /// block (the places its bindings lock, `Body::sync_bindings`). Not instrumentation
    ReleaseInner { root: Place, frame: InstrId, places: Vec<Place> },
    Nop,
}

/// A condition that must hold at a point of a body ([`StatementKind::CondObligation`]).
#[derive(Debug, Clone)]
pub struct CondObligation {
    /// the condition, over the places of the body
    pub cond: CondExpr<Place>,
    /// the condition in the terms of the code at the obligation (a precondition with the arguments' source text
    /// for the parameters)
    pub text: String,
    pub reason: ObligationReason,
    /// the places written by the assignment whose obligation this is (all of them for a joint assignment `a, b =
    /// ..`; none for a call or a construction): the conditions of the variables and structs that contain them are no
    /// facts for the obligation, they are what the obligations of the assignment establish
    pub written: Vec<Place>,
}

impl CondObligation {
    /// The places the condition reads.
    pub fn places(&self) -> Vec<&Place> {
        self.cond.bases()
    }
}

/// Why a condition must hold.
#[derive(Debug, Clone)]
pub enum ObligationReason {
    /// the precondition of the parameter `param` of the called function `callee`, declared at `declared` (`None`
    /// for a call through a function pointer, whose type carries the condition), checked at run time by the
    /// precondition check `check` right after the obligation where it is not proven (D-2026-12-22l,
    /// `hbc::precondition_checks`; `None` once the check is gone with unreachable code)
    Call { callee: String, param: String, declared: Option<(ModuleId, Span)>, check: Option<InstrId> },
    /// the condition of the variable `var`, declared at `declared`, after a change of it
    Write { var: String, declared: (ModuleId, Span), change: Change },
    /// the condition of a field of a struct (D240, declared at `declared`) that reads the field `field` (`Point.x`):
    /// after a change of the field, or at a construction of the struct
    Field { field: String, declared: (ModuleId, Span), change: Change },
    /// the postcondition of the function `func` (D214), declared at `declared`, at a normal return
    Return { func: String, declared: (ModuleId, Span) },
    /// the condition of the statement `ensure` (D215) where it is written
    Ensure,
    /// the invariant of a loop (D215), declared at `declared`, at the site `site` of the loop
    Invariant { declared: (ModuleId, Span), site: InvariantSite },
    /// a condition written with `assume` (D104, D-2026-12-21j), checked at run time by the assumption checks `sites`
    /// right after the obligation: never an error, only tried, so that the checks can go and the `assume` be
    /// suggested as `ensure` where all obligations naming a site are proven (`hbc::assumptions`)
    Assumed { sites: Vec<InstrId> },
}

/// How the value came about that a condition of a variable or field has to hold for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Change {
    /// a struct value is constructed
    Construction,
    /// an assignment writes it
    Assignment,
    /// the value of an optional is taken out, which leaves `none`
    Take,
}

/// Where a loop invariant is an obligation (D215). Together the sites `Entry` and `Iteration` cover every edge into the
/// loop's head, so the invariant holds at the head whenever they are proven.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InvariantSite {
    /// before the loop: the invariant must hold when the loop starts
    Entry,
    /// where an iteration ends and the next one starts: the end of the body, or a `continue` (`by_continue`)
    Iteration { by_continue: bool },
    /// the head of the loop: not checked, it holds by the obligations of the other sites; a fact from here on
    Head,
}

/// How a member of a destruction group whose value has been partially moved out takes part in the protocol
/// (book: `hbc/destruction.md`, "Partially moved objects"). The remaining initialized parts of the value are
/// members of their own.
#[derive(Debug, Clone, PartialEq)]
pub enum PartialMember {
    /// an owner whose target has been (partially) moved out: only the target's storage takes part (it is checked in
    /// step 3 and freed in step 4)
    Shell,
    /// a struct with a user destructor whose fields have been partially moved out: only its destructor runs (step
    /// 1), told the availability of every field (in declaration order)
    Destructor(Vec<FieldAvailability>),
    /// only the storage root containing the place takes part: it is checked in step 3, nothing is destroyed or
    /// freed. Used for a local with a header (links may point into its frame storage) that is not destroyed as a
    /// whole (its storage ends with the scope), and before a value is moved out of a place that links may reach
    /// through the root (D13, see `mir_build::elaborate::move_checks`). If the place is the target of a raw pointer in a
    /// block of `sal.heap`, the check asks about the place only, not about the other values in the block
    Storage,
    /// like [`Storage`](Self::Storage), but for the whole block of `sal.heap` that starts at the place, the target of a
    /// raw pointer
    Block(BlockEnd),
    /// the place is the first of as many values as the local says, one behind the other, the target of a raw pointer:
    /// each step of the protocol runs for all of them before the next one (`mem::destroy_all`)
    Elements(Local),
}

impl PartialMember {
    /// Whether nothing of the member is destroyed or freed: only its storage is checked.
    pub fn only_storage(&self) -> bool {
        matches!(self, PartialMember::Storage | PartialMember::Block(_))
    }
}

/// What happens to a block of `sal.heap` after the check that nothing links into it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BlockEnd {
    /// it is freed: the links stored in the block itself end with it, so they do not count
    Freed,
    /// it may move, and its values live on: no link may lead into it
    Moved,
}

/// Whether a field of a partially moved struct is available (fully initialized) when its destructor runs.
#[derive(Debug, Clone, PartialEq)]
pub enum FieldAvailability {
    Available,
    /// moved out (or only partially initialized)
    MovedOut,
    /// available if all these drop flags are set
    Flags(Vec<Local>),
}

/// How an error leaves a function ([`Rvalue::Failure`]); error traces record each exit at its site (D227,
/// `docs/language-reference/src/errors.md#error-traces`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorExit {
    /// `oof::E`: a new error, whose trace starts here
    Raise,
    /// `oof e`: an error held by a value (usually a caught one) is thrown again
    Rethrow,
    /// `f()!`: the error of a failed call is passed on
    Forward,
    /// `f()!` converting the error of a failed call to the function's error type: the same error is passed on,
    /// under the trace key of the new type
    Convert,
}

/// The value computed by an assignment.
#[derive(Debug, Clone, PartialEq)]
pub enum Rvalue {
    Use(Operand),
    /// `&place` / `&mut place`
    Link { mutable: bool, place: Place },
    /// address of a place as raw pointer
    RawAddr { mutable: bool, place: Place },
    Unary(UnOp, Operand),
    /// arithmetic is checked: the operation panics on overflow / division by zero
    Binary(BinOp, Operand, Operand),
    /// `Add`, `Sub` or `Mul` of integers proven not to overflow by the range analysis (`passes::hbc::ranges`), or
    /// `Div` or `Rem` whose divisor is known not to be zero (nor `-1` with the smallest dividend) from the facts of
    /// conditions (`passes::hbc::conditions`, D86): the code generator emits it without the check. The checks of
    /// shift amounts are never removed
    UncheckedBinary(BinOp, Operand, Operand),
    /// whether the integer `Add`, `Sub` or `Mul` of the operands overflows (a `u1`; nothing panics). Used by the
    /// guards of versioned loops (`passes::hbc::versioning`)
    Overflows(BinOp, Operand, Operand),
    Cast(Operand, TyId),
    /// `some(x)`
    Some(Operand),
    /// struct/array value from its parts
    Aggregate(AggregateKind, Vec<Operand>),
    /// `[x; n]`
    Repeat(Operand, u64),
    /// allocate a heap object initialized with the operand; result is an owner
    New(Operand),
    /// allocate an empty growable array
    NewBuffer,
    /// length of an array, slice or buffer place
    Len(Place),
    /// whether an optional place holds `some`
    IsSome(Place),
    /// discriminant of an enum place; for a `Result` place: its variant id (0 = success)
    Discriminant(Place),
    /// a failed result (of type `Result`) with the variant id of the operand; the exit says how the error got here
    /// (`oof::E`, `oof e`, forwarding with `!`), which error traces record (D227)
    Failure(Operand, ErrorExit),
    /// `place[lo..hi]` / `place[lo..hi]` — a slice of part of an array, slice or buffer
    /// (`hi == None`: up to the end). With `checked`, the bounds are checked (lo <= hi <= len, panics otherwise);
    /// the bounds analysis clears it where it proves them
    /// (`passes::hbc::bounds::elide_ordered_overflow_and_slice_checks`)
    SliceOf { mutable: bool, place: Place, lo: Operand, hi: Option<Operand>, checked: bool },
    /// `sizeof(T)` of a type whose size depends on the layout the code generator chooses (a `usize`); types with a
    /// fixed size (`Types::fixed_size`) are folded to a constant instead
    SizeOf(TyId),
}

/// The operands of an rvalue ([`Rvalue::operands`]), without collecting them: the analyses ask for them at every
/// statement they execute. Up to two operands of its own, then those of an aggregate.
#[derive(Clone, Copy)]
pub struct Operands<'a> {
    first: Option<&'a Operand>,
    second: Option<&'a Operand>,
    rest: &'a [Operand],
}

impl<'a> Operands<'a> {
    /// The operands, in order.
    pub fn iter(&self) -> <Self as IntoIterator>::IntoIter {
        self.into_iter()
    }
}

impl<'a> IntoIterator for Operands<'a> {
    type Item = &'a Operand;
    type IntoIter = std::iter::Chain<
        std::iter::Chain<std::option::IntoIter<&'a Operand>, std::option::IntoIter<&'a Operand>>,
        std::slice::Iter<'a, Operand>,
    >;

    fn into_iter(self) -> Self::IntoIter {
        self.first.into_iter().chain(self.second).chain(self.rest)
    }
}

impl Rvalue {
    /// The operands the rvalue reads (and, for `Move` operands, moves out of), in order.
    pub fn operands(&self) -> Operands<'_> {
        let (first, second, rest): (Option<&Operand>, Option<&Operand>, &[Operand]) = match self {
            Rvalue::Use(o)
            | Rvalue::Unary(_, o)
            | Rvalue::Cast(o, _)
            | Rvalue::Some(o)
            | Rvalue::New(o)
            | Rvalue::Repeat(o, _)
            | Rvalue::Failure(o, _) => (Some(o), None, &[]),
            Rvalue::Binary(_, a, b) | Rvalue::UncheckedBinary(_, a, b) | Rvalue::Overflows(_, a, b) => {
                (Some(a), Some(b), &[])
            }
            Rvalue::Aggregate(_, ops) => (None, None, ops),
            Rvalue::SliceOf { lo, hi, .. } => (Some(lo), hi.as_ref(), &[]),
            _ => (None, None, &[]),
        };
        Operands { first, second, rest }
    }

    /// The place the rvalue names directly (not through an operand): the target of a link, raw address or slice,
    /// or the place whose length, `some`-ness or discriminant it inspects.
    pub fn place(&self) -> Option<&Place> {
        match self {
            Rvalue::Link { place, .. }
            | Rvalue::RawAddr { place, .. }
            | Rvalue::Len(place)
            | Rvalue::IsSome(place)
            | Rvalue::Discriminant(place)
            | Rvalue::SliceOf { place, .. } => Some(place),
            _ => None,
        }
    }

    /// The place a link created by this rvalue points into: `&place`, `&mut place` and slices `place[lo..hi]`.
    /// The storage root of that place is a *link target*: it needs a link count unless hybrid borrow checking
    /// proves the links into it uncounted.
    pub fn linked_place(&self) -> Option<&Place> {
        match self {
            Rvalue::Link { place, .. } | Rvalue::SliceOf { place, .. } => Some(place),
            _ => None,
        }
    }

    /// The place a mutable link, mutable slice or mutable raw address created by this rvalue points into: the
    /// place may be written (or have fields moved out) through it. A `&mut sync T` is not among them, as only its type
    /// tells that it writes: `TyCx::writably_linked_place` (pass 6) counts it, too.
    pub fn mutably_linked_place(&self) -> Option<&Place> {
        match self {
            Rvalue::Link { mutable: true, place }
            | Rvalue::RawAddr { mutable: true, place }
            | Rvalue::SliceOf { mutable: true, place, .. } => Some(place),
            _ => None,
        }
    }
}

/// What an aggregate rvalue builds.
#[derive(Debug, Clone, PartialEq)]
pub enum AggregateKind {
    Struct(DefId),
    Array(TyId),
    Variant(DefId),
}

// ------------------------------------------------------------------------------------------------
// TERMINATORS
// ------------------------------------------------------------------------------------------------

/// The terminator of a basic block, with the source it was lowered from.
#[derive(Debug, Clone)]
pub struct Terminator {
    pub kind: TerminatorKind,
    pub origin: Origin,
}

/// The kinds of terminators: how control leaves a basic block.
#[derive(Debug, Clone)]
pub enum TerminatorKind {
    Goto(BlockId),
    /// branch on a `u1` operand
    If { cond: Operand, then: BlockId, else_: BlockId },
    /// branch on an integer value (match on integers, chars, enum discriminants)
    Switch { value: Operand, targets: Vec<(u128, BlockId)>, otherwise: BlockId },
    Call {
        callee: Callee,
        args: Vec<Operand>,
        destination: Place,
        target: BlockId,
        /// the lending flags passed to the callee, one per parameter in its `Body::lending_flags` (D193)
        lent: Vec<Lent>,
    },
    Return,
    /// an unconditional panic
    Panic(String),
    /// a panic naming the error `error` (`docs/language-reference/src/errors.md#panics`): "unhandled error `Set::ID`
    /// from call to `call`" for a failed call handled by `!!`, "error `Set::ID`" for `oof e!!` (`call` is `None`).
    /// `traced`: the error may have a trace to print (D227) — not for `oof::E!!`, which panics with a new error.
    /// `text`: the formatted value (a `[char]`) of an error held as a value, printed after its type (D228)
    PanicError { error: Operand, call: Option<String>, traced: bool, text: Option<Operand> },
    /// statically unreachable
    Unreachable,
}

/// The function a call calls.
#[derive(Debug, Clone, PartialEq)]
pub enum Callee {
    Fn(DefId),
    Indirect(Operand),
    /// an intrinsic; `site` is the instrumentation site of a check the intrinsic performs
    /// (the relocation check `R` of `push`)
    Intrinsic { kind: Intrinsic, site: Option<InstrId> },
    /// starts a context: the function `func` (lifted from a `context` block) on a thread of its own, with the
    /// arguments as its parameters; the destination receives the future
    Spawn(Box<Spawn>),
}

impl Callee {
    /// The instrumentation sites of the checks and bookkeeping the call itself performs (the relocation check of
    /// `push`; the isolation checks and view registrations of a context start).
    pub fn sites_mut(&mut self) -> Vec<&mut Option<InstrId>> {
        match self {
            Callee::Intrinsic { site, .. } => vec![site],
            Callee::Spawn(s) => s.args.iter_mut().flat_map(|a| [&mut a.view, &mut a.isolation]).collect(),
            Callee::Fn(_) | Callee::Indirect(_) => vec![],
        }
    }

    /// Whether the call is a pure `cix` operation ([`crate::datastructures::cix::CixOp::is_pure`]): it changes no
    /// memory and runs no code, so every fact about the caller's storage survives it.
    pub fn is_pure_intrinsic(&self) -> bool {
        matches!(self, Callee::Intrinsic { kind: Intrinsic::Cix(call), .. } if call.op.is_pure())
    }

    /// Whether the call leaves every fact about lengths and values of the caller's storage intact: printing, a
    /// length, or a pure `cix` operation.
    pub fn keeps_facts(&self) -> bool {
        matches!(self, Callee::Intrinsic { kind: Intrinsic::Println | Intrinsic::Print | Intrinsic::Len, .. })
            || self.is_pure_intrinsic()
    }

    /// The instrumentation sites of the call itself (see [`Callee::sites_mut`]).
    pub fn sites(&self) -> Vec<InstrId> {
        match self {
            Callee::Intrinsic { site, .. } => site.iter().copied().collect(),
            Callee::Spawn(s) => s.args.iter().flat_map(|a| a.view.iter().chain(a.isolation.iter()).copied()).collect(),
            Callee::Fn(_) | Callee::Indirect(_) => vec![],
        }
    }
}

/// A context start: the lifted function, how each argument is captured and where the task runs.
#[derive(Debug, Clone, PartialEq)]
pub struct Spawn {
    pub func: DefId,
    pub args: Vec<SpawnArg>,
    /// where the task runs; for a task of an executor, the call has one more argument after those of `func`: the
    /// executor's runtime handle
    pub thread: TaskThread,
}

/// Where a spawned task runs (D232).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TaskThread {
    /// a thread of its own (`thread::spawn`)
    Own,
    /// a thread of a `std.thread::Pool`
    Pool,
    /// the thread of a `std.thread::Serial`: the task holds the executor like a lock and must not wait (D45)
    Serial,
}

/// One argument of a context start, with the instrumentation sites of the operations the start performs on it.
#[derive(Debug, Clone, PartialEq)]
pub struct SpawnArg {
    pub mode: CaptureMode,
    /// `a`: the context's view on the root of the local passed by link (`Read`, `Write`), held until the join
    pub view: Option<InstrId>,
    /// `T`: the isolation check of the value (moved, or passed by link)
    pub isolation: Option<InstrId>,
}

// ------------------------------------------------------------------------------------------------
// RUNTIME OPERATIONS (hybrid borrow checking)
// ------------------------------------------------------------------------------------------------

/// Category of an instrumentation entry, see `docs/language-reference/src/hbc/runtime-checks.md`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RtKind {
    /// check `L`: link count of a root must be zero before destruction
    LifetimeCheck,
    /// check `R`: buffer link count must be zero before relocation
    RelocationCheck,
    /// check `A`: no conflicting held view
    AccessCheck,
    /// check `O`: destination is not owned by the moved object
    OwnershipCheck,
    /// check `B`: index in bounds
    BoundsCheck,
    /// bookkeeping `l`: increment / decrement a link count
    LinkCount,
    /// bookkeeping `a`: register / unregister a held view
    ViewRegistration,
    /// bookkeeping `o`: update the ownership parent
    ParentUpdate,
    /// check `T`: a value used by a context is isolated
    IsolationCheck,
    /// blocking `K`: acquiring the locks of shared-mutable storage, which may wait for another thread
    LockAcquire,
    /// check `D`: the thread holds no lock when it is about to wait (deadlock freedom, D45)
    DeadlockCheck,
    /// check `S`: the condition of an `assume` statement holds (D104)
    Assumption,
    /// check `N`: an `unreachable` expression is never reached (the claim the analysis could not prove)
    Unreachable,
    /// check `M`: the measure of a loop or a recursive function (`decreases e`) decreased
    MeasureCheck,
    /// check `C`: the precondition of a called function holds where the compiler does not prove it (D-2026-12-22l)
    PreconditionCheck,
    /// check `F`: an ownership-changing write does not touch storage whose destruction has begun (a root frozen by
    /// the destruction walk that runs the destructors, book: `hbc/destruction.md`, "Frozen storage")
    FrozenCheck,
}

impl RtKind {
    /// Every kind.
    pub const ALL: [RtKind; 16] = [
        RtKind::LifetimeCheck,
        RtKind::RelocationCheck,
        RtKind::AccessCheck,
        RtKind::OwnershipCheck,
        RtKind::BoundsCheck,
        RtKind::LinkCount,
        RtKind::ViewRegistration,
        RtKind::ParentUpdate,
        RtKind::IsolationCheck,
        RtKind::LockAcquire,
        RtKind::DeadlockCheck,
        RtKind::Assumption,
        RtKind::Unreachable,
        RtKind::MeasureCheck,
        RtKind::PreconditionCheck,
        RtKind::FrozenCheck,
    ];

    /// The letter of the kind in instrumentation ids (`L0003`).
    pub fn code(self) -> char {
        match self {
            RtKind::LifetimeCheck => 'L',
            RtKind::RelocationCheck => 'R',
            RtKind::AccessCheck => 'A',
            RtKind::OwnershipCheck => 'O',
            RtKind::BoundsCheck => 'B',
            RtKind::LinkCount => 'l',
            RtKind::ViewRegistration => 'a',
            RtKind::ParentUpdate => 'o',
            RtKind::IsolationCheck => 'T',
            RtKind::LockAcquire => 'K',
            RtKind::DeadlockCheck => 'D',
            RtKind::Assumption => 'S',
            RtKind::Unreachable => 'N',
            RtKind::MeasureCheck => 'M',
            RtKind::PreconditionCheck => 'C',
            RtKind::FrozenCheck => 'F',
        }
    }

    /// Whether the operation is a check (it may fail); otherwise it is bookkeeping or a blocking operation.
    pub fn is_check(self) -> bool {
        self != RtKind::LockAcquire && self.code().is_ascii_uppercase()
    }

    /// Whether the operation may wait for another thread (blocking entries of the report).
    pub fn is_blocking(self) -> bool {
        self == RtKind::LockAcquire
    }
}

/// Stable identifier of an instrumentation site: the item, the kind and the ordinal of the site
/// among the sites of that kind within the item (in source order).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct InstrId {
    pub item: DefId,
    pub kind: RtKind,
    pub ordinal: u32,
}

/// The identifier shown in reports, runtime failures and diagnostics: the kind's code and the 1-based ordinal,
/// e.g. `L0001` for the first lifetime-check site of an item.
impl std::fmt::Display for InstrId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}{:04}", self.kind.code(), self.ordinal + 1)
    }
}

/// A runtime operation inserted by MIR construction (a check or bookkeeping), identified by its instrumentation id.
#[derive(Debug, Clone, PartialEq)]
pub struct RtOp {
    pub id: InstrId,
    pub kind: RtOpKind,
    /// `Some(place)`: the operation is the *test* of a memory predicate (`unlinked(p)`, D104): a check (`L`, `A`, `O`
    /// or `D`) that does not fail, but stores whether it would succeed into the `u1` place. The analyses treat it
    /// like the check (it reads the same metadata); a test proven to succeed is replaced by storing `true`.
    pub test: Option<Place>,
}

impl RtOp {
    /// What takes the place of the operation once its check is known to succeed: nothing, or for a test, whose result
    /// is read, the store of `true`. Whoever removes an operation from a body asks this, so that no result stays
    /// unwritten.
    pub fn once_proven(&self) -> Option<StatementKind> {
        let result = self.test.clone()?;
        Some(StatementKind::Assign(result, Rvalue::Use(Operand::Const(Const::Bool(true)))))
    }
}

/// The kinds of runtime operations.
#[derive(Debug, Clone, PartialEq)]
pub enum RtOpKind {
    /// `l`: the link stored in `link` now contributes to its target root's count
    Retain { link: Place },
    /// `l`: the link stored in `link` no longer contributes
    Release { link: Place },
    /// `l`: the link stored in `new` now contributes and the link stored in `old` no longer does, unless both are
    /// the same link: a store of a counted link over a counted link (`hbc::fusion`, "Replaced links")
    Replace { new: Place, old: Place },
    /// `l`: the link stored in `link` has just been converted to the raw pointer `pointer`; its target is recorded
    /// with the root containing it (book: `unsafe.md`, "Links created from raw pointers"), so that a link created
    /// again from a raw pointer into it counts against that root
    Expose { link: Place, pointer: Place },
    /// `L`: the root containing `place` must have a zero link count
    CheckUnlinked { place: Place },
    /// `T`: the heap storage the value at `place` owns must have zero link counts; the storage root containing the
    /// place is not inspected. The check of a value that moves into shared-mutable storage
    /// (`passes::hbc::sync_moves`)
    CheckIsolated { place: Place },
    /// `R`: the buffer must have a zero link count
    CheckBufferUnlinked { buffer: Place },
    /// `F`: the root containing `place` must not be frozen: the place is about to change ownership (an owner or a
    /// growable array is moved in or out, or the value is destroyed), and a destruction walk that has run the
    /// destructor of that root, or is walking its parts, would destroy a value twice or miss one
    CheckNotFrozen { place: Place },
    /// `a`: register a held view on the root of `place`, held by `holder` (a `lock` block, a match arm or a guard).
    /// `part`: the part of the root the holder depends on, if it is known: the matched value. The view of a guard
    /// conflicts with writes to this part only, and with exclusive views whose part overlaps it
    EnterView { place: Place, mutable: bool, holder: ViewHolder, part: Option<Place> },
    /// `a`: unregister the held view
    ExitView { place: Place, mutable: bool, holder: ViewHolder },
    /// `A`: the access must not conflict with a held view. `lent`: whether the access goes through a link lent by
    /// the holder of a view on the accessed root (D193); the views of `lock` blocks and match arms on the root are
    /// then the holder's own or do not conflict, so only the views of contexts and the locks of shared-mutable
    /// storage are checked. `beside`: the registrations of shared views that arms of this body hold on the root during
    /// the access, for matched values in other fields than the accessed place: they do not conflict. `moves`: the
    /// write is a move out of the place (for messages; it is checked like any write). `part`: the part of the root
    /// that the access goes through, if `place` names more than that
    CheckAccess { place: Place, part: Option<Place>, write: bool, moves: bool, lent: Lent, beside: Vec<InstrId> },
    /// `o`: the owner in `owner` is now stored in the root containing `parent_place`. In an implicit destructor, an
    /// `o` on (a part of) a field of the receiver applies only if the availability mask passed to the destructor
    /// marks the field available (the moved-out fields of the receiver hold stale owners)
    SetParent { owner: Place, parent_place: Option<Place> },
    /// `O`: installing `owner` into `destination` must not create a cycle
    CheckNotAncestor { owner: Place, destination: Place },
    /// `B`: `index < len`
    CheckBounds { index: Operand, len: Operand },
    /// `K`: acquire the reader-writer locks of the shared-mutable roots of the places (exclusively where marked),
    /// all together in a global order; may wait for other threads
    AcquireLocks { targets: Vec<(Place, LockMode)> },
    /// `K` (D142): the intention mark of a `lock` block on places inside the shared-mutable root `root` on the
    /// place `place` (at the depth `depth` of the root's ownership tree), which the block reads to find its targets
    /// (a growable array, an owner or an optional): taken before the place is read, it keeps other threads from
    /// locking it (or anything around it) until the block ends. `write`: the block writes inside. `frame` is the
    /// acquisition of the root's frame lock the block is nested in; may wait for other threads
    InnerMark { root: Place, place: Place, depth: u32, write: bool, frame: InstrId },
    /// `K` (D142): acquire the inner locks of the targets of a `lock` block on places inside the shared-mutable root
    /// `root`, all together; may wait for other threads
    InnerLock { root: Place, targets: Vec<InnerTarget>, frame: InstrId },
    /// `D`: the thread is about to wait for a context (join, cancel) and must not hold a lock on shared-mutable
    /// storage (also the test `unlocked`)
    CheckNoLocksHeld,
    /// `D`: the thread is about to acquire the locks of the targets of a `lock` block (before their `AcquireLocks`):
    /// each must come after every lock the thread holds in the lock order ([`LockOrder`])
    CheckLockOrder { targets: Vec<Place> },
    /// `D`: the thread is about to take locks inside `opened`, shared-mutable storage it holds as a frame together with the
    /// `beside` ones (the other targets of the same `lock` block), which must all come before it in the lock order
    CheckOpenedRoot { opened: Place, beside: Vec<Place> },
    /// `D`: the thread is about to take locks inside the inner lock `opened`, while it holds the inner lock `beside` of the
    /// same `lock` block, which must come before it. The two are places of one piece of storage, found through different
    /// indices (`indices`: the first ones that differ, of `beside` and `opened`), so their addresses have the order of the
    /// places: fields and elements are laid out in their order
    CheckOpenedElement { opened: Place, beside: Place, indices: Option<(Operand, Operand)> },
    /// `A`: the two targets of each pair, targets of one `lock` block on shared-mutable storage of which at least one
    /// is not only read, are different storage: the bindings of a block that writes never alias (before the
    /// block's `CheckLockOrder`)
    CheckDistinctLocks { pairs: Vec<(Place, Place)> },
    /// `S`: the condition of an `assume` statement, evaluated into the `u1` local `cond`, is false: the program
    /// panics, naming the condition (its source `text`). The operation is the only statement of the block an `assume`
    /// branches to when its condition is false, so the analyses learn the condition from the branch.
    FailAssumption { cond: Local, text: String },
    /// `C`: the precondition `text` (in the terms of the call) of the parameter `param` of the called function `callee`
    /// (`None`: a call through a function pointer, whose type carries the condition), evaluated into the
    /// `u1` local `cond`, is false: the program panics, naming the condition. The operation is the only statement of
    /// the block the check branches to when the condition is false, which ends with `TerminatorKind::Unreachable`:
    /// the analyses learn the condition from the branch, and a proven check leaves no code (D-2026-12-22l)
    FailPrecondition { cond: Local, text: String, callee: Option<String>, param: String },
    /// `N`: a point is reached that the `claim` says is never reached: the program panics with its message. The
    /// operation is the last statement of its block, which ends with `TerminatorKind::Unreachable`, so a proven site
    /// leaves no code
    FailUnreachable { claim: Unreached },
    /// `M`: the measure of a loop or a recursive function (`decreases e`) decreased: `new < old`, unsigned integers
    /// of one type (book: `items/capabilities.md`, "Measures")
    CheckMeasure { new: Operand, old: Operand },
}

impl RtOpKind {
    /// The panic message of a failed precondition check: the precondition `text` of `callee` (`None`: of the
    /// function a pointer points to) does not hold.
    pub fn precondition_message(text: &str, callee: Option<&str>) -> String {
        match callee {
            Some(f) => format!("the precondition `{text}` of `{f}` does not hold"),
            None => format!("the precondition `{text}` of the function pointer's type does not hold"),
        }
    }
}

/// The claim that a point of a body is never reached ([`RtOpKind::FailUnreachable`]).
#[derive(Debug, Clone, PartialEq)]
pub enum Unreached {
    /// an `unreachable` expression, with the reason it gives
    Written(Option<String>),
    /// a guard leaves the matched value as it is (`mir_build::lower::guards`)
    Guard(Box<GuardClaim>),
}

/// The point after a guard where the matched value is found changed: it was tested before the guard ran.
#[derive(Debug, Clone, PartialEq)]
pub struct GuardClaim {
    /// a local whose lifetime starts after the tests of the value and before the guard (if `exhausted`: before all
    /// tests of the `match`)
    pub start: Local,
    /// the places whose values the tests read
    pub tested: Vec<Place>,
    /// whether no arm matches any more (otherwise: the pattern of the guard's own arm does not match any more)
    pub exhausted: bool,
}

impl Unreached {
    /// The panic message when the point is reached.
    pub fn message(&self) -> String {
        match self {
            Unreached::Written(Some(r)) => format!("reached unreachable code: {r}"),
            Unreached::Written(None) => "reached unreachable code".to_string(),
            Unreached::Guard(claim) if claim.exhausted => {
                "a guard changed the matched value: no arm matches it any more".to_string()
            }
            Unreached::Guard(_) => {
                "the guard changed the matched value: it does not match the pattern of the arm any more".to_string()
            }
        }
    }
}

/// Whether a link is lent by the holder of a held view (D193, `passes::hbc::access::lending`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Lent {
    #[default]
    No,
    Yes,
    /// if the caller lent the parameter (its lending flag is set)
    IfLent(Local),
}

