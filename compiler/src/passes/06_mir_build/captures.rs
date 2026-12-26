//! How a `context` block or a capturing lambda uses the locals of the enclosing body, decided from the uses in its
//! HIR, and how a lifted function receives them ([`capture_parameter`]).
//!
//! # Contexts
//!
//! (`docs/language-reference/src/concurrency.md`, "What a context may use")
//!
//! | uses inside the block | capture |
//! |---|---|
//! | a copy value (copy type without links) that is read, but not linked explicitly (D95) | [`CaptureMode::Copy`] |
//! | only copies of the value (other copy types) | [`CaptureMode::Copy`] |
//! | the value (or a part of it) is moved | [`CaptureMode::Move`] |
//! | the place is linked mutably, or written (except copy values) | [`CaptureMode::Write`] |
//! | otherwise (the place is read or linked) | [`CaptureMode::Read`], or [`CaptureMode::Write`] if the value stores mutable links |
//! | a `sync` variable | [`CaptureMode::Sync`] |
//!
//! A copy value is captured by value even where the block reads it in place (printed, a field read, the receiver
//! of a method), so that its context does not depend on the enclosing scope. Writing a copy value captured this
//! way is an error: the write would change the context's copy only. Links are taken only where the code writes
//! them: `&x` / `&mut x`, `with x as v`, `lock`, `for v in &x`; the links the type checker inserts (receivers,
//! operands of comparisons) count as uses in place.
//!
//! A use is classified like MIR construction treats it: an operand of a copy type copies, an operand of a move
//! type moves; the base of a field, index or owner dereference is a place with the access of the whole expression
//! (a copy out of a field reads the base, a move out of it moves the base); the operand of `&`/`&mut`, assignment
//! targets and the targets of `lock`/`for x in &..` are places. A link value used by the block (also the
//! one dereferenced by `*l` and `l.f`) is a copy of the link, which is only allowed for links to shared-mutable
//! storage: a copied link would let the context reach storage of the enclosing code that no view protects.
//!
//! # Closures (D169)
//!
//! A closure (`docs/language-reference/src/expr/lambdas.md`, "Captures") runs on the thread that calls it, while the
//! enclosing code waits, and it takes its captures anew at every call. So the rules for contexts that protect
//! concurrent code do not apply. A closure uses the variables themselves, not copies: every variable it reads or
//! writes in place is captured by link (`&x`, or `&mut x` if it is written), also a copy value. Only a variable
//! that cannot change is copied — an immutable variable holding a number, a `bool`, a `char`, a link or a function
//! pointer — and a moved value is moved. `sync` variables cannot be captured (they are accessed through `lock`
//! blocks of their own).
//!
//! *Links stored in a variable.* What a shared link reaches is frozen, also behind the mutable links stored there
//! (book: `types/indirection.md`, "Frozen values"), and every analysis of the lifted function relies on it: a function
//! that takes only shared links writes nothing of its caller. So a variable is captured by `&mut` link too if the
//! closure writes through a link stored in it (`h.r.pop()` with `H(&mut [u32] r)`) or copies a mutable link out of it,
//! which writes later ([`Use::ReadToWrite`]). The variable itself does not change, so it need not be `mut`.

use std::collections::{BTreeMap, HashSet};

use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::{
    self, BindingMode, Body, CaptureMode, Claim, Coercion, Cond, ElemAccess, ExprId, ExprKind, ForIter, Intrinsic,
    LocalId, LocalKind, LoopMeasure, PatId, PatKind,
};
use crate::datastructures::span::Span;
use crate::datastructures::types::sigs::{ParamSig, Typed};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;

/// What captures the locals: the rules differ (see the module documentation).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Capturer {
    /// a `context` block, which runs concurrently with the enclosing code
    Context,
    /// a capturing lambda, which runs when it is called
    Closure,
}

/// How an expression is used by its parent.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Use {
    /// evaluated into an operand (copied or moved)
    Value,
    /// a link or slice that is copied to reach its target; `write`: which is written, linked mutably or moved out of
    Follow { write: bool },
    /// a place that is read in place (or linked immutably by the type checker)
    Read,
    /// a place that is read in place for a mutable link stored in it, through which the code writes or may write
    ReadToWrite,
    /// a place that is written in place (or linked mutably by the type checker)
    Write,
    /// a place the code links to explicitly (`&x`, `lock`, `for v in &x`)
    Link { mutable: bool },
}

/// A captured local with its mode.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Captured {
    pub local: LocalId,
    pub mode: CaptureMode,
    /// the use that decided the mode
    pub span: Span,
}

/// A use of a local of the enclosing body that a context cannot make, with the reason and a fix.
#[derive(Debug, Clone)]
pub(crate) struct BadCapture {
    pub span: Span,
    pub msg: String,
    /// the declaration of the local, with a label text
    pub decl: (Span, String),
    pub why: &'static str,
    pub hint: String,
}

/// The locals of `body` (declared outside of `root`, a context block or a lambda) that `root` uses, in the order of
/// the locals, with their capture modes.
pub(crate) fn classify(tcx: &TyCx, body: &Body, root: ExprId, capturer: Capturer) -> Result<Vec<Captured>, BadCapture> {
    let mut c = Classifier::new(tcx, body);
    c.declared_inside(root);
    c.walk(root, Use::Value);
    if capturer == Capturer::Closure {
        return closure_captures(tcx, body, c.uses, &c.copy_writes, &c.link_writes);
    }
    let mut out = Vec::new();
    for (local, (mut mode, span)) in c.uses {
        if let Some(write) = c.copy_writes.get(&local) {
            match mode {
                CaptureMode::Copy => return Err(write_to_copy(body, local, *write)),
                // an explicit link to the value: captured by link as before D95, the write goes through the link
                CaptureMode::Read => mode = CaptureMode::Write,
                _ => {}
            }
        }
        // a shared view does not protect the targets of mutable links stored in the value: the enclosing code could
        // read such a link (a read, allowed by the view) and write through it while the context reads (hole H1 of
        // the structured-contexts paper); an exclusive view keeps the enclosing code from reading the value at all
        if mode == CaptureMode::Read && tcx.stores_mut_links(body.local(local).ty) {
            mode = CaptureMode::Write;
        }
        if mode == CaptureMode::Copy {
            let ty = body.local(local).ty;
            if tcx.stores_plain_links(ty) {
                let decl = body.local(local);
                return Err(BadCapture {
                    span,
                    msg: format!("a task cannot use a copy of the link `{}`", decl.name),
                    decl: (decl.span, format!("the link `{}` is declared here", decl.name)),
                    why: "a link copied into a task could reach storage of the enclosing code while it changes",
                    hint: "use the linked variable itself in the task (it is then used by link and protected by a \
                           view while the task runs), or share the data in `sync` storage"
                        .into(),
                });
            }
        }
        out.push(Captured { local, mode, span });
    }
    Ok(out)
}

/// The locals of `body` that hold a link whose target is only read in place, for links that patterns bind
/// ([`super::pattern_modes`]): no use writes the target, moves out of it, links it mutably, copies the link itself, or
/// is made by a task.
pub(crate) fn targets_only_read(tcx: &TyCx, body: &Body) -> HashSet<LocalId> {
    let mut c = Classifier::new(tcx, body);
    c.walk(body.value, Use::Value);
    c.targets.into_iter().filter(|(l, read)| *read && !c.copied.contains(l)).map(|(l, _)| l).collect()
}

/// The captures of a lambda from the strongest use of each local (`uses`) and the writes in place to copy values
/// (`copy_writes`): a written copy value is captured by `&mut` link, so that the write changes the variable itself. So
/// is a local with a stored link that the lambda writes through (`link_writes`), unless the local is copied.
fn closure_captures(
    tcx: &TyCx,
    body: &Body,
    uses: BTreeMap<LocalId, (CaptureMode, Span)>,
    copy_writes: &BTreeMap<LocalId, Span>,
    link_writes: &BTreeMap<LocalId, Span>,
) -> Result<Vec<Captured>, BadCapture> {
    let mut out = Vec::new();
    for (local, (mut mode, mut span)) in uses {
        if mode == CaptureMode::Sync {
            return Err(sync_in_closure(body, local, span));
        }
        if copy_writes.contains_key(&local) {
            mode = CaptureMode::Write;
        } else if mode == CaptureMode::Copy && !copied_by_closures(tcx, body.local(local)) {
            mode = CaptureMode::Read;
        }
        if mode == CaptureMode::Read
            && let Some(write) = link_writes.get(&local)
        {
            (mode, span) = (CaptureMode::Write, *write);
        }
        out.push(Captured { local, mode, span });
    }
    Ok(out)
}

/// Whether a closure that reads the local `decl` copies it: the local cannot change, and its value is a small
/// scalar, a link or a function pointer (a copy is as good as a link to it, and cheaper).
fn copied_by_closures(tcx: &TyCx, decl: &hir::LocalDecl) -> bool {
    let scalar = matches!(
        tcx.kind(decl.ty),
        TyKind::Bool
            | TyKind::Char
            | TyKind::Int(_)
            | TyKind::Float(_)
            | TyKind::EnumSet(_)
            | TyKind::Link { .. }
            | TyKind::Fn(_)
    );
    scalar && !decl.mutable
}

/// The error for a use at `span` of the shared-mutable variable `local` in a lambda.
fn sync_in_closure(body: &Body, local: LocalId, span: Span) -> BadCapture {
    let decl = body.local(local);
    BadCapture {
        span,
        msg: format!("a lambda cannot capture the shared-mutable variable `{}`", decl.name),
        decl: (decl.span, format!("`{}` is declared `sync` here", decl.name)),
        why: "a `sync` variable is only accessed in `lock` blocks, and a lambda captures variables as plain links",
        hint: format!("pass a link to it as a parameter of the lambda: `(&sync T {0}) => ..`", decl.name),
    }
}

/// The error for a write at `span` to the copy value `local`, which the context captures by value (D95).
fn write_to_copy(body: &Body, local: LocalId, span: Span) -> BadCapture {
    let decl = body.local(local);
    BadCapture {
        span,
        msg: format!(
            "`{}` is a copy captured by the task: writes inside the task would not be seen outside",
            decl.name
        ),
        decl: (decl.span, format!("`{}` is declared here; the task gets its own copy when it starts", decl.name)),
        why: "a task captures the copy values it uses by value, so that it does not depend on the scope that \
              started it",
        hint: format!(
            "to change the value only inside the task, copy it into a local there (`mut c := {}`); to share it \
             with the enclosing code, declare it `sync` and write it in a `lock` block",
            decl.name
        ),
    }
}

struct Classifier<'a, 'b> {
    tcx: &'b TyCx<'a>,
    body: &'b Body,
    /// the locals declared inside the context block
    inner: HashSet<LocalId>,
    /// the strongest use of each captured local so far, with the span of the use that decided it
    uses: BTreeMap<LocalId, (CaptureMode, Span)>,
    /// the first write in place to each captured copy value (an error unless it is captured by link)
    copy_writes: BTreeMap<LocalId, Span>,
    /// the first use of each captured local that writes, or may write, through a mutable link stored in it
    link_writes: BTreeMap<LocalId, Span>,
    /// the locals that are dereferenced links, and whether every dereference only reads the target
    targets: BTreeMap<LocalId, bool>,
    /// the locals that are used other than by dereferencing them
    copied: HashSet<LocalId>,
    /// the expression being walked belongs to a context block inside of the walked code
    in_context: bool,
}

impl<'a, 'b> Classifier<'a, 'b> {
    fn new(tcx: &'b TyCx<'a>, body: &'b Body) -> Classifier<'a, 'b> {
        Classifier {
            tcx,
            body,
            inner: HashSet::new(),
            uses: BTreeMap::new(),
            copy_writes: BTreeMap::new(),
            link_writes: BTreeMap::new(),
            targets: BTreeMap::new(),
            copied: HashSet::new(),
            in_context: false,
        }
    }

    fn ty(&self, e: ExprId) -> TyId {
        self.body.expr(e).ty
    }

    fn kind(&self, ty: TyId) -> &TyKind {
        self.tcx.kind(ty)
    }

    /// Collects the locals declared inside `e` (they are the context's own).
    fn declared_inside(&mut self, e: ExprId) {
        let kind = &self.body.expr(e).kind;
        self.inner.extend(kind.declared_locals());
        let (es, ps) = kind.children();
        for p in ps {
            self.declared_in_pattern(p);
        }
        for x in es {
            self.declared_inside(x);
        }
    }

    fn declared_in_pattern(&mut self, p: PatId) {
        let mut kind = self.body.pat(p).kind.clone();
        self.inner.extend(kind.bound_local());
        let mut subs = Vec::new();
        kind.visit_ids_mut(&mut |q| subs.push(*q));
        for q in subs {
            self.declared_in_pattern(q);
        }
    }

    /// Records a use of the local `l` (if it is captured).
    fn record(&mut self, l: LocalId, u: Use, span: Span) {
        if self.inner.contains(&l) {
            return;
        }
        let decl = self.body.local(l);
        let copy_value = self.tcx.is_copy(decl.ty) && !self.tcx.has_link(decl.ty);
        if u == Use::Write && copy_value && !decl.sync {
            self.copy_writes.entry(l).or_insert(span);
        }
        if self.writes_through_links(u, decl.ty) {
            self.link_writes.entry(l).or_insert(span);
        }
        let mode = match u {
            _ if decl.sync => CaptureMode::Sync,
            Use::Value | Use::Follow { .. } if self.tcx.is_copy(decl.ty) => CaptureMode::Copy,
            Use::Value | Use::Follow { .. } => CaptureMode::Move,
            Use::Read | Use::Write if copy_value => CaptureMode::Copy,
            Use::Read | Use::ReadToWrite | Use::Link { mutable: false } => CaptureMode::Read,
            Use::Write | Use::Link { mutable: true } => CaptureMode::Write,
        };
        let e = self.uses.entry(l).or_insert((mode, span));
        if rank(mode) > rank(e.0) {
            *e = (mode, span);
        }
    }

    /// Records a use `u` of the target (of type `ty`) of the link in the local `l`.
    fn record_target(&mut self, l: LocalId, u: Use, ty: TyId) {
        let reads = !self.writes(u, ty) && !self.writes_through_links(u, ty);
        *self.targets.entry(l).or_insert(true) &= reads && !self.in_context;
    }

    /// Whether the use `u` of a place of type `ty` writes it: also by moving out of it, or by a mutable link to it.
    fn writes(&self, u: Use, ty: TyId) -> bool {
        match u {
            Use::Value => !self.tcx.is_copy(ty),
            Use::Read | Use::ReadToWrite | Use::Follow { .. } | Use::Link { mutable: false } => false,
            Use::Write | Use::Link { mutable: true } => true,
        }
    }

    /// Whether the use `u` of a place of type `ty` writes through a mutable link stored there, or gives a copy of such
    /// a link to code that may.
    fn writes_through_links(&self, u: Use, ty: TyId) -> bool {
        match u {
            Use::Value => self.tcx.is_copy(ty) && self.tcx.stores_mutable_handles(ty),
            Use::ReadToWrite | Use::Follow { write: true } => true,
            _ => false,
        }
    }

    /// The use of the link (of type `link`) whose target, of type `ty`, is used as `u`. A shared value ends at links to
    /// `sync` storage and at raw pointers: writes behind them are no writes through the place that stores the link.
    fn link_use(&self, link: TyId, u: Use, ty: TyId) -> Use {
        let ends = match self.kind(link) {
            TyKind::Raw { .. } => true,
            TyKind::Link { target, .. } => matches!(self.kind(*target), TyKind::Sync { .. }),
            _ => false,
        };
        Use::Follow { write: !ends && (self.writes(u, ty) || self.writes_through_links(u, ty)) }
    }

    /// Whether the link `link` to `place` was inserted by the type checker (a method receiver, an operand of a
    /// comparison) rather than written as `&place`: an inserted link is derived from its place and has its origin.
    fn inserted_link(&self, link: ExprId, place: ExprId) -> bool {
        self.body.expr(link).origin == self.body.expr(place).origin
    }

    /// The use of the base of a field, index, owner dereference or unwrap whose result is used as `u`: a value of
    /// a copy type is copied out of the base (a read), a value of a move type moved out of it, and a link is read there.
    fn base_use(&self, u: Use, result_ty: TyId) -> Use {
        match u {
            _ if self.writes_through_links(u, result_ty) => Use::ReadToWrite,
            Use::Value if self.tcx.is_copy(result_ty) => Use::Read,
            Use::Follow { .. } => Use::Read,
            other => other,
        }
    }

    /// The use of the place of a pattern test (`match`, `if x = e`): a binding by value of a move type moves out of
    /// it, a binding by `&mut` link may write it, one that copies a mutable link may write through it, otherwise the
    /// place is only read.
    fn scrutinee_use(&self, pats: &[PatId]) -> Use {
        let moves = |p: PatId, mode| mode == BindingMode::Value && !self.tcx.is_copy(self.body.pat(p).ty);
        let writes = |_, mode| matches!(mode, BindingMode::Link { mutable: true, .. });
        let copies_link = |p: PatId, mode| {
            mode == BindingMode::Value && self.writes_through_links(Use::Value, self.body.pat(p).ty)
        };
        if pats.iter().any(|p| self.pattern_binds(*p, &moves)) {
            Use::Value
        } else if pats.iter().any(|p| self.pattern_binds(*p, &writes)) {
            Use::Write
        } else if pats.iter().any(|p| self.pattern_binds(*p, &copies_link)) {
            Use::ReadToWrite
        } else {
            Use::Read
        }
    }

    /// Whether `pred` holds for a binding of the pattern `p` and its mode.
    fn pattern_binds(&self, p: PatId, pred: &dyn Fn(PatId, BindingMode) -> bool) -> bool {
        let mut kind = self.body.pat(p).kind.clone();
        if let PatKind::Binding { mode, .. } = kind
            && pred(p, mode)
        {
            return true;
        }
        let mut subs = Vec::new();
        kind.visit_ids_mut(&mut |q| subs.push(*q));
        subs.into_iter().any(|q| self.pattern_binds(q, pred))
    }

    fn walk_all(&mut self, es: &[ExprId], u: Use) {
        for e in es {
            self.walk(*e, u);
        }
    }

    /// The places a loop invariant reads (they are never evaluated), and its check if it is written with `assume`.
    fn walk_claim(&mut self, claim: Option<&Claim>) {
        if let Some(c) = claim {
            self.walk_all(&c.reads, Use::Read);
            self.walk_all(c.check.as_slice(), Use::Value);
        }
    }

    /// The measure of a loop reads its places (it is evaluated where it is not proven to decrease).
    fn walk_measure(&mut self, measure: Option<&LoopMeasure>) {
        if let Some(m) = measure {
            self.walk_all(&m.reads, Use::Read);
        }
    }

    fn walk_cond(&mut self, c: &Cond) {
        match c {
            Cond::Expr(e) => self.walk(*e, Use::Value),
            Cond::Pattern { pat, expr } => {
                let u = self.scrutinee_use(&[*pat]);
                self.walk(*expr, u)
            }
        }
    }

    /// Classifies the uses in `e`, which its parent uses as `u`.
    fn walk(&mut self, e: ExprId, u: Use) {
        let ex = self.body.expr(e);
        let (ty, span) = (ex.ty, ex.span);
        match &ex.kind {
            ExprKind::Local(l) => {
                self.copied.insert(*l);
                self.record(*l, u, span)
            }
            ExprKind::Deref(inner) => match self.kind(self.ty(*inner)) {
                TyKind::Owner { .. } => self.walk(*inner, self.base_use(u, ty)),
                // the link (or raw pointer) itself is copied
                _ => {
                    let followed = self.link_use(self.ty(*inner), u, ty);
                    match self.body.expr(*inner).kind {
                        ExprKind::Local(l) => {
                            self.record_target(l, u, ty);
                            self.record(l, followed, self.body.expr(*inner).span)
                        }
                        _ => self.walk(*inner, followed),
                    }
                }
            },
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) => self.walk(*base, self.base_use(u, ty)),
            // the same place, seen with an `ext` type or its representation
            ExprKind::Coerce { kind: Coercion::Reinterpret, expr } => self.walk(*expr, u),
            ExprKind::Index { base, index } => {
                let bu = match self.kind(self.ty(*base)) {
                    TyKind::Slice { .. } => self.link_use(self.ty(*base), u, ty),
                    _ => self.base_use(u, ty),
                };
                self.walk(*base, bu);
                self.walk(*index, Use::Value)
            }
            ExprKind::Link { mutable, place } => {
                let u = if self.inserted_link(e, *place) {
                    if *mutable { Use::Write } else { Use::Read }
                } else {
                    Use::Link { mutable: *mutable }
                };
                self.walk(*place, u)
            }
            ExprKind::Assign { place, value, .. } => {
                self.walk(*place, Use::Write);
                self.walk(*value, Use::Value)
            }
            // a comparison reads its operands and moves none
            ExprKind::Binary { op: BinOp::Eq | BinOp::Ne, lhs, rhs } => {
                for operand in [*lhs, *rhs] {
                    self.walk(operand, if self.tcx.is_copy(self.ty(operand)) { Use::Follow { write: false } } else { Use::Read });
                }
            }
            ExprKind::Slice { base, lo, hi, .. } => {
                let bu = match (self.kind(self.ty(*base)), self.kind(ty)) {
                    (TyKind::Slice { .. }, k) => Use::Follow { write: matches!(k, TyKind::Slice { mutable: true, .. }) },
                    (_, TyKind::Slice { mutable: true, .. }) => Use::Write,
                    _ => Use::Read,
                };
                self.walk(*base, bu);
                let bounds: Vec<ExprId> = lo.iter().chain(hi.iter()).copied().collect();
                self.walk_all(&bounds, Use::Value)
            }
            ExprKind::Coerce { kind, expr } => {
                let inner = match (kind, self.kind(ty)) {
                    // a place converted into a link to (a part of) it
                    (Coercion::OwnerToLink | Coercion::OptionalOwnerToLink | Coercion::ToSlice, k) => {
                        let mutable = matches!(
                            k,
                            TyKind::Link { mutable: true, .. } | TyKind::Slice { mutable: true, .. }
                        ) || matches!(k, TyKind::Optional(t) if matches!(self.kind(*t), TyKind::Link { mutable: true, .. }));
                        if mutable { Use::Write } else { Use::Read }
                    }
                    (Coercion::LinkWeaken, _) => Use::Follow { write: false },
                    _ => Use::Value,
                };
                self.walk(*expr, inner)
            }
            ExprKind::Intrinsic { kind, args } => {
                let u = match kind {
                    // the length of a place, the printed values, the places a memory predicate asks about: read
                    // in place
                    Intrinsic::Len
                    | Intrinsic::Print
                    | Intrinsic::Println
                    | Intrinsic::Unlinked
                    | Intrinsic::Owns
                    | Intrinsic::Unviewed => Use::Read,
                    _ => Use::Value,
                };
                self.walk_all(args, u)
            }
            ExprKind::Match { scrutinee, arms } => {
                let pats: Vec<PatId> = arms.iter().map(|a| a.pat).collect();
                let su = self.scrutinee_use(&pats);
                self.walk(*scrutinee, su);
                for a in arms {
                    if let Some(g) = a.guard {
                        self.walk(g, Use::Value);
                    }
                    self.walk(a.body, u);
                }
            }
            ExprKind::If { cond, then, else_ } => {
                self.walk_cond(cond);
                self.walk(*then, u);
                if let Some(x) = else_ {
                    self.walk(*x, u);
                }
            }
            // a condition proven statically reads its places, it is never evaluated
            ExprKind::Ensure(claim) => self.walk_all(&claim.reads, Use::Read),
            ExprKind::Loop { body, invariant, measure } => {
                self.walk_claim(invariant.as_deref());
                self.walk_measure(measure.as_deref());
                self.walk(*body, Use::Value)
            }
            ExprKind::While { cond, body, invariant, measure } => {
                self.walk_cond(cond);
                self.walk_claim(invariant.as_deref());
                self.walk_measure(measure.as_deref());
                self.walk(*body, Use::Value)
            }
            ExprKind::For { binding, iter, body, invariant, .. } => {
                match iter {
                    ForIter::Range { lo, hi, .. } => self.walk_all(&[*lo, *hi], Use::Value),
                    ForIter::Elements { seq, access } => {
                        let mutable = *access == ElemAccess::Link { mutable: true };
                        // (the elements of a frozen sequence have a type that only reads)
                        let element = self.body.local(*binding).ty;
                        let copies_links =
                            *access == ElemAccess::Copy && self.writes_through_links(Use::Value, element);
                        let su = match *self.kind(self.ty(*seq)) {
                            TyKind::Slice { .. } => Use::Follow { write: mutable || copies_links },
                            _ if copies_links => Use::ReadToWrite,
                            _ => Use::Link { mutable },
                        };
                        self.walk(*seq, su)
                    }
                    ForIter::Consume { seq } | ForIter::RangeValue { range: seq } => self.walk(*seq, Use::Value),
                    ForIter::Next { init, next, .. } => self.walk_all(&[*init, *next], Use::Value),
                }
                self.walk_claim(invariant.as_deref());
                self.walk(*body, Use::Value)
            }
            ExprKind::Lock { targets, body } => {
                for t in targets {
                    self.walk(t.place, Use::Link { mutable: t.mutable });
                }
                self.walk(*body, u)
            }
            ExprKind::Context { body, executor } => {
                self.walk_all(&executor.iter().map(|x| x.handle).collect::<Vec<_>>(), Use::Value);
                let outside = std::mem::replace(&mut self.in_context, true);
                self.walk(*body, Use::Value);
                self.in_context = outside;
            }
            // a block passes its use on to its value; everything else evaluates its operands
            ExprKind::Block(b) => {
                let (es, _) = ex.kind.children();
                let tail = b.tail;
                for x in es {
                    self.walk(x, if Some(x) == tail { u } else { Use::Value });
                }
            }
            kind => {
                let (es, _) = kind.children();
                self.walk_all(&es, Use::Value)
            }
        }
    }
}

/// The order of capture modes: a stronger use decides the capture (`Sync` is decided by the declaration).
fn rank(m: CaptureMode) -> u8 {
    match m {
        CaptureMode::Copy => 0,
        CaptureMode::Read => 1,
        CaptureMode::Write => 2,
        CaptureMode::Move => 3,
        CaptureMode::Sync => 4,
    }
}

/// Turns the parameter `local` of a lifted body (a context block or a lambda), captured with `mode`, into a parameter
/// of the type it is passed with (a link for captures by link, whose uses then go through the link); returns its
/// signature.
pub(crate) fn capture_parameter(body: &mut hir::Body, local: LocalId, mode: CaptureMode, typed: &mut Typed) -> ParamSig {
    let decl = &body.locals[local.0 as usize];
    let ty = match mode {
        CaptureMode::Copy | CaptureMode::Move => decl.ty,
        CaptureMode::Read | CaptureMode::Write => typed.types.link(mode == CaptureMode::Write, decl.ty),
        CaptureMode::Sync => {
            let sync = typed.types.intern(TyKind::Sync { writable: decl.mutable, inner: decl.ty });
            typed.types.link(false, sync)
        }
    };
    // a moved value is owned by the lifted function (and as mutable as declared); a link parameter is not reassigned
    let mutable = decl.mutable && mode == CaptureMode::Move;
    if mode.by_link() {
        deref_uses(body, local, ty, typed);
    }
    let decl = &mut body.locals[local.0 as usize];
    decl.ty = ty;
    decl.mutable = mutable;
    decl.kind = LocalKind::Param;
    decl.sync = false;
    if let Some(c) = &mut decl.cond {
        c.derefs += usize::from(mode.by_link());
    }
    ParamSig { name: decl.name.clone(), ty, mutable, cond: None }
}

/// In the lifted body, every use of the local `l`, now a parameter of the link type `link_ty`, becomes a use of the
/// link's target: `Local(l)` is replaced by `Deref(Local(l))`.
fn deref_uses(body: &mut hir::Body, l: LocalId, link_ty: TyId, typed: &Typed) {
    let target = match typed.types.kind(link_ty) {
        TyKind::Link { target, .. } => *target,
        _ => return,
    };
    let uses: Vec<usize> =
        (0..body.exprs.len()).filter(|i| matches!(body.exprs[*i].kind, ExprKind::Local(x) if x == l)).collect();
    for i in uses {
        let mut link = body.exprs[i].clone();
        link.ty = link_ty;
        let id = ExprId(body.exprs.len() as u32);
        body.exprs.push(link);
        body.exprs[i].kind = ExprKind::Deref(id);
        body.exprs[i].ty = target;
    }
}
