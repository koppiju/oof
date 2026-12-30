//! HIR → MIR lowering with full instrumentation (phase 1 of MIR construction).
//!
//! **Conventions:**
//! - `expr_into(dest, e)` writes the value of `e` into `dest`, which is always a fresh (uninitialized) place: a new
//!   local, a temporary or the return place. Assignments to existing places go through `assign_expr`, which
//!   evaluates the right-hand side into a temporary first and destroys the old value (`Drop` marker).
//! - Temporaries live until the end of the enclosing statement (temp scope). Locals live until the end of their
//!   block. Every scope exit emits an unelaborated `DestroyGroup` of all locals of the exited scopes followed by
//!   their `StorageDead`s; drop elaboration removes what is not initialized.
//! - Link counting (`l`): every place holding a link holds one contribution (book: `hbc/lifetime.md`, "Link
//!   counts"). Storing a copy of a link (copy operands, `&place`, slices) retains; moves transfer; destruction
//!   (group protocol, phase 2) releases.
//! - Ownership (`O`, `o`): every store of owners maintains the parent invariant (book: `hbc/ownership-forest.md`).
//! - Every emitted statement carries the origin of the HIR node being lowered (`Builder::origin`), which also
//!   orders the instrumentation sites.
//!
//! **Files** (sub-modules in `lower/`, each an `impl Builder` block):
//! - `scopes.rs`: locals, temporaries and scopes, scope exits,
//! - `places.rs`: places of place expressions, bounds checks,
//! - `moves.rs`: transfers out of places and the rules for moving out of places reached through links,
//! - `operands.rs`: constants and operands,
//! - `evaluation_order.rs`: the values of operands, fixed from left to right,
//! - `rvalues.rs`: rvalues (value expressions without control flow),
//! - `instrumentation.rs`: assignments with their bookkeeping (`l`, `o`) and ownership checks (`O`),
//! - `expr.rs`: the expression dispatcher (`expr_into`) and assignments,
//! - `statements.rs`: blocks and statements,
//! - `control_flow.rs`: `if`, `loop`, `while`, `match`, short-circuit operators,
//! - `loops.rs`: `for` loops over ranges and sequences,
//! - `patterns.rs`: pattern tests and bindings,
//! - `guards.rs`: pattern guards (bindings in place, read-only, until the guard has succeeded),
//! - `calls.rs`: calls, aggregates of constructors and intrinsics,
//! - `concurrency.rs`: `lock` blocks, context starts, joins and cancellation,
//! - `errors.rs`: handled calls of fallible functions, throwing errors and panicking with them,
//! - `assume.rs`: `assume` statements (the branch to a failed assumption `S`),
//! - `in_place.rs`: destroying, moving out and checking the value at a raw pointer,
//! - `predicates.rs`: the memory predicates (`unlinked(p)`, ...) as tests of checks,
//! - `access.rs`: access checks (`A`) for held views (a pass over the lowered body),
//! - `receiver_moves.rs`: the rule that fields a user destructor reads are never moved out (the destructor also runs
//!   on partially moved objects),
//! - `receiver_unpacking.rs`: the rule that a destructor unpacks its receiver only if values of its type cannot be
//!   linked.

mod access;
mod assume;
mod buffers;
mod calls;
mod claims;
mod collect;
mod conditions;
mod concurrency;
mod control_flow;
mod errors;
mod evaluation_order;
mod expr;
mod field_conds;
mod guards;
mod in_place;
mod inner_locks;
mod instrumentation;
mod loops;
mod measures;
mod moves;
mod operands;
mod patterns;
mod places;
mod precondition_checks;
mod predicates;
mod receiver_moves;
mod receiver_unpacking;
mod rvalues;
mod scopes;
mod statements;
mod stored_links;
mod unreachable;

use std::collections::{HashMap, HashSet};

use self::scopes::{LoopCx, Scope, ScopeKind};
use super::{PTy, Sites, TyCx};
use super::ty_cx::{TEMPORARY_VALUE, Temporaries};
use crate::datastructures::ir::hir::{self, ExprId, ExprKind, LocalId, PatId};
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, CondObligation, InstrId, Local, LocalDecl, LockMode, Origin, Place, Projection,
    RETURN_PLACE, RtKind, RtOp, RtOpKind, Statement, StatementKind, Terminator, TerminatorKind,
};
use crate::datastructures::instrumentation::SiteRole;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

pub(crate) use self::receiver_moves::moved_fields_read_by_destructors;
pub(crate) use self::receiver_unpacking::{structs_unpacked_by_destructor, unpacked_linked_receivers};

/// Types of places on which views may be held ("held-type sets").
///
/// Shared-mutable storage contributes no type: a `lock` block on it acquires its lock instead of registering a
/// view, and every access to it holds that lock — it is reached only through the binding of a block, and no link
/// derived from the binding outlives the block (`hbc::lock_links`, an error in every mode). So an access whose root
/// type is only ever locked as shared-mutable storage gets no access check, except for the view of an arm that matches
/// a part of the storage inside of the block ([`Self::matched`]).
#[derive(Debug, Default)]
pub(crate) struct HeldTypes {
    /// the types the storage roots of the targets of `lock` blocks that register a view ([`registers_view`]) may
    /// have ([`lock_roots`]) and of the locals contexts use by link for reading or writing: accesses to roots
    /// of these types get access checks. A view is held on the root of its place, not only on the place: a link to
    /// the whole struct taken before `lock u.a as mut x` writes `u.a` without passing the binding
    pub all: HashSet<TyId>,
    /// the types of the locals contexts use by link for reading or writing: links to (and owners in) roots of these
    /// types are checked when they are created or followed, since a context's view protects the whole subtree
    pub contexts: HashSet<TyId>,
    /// the types of the values matched by arms with in-place bindings (D121). Such a value is reached through a
    /// link to it, and also through the storage that holds it (the struct with the field, the array with the
    /// element): accesses to places of types that store one of these types get access checks
    pub matched: HashSet<TyId>,
    /// the types stored inline (fields, payloads, elements of fixed arrays and of buffers) in the roots of the targets
    /// of `lock` blocks that register a view and in the locals contexts use by link, the types themselves among them: the types of the targets of
    /// links that may point into a root on which such a view may be held. (A link into the payload of a
    /// value an arm matches in place is not followed: the view of the arm keeps the payload where it is, which
    /// only writes to the storage that holds the matched value can change, [`Self::matched`].)
    pub inline: HashSet<TyId>,
}

/// The held-type sets of the program.
pub(crate) fn held_types(tcx: &TyCx) -> HeldTypes {
    let mut held = HeldTypes::default();
    // the types of the roots `lock` blocks and contexts hold views on
    let mut viewed: Vec<TyId> = Vec::new();
    let containers = Containers::new(tcx);
    let bodies = tcx.typed.bodies.values().chain(tcx.typed.statics.values().map(|(_, b)| b));
    for body in bodies {
        let registers = registers_view(body);
        for e in &body.exprs {
            if let ExprKind::Lock { targets, .. } = &e.kind {
                for t in targets.iter().filter(|t| registers(t)) {
                    // an inner lock's root is shared-mutable storage, reached as its contents
                    viewed.extend(lock_roots(tcx, &containers, body, t.place).into_iter().map(|ty| match tcx.kind(ty) {
                        TyKind::Sync { inner, .. } => *inner,
                        _ => ty,
                    }));
                }
            }
            for c in concurrency::view_captures(&e.kind) {
                let ty = body.local(c.local).ty;
                viewed.push(ty);
                held.contexts.insert(ty);
            }
        }
        let matched = in_place_view_types(body);
        held.all.extend(matched.iter().copied());
        held.matched.extend(matched);
    }
    held.all.extend(viewed.iter().copied());
    let mut stack: Vec<TyId> = viewed;
    while let Some(t) = stack.pop() {
        if held.inline.insert(t) {
            stack.extend(tcx.children(t, false));
            // the root of a buffer stores its elements
            if let TyKind::Buffer(elem) = tcx.kind(t) {
                stack.push(*elem);
            }
        }
    }
    held
}

/// Whether a `lock` target of `body` registers a held view: it is ordinary storage, or an inner lock (D142) that
/// is not taken in the side table of a frame. Shared-mutable targets acquire their lock instead, and so do the inner
/// targets under a frame lock on the root, at any depth.
fn registers_view(body: &hir::Body) -> impl Fn(&hir::LockTarget) -> bool + '_ {
    let mut by_binding: HashMap<LocalId, &hir::LockTarget> = HashMap::new();
    for e in &body.exprs {
        if let ExprKind::Lock { targets, .. } = &e.kind {
            by_binding.extend(targets.iter().map(|t| (t.binding, t)));
        }
    }
    move |t| {
        // the bases of inner locks lead outwards to the block on the shared-mutable root
        let mut cur = t;
        while let Some(base) = cur.inner {
            match by_binding.get(&base) {
                Some(b) => cur = b,
                None => return true,
            }
        }
        match (cur.sync, t.inner) {
            (false, _) => true,
            (true, None) => false,
            (true, Some(_)) => concurrency::lock_mode(cur) != LockMode::Frame,
        }
    }
}

/// The types that store a type inline (fields, payloads, elements of fixed arrays), or as the elements of a growable
/// array: for each type, the types of the storage roots a value of it may lie in ([`Containers::of`]).
struct Containers(HashMap<TyId, Vec<TyId>>);

impl Containers {
    fn new(tcx: &TyCx) -> Containers {
        let mut of: HashMap<TyId, Vec<TyId>> = HashMap::new();
        for t in (0..tcx.typed.types.len()).map(|i| TyId(i as u32)) {
            for c in tcx.children(t, false) {
                of.entry(c).or_default().push(t);
            }
            if let TyKind::Buffer(elem) = tcx.kind(t) {
                of.entry(*elem).or_default().push(t);
            }
        }
        Containers(of)
    }

    /// `t` and the types of the roots that may store it: the types that store it inline, and the growable arrays
    /// of any of them (whose elements are a root of their own: the closure does not go on to what stores the array).
    fn of(&self, tcx: &TyCx, t: TyId) -> HashSet<TyId> {
        let mut out = HashSet::new();
        let mut stack = vec![t];
        while let Some(t) = stack.pop() {
            if out.insert(t) && !matches!(tcx.kind(t), TyKind::Buffer(_)) {
                stack.extend(self.0.get(&t).into_iter().flatten().copied());
            }
        }
        out
    }
}

/// The types the storage root of the place `e` (a `lock` target) may have: the type of its base variable if it does
/// not leave it, else of the object or buffer it lies in, or — behind a link — of any value that stores the place's
/// type inline (the link may point into one).
fn lock_roots(tcx: &TyCx, containers: &Containers, body: &hir::Body, e: ExprId) -> HashSet<TyId> {
    let ty = body.expr(e).ty;
    match &body.expr(e).kind {
        ExprKind::Local(_) | ExprKind::Static(_) => HashSet::from([ty]),
        ExprKind::Field { base, .. } => lock_roots(tcx, containers, body, *base),
        ExprKind::Index { base, .. } => match tcx.kind(body.expr(*base).ty) {
            TyKind::Array { .. } => lock_roots(tcx, containers, body, *base),
            TyKind::Buffer(_) => HashSet::from([body.expr(*base).ty]),
            _ => containers.of(tcx, ty),
        },
        ExprKind::Deref(inner) => match tcx.kind(body.expr(*inner).ty) {
            TyKind::Owner { .. } => HashSet::from([ty]),
            _ => containers.of(tcx, ty),
        },
        _ => containers.of(tcx, ty),
    }
}

/// The types of the matched values that the arms with in-place bindings (D121) of `body` may hold views of: of every
/// pattern that contains such a binding (a superset of the storage roots the views are registered on).
pub(super) fn in_place_view_types(body: &hir::Body) -> Vec<TyId> {
    fn has_in_place(body: &hir::Body, pat: &hir::Pat) -> bool {
        matches!(pat.kind, hir::PatKind::Binding { mode: hir::BindingMode::Link { in_place: true, .. }, .. })
            || contains_in_place(body, pat)
    }
    fn contains_in_place(body: &hir::Body, pat: &hir::Pat) -> bool {
        let inner = |sub: &PatId| has_in_place(body, body.pat(*sub));
        match &pat.kind {
            hir::PatKind::Some(sub) | hir::PatKind::Member { pat: sub, .. } => inner(sub),
            hir::PatKind::Variant { fields: subs, .. } | hir::PatKind::Tuple(subs) | hir::PatKind::Or(subs) => {
                subs.iter().any(inner)
            }
            hir::PatKind::Binding { .. }
            | hir::PatKind::Wild
            | hir::PatKind::Lit { .. }
            | hir::PatKind::Range { .. }
            | hir::PatKind::Bool(_)
            | hir::PatKind::None
            | hir::PatKind::Const(_) => false,
        }
    }
    body.pats.iter().filter(|p| contains_in_place(body, p)).map(|p| p.ty).collect()
}

/// The state of lowering one body.
pub(crate) struct Builder<'a, 'b> {
    tcx: &'b TyCx<'a>,
    hir: &'b hir::Body,
    owner: DefId,
    body: Body,
    /// the block code is emitted into
    cur: BlockId,
    locals: HashMap<LocalId, Local>,
    scopes: Vec<Scope>,
    loops: Vec<LoopCx>,
    /// origin of the emitted statements
    origin: Origin,
    sites: &'b mut Sites,
    held: &'b HeldTypes,
    /// sites whose description names a place in a temporary, completed by [`Self::describe_temporaries`]: link
    /// counts (`None`) and other sites, with their description with `{}` for the place
    temp_sites: Vec<(InstrId, Place, Option<String>)>,
    /// the bindings of `lock` blocks and arms binding in place (accesses through them that stay in the viewed root
    /// need no access check)
    lock_bindings: HashSet<Local>,
    /// the bindings of `lock` blocks under a frame lock (D142) through which inner locks are taken in the side table
    /// of the root
    frames: HashMap<Local, inner_locks::InnerFrame>,
    /// the values that the views of arms protect, by registration ([`Self::protect_matched`])
    matched_by_view: HashMap<InstrId, Vec<Place>>,
    /// the by-value bindings of the pattern whose guard is being lowered, with the matched part each denotes in
    /// place (see `guards.rs`)
    guard_bindings: HashMap<LocalId, Place>,
    /// value expressions already evaluated into a (scope-extended) temporary
    preplaced: HashMap<ExprId, Local>,
    /// destination of values that are not used (statements of type `u0`, loop bodies, `break` without loop value)
    unit_sink: Local,
    /// where the returned value is stored: the return place, or its payload in a fallible function
    ret_value: Place,
    /// the results (of type `Result`) of the calls whose handler is being lowered, innermost last: the place of
    /// `CallValue` is the payload of the last one
    call_results: Vec<Local>,
    /// while the condition of an `assume` is lowered: the tests of the memory predicates in it, which become part of
    /// the assumption's check once its site exists
    assumed_tests: Option<Vec<InstrId>>,
    /// the obligation of the function's postcondition (D214) at a normal return, over the return place and the
    /// parameters' values at the start ([`Builder::prepare_postcondition`])
    postcondition: Option<CondObligation>,
    /// for a postcondition written with `assume`: the places its check reads for the result and the `mut`
    /// parameters it reads (their copies from the start)
    post_bound: Vec<(LocalId, Place)>,
    /// what `this.len` in the postcondition of a method of a slice type means: the length at the start of the call
    receiver_len: Option<Local>,
    /// whether the check of the postcondition is being lowered ([`Builder::len_at_start`])
    checks_postcondition: bool,
    /// the expressions whose values the function returns at its end ([`Builder::collect_tail_leaves`]): the
    /// postcondition is an obligation after each
    tail_leaves: HashSet<ExprId>,
    /// errors: moves the language forbids (`moves.rs`) and constructs that cannot be lowered (yet)
    errors: Vec<Diag>,
    /// the writes of the joint assignment being lowered, before its last one: the places with the temporaries
    /// holding their values (`expr::joint_assign`)
    joint_writes: Vec<(ExprId, ExprId)>,
    /// the bounds checks of the place being lowered, if its user emits them later ([`Self::place_with_checks`])
    pending_checks: Option<Vec<places::IndexCheck>>,
    /// the variables the body links mutably, computed when first needed (`evaluation_order.rs`)
    linked_mutably: Option<HashSet<LocalId>>,
    /// the measure of the function (`decreases e`), checked before every call of itself
    fn_measure: Option<measures::FnMeasure>,
}

/// Lowers one body (function body or global initializer returning `ret`). Returns the body with unelaborated
/// drops and the errors.
pub(crate) fn lower_body(
    tcx: &TyCx,
    owner: DefId,
    hir: &hir::Body,
    ret: TyId,
    held: &HeldTypes,
    sites: &mut Sites,
) -> (Body, Vec<Diag>) {
    let value = hir.expr(hir.value);
    let span = value.span;
    let origin = Origin::new(span, value.origin);
    let mut locals = vec![LocalDecl::temporary(ret, span)];
    let mut map = HashMap::new();
    for (i, p) in hir.params.iter().enumerate() {
        let d = hir.local(*p);
        let (name, cond) = (Some(d.name.clone()), d.cond.clone());
        locals.push(LocalDecl { mutable: d.mutable, name, cond, ..LocalDecl::temporary(d.ty, d.span) });
        map.insert(*p, Local(i as u32 + 1));
    }
    let arg_count = hir.params.len();
    let entry = BasicBlock { statements: vec![], terminator: Terminator { kind: TerminatorKind::Unreachable, origin } };
    let body = Body::new(owner, locals, arg_count, vec![entry], span);
    let mut b = Builder {
        tcx,
        hir,
        owner,
        body,
        cur: BlockId(0),
        locals: map,
        scopes: Vec::new(),
        loops: Vec::new(),
        origin,
        sites,
        held,
        lock_bindings: HashSet::new(),
        frames: HashMap::new(),
        matched_by_view: HashMap::new(),
        temp_sites: Vec::new(),
        guard_bindings: HashMap::new(),
        preplaced: HashMap::new(),
        unit_sink: RETURN_PLACE,
        ret_value: Place::local(RETURN_PLACE),
        call_results: Vec::new(),
        assumed_tests: None,
        postcondition: None,
        post_bound: Vec::new(),
        receiver_len: None,
        checks_postcondition: false,
        tail_leaves: HashSet::new(),
        errors: Vec::new(),
        joint_writes: Vec::new(),
        pending_checks: None,
        linked_mutably: None,
        fn_measure: None,
    };
    b.unit_sink = b.new_local(tcx.typed.common.unit, None, true, span);
    let params: Vec<Local> = (1..=arg_count as u32).map(Local).collect();
    // the receiver of a destructor is not destroyed by the destructor itself: its fields are destroyed by the
    // destruction protocol after the destructor has run. An explicit destructor is an ordinary function that
    // consumes its parameter: it is never run by the protocol, which only destroys the fields of such values.
    let is_destructor = tcx.destructor_owners().implicit_destructor_owner(owner).is_some();
    let scoped = if is_destructor { vec![] } else { params.clone() };
    b.scopes.push(Scope { kind: ScopeKind::Block, locals: scoped, views: vec![], locks: vec![], inner: None, consumed: vec![] });

    // owners passed in are ownership roots of this frame (the arguments may have been moved out of heap objects,
    // and the receiver of a destructor is a copy of the destroyed object)
    for p in &params {
        let ty = b.body.locals[p.0 as usize].ty;
        if is_destructor {
            b.receiver_parent_updates(*p, ty);
        } else {
            b.parent_update(&Place::local(*p), ty, None, true);
        }
    }

    if let TyKind::Result { .. } = tcx.kind(ret) {
        b.ret_value = Place::local(RETURN_PLACE).project(Projection::Payload);
    }
    b.entry_facts();
    b.prepare_postcondition();
    b.start_fn_measure();
    let dest = b.ret_value.clone();
    b.expr_into(&dest, hir.value);
    b.initialized_global(&dest);
    b.cleanup(0);
    b.terminate(TerminatorKind::Return);
    if let Some(origin) = b.uncounted_copy().filter(|_| b.errors.is_empty()) {
        b.origin = origin;
        b.internal_error("a copied link is not counted", "every copy of a value that stores a link needs a retain");
    }
    // the parameters of a context function passed by link are the holders of the context's views
    if let Some(modes) = tcx.typed.contexts.get(&owner) {
        b.lock_bindings.extend(params.iter().zip(modes).filter(|(_, m)| m.holds_view()).map(|(p, _)| *p));
    }
    if !b.held.all.is_empty() {
        b.access_checks();
    }
    b.errors.extend(super::write_access::taken_from_frozen(tcx, &b.body));
    super::last_use::end_links_at_last_use(tcx, &mut b.body, &b.lock_bindings, is_destructor);
    b.describe_temporaries();
    (b.body, b.errors)
}

impl<'a> Builder<'a, '_> {
    fn ty(&self, e: ExprId) -> TyId {
        self.hir.expr(e).ty
    }

    fn kind(&self, ty: TyId) -> &'a TyKind {
        self.tcx.kind(ty)
    }

    fn place_ty(&self, p: &Place) -> PTy {
        self.tcx.place_ty(&self.body.locals, p)
    }

    fn place_ty_id(&self, p: &Place) -> TyId {
        self.tcx.place_ty_id(&self.body.locals, p).unwrap_or(self.tcx.typed.common.error)
    }

    /// The kind of the (sized) type of a place.
    fn place_kind(&self, p: &Place) -> Option<&'a TyKind> {
        self.tcx.place_kind(&self.body.locals, p)
    }

    fn desc(&self, p: &Place) -> String {
        self.tcx.place_desc(&self.body.locals, p)
    }

    /// The descriptions of the sites that name a place in a temporary, completed once the body is lowered: link
    /// counts by [`Self::temporary_link`], other sites by where the temporary's value goes (`TyCx::place_ref_in`).
    fn describe_temporaries(&mut self) {
        let descriptions: Vec<(InstrId, String)> = {
            let temps = Temporaries::index(&self.body);
            let describe = |(id, place, template): &(InstrId, Place, Option<String>)| match template {
                None => format!("link count: counts the link {}", self.temporary_link(&temps, *id, place)),
                Some(t) => t.replace("{}", &self.tcx.temp_place_ref(&temps, place)),
            };
            self.temp_sites.iter().map(|site| (site.0, describe(site))).collect()
        };
        self.temp_sites.clear();
        for (id, desc) in descriptions {
            self.sites.set_description(id, desc);
        }
    }

    /// Whether `p` is a place in a temporary (not in a named local, a global or the return place).
    fn in_temporary(&self, p: &Place) -> bool {
        p.global.is_none() && self.body.local(p.local).name.is_none() && p.local != RETURN_PLACE
    }

    /// A site of kind `kind` whose description is `template` with `{}` for the place `p`: `` `p` ``, or for a place
    /// in a temporary where its value goes (completed by [`Self::describe_temporaries`]).
    fn site_on(&mut self, kind: RtKind, template: &str, p: &Place) -> InstrId {
        let id = self.site(kind, template.replace("{}", &self.tcx.place_ref(&self.body.locals, p)));
        if self.in_temporary(p) {
            self.temp_sites.push((id, p.clone(), Some(template.to_string())));
        }
        id
    }

    /// The link in the temporary `place` that the site `id` counts: "`&a` passed to `max`" (by its source text),
    /// "passed to `add`" (a link copied from elsewhere),
    /// "to `counter` captured by the task", "stored in the new `Node` in `curr.next`" (where the temporary's value
    /// goes, `TyCx::place_ref_in`) or "to `x`" (the link the temporary holds, `TyCx::held_link`).
    fn temporary_link(&self, temps: &Temporaries, id: InstrId, place: &Place) -> String {
        let whole = place.projection.is_empty();
        let held = || self.tcx.held_link(temps, place.local).filter(|_| whole);
        match self.tcx.call_argument(temps, place.local).filter(|_| whole) {
            Some(callee) if callee == "the task" => match held() {
                Some(link) => return format!("{link} captured by the task"),
                None => return "captured by the task".to_string(),
            },
            Some(callee) => {
                // the site is at the link expression `&a`, or at the whole call for a link copied from elsewhere
                let text = self.span_text(self.sites.recs[id.ordinal as usize].origin.span);
                return match (text.filter(|t| t.starts_with('&')), held()) {
                    (Some(text), _) => format!("`{text}` passed to {callee}"),
                    (None, Some(link)) => format!("{link} passed to {callee}"),
                    (None, None) => format!("passed to {callee}"),
                };
            }
            None => {}
        }
        match (self.tcx.temp_place_ref(temps, place), held()) {
            (r, Some(link)) if r == TEMPORARY_VALUE => link,
            (r, _) => format!("stored in {r}"),
        }
    }

    /// The source text at `span` in the module of the body, on one line (`None` if it is empty or out of range).
    fn span_text(&self, span: Span) -> Option<String> {
        let source = &self.tcx.program.module(self.tcx.def_module(self.owner)).source;
        let text = source.get(span.lo..span.hi)?.split_whitespace().collect::<Vec<_>>().join(" ");
        (!text.is_empty()).then_some(text)
    }

    /// An error at the current origin, to be completed with labels and notes and reported with [`Self::emit`].
    fn error_here(&self, msg: impl Into<String>) -> Diag {
        Diag::error(self.tcx.def_module(self.owner), self.origin.span, msg)
    }

    fn emit(&mut self, d: Diag) {
        self.errors.push(d);
    }

    /// Reports a broken invariant of the compiler at the current origin; `detail` names it.
    fn internal_error(&mut self, msg: &str, detail: &str) {
        let d = self.error_here(format!("internal error: {msg}")).note(detail);
        self.emit(d);
    }

    /// `d` with a label at the declaration of the named local `l` (with its type), if it has a name.
    fn with_local_declaration(&self, d: Diag, l: Local) -> Diag {
        let decl = &self.body.locals[l.0 as usize];
        match &decl.name {
            Some(name) => {
                let ts = self.tcx.ty_str(decl.ty);
                d.local_label(decl.span, format!("`{name}` declared here with type `{ts}`"))
            }
            None => d,
        }
    }

    fn push(&mut self, kind: StatementKind) {
        let origin = self.origin;
        self.body.blocks[self.cur.0 as usize].statements.push(Statement { kind, origin });
    }

    fn new_block(&mut self) -> BlockId {
        self.body.blocks.push(BasicBlock {
            statements: vec![],
            terminator: Terminator { kind: TerminatorKind::Unreachable, origin: self.origin },
        });
        BlockId(self.body.blocks.len() as u32 - 1)
    }

    /// Ends the current block; code emitted afterwards goes to a fresh unreachable block.
    fn terminate(&mut self, kind: TerminatorKind) {
        let origin = self.origin;
        self.body.blocks[self.cur.0 as usize].terminator = Terminator { kind, origin };
        self.cur = self.new_block();
    }

    fn goto(&mut self, target: BlockId) {
        self.terminate(TerminatorKind::Goto(target));
    }

    /// Registers an instrumentation site at the current origin.
    fn site(&mut self, kind: RtKind, desc: String) -> InstrId {
        self.sites.add(self.owner, kind, self.origin, desc)
    }

    /// Emits a runtime operation at a new site.
    fn rt(&mut self, kind: RtKind, op: RtOpKind, desc: String) {
        let id = self.site(kind, desc);
        self.push(StatementKind::Rt(RtOp { id, kind: op, test: None }));
    }

    /// Emits a runtime operation the program writes explicitly (D141: the locks and views of a `lock` block or a
    /// match arm), located at `span` (the block's header, the arm's binding) instead of the whole construct.
    /// Returns its site.
    fn explicit_rt(&mut self, kind: RtKind, op: RtOpKind, desc: String, span: Span) -> InstrId {
        self.at_span(span, |b| {
            let id = b.site(kind, desc);
            b.sites.set_role(id, SiteRole::Explicit);
            b.push(StatementKind::Rt(RtOp { id, kind: op, test: None }));
            id
        })
    }

    /// Runs `f` with the origin of the emitted code located at `span` (same node).
    fn at_span<R>(&mut self, span: Span, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.origin;
        self.origin.span = span;
        let r = f(self);
        self.origin = saved;
        r
    }

    /// Makes `e` the origin of the emitted code; returns the previous origin (to be restored by the caller).
    fn set_origin(&mut self, e: ExprId) -> Origin {
        let ex = self.hir.expr(e);
        let inside = Origin { span: ex.span, node: ex.origin, ..self.origin };
        std::mem::replace(&mut self.origin, inside)
    }

    /// Runs `f` with `e` as the origin of the emitted code.
    fn with_origin<R>(&mut self, e: ExprId, f: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.set_origin(e);
        let r = f(self);
        self.origin = saved;
        r
    }
}
