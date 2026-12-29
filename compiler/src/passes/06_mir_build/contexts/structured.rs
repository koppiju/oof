//! Structured contexts (`docs/language-reference/src/concurrency.md`, "Context blocks"), checked on the HIR after
//! context lifting: a context that uses locals of the enclosing function by link must be joined (or cancelled)
//! while those locals live. Its future is therefore consumed in their scope by a *visible join* (D149):
//!
//! - `Future::join` / `Future::cancel`, or
//! - a call that passes it to a parameter its callee joins ([`joined_params`]),
//!
//! directly (`Future::join(thread::spawn { .. })`) or through a local variable declared in the scope of every such local
//! (or a scope nested in it) that is used only in these ways. Since futures are linear, the variable is consumed
//! before its scope ends, hence before the linked locals are destroyed.
//!
//! The local variable may also hold an array or a growable array of futures (an array literal of them, or futures
//! pushed onto it) that is used only by `push`, `len` and a consuming `for` loop whose variable is used in these
//! ways. An array of linear elements must be empty (or moved out) when its scope ends (D100), and the loop is the
//! only way out of it, so every future in it is joined in the scope as well.
//!
//! A collecting `for` loop that initializes such a variable (`workers := for _ in 0..n { thread::spawn { .. } }`)
//! builds it like the pushes: collecting into a growable array moves the value of each iteration into a fresh array,
//! exactly like `push` (D65), and a filtering loop pushes only the `some` payloads. So `a := for x in s { e }` is
//! `mut a := new [T]; for x in s { a.push(e) }`, with the futures produced by the same iterations: every one of them
//! ends up in `a`, whose uses are then checked as above (D100 applies to `a` however it was built). The value of an
//! iteration is followed through the tails of blocks, the branches of `if` and `match`, and `some` (filters and
//! nested blocks); any other use of the loop's value (returning it, storing it in a field, passing it to a function)
//! is rejected like any other escape of a future.
//!
//! A context that copies a link (to shared-mutable storage, the only links it may copy) is structured as well: the
//! link may point to a local of this or a calling function (rule (S5) of the structured-contexts model).

use std::cell::OnceCell;
use std::collections::HashMap;

use crate::datastructures::ir::hir::{Body, CaptureMode, ExprId, ExprKind, ForIter, Intrinsic, LocalId, Stmt};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::{JoinedParams, Typed};
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::TyCx;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::def_module;

const WHY_STRUCTURED: &str = "a task that uses local variables by link, or copies links, must finish while they \
                              live";
const HINT_STRUCTURED: &str = "consume its future with `Future::join` or `Future::cancel` in their scope, \
                               directly, through a local variable declared there, or by passing it to a function \
                               that joins it";

/// A parameter of a function: the function and the position.
type Param = (DefId, usize);

/// The future parameters every function joins ([`JoinedParams`]): the greatest fixpoint over the call graph.
/// A parameter that is joined on some paths and passed on to the function itself on the others is joined: when
/// such a call returns, the future has been joined (by induction on the depth of the calls).
pub(super) fn joined_params(typed: &Typed) -> JoinedParams {
    let mut defs: Vec<DefId> = typed.bodies.keys().copied().collect();
    defs.sort();
    let mut out: JoinedParams = HashMap::new();
    // per future parameter whose uses are all joins or calls: the parameters of the calls it is passed to
    let mut passed: Vec<(Param, Vec<Param>)> = Vec::new();
    for def in defs {
        let body = &typed.bodies[&def];
        out.insert(def, vec![false; body.params.len()]);
        let tree = Tree::new(body);
        for (i, p) in body.params.iter().enumerate() {
            if !matches!(typed.types.kind(body.local(*p).ty), TyKind::Future(_)) {
                continue;
            }
            // a future moved into a context is joined (if at all) by that context, which may outlive the call
            let captured = body.exprs.iter().any(|x| {
                matches!(&x.kind, ExprKind::Spawn { captures, .. } if captures.iter().any(|c| c.local == *p))
            });
            if !captured && let Some(calls) = tree.joining_uses(body, *p) {
                out.get_mut(&def).expect("just inserted")[i] = true;
                passed.push(((def, i), calls));
            }
        }
    }
    loop {
        let mut changed = false;
        for ((f, i), calls) in &passed {
            let joins = |(g, j): &Param| out.get(g).and_then(|v| v.get(*j)).copied().unwrap_or(false);
            if out[f][*i] && !calls.iter().all(joins) {
                out.get_mut(f).expect("summary of a function with a body")[*i] = false;
                changed = true;
            }
        }
        if !changed {
            return out;
        }
    }
}

/// A violation of the structured-context rule: the location, the message, the related locations and the hint (the
/// general one if `None`).
struct Unstructured {
    span: Span,
    msg: String,
    labels: Vec<(ModuleId, Span, String)>,
    hint: Option<&'static str>,
}

const HINT_ARRAY: &str = "join the futures of the array with a consuming loop: `for p in futures { p->join() }`";

/// The structured-context rule for the spawns of one body (`joined`: the future parameters functions join).
pub(super) fn check(tcx: &TyCx, body: &Body, joined: &JoinedParams) -> Vec<Diag> {
    let module = def_module(tcx.program, body.owner);
    let rule = Rule { tcx, body, module, tree: Tree::new(body), joined };
    let mut out = Vec::new();
    for (i, e) in body.exprs.iter().enumerate() {
        let ExprKind::Spawn { captures, .. } = &e.kind else { continue };
        // a copied link (to shared-mutable storage, the only links a context may copy) may point to a local of
        // this or a calling function, so it ties the context to the scope of the link like a capture by link
        let linked: Vec<Linked> = captures
            .iter()
            .filter_map(|c| match c.mode {
                m if m.by_link() => Some(Linked { local: c.local, copied_link: false }),
                CaptureMode::Copy if tcx.has_link(body.local(c.local).ty) => {
                    Some(Linked { local: c.local, copied_link: true })
                }
                _ => None,
            })
            .collect();
        if linked.is_empty() {
            continue;
        }
        if let Err(u) = rule.consumed_in_scope(ExprId(i as u32), &linked) {
            let d = u.labels.into_iter().fold(Diag::error(module, u.span, u.msg), |d, (m, s, l)| d.label(m, s, l));
            out.push(d.note(WHY_STRUCTURED).hint(u.hint.unwrap_or(HINT_STRUCTURED)));
        }
    }
    out
}

/// A local that ties a context to its scope: used by link, or a link the context copies.
#[derive(Clone, Copy)]
struct Linked {
    local: LocalId,
    copied_link: bool,
}

impl Linked {
    /// How the context uses the local, e.g. "`x` by link" or "a copy of the link `l`".
    fn describe(&self, body: &Body) -> String {
        let name = &body.local(self.local).name;
        if self.copied_link { format!("a copy of the link `{name}`") } else { format!("`{name}` by link") }
    }

    /// A label at the declaration of the local saying how the context uses it.
    fn label(&self, body: &Body) -> (Span, String) {
        let decl = body.local(self.local);
        let how = if self.copied_link { "the task copies this link" } else { "the task uses it by link" };
        (decl.span, format!("`{}` is declared here; {how}", decl.name))
    }
}

/// The parent of every expression and the scope (declaring expression) of every local of a body.
struct Tree {
    parent: FxHashMap<ExprId, ExprId>,
    /// the expression declaring the local (a block, or the expression whose pattern binds it); parameters have none
    scope: FxHashMap<LocalId, ExprId>,
    /// the local variable a statement of a block declares, by the expression that initializes it
    initialized: FxHashMap<ExprId, LocalId>,
    /// the expressions that use each local, in increasing order (of every expression of the body, reached or not);
    /// built at the first request
    uses: OnceCell<FxHashMap<LocalId, Vec<ExprId>>>,
}

impl Tree {
    fn new(body: &Body) -> Tree {
        let (parent, scope, initialized) = Default::default();
        let mut t = Tree { parent, scope, initialized, uses: OnceCell::new() };
        let mut stack = vec![body.value];
        while let Some(e) = stack.pop() {
            let kind = &body.expr(e).kind;
            for l in kind.declared_locals() {
                t.scope.insert(l, e);
            }
            if let ExprKind::Block(b) = kind {
                for s in &b.stmts {
                    if let Stmt::Local { local, init: Some(i) } = s {
                        t.initialized.entry(*i).or_insert(*local);
                    }
                }
            }
            let (es, ps) = kind.children();
            let mut pats = ps;
            while let Some(p) = pats.pop() {
                let mut k = body.pat(p).kind.clone();
                if let Some(l) = k.bound_local() {
                    t.scope.insert(l, e);
                }
                k.visit_ids_mut(&mut |q| pats.push(*q));
            }
            for x in es {
                t.parent.insert(x, e);
                stack.push(x);
            }
        }
        t
    }

    /// The expressions of the body that use the local `l`, in increasing order.
    fn uses_of(&self, body: &Body, l: LocalId) -> &[ExprId] {
        let uses = self.uses.get_or_init(|| {
            let mut uses: FxHashMap<LocalId, Vec<ExprId>> = FxHashMap::default();
            for (i, e) in body.exprs.iter().enumerate() {
                if let ExprKind::Local(x) = e.kind {
                    uses.entry(x).or_default().push(ExprId(i as u32));
                }
            }
            uses
        });
        uses.get(&l).map_or(&[], Vec::as_slice)
    }

    /// The child of `outer` that the expression `inner` lies in (or is), if `inner` lies strictly in `outer`.
    fn child_toward(&self, mut inner: ExprId, outer: ExprId) -> Option<ExprId> {
        loop {
            let p = *self.parent.get(&inner)?;
            if p == outer {
                return Some(inner);
            }
            inner = p;
        }
    }

    /// Whether the expression `inner` lies in `outer` (or is it).
    fn within(&self, mut inner: ExprId, outer: ExprId) -> bool {
        loop {
            if inner == outer {
                return true;
            }
            match self.parent.get(&inner) {
                Some(p) => inner = *p,
                None => return false,
            }
        }
    }

    /// The parent of `e`, skipping conversions (a future converted to its own type).
    fn consumer(&self, body: &Body, mut e: ExprId) -> Option<ExprId> {
        loop {
            let p = *self.parent.get(&e)?;
            match body.expr(p).kind {
                ExprKind::Coerce { .. } => e = p,
                _ => return Some(p),
            }
        }
    }

    /// The callee and the position of `e` among the arguments of its consumer, if that is a call.
    fn argument(&self, body: &Body, e: ExprId) -> Option<Param> {
        match &body.expr(self.consumer(body, e)?).kind {
            ExprKind::Call { callee, args, .. } => Some((*callee, args.iter().position(|a| self.within(e, *a))?)),
            _ => None,
        }
    }

    /// Whether `e` is the argument of `Future::join` or `Future::cancel`.
    fn joined(&self, body: &Body, e: ExprId) -> bool {
        self.consumer(body, e).is_some_and(|p| {
            matches!(body.expr(p).kind, ExprKind::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. })
        })
    }

    /// If every use of the local `p` is a join, a cancel or the argument of a call: the parameters of those calls.
    fn joining_uses(&self, body: &Body, p: LocalId) -> Option<Vec<Param>> {
        let mut calls = Vec::new();
        for &e in self.uses_of(body, p) {
            if !self.joined(body, e) {
                calls.push(self.argument(body, e)?);
            }
        }
        Some(calls)
    }
}

/// What consumes the value of a future expression.
enum Consumer {
    /// a join, a cancel, or a call that joins it
    Joined,
    /// it is stored in a local variable
    Stored(LocalId),
    /// it becomes an element of the array (or growable array) in a local variable: an element of an array literal
    /// that initializes it, or pushed onto it
    Collected(LocalId),
    /// it is passed to parameter `param` of `callee`, which does not join it
    NotJoinedBy { callee: DefId, param: usize },
    Other,
}

/// The structured-context rule applied to one body.
struct Rule<'a> {
    tcx: &'a TyCx<'a>,
    body: &'a Body,
    module: ModuleId,
    tree: Tree,
    joined: &'a JoinedParams,
}

/// The locals a context uses by link, described for messages, and the location of its start.
struct Started<'l> {
    linked: &'l [Linked],
    uses: String,
    span: Span,
}

impl Rule<'_> {
    /// What consumes the value of the future expression `e`.
    fn consumer(&self, e: ExprId) -> Consumer {
        let (body, tree) = (self.body, &self.tree);
        if tree.joined(body, e) {
            return Consumer::Joined;
        }
        if let Some((callee, param)) = tree.argument(body, e) {
            let joins = self.joined.get(&callee).and_then(|v| v.get(param)).copied().unwrap_or(false);
            return if joins { Consumer::Joined } else { Consumer::NotJoinedBy { callee, param } };
        }
        let Some(c) = tree.consumer(body, e) else { return Consumer::Other };
        if self.forwards(c, e) {
            return self.consumer(c);
        }
        match &body.expr(c).kind {
            // (the initializer of a statement of the block that `e` lies in is the block's child on the way to `e`)
            ExprKind::Block(_) => tree
                .child_toward(e, c)
                .and_then(|i| tree.initialized.get(&i))
                .map_or(Consumer::Other, |local| Consumer::Stored(*local)),
            ExprKind::Assign { op: None, place, .. } => match body.expr(*place).kind {
                ExprKind::Local(l) => Consumer::Stored(l),
                _ => Consumer::Other,
            },
            // an element of an array literal (or of `new [..]`) that is stored in a local variable
            ExprKind::List(_) => {
                let list = tree.consumer(body, c).filter(|n| matches!(body.expr(*n).kind, ExprKind::New(_)));
                self.collected_into(list.unwrap_or(c))
            }
            // the value of an iteration of a collecting `for` loop that is stored in a local variable
            ExprKind::For { body: iteration, collect: Some(_), .. } if tree.within(e, *iteration) => {
                self.collected_into(c)
            }
            ExprKind::Intrinsic { kind: Intrinsic::Push, args } if args.len() == 2 && tree.within(e, args[1]) => {
                self.local_of(args[0]).map_or(Consumer::Other, Consumer::Collected)
            }
            _ => Consumer::Other,
        }
    }

    /// Whether the value of `e` becomes (the payload of) the value of its consumer `c`: `e` is the tail of the block
    /// `c`, a branch of the `if` `c`, the body of an arm of the `match` `c` (not a condition, a scrutinee or a
    /// guard), or the payload of `some` (an `if` without `else` yields `some` of the value of its block). A future
    /// that ends up in a local of an optional type is no less tied to its scope: no use of such a local joins it.
    fn forwards(&self, c: ExprId, e: ExprId) -> bool {
        let within = |x: &ExprId| self.tree.within(e, *x);
        match &self.body.expr(c).kind {
            ExprKind::Some(x) => within(x),
            ExprKind::Block(b) => b.tail.as_ref().is_some_and(within),
            ExprKind::If { then, else_, .. } => within(then) || else_.as_ref().is_some_and(within),
            ExprKind::Match { arms, .. } => arms.iter().any(|a| within(&a.body)),
            _ => false,
        }
    }

    /// What consumes a future that becomes an element of the array (or growable array) built by the expression
    /// `array`: [`Consumer::Collected`] if `array` initializes (or is assigned to) a local variable.
    fn collected_into(&self, array: ExprId) -> Consumer {
        match self.consumer(array) {
            Consumer::Stored(a) => Consumer::Collected(a),
            _ => Consumer::Other,
        }
    }

    /// The local variable the place expression `e` names, through links and conversions.
    fn local_of(&self, mut e: ExprId) -> Option<LocalId> {
        loop {
            match self.body.expr(e).kind {
                ExprKind::Local(l) => return Some(l),
                ExprKind::Link { place: x, .. } | ExprKind::Coerce { expr: x, .. } => e = x,
                _ => return None,
            }
        }
    }

    /// Whether the local holds an array or a growable array of futures.
    fn future_array(&self, l: LocalId) -> bool {
        let elem = match self.tcx.kind(self.body.local(l).ty) {
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) => *elem,
            _ => return false,
        };
        matches!(self.tcx.kind(elem), TyKind::Future(_))
    }

    /// How the use `e` of an array of futures keeps its futures joined: `Some(None)` if it pushes onto the array
    /// or reads its length, `Some(Some(x))` if it is consumed by a `for` loop whose variable `x` holds each element.
    fn array_use(&self, e: ExprId) -> Option<Option<LocalId>> {
        let (body, tree) = (self.body, &self.tree);
        let mut c = tree.consumer(body, e)?;
        if matches!(body.expr(c).kind, ExprKind::Link { .. }) {
            c = tree.consumer(body, c)?;
        }
        match &body.expr(c).kind {
            ExprKind::Intrinsic { kind: Intrinsic::Push | Intrinsic::Len, args } if tree.within(e, *args.first()?) => {
                Some(None)
            }
            ExprKind::For { binding, iter: ForIter::Consume { seq }, .. } if tree.within(e, *seq) => {
                Some(Some(*binding))
            }
            _ => None,
        }
    }

    /// A label at the parameter `param` of `callee` saying that it does not join the future.
    fn not_joined_label(&self, callee: DefId, param: usize) -> Option<(ModuleId, Span, String)> {
        let body = self.tcx.typed.bodies.get(&callee)?;
        let decl = body.local(*body.params.get(param)?);
        let name = &self.tcx.program.def(callee).name;
        let msg = format!("`{name}` does not only join or cancel `{}`", decl.name);
        Some((def_module(self.tcx.program, callee), decl.span, msg))
    }

    /// A label in the body.
    fn here(&self, (span, msg): (Span, String)) -> (ModuleId, Span, String) {
        (self.module, span, msg)
    }

    /// Checks that the future of the spawn `spawn`, whose context uses the locals `linked` by link, is consumed in
    /// their scope (see the module documentation).
    fn consumed_in_scope(&self, spawn: ExprId, linked: &[Linked]) -> Result<(), Unstructured> {
        let body = self.body;
        let uses: Vec<String> = linked.iter().map(|l| l.describe(body)).collect();
        let start = Started { linked, uses: uses.join(", "), span: body.expr(spawn).span };
        match self.consumer(spawn) {
            Consumer::Joined => Ok(()),
            Consumer::Stored(p) | Consumer::Collected(p) => self.held_in_scope(p, &start),
            c => {
                let msg = format!(
                    "the future of a task that uses {} must be stored in a local variable or joined right away",
                    start.uses
                );
                let mut labels: Vec<_> = linked.iter().map(|l| self.here(l.label(body))).collect();
                if let Consumer::NotJoinedBy { callee, param } = c {
                    labels.extend(self.not_joined_label(callee, param));
                }
                Err(Unstructured { span: start.span, msg, labels, hint: None })
            }
        }
    }

    /// Checks that the futures stored in the local `p` (a future variable, or an array of futures) are joined in
    /// the scope of the locals the context `start` uses by link: `p` is declared there, and every use of it joins
    /// them or keeps them in such a local.
    fn held_in_scope(&self, p: LocalId, start: &Started) -> Result<(), Unstructured> {
        let body = self.body;
        let array = self.future_array(p);
        let pname = &body.local(p).name;
        let what = if array { format!("the futures in `{pname}`") } else { format!("the future `{pname}`") };
        let holder = (body.local(p).span, format!("the future is stored in `{pname}`, declared here"));
        for l in start.linked {
            let fits = match (self.tree.scope.get(&p), self.tree.scope.get(&l.local)) {
                (_, None) => true,
                (Some(ps), Some(ls)) => self.tree.within(*ps, *ls),
                (None, Some(_)) => false,
            };
            if !fits {
                let name = &body.local(l.local).name;
                let why = if l.copied_link { "a link its task copies" } else { "which its task uses by link" };
                let msg = format!("{what} may outlive `{name}`, {why}");
                let mut outlived = l.label(body);
                outlived.1 = format!("`{name}` is declared here, in a scope that ends before the one of `{pname}`");
                let labels = vec![self.here(holder), self.here(outlived)];
                return Err(Unstructured { span: start.span, msg, labels, hint: None });
            }
        }
        for &e in self.tree.uses_of(body, p) {
            let c = if array {
                match self.array_use(e) {
                    Some(None) => continue,
                    Some(Some(x)) => {
                        self.held_in_scope(x, start)?;
                        continue;
                    }
                    None => Consumer::Other,
                }
            } else {
                match self.consumer(e) {
                    Consumer::Joined => continue,
                    Consumer::Collected(a) => {
                        self.held_in_scope(a, start)?;
                        continue;
                    }
                    c => c,
                }
            };
            let msg = if array {
                format!(
                    "the array `{pname}` of futures of a task that uses {} can only be pushed to and consumed by a \
                     `for` loop that joins its elements",
                    start.uses
                )
            } else {
                format!(
                    "the future `{pname}` of a task that uses {} can only be joined or cancelled, or passed to a \
                     function that joins it",
                    start.uses
                )
            };
            let started = (start.span, "the thread is spawned here".to_string());
            let mut labels = vec![self.here(started), self.here(holder.clone())];
            if let Consumer::NotJoinedBy { callee, param } = c {
                labels.extend(self.not_joined_label(callee, param));
            }
            let hint = array.then_some(HINT_ARRAY);
            return Err(Unstructured { span: body.expr(e).span, msg, labels, hint });
        }
        Ok(())
    }
}
