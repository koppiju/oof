//! The warnings about code that is written for values that are moved, although their type is a copy type only because all its
//! fields can be copied (`docs/language-reference/src/ownership/copy-move.md`, "Copy"). That a copied value can be used again
//! is no reason for a warning, but that a change or an effect which happens once is lost or repeated:
//!
//! - an optional is read where it should be emptied, which the code shows by a mutable link that has no other use
//!   (`for s in &mut this.slots { if some(j) = *s { run(j) } }`) or by the name of the function (`take`),
//! - a `for` loop that ends early over an iterator that is used again: the loop advances a copy,
//! - a function that ends the value it consumes: it frees or closes what the value stands for, or is named like that.
//!
//! `@copy` on the type says that copies are wanted, and silences all of them.

use std::collections::HashSet;

use super::locals::{changed_places, parent_exprs};
use super::places::{Access, Path, Step, is_place, subtree};
use super::{Lint, Lints};
use crate::datastructures::ir::ast::{BinOp, ItemKind};
use crate::datastructures::ir::hir::{self, BindingMode, Coercion, Cond, ElemAccess, ExprId, ExprKind, ForIter, LocalId, LocalKind, PatKind, Stmt};
use crate::datastructures::types::copying::Copying;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::FnSig;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

/// The first words of the names of functions that take a value out of its place.
const TAKING: [&str; 4] = ["take", "pop", "dequeue", "remove"];
/// The first words of the names of functions that end the value they consume.
const ENDING: [&str; 6] = ["close", "free", "dealloc", "release", "destroy", "dispose"];

/// Whether the function name `name` starts with one of `words`: `take`, `take_next` or `try_take`.
fn starts_with_word(name: &str, words: &[&str]) -> bool {
    let name = name.strip_prefix("try_").unwrap_or(name);
    words.contains(&name.split('_').next().unwrap_or(name))
}

/// An optional place whose value is copied out of it.
struct Taken {
    place: ExprId,
    /// the type of the value
    ty: DefId,
    /// a pattern takes the value
    matched: bool,
    /// the value is taken by `?!`, not as an optional
    unwrapped: bool,
}

/// A body with what the questions about it need.
struct Uses<'a> {
    lints: &'a Lints<'a>,
    body: &'a hir::Body,
    parents: Vec<Option<ExprId>>,
}

/// Where a value has to go.
#[derive(Clone, Copy, PartialEq)]
enum Goal {
    /// to the caller
    Caller,
    /// anywhere, instead of being only looked at
    Anywhere,
}

/// A variable with a mutable link that the body makes: the expression that makes it, and the place it leads to.
struct MadeLink {
    by: ExprId,
    place: ExprId,
}

impl Lints<'_> {
    /// Warns about the values that `body` takes and that stay, except in the places `reported`.
    pub(super) fn inferred_copies(&mut self, def: DefId, body: &hir::Body, reported: &[ExprId]) {
        let decl = self.program.def(def);
        let module = decl.module;
        let taking = starts_with_word(&decl.name, &TAKING);
        let uses = Uses { lints: self, body, parents: parent_exprs(body) };
        let mut found = Vec::new();
        for i in 0..body.exprs.len() {
            let e = ExprId(i as u32);
            if let Some(taken) = uses.taken(e)
                && !reported.contains(&taken.place)
                && (uses.link_only_takes(taken.place) || taking && uses.is_result(e, &taken) && uses.stays_visible(taken.place, None))
            {
                found.push(self.value_stays(module, body, &taken));
            }
            if let Some((iterator, again)) = uses.reused_iterator(e) {
                found.push(self.iterator_stays(module, body, iterator, again));
            }
        }
        self.diags.extend(found);
    }

    /// The struct or enum `ty` if one of the checked modules declares it without `@copy`, and it is copied. (Enums without
    /// payloads are values like numbers.)
    pub(super) fn inferred_copy_type(&self, ty: TyId) -> Option<DefId> {
        self.own_type(ty).filter(|_| self.is_inferred_copy(ty, false))
    }

    /// Whether the struct or enum `ty` is an inferred copy type, but not an enum without payloads. `copy_params`: whether type
    /// parameters in it count as copy types.
    fn is_inferred_copy(&self, ty: TyId, copy_params: bool) -> bool {
        let inferred = matches!(self.typed.copying(ty), Some(Copying::Where(_))) && self.typed.is_copy_assuming(ty, copy_params);
        let plain = |def| self.typed.enums.get(def).is_some_and(|e| e.variants.iter().all(|v| v.fields.is_empty()));
        inferred && !matches!(self.typed.types.kind(ty), TyKind::Enum { def, .. } if plain(def))
    }

    /// The label at the declaration of `ty`, and the hint what to declare instead.
    fn explain_inference(&self, d: Diag, ty: DefId) -> Diag {
        let ty = self.program.def(ty);
        let name = &ty.name;
        d.label(ty.module, ty.span, format!("the values of `{name}` are copied, since all its fields can be copied"))
            .hint(format!("declare `{name}` `@copy` if the copy is wanted, or `@affine` to move its values"))
            .note(Lint::InferredCopy.allow_note())
    }

    fn value_stays(&self, module: ModuleId, body: &hir::Body, taken: &Taken) -> Diag {
        let place = body.expr(taken.place).span;
        let text = self.text(module, place);
        let unwrap = if taken.unwrapped { "?!" } else { "" };
        // a link that is followed without a `*`: it is the link that `replace` needs
        let followed = matches!(body.expr(taken.place).kind, ExprKind::Deref(_)) && !text.starts_with('*');
        let (to_change, to_look) = match followed {
            true => (text.to_string(), format!("&*{text}")),
            false => (format!("&mut {text}"), format!("&{text}")),
        };
        let d = Diag::warning(module, place, format!("`{text}` keeps the value that is taken here"))
            .local_label(place, "the value is copied, so this does not leave `none`")
            .note("only a value of a move type is taken out of an optional by reading it")
            .hint(format!("write `replace({to_change}, none){unwrap}` to take the value out"));
        let d = match taken.matched {
            true => d.hint(format!("write `{to_look}` to only look at the value")),
            false => d,
        };
        self.explain_inference(d, taken.ty)
    }

    fn iterator_stays(&self, module: ModuleId, body: &hir::Body, iterator: ExprId, again: ExprId) -> Diag {
        let at = body.expr(iterator).span;
        let text = self.text(module, at);
        let in_place = format!("iterate over it in place to advance it: `in &mut {text}`");
        let hint = match self.access(body, iterator) {
            Access::Variable(l) => format!("declare `{}` `mut` and {in_place}", body.local(l).name),
            _ => in_place,
        };
        let d = Diag::warning(module, at, format!("this loop does not advance `{text}`"))
            .local_label(at, format!("the loop runs over a copy of `{text}`"))
            .local_label(body.expr(again).span, "used again here, where it has not advanced")
            .hint(hint);
        let ty = self.inferred_copy_type(body.expr(iterator).ty).expect("the iterator has an inferred copy type");
        self.explain_inference(d, ty)
    }

    /// The warnings for the types of `module` that have functions which end their values.
    pub(super) fn copies_after_consumption(&mut self, module: ModuleId) {
        let mut consumers: Vec<(DefId, Vec<DefId>)> = Vec::new();
        for item in &self.program.module(module).ast.items {
            let ids = match &item.kind {
                ItemKind::Impl(imp) if !imp.provided => imp.items.iter().map(|i| i.id).collect(),
                ItemKind::Fn(_) => vec![item.id],
                _ => continue,
            };
            for def in ids.iter().filter_map(|i| self.program.node_defs.get(&(module, *i))) {
                let Some(ty) = self.ended_type(*def) else { continue };
                match consumers.iter_mut().find(|(t, _)| *t == ty) {
                    Some((_, fns)) => fns.push(*def),
                    None => consumers.push((ty, vec![*def])),
                }
            }
        }
        for (ty, fns) in consumers {
            let decl = self.program.def(ty);
            if self.allowed(ty, Lint::InferredCopy) || self.damage.covers(decl.module, decl.span) {
                continue;
            }
            let (name, first) = (&decl.name, &self.program.def(fns[0]).name);
            let mut d = Diag::warning(decl.module, decl.span, format!("values of `{name}` can still be used after `{first}`"))
                .note(format!("`{first}` ends the value it gets, but that is a copy: the caller can use or end its own value again"));
            for f in &fns {
                let f = self.program.def(*f);
                d = d.label(f.module, f.span, format!("`{}` consumes a copy", f.name));
            }
            self.diags.push(
                d.local_label(decl.span, format!("the values of `{name}` are copied, since all its fields can be copied"))
                    .hint(format!("declare `{name}` `@affine` if `{first}` ends the value, or `@copy` if copies are wanted"))
                    .note(Lint::InferredCopy.allow_note()),
            );
        }
    }

    /// The inferred copy type whose values the function `def` consumes and ends: it frees or closes what they stand for, or it
    /// has a name like `close` and no result.
    fn ended_type(&self, def: DefId) -> Option<DefId> {
        let sig = self.sig(def)?;
        let no_result = matches!(self.typed.types.kind(sig.ret), TyKind::Unit);
        let named = no_result && starts_with_word(&self.program.def(def).name, &ENDING);
        sig.params.iter().enumerate().find_map(|(i, p)| {
            let ty = self.own_type(p.ty).filter(|_| self.is_inferred_copy(p.ty, true) && !self.holds(sig.ret, p.ty))?;
            (named && i == 0 || self.ends_param(def, i, &mut HashSet::new())).then_some(ty)
        })
    }

    /// The signature of the function `def`, generic or not.
    fn sig(&self, def: DefId) -> Option<&FnSig> {
        self.typed.fns.get(&def).or_else(|| self.typed.generic.fns.get(&def))
    }

    /// Whether the function `def` gives its parameter `index`, or a value made of it, to an unsafe function that ends it: one
    /// that takes over an owning raw pointer (`heap::dealloc`), or has a name like `close`. Functions of the same module that
    /// it calls count, too; `seen` are those looked at already.
    fn ends_param(&self, def: DefId, index: usize, seen: &mut HashSet<(DefId, usize)>) -> bool {
        if !seen.insert((def, index)) {
            return false;
        }
        let Some(body) = self.body(def) else { return false };
        let Some(param) = body.params.get(index) else { return false };
        let made = values_made_of(body, *param);
        body.exprs.iter().any(|expr| {
            let ExprKind::Call { callee, args, .. } = &expr.kind else { return false };
            args.iter().enumerate().filter(|(_, a)| names_one(body, **a, &made)).any(|(i, _)| {
                let Some(sig) = self.sig(*callee) else { return false };
                let ends = sig.is_unsafe && (self.takes_over(sig, i) || self.is_named_like_an_end(*callee));
                let near = self.program.def(*callee).module == self.program.def(def).module;
                ends || near && self.ends_param(*callee, i, seen)
            })
        })
    }

    /// Whether the parameter `index` of a function with the signature `sig` is an owning raw pointer.
    fn takes_over(&self, sig: &FnSig, index: usize) -> bool {
        sig.params.get(index).is_some_and(|p| matches!(self.typed.types.kind(p.ty), TyKind::Raw { own: true, .. }))
    }

    /// Whether one of the words that end a value is in the name of `def`, e.g. of a C function: `fclose`, `sem_destroy`.
    fn is_named_like_an_end(&self, def: DefId) -> bool {
        ENDING.iter().any(|w| self.program.def(def).name.contains(w))
    }

    /// Whether a value of the type `ty` may hold one of the type `part` (as itself, in an optional, a tuple, ..).
    fn holds(&self, ty: TyId, part: TyId) -> bool {
        ty == part || self.typed.types.kind(ty).components().into_iter().any(|t| self.holds(t, part))
    }
}

/// The variable `param` of `body`, and the variables whose values are made of its value.
fn values_made_of(body: &hir::Body, param: LocalId) -> Vec<LocalId> {
    let stmts = || body.exprs.iter().filter_map(|e| if let ExprKind::Block(b) = &e.kind { Some(&b.stmts) } else { None }).flatten();
    let mut made = vec![param];
    loop {
        let before = made.len();
        for stmt in stmts() {
            match stmt {
                Stmt::Local { local, init: Some(init) } if !made.contains(local) && names_one(body, *init, &made) => {
                    made.push(*local);
                }
                Stmt::Unpack { targets, value } if names_one(body, *value, &made) => {
                    let new: Vec<LocalId> = targets.iter().flatten().filter(|t| !made.contains(t)).copied().collect();
                    made.extend(new);
                }
                _ => {}
            }
        }
        if made.len() == before {
            return made;
        }
    }
}

/// Whether a `break` in the body `e` of a loop ends that loop.
fn has_break(body: &hir::Body, e: ExprId) -> bool {
    match &body.expr(e).kind {
        ExprKind::Break { .. } => true,
        ExprKind::Lambda { .. } | ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. } => false,
        kind => kind.children().0.into_iter().any(|e| has_break(body, e)),
    }
}

/// Whether the expression `e` uses one of the variables `locals`.
fn names_one(body: &hir::Body, e: ExprId, locals: &[LocalId]) -> bool {
    subtree(body, e).into_iter().any(|e| matches!(body.expr(e).kind, ExprKind::Local(l) if locals.contains(&l)))
}

impl Uses<'_> {
    fn kind(&self, e: ExprId) -> &ExprKind {
        &self.body.expr(e).kind
    }

    /// The optional place that the expression `e` takes the value out of: as the matched place of a pattern, or by reading it.
    fn taken(&self, e: ExprId) -> Option<Taken> {
        match self.kind(e) {
            ExprKind::If { cond: Cond::Pattern { pat, expr }, .. } | ExprKind::While { cond: Cond::Pattern { pat, expr }, .. } => {
                self.taken_by_pattern(*expr, [*pat])
            }
            ExprKind::Match { scrutinee, arms } => self.taken_by_pattern(*scrutinee, arms.iter().map(|a| a.pat)),
            _ if !is_place(self.body, e) || !self.goes_on(e, Goal::Anywhere) => None,
            ExprKind::Unwrap(place) => {
                let ty = self.optional_value(*place)?;
                Some(Taken { place: *place, ty, matched: false, unwrapped: true })
            }
            _ => Some(Taken { place: e, ty: self.optional_value(e)?, matched: false, unwrapped: false }),
        }
    }

    fn taken_by_pattern(&self, place: ExprId, pats: impl IntoIterator<Item = hir::PatId>) -> Option<Taken> {
        let ty = self.optional_value(place).filter(|_| is_place(self.body, place))?;
        let taken = pats.into_iter().filter_map(|p| self.taken_binding(p)).any(|l| self.binding_goes_on(l, Goal::Anywhere));
        taken.then_some(Taken { place, ty, matched: true, unwrapped: false })
    }

    /// The variable that the pattern `some(x)` binds to the value.
    fn taken_binding(&self, p: hir::PatId) -> Option<LocalId> {
        let PatKind::Some(inner) = self.body.pat(p).kind else { return None };
        match self.body.pat(inner).kind {
            PatKind::Binding { local, mode: BindingMode::Value } => Some(local),
            _ => None,
        }
    }

    /// The inferred copy type `T` if `e` has the type `?T`.
    fn optional_value(&self, e: ExprId) -> Option<DefId> {
        match self.lints.typed.types.kind(self.body.expr(e).ty) {
            TyKind::Optional(value) => self.lints.inferred_copy_type(*value),
            _ => None,
        }
    }

    fn uses_of(&self, l: LocalId) -> impl Iterator<Item = ExprId> + '_ {
        let ids = (0..self.body.exprs.len()).map(|i| ExprId(i as u32));
        ids.filter(move |e| matches!(self.kind(*e), ExprKind::Local(x) if *x == l))
    }

    /// Whether the value in the variable `l` reaches `goal`.
    fn binding_goes_on(&self, l: LocalId, goal: Goal) -> bool {
        self.uses_of(l).any(|e| self.goes_on(e, goal))
    }

    /// Whether the value of the expression `e` reaches `goal`. It is only looked at if a field of it is read, or if it is
    /// linked, compared or matched, and goes on if it is returned, stored or given to a function.
    fn goes_on(&self, e: ExprId, goal: Goal) -> bool {
        let Some(parent) = self.parents[e.0 as usize] else { return true };
        match self.kind(parent) {
            ExprKind::Field { .. } | ExprKind::Index { .. } | ExprKind::Unwrap(_) | ExprKind::Deref(_) => false,
            // one of the branches, or what is tested, matched, locked or looped over
            ExprKind::If { then, else_, .. } => (*then == e || *else_ == Some(e)) && self.goes_on(parent, goal),
            ExprKind::Match { scrutinee, .. } => *scrutinee != e && self.goes_on(parent, goal),
            ExprKind::Lock { body, .. } => *body == e && self.goes_on(parent, goal),
            ExprKind::For { body, .. } => *body == e && goal == Goal::Anywhere,
            ExprKind::While { .. } => false,
            // `place else other`
            ExprKind::Binary { op: BinOp::Coalesce, .. } => self.goes_on(parent, goal),
            ExprKind::Link { .. } | ExprKind::Slice { .. } | ExprKind::Binary { .. } => false,
            ExprKind::Assign { place, .. } => *place != e && goal == Goal::Anywhere,
            ExprKind::Coerce { .. } | ExprKind::Tuple(_) if goal == Goal::Caller => self.goes_on(parent, goal),
            ExprKind::Coerce { kind: Coercion::Reinterpret, .. } => self.goes_on(parent, goal),
            ExprKind::Block(block) => {
                let bound = block.stmts.iter().find_map(|s| match s {
                    Stmt::Local { local, init } if *init == Some(e) => Some(*local),
                    _ => None,
                });
                match bound {
                    Some(l) => self.binding_goes_on(l, goal),
                    None => goal == Goal::Anywhere || block.tail == Some(e) && self.goes_on(parent, goal),
                }
            }
            ExprKind::Return(_) => true,
            _ => goal == Goal::Anywhere,
        }
    }

    /// Whether the function returns the value that the expression `e` takes.
    fn is_result(&self, e: ExprId, taken: &Taken) -> bool {
        if !taken.matched {
            return self.goes_on(e, Goal::Caller);
        }
        let pats = match self.kind(e) {
            ExprKind::If { cond: Cond::Pattern { pat, .. }, .. } | ExprKind::While { cond: Cond::Pattern { pat, .. }, .. } => vec![*pat],
            ExprKind::Match { arms, .. } => arms.iter().map(|a| a.pat).collect(),
            _ => Vec::new(),
        };
        pats.into_iter().filter_map(|p| self.taken_binding(p)).any(|l| self.binding_goes_on(l, Goal::Caller))
    }

    /// Whether the place `e` is reached through a mutable link that serves only to take its value: the body makes the link,
    /// or gets one to the optional itself, and changes nothing through it.
    fn link_only_takes(&self, e: ExprId) -> bool {
        let Some(path) = Path::of(self.body, e) else { return false };
        let root = self.body.local(path.root);
        let TyKind::Link { mutable: true, target } = self.lints.typed.types.kind(root.ty) else { return false };
        // (another use may pass the link on)
        let only_followed = self.uses_of(path.root).all(|u| {
            self.parents[u.0 as usize].is_some_and(|p| matches!(self.kind(p), ExprKind::Deref(_)))
        });
        if !only_followed {
            return false;
        }
        match root.kind {
            LocalKind::This => false,
            LocalKind::Param => {
                matches!(self.lints.typed.types.kind(*target), TyKind::Optional(_)) && self.stays_visible(e, None)
            }
            _ => self.made_link(path.root).is_some_and(|link| self.stays_visible(link.place, Some(link.by)) && !self.is_changed(path.root)),
        }
    }

    /// Whether the body changes something through the variable `l`.
    fn is_changed(&self, l: LocalId) -> bool {
        self.changes().any(|(_, place)| Path::of(self.body, place).is_some_and(|p| p.root == l))
    }

    /// How the body makes the mutable link in the variable `l`, if it links to a place.
    fn made_link(&self, l: LocalId) -> Option<MadeLink> {
        (0..self.body.exprs.len()).map(|i| ExprId(i as u32)).find_map(|by| match self.kind(by) {
            ExprKind::For { binding, iter: ForIter::Elements { seq, access: ElemAccess::Link { mutable: true } }, .. } if *binding == l => {
                Some(MadeLink { by, place: *seq })
            }
            ExprKind::Block(block) => block.stmts.iter().find_map(|s| match s {
                Stmt::Local { local, init: Some(by) } if *local == l => match self.kind(*by) {
                    ExprKind::Link { mutable: true, place } => Some(MadeLink { by: *by, place: *place }),
                    _ => None,
                },
                _ => None,
            }),
            _ => None,
        })
    }

    /// Whether the code after `e` can see that the place `e` keeps its value: the place can be changed, nothing in the body
    /// writes it (except the link made by `link`, which does not change it), and it is behind a link or in a variable that
    /// is used again.
    fn stays_visible(&self, e: ExprId, link: Option<ExprId>) -> bool {
        let Some(path) = Path::of(self.body, e) else { return false };
        let linked = matches!(self.lints.typed.types.kind(self.body.local(path.root).ty), TyKind::Link { .. });
        self.lints.access(self.body, e) == Access::Mutable
            && (linked || self.used_again(path.root, e).is_some())
            && !self.is_written(&path, &self.fields_on_way(e), link)
    }

    /// The fields on the way to the place `e`, the outermost last.
    fn fields_on_way(&self, mut e: ExprId) -> Vec<DefId> {
        let mut fields = Vec::new();
        while let ExprKind::Field { base, .. }
        | ExprKind::Index { base, .. }
        | ExprKind::Unwrap(base)
        | ExprKind::Deref(base)
        | ExprKind::Coerce { expr: base, .. } = self.kind(e)
        {
            if let ExprKind::Field { field: Some(f), .. } = self.kind(e) {
                fields.push(*f);
            }
            e = *base;
        }
        fields
    }

    /// The places that the body changes in place or takes a mutable link of, each with the expression that does it.
    fn changes(&self) -> impl Iterator<Item = (ExprId, ExprId)> + '_ {
        (0..self.body.exprs.len()).map(|i| ExprId(i as u32)).flat_map(|e| {
            let expr = self.body.expr(e);
            changed_places(self.lints, &expr.kind, expr.ty).into_iter().map(move |place| (e, place))
        })
    }

    /// Whether the body may write the place `read`, which goes through `fields`, other than by the expression `link`.
    fn is_written(&self, read: &Path, fields: &[DefId], link: Option<ExprId>) -> bool {
        let is_param = |l: LocalId| matches!(self.body.local(l).kind, LocalKind::Param | LocalKind::This);
        self.changes().filter(|(e, _)| Some(*e) != link).any(|(e, place)| {
            let Some(path) = Path::of(self.body, place) else { return false };
            if path.root != read.root {
                // two parameters do not lead to the same place
                return path.steps.contains(&Step::Deref) && !(is_param(path.root) && is_param(read.root));
            }
            let around = path.steps.len() < read.steps.len();
            path.steps.iter().zip(&read.steps).all(|(a, b)| a == b) && !(around && self.is_harmless_call(e, fields))
        })
    }

    /// Whether the mutable link `link` is the argument of a function that writes none of `fields`.
    fn is_harmless_call(&self, link: ExprId, fields: &[DefId]) -> bool {
        let ExprKind::Link { .. } = self.kind(link) else { return false };
        match self.parents[link.0 as usize].map(|p| self.kind(p)) {
            Some(ExprKind::Call { callee, .. }) => !self.lints.writes_field(*callee, fields, &mut HashSet::new()),
            _ => false,
        }
    }

    /// The next use of the variable `l` after the expression `e`, or any use if `e` runs again and `l` is still there.
    fn used_again(&self, l: LocalId, e: ExprId) -> Option<ExprId> {
        let at = self.body.expr(e).span;
        let decl = self.body.local(l).span;
        let mut outer = self.parents[e.0 as usize];
        let mut repeated = false;
        while let Some(o) = outer {
            let expr = self.body.expr(o);
            let repeats = matches!(expr.kind, ExprKind::Loop { .. } | ExprKind::While { .. } | ExprKind::For { .. } | ExprKind::Lambda { .. });
            // (the head of a `for` loop runs once)
            let head = matches!(&expr.kind, ExprKind::For { body, .. } if !subtree(self.body, *body).contains(&e));
            repeated |= repeats && !head && !(expr.span.lo <= decl.lo && decl.hi <= expr.span.hi);
            outer = self.parents[o.0 as usize];
        }
        let assigned = |u: ExprId| {
            let parent = self.parents[u.0 as usize].map(|p| self.kind(p));
            matches!(parent, Some(ExprKind::Assign { op: None, place, .. }) if *place == u)
        };
        self.uses_of(l).filter(|u| !assigned(*u)).find(|u| repeated || self.body.expr(*u).span.lo >= at.hi)
    }

    /// The iterator variable that the `for` loop `e` copies and may leave before its end, with a use of it that sees it
    /// unchanged. (After a whole run, a use of the iterator only starts again.)
    fn reused_iterator(&self, e: ExprId) -> Option<(ExprId, ExprId)> {
        let ExprKind::For { iter: ForIter::Next { init, .. }, body, .. } = self.kind(e) else { return None };
        let ExprKind::Local(l) = self.kind(*init) else { return None };
        if !has_break(self.body, *body) {
            return None;
        }
        self.lints.inferred_copy_type(self.body.expr(*init).ty)?;
        Some((*init, self.used_again(*l, *init)?))
    }
}

impl Lints<'_> {
    /// Whether the function `def`, or one that it calls, may write one of `fields` or a whole value that holds them.
    fn writes_field(&self, def: DefId, fields: &[DefId], seen: &mut HashSet<DefId>) -> bool {
        if !seen.insert(def) {
            return false;
        }
        let Some(body) = self.body(def) else { return true };
        let parents = parent_exprs(body);
        body.exprs.iter().enumerate().any(|(i, expr)| {
            let callee = parents[i].and_then(|p| match &body.expr(p).kind {
                ExprKind::Call { callee, .. } => Some(*callee),
                _ => None,
            });
            changed_places(self, &expr.kind, expr.ty).into_iter().any(|mut place| {
                while let ExprKind::Index { base, .. } | ExprKind::Unwrap(base) | ExprKind::Coerce { expr: base, .. } = &body.expr(place).kind {
                    place = *base;
                }
                match &body.expr(place).kind {
                    ExprKind::Field { field, .. } => field.is_none_or(|f| fields.contains(&f)),
                    ExprKind::Deref(_) => match (&expr.kind, callee) {
                        (ExprKind::Link { .. }, Some(callee)) => self.writes_field(callee, fields, seen),
                        _ => true,
                    },
                    _ => false,
                }
            })
        })
    }
}
