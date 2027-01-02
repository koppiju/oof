//! Unused variables, `mut` that is never needed, and changes to a value a pattern took out of a place that are lost
//! (D173, `docs/language-reference/src/expr/match.md#bindings`).
//!
//! A variable is *read* by every use except as the target of a plain assignment (`x = ..`); it *needs `mut`* if a
//! use changes it or a part of it in place: an assignment to it, a field or an element of it, a mutable link or
//! slice to it or a part of it (also the ones the compiler takes for a mutating method, `push` or a `for` loop
//! over `&mut`), a mutable `lock` of it. Changes through an owner or a link held by the variable change the
//! target, not the variable, and need no `mut`.
//!
//! A copy that is changed but never read is the same mistake without a pattern: `mut x := xs[i]`, `for mut x in xs`
//! ([`ChangedCopy`]).
//!
//! Each variable gets at most one of the warnings: lost changes before unused before unneeded `mut`. Lost changes are
//! a value that is never read, so the name `_..` and `@allow(unused_variable)` silence them like an unused variable.

use super::places::{Access, is_place};
use super::{Lint, Lints};
use crate::datastructures::ir::hir::{self, Coercion, ElemAccess, ExprId, ExprKind, ForIter, LocalId, LocalKind, Stmt};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::TakenOut;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::expr::visible_constants;
use crate::utils::diag::{Diag, Edit, Fix};
use crate::utils::suggest::closest;

/// How the locals of a body are used.
struct LocalUses {
    /// uses that read the variable, per local
    reads: Vec<u32>,
    /// the first plain assignment `x = ..` to the variable itself, per local
    assigned: Vec<Option<Span>>,
    /// whether a use changes the variable or a part of it in place, per local
    written: Vec<bool>,
    /// the assignments whose target is the variable or a part of it (`x = ..`, `x.f += ..`), with whether every
    /// use of the variable is one of them (the D173 lint)
    assignments: Vec<Vec<Span>>,
    only_assigned: Vec<bool>,
    /// the variables of `for` loops
    loop_vars: Vec<LocalId>,
    /// the variables that start as a copy of the value in a place
    copies: Vec<ChangedCopy>,
}

/// A variable that holds a copy of the value in the place `place`, or, one after the other, of its elements.
struct ChangedCopy {
    local: LocalId,
    place: ExprId,
    elements: bool,
}

impl LocalUses {
    fn of(lints: &Lints<'_>, body: &hir::Body) -> LocalUses {
        let n = body.locals.len();
        let mut uses = LocalUses {
            reads: vec![0; n],
            assigned: vec![None; n],
            written: vec![false; n],
            assignments: vec![Vec::new(); n],
            only_assigned: vec![true; n],
            loop_vars: Vec::new(),
            copies: Vec::new(),
        };
        let parents = parent_exprs(body);
        let link_bindings: Vec<LocalId> = body
            .pats
            .iter()
            .filter_map(|p| match p.kind {
                hir::PatKind::Binding { local, mode: hir::BindingMode::Link { .. } } => Some(local),
                _ => None,
            })
            .collect();
        let roots = PlaceRoots { lints, body, link_bindings: &link_bindings };
        for (i, e) in body.exprs.iter().enumerate() {
            match &e.kind {
                ExprKind::Local(l) => {
                    let id = ExprId(i as u32);
                    let target = plain_assignment_target(body, &parents, id);
                    if target.is_none() {
                        uses.reads[l.0 as usize] += 1;
                    }
                    let change = assignment_through(lints, body, &parents, id)
                        .or_else(|| changing_call(lints, body, &parents, id));
                    match change {
                        Some(span) => uses.assignments[l.0 as usize].push(span),
                        None => uses.only_assigned[l.0 as usize] = false,
                    }
                    if let Some(span) = target {
                        uses.assigned[l.0 as usize].get_or_insert(span);
                    }
                }
                _ => {
                    if let ExprKind::For { binding, .. } = e.kind {
                        uses.loop_vars.push(binding);
                    }
                    uses.copies.extend(copies_made(lints, body, &e.kind));
                    for place in changed_places(lints, &e.kind, e.ty) {
                        if let Some(l) = roots.root(place) {
                            uses.written[l.0 as usize] = true;
                        }
                    }
                }
            }
        }
        uses
    }
}

impl Lints<'_> {
    pub(super) fn check_locals(&mut self, def: DefId, body: &hir::Body) {
        let module = self.program.def(def).module;
        let uses = LocalUses::of(self, body);
        let taken_out = self.typed.taken_out.get(&def).map(Vec::as_slice).unwrap_or_default();
        for (i, decl) in body.locals.iter().enumerate() {
            let (l, idx) = (LocalId(i as u32), i);
            // (the result in a postcondition written with `assume` is the function's name, not a variable)
            let result = body.post_check.is_some_and(|(r, _)| r == l);
            if !decl.has_source_name() || decl.kind == LocalKind::This || result {
                continue;
            }
            let taken = taken_out.iter().find(|t| t.local == l);
            let silenced = decl.name.starts_with('_') || self.allowed(def, Lint::UnusedVariable);
            if let Some(taken) = taken
                && decl.mutable
                && uses.only_assigned[idx]
                && let Some(first) = uses.assignments[idx].first()
            {
                if !silenced {
                    self.diags.push(self.lost_changes(module, decl, taken, *first));
                }
            } else if let Some(copy) = uses.copies.iter().find(|c| c.local == l)
                && uses.only_assigned[idx]
                // (a variable that is only replaced as a whole is just unused)
                && uses.reads[idx] > 0
                && let Some(first) = uses.assignments[idx].first()
            {
                if !silenced {
                    self.diags.push(self.changed_copy(module, body, copy, *first));
                }
            } else if uses.reads[idx] == 0 && decl.kind != LocalKind::Param && !silenced {
                let loop_var = uses.loop_vars.contains(&l);
                self.diags.push(self.unused_variable(module, decl, uses.assigned[idx], loop_var));
            } else if decl.mutable && !decl.sync && !uses.written[idx] && !self.allowed(def, Lint::UnusedMut) {
                self.diags.push(self.unused_mut(module, decl));
            }
        }
    }

    /// The warning for the variable `decl`, which nothing reads (`assigned`: the first assignment to it, if any).
    fn unused_variable(&self, module: ModuleId, decl: &hir::LocalDecl, assigned: Option<Span>, loop_var: bool) -> Diag {
        let name = &decl.name;
        let rename = match loop_var {
            true => Fix::replace(format!("replace `{name}` by `_`: the loop runs without a variable"), decl.span, "_"),
            false => Fix::replace(
                format!("start the name with `_` to keep it unused on purpose: `_{name}`"),
                decl.span,
                format!("_{name}"),
            ),
        };
        let d = match assigned {
            Some(at) => Diag::warning(module, decl.span, format!("the variable `{name}` is assigned but never read"))
                .local_label(at, format!("`{name}` is assigned here, but the value is never read")),
            None => Diag::warning(module, decl.span, format!("the variable `{name}` is never used")),
        };
        let d = d.local_label(decl.span, format!("`{name}` is declared here")).note(
            "a variable that is never read is most often a mistake: a forgotten use, or a use of another variable",
        );
        // in a pattern, a misspelt constant is a new variable
        let meant = closest(name, visible_constants(self.program, module)).filter(|_| decl.kind == LocalKind::Binding);
        let d = match meant {
            Some(meant) => d.hint(format!("a similar name exists: the constant `{meant}`")),
            None => d,
        };
        let d = match (decl.kind, loop_var) {
            (_, true) => d,
            (LocalKind::Var, _) => d.hint(
                "remove the declaration if the variable is not needed (keep the initializer as a statement if it has \
                 an effect)",
            ),
            _ => d.hint("remove the binding if it is not needed (`_` matches without binding)"),
        };
        d.fix(rename).note(Lint::UnusedVariable.allow_note())
    }

    /// The warning for the `mut` of `decl`, which nothing needs.
    fn unused_mut(&self, module: ModuleId, decl: &hir::LocalDecl) -> Diag {
        let name = &decl.name;
        let d = Diag::warning(module, decl.span, format!("`{name}` is declared `mut` but never changed"))
            .local_label(
                decl.span,
                format!("`{name}` is declared here; no assignment, mutable link or mutating call changes it"),
            )
            .note("`mut` says that the variable changes; without it, readers know it keeps its first value");
        let d = match mut_keyword(self.source(module), decl.span) {
            Some(span) => {
                let removal = Edit::removal(self.source(module), span);
                d.fix(Fix { title: "remove `mut`".into(), edits: vec![removal] })
            }
            None => d.hint("remove `mut`"),
        };
        d.note(Lint::UnusedMut.allow_note())
    }

    /// The warning for the `mut` binding `decl` holding the value `taken` out of a place, which is only assigned to
    /// (`first`: the first assignment): the changes are lost with the binding instead of reaching the place.
    fn lost_changes(&self, module: ModuleId, decl: &hir::LocalDecl, taken: &TakenOut, first: Span) -> Diag {
        let (name, text) = (&decl.name, self.text(module, taken.place));
        let why = match taken.copied {
            true => format!("`{name}` is a copy of the value in `{text}`: changing it does not change `{text}`"),
            false => format!(
                "`{name}` holds the value moved out of `{text}`: changing it does not change `{text}`, and the changed \
                 value is destroyed with `{name}`"
            ),
        };
        Diag::warning(module, decl.span, format!("the changes to `{name}` are lost"))
            .local_label(taken.place, taken.label())
            .local_label(first, format!("`{name}` is changed here, but never used afterwards"))
            .note(why)
            .hint(taken.in_place_hint(text, name))
            .note(Lint::UnusedVariable.allow_note())
    }

    /// The warning for the variable of `copy`, which is only assigned to (`first`: the first assignment).
    fn changed_copy(&self, module: ModuleId, body: &hir::Body, copy: &ChangedCopy, first: Span) -> Diag {
        let (decl, place) = (body.local(copy.local), body.expr(copy.place).span);
        let (name, text) = (&decl.name, self.text(module, place));
        let (source, change) = match copy.elements {
            true => (
                format!("`{name}` is a copy of each element of this place"),
                format!("loop over links to change the elements in place: `for {name} in &mut {text}`"),
            ),
            false => (
                format!("`{name}` is a copy of the value in this place"),
                format!("link to the place to change its value: `{name} := &mut {text}`"),
            ),
        };
        let hint = match self.access(body, copy.place) {
            Access::Mutable => change,
            Access::Variable(l) => format!("declare `{}` `mut` and {change}", body.local(l).name),
            Access::ReadOnly => format!("remove the change: `{text}` is read-only here, so it cannot be changed in place either"),
        };
        Diag::warning(module, decl.span, format!("the changes to `{name}` are lost"))
            .local_label(place, source)
            .local_label(first, format!("only the copy is changed here, and nothing reads `{name}` afterwards"))
            .note(format!("`{name}` has a copy type: changing the copy does not change `{text}`"))
            .hint(hint)
            .note(Lint::UnusedVariable.allow_note())
    }
}

/// The span of the keyword `mut` declaring the variable whose name is at `name`: the last `mut` before the name on
/// its line that is not part of a type (`&mut`, `*mut`, `[]mut`, `#mut`).
fn mut_keyword(source: &str, name: Span) -> Option<Span> {
    let line_start = source[..name.lo].rfind('\n').map_or(0, |i| i + 1);
    let before = &source[line_start..name.lo];
    let is_word = |c: Option<char>| c.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
    before
        .match_indices("mut")
        .map(|(i, _)| i)
        .filter(|&i| !is_word(before[..i].chars().next_back()) && !is_word(before[i + 3..].chars().next()))
        .filter(|&i| !before[..i].trim_end().ends_with(['&', '*', ']', '#']))
        .last()
        .map(|i| Span::new(line_start + i, line_start + i + 3))
}

/// The parent of every expression of `body`.
pub(super) fn parent_exprs(body: &hir::Body) -> Vec<Option<ExprId>> {
    let mut parents = vec![None; body.exprs.len()];
    for (i, e) in body.exprs.iter().enumerate() {
        for c in e.kind.children().0 {
            parents[c.0 as usize] = Some(ExprId(i as u32));
        }
    }
    parents
}

/// The span of the plain assignment `x = ..` whose target is the use `u` of a variable itself.
fn plain_assignment_target(body: &hir::Body, parents: &[Option<ExprId>], u: ExprId) -> Option<Span> {
    let parent = body.expr(parents[u.0 as usize]?);
    match parent.kind {
        ExprKind::Assign { op: None, place, .. } if place == u => Some(parent.span),
        _ => None,
    }
}

/// The span of the assignment whose target is the use `u` of a variable or a part of it (`x = ..`, `x.f += ..`,
/// `x.items[i] = ..`); `None` if the use reads, moves or links the variable.
fn assignment_through(lints: &Lints<'_>, body: &hir::Body, parents: &[Option<ExprId>], u: ExprId) -> Option<Span> {
    let mut child = u;
    loop {
        let parent = parents[child.0 as usize]?;
        let pe = body.expr(parent);
        // an element of a slice, or behind a raw pointer, is no part of the variable
        let holds_elements = |e: ExprId| {
            matches!(lints.typed.types.kind(body.expr(e).ty), TyKind::Array { .. } | TyKind::Buffer(_))
        };
        match pe.kind {
            ExprKind::Field { base, .. } if base == child => child = parent,
            ExprKind::Index { base, .. } if base == child && holds_elements(base) => child = parent,
            ExprKind::Assign { place, .. } if place == child => return Some(pe.span),
            _ => return None,
        }
    }
}

/// The span of the call that gets a `&mut` link to the variable at its use `u` and does nothing but change it, as far as its
/// types tell: it returns nothing, and no other argument lets it change something else. Only for a type that is copied by
/// inference: without that, the variable would hold the value itself.
fn changing_call(lints: &Lints<'_>, body: &hir::Body, parents: &[Option<ExprId>], u: ExprId) -> Option<Span> {
    lints.inferred_copy_type(body.expr(u).ty)?;
    let link = parents[u.0 as usize].filter(|p| matches!(body.expr(*p).kind, ExprKind::Link { mutable: true, .. }))?;
    let call = body.expr(parents[link.0 as usize]?);
    let ExprKind::Call { args, .. } = &call.kind else { return None };
    let only_this = args.iter().all(|a| *a == link || !lints.reaches_others(body.expr(*a).ty));
    let copy_reaches_others = lints.reaches_others(body.expr(u).ty);
    (call.ty == lints.typed.common.unit && only_this && !copy_reaches_others).then_some(call.span)
}

/// The variables that the expression `kind` declares as copies of the value in a place.
fn copies_made(lints: &Lints<'_>, body: &hir::Body, kind: &ExprKind) -> Vec<ChangedCopy> {
    match kind {
        ExprKind::For { binding, iter: ForIter::Elements { seq, access: ElemAccess::Copy }, .. } => {
            vec![ChangedCopy { local: *binding, place: *seq, elements: true }]
        }
        ExprKind::Block(block) => {
            let copy = |s: &Stmt| match s {
                Stmt::Local { local, init: Some(init) } if is_place(body, *init) && lints.typed.is_copy(body.expr(*init).ty) => {
                    Some(ChangedCopy { local: *local, place: *init, elements: false })
                }
                _ => None,
            };
            block.stmts.iter().filter_map(copy).collect()
        }
        _ => Vec::new(),
    }
}

/// The places the expression `kind` (of type `ty`) changes in place or takes a mutable link or slice of.
pub(super) fn changed_places(lints: &Lints<'_>, kind: &ExprKind, ty: TyId) -> Vec<ExprId> {
    let mutable_slice = || matches!(lints.typed.types.kind(ty), TyKind::Slice { mutable: true, .. });
    match kind {
        ExprKind::Assign { place, .. } | ExprKind::Link { mutable: true, place } => vec![*place],
        ExprKind::Coerce { kind: Coercion::ToSlice, expr } if mutable_slice() => vec![*expr],
        ExprKind::Slice { base, .. } if mutable_slice() => vec![*base],
        ExprKind::For { iter: ForIter::Elements { seq, access: ElemAccess::Link { mutable: true } }, .. } => vec![*seq],
        ExprKind::Lock { targets, .. } => targets.iter().filter(|t| t.mutable).map(|t| t.place).collect(),
        _ => Vec::new(),
    }
}

/// Finds the variables whose `mut` a change of a place needs.
struct PlaceRoots<'a> {
    lints: &'a Lints<'a>,
    body: &'a hir::Body,
    /// the pattern bindings that are links to the matched value or part: their `mut` makes the link mutable
    link_bindings: &'a [LocalId],
}

impl PlaceRoots<'_> {
    /// The variable whose `mut` a change of the place `e` needs: the variable holding the place (through fields,
    /// elements of arrays and unwrapped optionals), or the pattern binding the place is reached through. `None` if
    /// the place lies behind another link, an owner or a slice.
    fn root(&self, e: ExprId) -> Option<LocalId> {
        match &self.body.expr(e).kind {
            ExprKind::Local(l) => Some(*l),
            ExprKind::Field { base, .. } | ExprKind::Unwrap(base) => self.root(*base),
            ExprKind::Coerce { kind: Coercion::Reinterpret, expr } => self.root(*expr),
            ExprKind::Index { base, .. } => match self.lints.typed.types.kind(self.body.expr(*base).ty) {
                TyKind::Slice { .. } => None,
                _ => self.root(*base),
            },
            ExprKind::Deref(inner) => match self.body.expr(*inner).kind {
                ExprKind::Local(l) if self.link_bindings.contains(&l) => Some(l),
                _ => None,
            },
            _ => None,
        }
    }
}
