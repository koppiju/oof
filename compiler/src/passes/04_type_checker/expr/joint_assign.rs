//! Joint assignments `p.x, p.y = a, b` (D240, `docs/language-reference/src/expr/operators.md#joint-assignment`).
//!
//! The values are computed first, from left to right, into temporaries; then the places are written. The writes
//! count as one: the conditions of the written fields (D240) are established for all of them together, before the
//! first write, and those of the written variables (D148) after the last (MIR construction, [`hir::Joint`]), so
//! fields whose conditions relate them can change together.
//!
//! Between the writes a condition may not hold, so nothing may run there that could leave or observe the half-written
//! value: the places are *simple* (names, fields, dereferences and elements at variables or literals, which compute
//! nothing); if one place lies in a field with a condition, every place does, all lie in one struct value, named the
//! same way in all of them (`p.x, p.y`, not `p.x, l.y` with a link `l` that may lead to `p`), and do not overlap (no
//! other place may write the struct value, a link or an index it is reached by: `p, p.x`, `l, l.x`, `i, ps[i].x`,
//! `*a, b.x` with links `a` and `b` that may be the same); and at most one of the
//! written values is of a move type. The old values are destroyed after the last write (the lowering marks the end of
//! the assignment), so a destructor finds the conditions holding again.

use super::super::Checker;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{self, Coercion, ExprId, ExprKind, Joint, LocalKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};

/// A step from the struct value whose condition reads a field to a place in it.
#[derive(Debug, Clone, Copy, PartialEq)]
enum Step {
    Field(u32),
    /// an element: it may be any other element of the array too
    Element,
}

impl Checker<'_> {
    /// `places = values` (written at `span`): the declarations of the temporaries holding the values and the writes.
    pub(super) fn check_joint_assign(&mut self, places: &[ast::Expr], values: &[ast::Expr], span: Span) -> Vec<hir::Stmt> {
        // (before the places: `a, b = p` meant to unpack names undeclared variables)
        if places.len() != values.len() {
            self.joint_count_mismatch(places, values, span);
            return Vec::new();
        }
        let targets: Vec<(ExprId, TyId)> = places
            .iter()
            .map(|p| {
                let id = self.check_expr(p, super::Expect::None);
                let ty = self.resolve(self.ety(id));
                self.check_assign_target(id, ty, p.span, span, true);
                (id, ty)
            })
            .collect();
        let mut stmts = Vec::new();
        let mut temps = Vec::new();
        for (i, (v, (_, ty))) in values.iter().zip(&targets).enumerate() {
            let value = self.check_coerce(v, *ty);
            let t = self.b.add_local(&format!("$joint{i}"), *ty, false, LocalKind::Var, v.span);
            stmts.push(hir::Stmt::Local { local: t, init: Some(value) });
            temps.push((t, v.span, v.id));
        }
        for (p, (id, _)) in places.iter().zip(&targets) {
            self.require_simple_place(*id, p.span);
        }
        self.check_joint_fields(&targets, places);
        let last = targets.len() - 1;
        for (i, ((place, ty), (t, vspan, origin))) in targets.into_iter().zip(temps).enumerate() {
            let value = self.add_expr(ExprKind::Local(t), ty, vspan, origin);
            let joint = if i == last { Joint::Last } else { Joint::Member };
            let unit = self.common.unit;
            let write = self.add_expr(ExprKind::Assign { op: None, place, value, joint }, unit, span, places[i].id);
            stmts.push(hir::Stmt::Expr(write));
        }
        stmts
    }

    fn joint_count_mismatch(&mut self, places: &[ast::Expr], values: &[ast::Expr], span: Span) {
        let (np, nv) = (places.len(), values.len());
        let first = |es: &[ast::Expr]| Span::new(es[0].span.lo, es[es.len() - 1].span.hi);
        let d = self
            .err(span, format!("this assignment writes {np} places with {nv} values"))
            .local_label(first(places), format!("{np} places"))
            .local_label(first(values), format!("{nv} values"))
            .note("a joint assignment `a, b = x, y` writes the first value to the first place, and so on")
            .hint(if nv == 1 {
                "write one value per place; to unpack one value into new variables, declare them with `:=`"
            } else {
                "write one value per place"
            });
        self.emit(d);
    }

    /// A place of a joint assignment must compute nothing: names, fields, dereferences and elements at variables or
    /// literals.
    fn require_simple_place(&mut self, e: ExprId, span: Span) {
        let mut cur = e;
        let simple = loop {
            match &self.ex(cur).kind {
                ExprKind::Local(_) | ExprKind::Static(_) | ExprKind::Error => break true,
                ExprKind::Field { base, .. }
                | ExprKind::Deref(base)
                | ExprKind::Coerce { kind: Coercion::Reinterpret, expr: base } => cur = *base,
                ExprKind::Index { base, index } if matches!(self.ex(*index).kind, ExprKind::Local(_) | ExprKind::Lit(_)) => {
                    cur = *base
                }
                _ => break false,
            }
        };
        if !simple {
            let d = self
                .err(span, "this place of a joint assignment computes a value")
                .note("between the writes of a joint assignment the conditions of the written values may not hold yet, \
                       so nothing may run there: its places are names, fields, dereferences and elements at variables \
                       or literals")
                .hint("compute the index (or the link) into a variable before the assignment");
            self.emit(d);
        }
    }

    /// If a place lies in a field with a condition, every place does; they lie in one struct value, named the same
    /// way, and do not overlap.
    fn check_joint_fields(&mut self, targets: &[(ExprId, TyId)], places: &[ast::Expr]) {
        let mut constrained: Vec<(usize, ExprId, Vec<Step>)> = Vec::new();
        let mut others = Vec::new();
        for (i, (id, _)) in targets.iter().enumerate() {
            match self.joint_root(*id) {
                Some((root, path)) => constrained.push((i, root, path)),
                None => others.push(i),
            }
        }
        if let Some((first, ..)) = constrained.first() {
            for i in others {
                self.joint_place_outside_fields(places, i, *first);
            }
        }
        for (k, (i, root, path)) in constrained.iter().enumerate() {
            let conflict = constrained[..k].iter().find_map(|(j, root0, path0)| {
                let overlaps = path.iter().zip(path0).all(|(a, b)| a == b || *a == Step::Element || *b == Step::Element);
                match (self.same_place(*root, *root0), overlaps) {
                    (false, _) => Some((*j, "lies in another struct value than")),
                    (true, true) => Some((*j, "may overlap")),
                    (true, false) => None,
                }
            });
            if let Some((j, problem)) = conflict {
                let problem = format!("this place {problem} an earlier place in a field with a condition");
                let d = self
                    .err(places[*i].span, problem)
                    .local_label(places[j].span, "the earlier place")
                    .note("a joint assignment writes fields with conditions of one struct value, each once: the \
                           conditions are established after the last write, for the value as the places name it")
                    .hint("write the fields of one struct value (`p.x, p.y = ..`), or assign the struct values one \
                           after the other");
                self.emit(d);
            }
        }
        if constrained.is_empty() {
            return;
        }
        let moved: Vec<usize> = (0..targets.len()).filter(|i| !self.is_copy(targets[*i].1)).collect();
        if let [first, second, ..] = moved[..] {
            let d = self
                .err(places[second].span, "this joint assignment of fields with conditions writes two values of move types")
                .local_label(places[first].span, "the first value of a move type")
                .note("a joint assignment of fields with conditions can move only one value into the struct value \
                       for now; the old values are destroyed after the last write")
                .hint("write at most one value of a move type in a joint assignment of fields with conditions");
            self.emit(d);
        }
    }

    /// The place `i` of a joint assignment lies in no field with a condition, but the place `field` does.
    fn joint_place_outside_fields(&mut self, places: &[ast::Expr], i: usize, field: usize) {
        let d = self
            .err(places[i].span, "this place of a joint assignment lies in no field with a condition, but another does")
            .local_label(places[field].span, "this place lies in a field with a condition")
            .note("the conditions of the fields are established for the written values before the writes; a place \
                   outside the fields (the struct value itself, a link or an index it is reached by) could change \
                   which struct value the fields are, or overwrite them after the conditions were established")
            .hint("write only fields of one struct value jointly; assign a whole struct value with a constructor \
                   (`p = Point(..)`), and other places in a separate assignment");
        self.emit(d);
    }

    /// The outermost struct value whose conditions read a field the place `e` lies in, and the steps from it to `e`.
    fn joint_root(&mut self, e: ExprId) -> Option<(ExprId, Vec<Step>)> {
        let mut cur = e;
        let mut steps = Vec::new();
        let mut found = None;
        loop {
            match self.ex(cur).kind.clone() {
                ExprKind::Field { base, index, .. } => {
                    steps.push(Step::Field(index));
                    let ty = self.ex(base).ty;
                    let ty = self.resolve(ty);
                    if let TyKind::Struct { def, .. } = self.kind_of(ty)
                        && self.structs.get(&def).is_some_and(|s| s.conditions_reading(index).next().is_some())
                    {
                        found = Some((base, steps.iter().rev().copied().collect()));
                    }
                    cur = base;
                }
                ExprKind::Index { base, .. } => {
                    steps.push(Step::Element);
                    cur = base;
                }
                ExprKind::Coerce { kind: Coercion::Reinterpret, expr } => cur = expr,
                _ => return found,
            }
        }
    }

    /// Whether the simple places `a` and `b` are written the same way (the same names, fields, dereferences and
    /// indices).
    fn same_place(&self, a: ExprId, b: ExprId) -> bool {
        match (&self.ex(a).kind, &self.ex(b).kind) {
            (ExprKind::Local(x), ExprKind::Local(y)) => x == y,
            (ExprKind::Static(x), ExprKind::Static(y)) => x == y,
            (ExprKind::Lit(x), ExprKind::Lit(y)) => x == y,
            (ExprKind::Field { base: x, index: i, .. }, ExprKind::Field { base: y, index: j, .. }) => {
                i == j && self.same_place(*x, *y)
            }
            (ExprKind::Deref(x), ExprKind::Deref(y)) => self.same_place(*x, *y),
            (ExprKind::Index { base: x, index: i }, ExprKind::Index { base: y, index: j }) => {
                self.same_place(*x, *y) && self.same_place(*i, *j)
            }
            (
                ExprKind::Coerce { kind: Coercion::Reinterpret, expr: x },
                ExprKind::Coerce { kind: Coercion::Reinterpret, expr: y },
            ) => self.same_place(*x, *y),
            _ => false,
        }
    }
}
