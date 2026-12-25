//! Conditions on struct fields (D240; book: `conditions.md#conditions-on-struct-fields`): `struct Point(u32 x: x > 10, ..)`.
//!
//! A field condition is an invariant of every value of the struct. It reads the struct's fields (and their fields and
//! `.len`), literals and immutable globals, never through a link or an owner: the targets of those can change without
//! a write of a field. MIR construction makes every construction and every write of a field an obligation of the
//! conditions that read the field (`mir_build::lower::conditions`), and hybrid borrow checking proves it.
//!
//! Every write of a field must therefore be visible as one: a mutable link into a field that a condition reads —
//! `&mut p.x`, a `mut` receiver, a mutable slice, a `lock .. as mut` of the field — is an error, wherever the struct
//! value lies (in a variable, behind a link, in an array). Links to the whole struct are fine: a write through them
//! names the field (`l.x = 5`) and is checked like any other.

use super::Checker;
use super::conditions::{CondScope, GlobalUse};
use crate::datastructures::ir::hir::{self, Coercion, ExprId};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::utils::diag::Label;

/// A mutable link into a field that a condition reads.
struct LinkIntoField {
    /// the expression that takes the link
    span: Span,
    what: &'static str,
    /// `Point.x`
    field: String,
    /// where the condition that reads the field is declared
    declared: Label,
}

impl Checker<'_> {
    /// Checks the conditions of the fields of all structs (once the types of the globals are known) and stores them in
    /// the fields' signatures.
    pub(super) fn field_condition_sigs(&mut self) {
        let items: Vec<_> = self.struct_items.iter().map(|(d, (m, _, s))| (*d, *m, *s)).collect();
        for (def, module, s) in items {
            if s.fields.iter().all(|f| f.cond.is_none()) {
                continue;
            }
            self.enter_generic_item(module, def);
            let scope = self.field_scope(def);
            for f in &s.fields {
                let Some(c) = f.cond.as_ref().and_then(|c| self.lower_condition(c, &scope)) else { continue };
                let field = self.structs.get_mut(&def).and_then(|sig| sig.fields.iter_mut().find(|x| x.name == f.name.name));
                if let Some(field) = field {
                    field.cond = Some(c);
                }
            }
        }
    }

    /// The names the field conditions of the struct `def` can use: its fields.
    fn field_scope(&self, def: DefId) -> CondScope {
        let fields = self.structs.get(&def).map(|s| s.fields.as_slice()).unwrap_or_default();
        CondScope {
            names: Vec::new(),
            fields: fields.iter().enumerate().map(|(i, f)| (f.name.clone(), i as u32, f.ty)).collect(),
            globals: GlobalUse::Immutable,
            what: "the condition of a field",
            arithmetic: false,
            locals: None,
        }
    }

    /// Reports every mutable link into a field that a condition reads (see the module documentation).
    pub(super) fn check_field_condition_links(&mut self, body: &hir::Body) {
        use hir::ExprKind as K;
        let mut found = Vec::new();
        for ex in &body.exprs {
            let (place, span, what) = match &ex.kind {
                K::Link { place, .. } if self.writable_link_ty(ex.ty) => (*place, ex.span, "takes a mutable link to"),
                K::Coerce { kind: Coercion::ToSlice | Coercion::OwnerToLink | Coercion::OptionalOwnerToLink, expr }
                    if self.writable_link_ty(ex.ty) =>
                {
                    (*expr, ex.span, "takes a mutable link to")
                }
                K::Lock { targets, .. } => {
                    for t in targets.iter().filter(|t| t.mutable) {
                        let span = body.expr(t.place).span;
                        found.extend(self.link_into_field(body, t.place, span, "locks for writing"));
                    }
                    continue;
                }
                _ => continue,
            };
            found.extend(self.link_into_field(body, place, span, what));
        }
        for m in found {
            let d = self
                .err(m.span, format!("this {} the field `{}`, which a condition reads", m.what, m.field))
                .with_label(Label { msg: format!("the condition that reads `{}` is declared here", m.field), ..m.declared })
                .note("every write of a field must establish the conditions that read it; a write through a mutable \
                       link to the field could not be checked")
                .hint("assign the field directly (`p.x = ..`), or link the whole struct and write the field through \
                       the link (`l.x = ..`): both are checked");
            self.emit(d);
        }
    }

    /// The field that a condition reads and that the place `e` lies in (through fields and elements; the target of a
    /// link or owner is a value of its own), if there is one.
    fn link_into_field(&self, body: &hir::Body, e: ExprId, span: Span, what: &'static str) -> Option<LinkIntoField> {
        use hir::ExprKind as K;
        let mut cur = e;
        loop {
            match &body.expr(cur).kind {
                K::Field { base, index, .. } => {
                    if let TyKind::Struct { def, .. } = self.types.kind(body.expr(*base).ty)
                        && let Some(sig) = self.structs.get(def)
                        && let Some((_, c)) = sig.conditions_reading(*index).next()
                    {
                        let name = &self.program.def(*def).name;
                        let field = format!("{name}.{}", sig.fields[*index as usize].name);
                        let declared = Label { module: self.program.def(*def).module, span: c.span, msg: String::new() };
                        return Some(LinkIntoField { span, what, field, declared });
                    }
                    cur = *base;
                }
                K::Index { base, .. } | K::Coerce { kind: Coercion::Reinterpret, expr: base } => cur = *base,
                _ => return None,
            }
        }
    }
}
