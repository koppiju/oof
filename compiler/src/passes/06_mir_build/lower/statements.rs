//! Blocks and statements.

use super::Builder;
use super::scopes::ScopeKind;
use crate::datastructures::ir::hir::{self, Coercion, ExprId, ExprKind, LocalId};
use crate::datastructures::ir::mir::{Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::ty::TyId;

impl Builder<'_, '_> {
    pub(super) fn block_into(&mut self, dest: &Place, b: &hir::Block) {
        self.push_scope(ScopeKind::Block);
        for s in &b.stmts {
            self.stmt(s);
        }
        if let Some(t) = b.tail {
            self.temp_scope(|this| this.expr_into(dest, t));
        }
        self.pop_scope();
    }

    /// For `T x = &value` (also through coercions): the value expression whose temporary must live as long as the
    /// declared variable.
    fn extended_temp(&self, e: ExprId) -> Option<ExprId> {
        match &self.hir.expr(e).kind {
            ExprKind::Link { place, .. } if !self.is_place(*place) => Some(*place),
            ExprKind::Coerce { kind: Coercion::ToSlice | Coercion::OwnerToLink | Coercion::OptionalOwnerToLink, expr }
                if !self.is_place(*expr) =>
            {
                Some(*expr)
            }
            ExprKind::Coerce { expr, .. } | ExprKind::Some(expr) => self.extended_temp(*expr),
            _ => None,
        }
    }

    fn stmt(&mut self, s: &hir::Stmt) {
        match s {
            hir::Stmt::Local { local, init } => self.local_stmt(*local, *init),
            hir::Stmt::Unpack { targets, value } => self.unpack_stmt(targets, *value),
            hir::Stmt::Expr(e) => {
                let e = *e;
                self.with_origin(e, |this| {
                    this.temp_scope(|this| {
                        if this.tcx.is_zst(this.ty(e)) {
                            let sink = Place::local(this.unit_sink);
                            this.expr_into(&sink, e);
                        } else {
                            this.eval_to_temp(e);
                        }
                    })
                });
            }
        }
    }

    /// `T x = init;` (a temporary linked by `init` lives as long as `x`).
    fn local_stmt(&mut self, local: LocalId, init: Option<ExprId>) {
        let l = self.declare(local);
        let Some(init) = init else { return };
        self.with_origin(init, |this| {
            if let Some(inner) = this.extended_temp(init) {
                let t = this.temp_in_block(this.ty(inner));
                this.temp_scope(|this| this.expr_into(&Place::local(t), inner));
                this.preplaced.insert(inner, t);
            }
        });
        self.temp_scope(|this| this.expr_into(&Place::local(l), init));
        self.with_origin(init, |this| {
            let facts = this.written(&Place::local(l));
            this.facts(&facts);
        });
    }

    /// `a, _, c := value`: the fields of a struct value are moved (or copied) into new variables; ignored fields are
    /// destroyed at the end of the statement. A value of a move type is moved into a temporary first, which the
    /// fields are moved out of and which then ends: the value is consumed as a whole, without its destructor. The
    /// fields of a copy type stay in the temporary (bound ones are copied); those holding links are destroyed before
    /// it ends ([`Self::destroy_copied_fields`]).
    fn unpack_stmt(&mut self, targets: &[Option<LocalId>], value: ExprId) {
        self.with_origin(value, |this| {
            this.temp_scope(|this| {
                let ty = this.ty(value);
                let p = match this.tcx.is_copy(ty) {
                    true => this.place(value),
                    false => {
                        let whole = this.place(value);
                        Place::local(this.unpacked_temp(whole, ty))
                    }
                };
                let fields = this.tcx.struct_fields(ty);
                for (i, t) in targets.iter().enumerate() {
                    let Some(fty) = fields.get(i).copied() else { continue };
                    let fp = p.project(Projection::Field(i as u32));
                    let dest = match t {
                        Some(local) => this.declare(*local),
                        None if !this.tcx.is_copy(fty) => this.temp(fty),
                        None => continue,
                    };
                    // the variable's type: parts of a frozen value are frozen
                    let op = this.move_or_copy(fp, this.body.locals[dest.0 as usize].ty);
                    this.assign(Place::local(dest), Rvalue::Use(op));
                }
                if p.projection.is_empty() && this.body.unpacked.contains(&p.local) {
                    this.destroy_copied_fields(&p, &fields);
                    this.push(StatementKind::StorageDead(p.local));
                }
            })
        });
    }

    /// Destroys the fields of a copy type that need destruction (links, and values storing them) in the unpacked
    /// temporary `t` with the field types `fields`: binding such a field copies it (counting the link again), so the
    /// links the unpacked value itself holds must be released, as destroying the whole value would have done.
    /// Fields of move types have been moved out.
    fn destroy_copied_fields(&mut self, t: &Place, fields: &[TyId]) {
        for (i, fty) in fields.iter().enumerate() {
            if self.tcx.is_copy(*fty) && self.tcx.needs_destroy(*fty) {
                self.push(StatementKind::Drop(t.project(Projection::Field(i as u32))));
            }
        }
    }
}
