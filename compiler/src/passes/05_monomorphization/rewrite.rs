//! Rewriting a HIR body for an instance: the type arguments are substituted in every type, generic struct and enum
//! types are replaced by their instances (and their fields and variants by the instance's), tuple values by values
//! of the structs that represent their types, and every call of a generic function or trait member by a call of the
//! concrete function.

use super::Mono;
use crate::datastructures::ir::hir::{Body, ExprKind, PatKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

impl Mono<'_> {
    /// Rewrites `body` for the type arguments `args` of its instance (empty for a concrete function).
    pub(super) fn rewrite_body(&mut self, body: &mut Body, args: &[TyId]) {
        for i in 0..body.locals.len() {
            body.locals[i].ty = self.concrete(body.locals[i].ty, args);
        }
        for i in 0..body.exprs.len() {
            body.exprs[i].ty = self.concrete(body.exprs[i].ty, args);
        }
        for i in 0..body.pats.len() {
            let ty = self.concrete(body.pats[i].ty, args);
            body.pats[i].ty = ty;
            match &mut body.pats[i].kind {
                PatKind::Const(d) | PatKind::Variant { def: d, .. } => *d = self.instance_variant(*d, ty),
                _ => {}
            }
        }
        for i in 0..body.exprs.len() {
            let ty = body.exprs[i].ty;
            let mut kind = std::mem::replace(&mut body.exprs[i].kind, ExprKind::Error);
            match &mut kind {
                ExprKind::Call { callee, ty_args, .. } | ExprKind::FnRef { def: callee, ty_args } => {
                    let concrete: Vec<TyId> = ty_args.iter().map(|t| self.concrete_keeping_exts(*t, args)).collect();
                    *callee = self.resolve_callee(*callee, &concrete);
                    ty_args.clear();
                }
                ExprKind::Tuple(elems) => {
                    let TyKind::Struct { def, .. } = *self.typed.types.kind(ty) else {
                        unreachable!("the type of a tuple value is the struct of its tuple type")
                    };
                    kind = ExprKind::StructInit { def, fields: std::mem::take(elems) };
                }
                ExprKind::StructInit { def, .. } => {
                    if let TyKind::Struct { def: inst, .. } = self.typed.types.kind(ty) {
                        *def = *inst;
                    }
                }
                ExprKind::VariantInit { variant: d, .. } | ExprKind::Const(d) => *d = self.instance_variant(*d, ty),
                ExprKind::Field { base, field, index } => {
                    let base_ty = body.exprs[base.0 as usize].ty;
                    if let TyKind::Struct { def, .. } = self.typed.types.kind(base_ty)
                        && let Some(f) = self.typed.structs.get(def).and_then(|s| s.fields.get(*index as usize))
                    {
                        *field = Some(f.def);
                    }
                }
                ExprKind::SizeOf(t) => *t = self.concrete(*t, args),
                _ => {}
            }
            body.exprs[i].kind = kind;
        }
    }

    /// The variant of the enum instance `ty` (an enum type, or a link or owner to one) that corresponds to the
    /// variant `variant` of its generic enum; `variant` itself if its enum is not generic.
    fn instance_variant(&self, variant: DefId, ty: TyId) -> DefId {
        let Some(parent) = self.program.def(variant).parent else { return variant };
        let Some(generic) = self.generic_enums.get(&parent) else { return variant };
        let Some(index) = generic.variants.iter().position(|v| v.def == variant) else { return variant };
        let mut t = ty;
        loop {
            match self.typed.types.kind(t) {
                TyKind::Link { target, .. } | TyKind::Owner { target, .. } => t = *target,
                TyKind::Enum { def, .. } => {
                    return self.typed.enums.get(def).and_then(|e| e.variants.get(index)).map_or(variant, |v| v.def);
                }
                _ => return variant,
            }
        }
    }
}
