//! Rewriting a HIR body for an instance: the type arguments are substituted in every type, generic struct and enum
//! types are replaced by their instances (and their fields and variants by the instance's), tuple values by values
//! of the structs that represent their types, and every call of a generic function or trait member by a call of the
//! concrete function.

use super::Mono;
use crate::datastructures::cix::{AtomicOrdering, CixCall, CixOp, constant_ordering};
use crate::datastructures::ir::hir::{Body, Coercion, ExprId, ExprKind, Intrinsic, Lit, PatId, PatKind};
use crate::datastructures::types::consts::ConstKind;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind};

impl Mono<'_> {
    /// Rewrites `body` for the type arguments `args` of its instance (empty for a concrete function).
    pub(super) fn rewrite_body(&mut self, body: &mut Body, args: &[TyId]) {
        let written = self.deciding_types(body, args);
        for i in 0..body.locals.len() {
            body.locals[i].ty = self.concrete(body.locals[i].ty, args);
            if let Some(c) = &mut body.locals[i].cond {
                self.concrete_cond(&mut c.cond.expr, args);
            }
        }
        for i in 0..body.exprs.len() {
            body.exprs[i].ty = self.concrete(body.exprs[i].ty, args);
        }
        for i in 0..body.pats.len() {
            let ty = self.concrete(body.pats[i].ty, args);
            body.pats[i].ty = ty;
            match &mut body.pats[i].kind {
                PatKind::Const(d) | PatKind::Variant { def: d, .. } => *d = self.instance_variant(*d, ty),
                PatKind::Member { member, .. } => *member = self.concrete_keeping_exts(*member, args),
                _ => {}
            }
            self.wrap_set_pattern(body, PatId(i as u32));
        }
        for i in 0..body.exprs.len() {
            let ty = body.exprs[i].ty;
            let mut kind = std::mem::replace(&mut body.exprs[i].kind, ExprKind::Error);
            if let Some(claim) = kind.claim_mut() {
                self.concrete_cond(&mut claim.cond.expr, args);
            }
            if let Some(m) = kind.measure_mut() {
                m.measure.term.visit_mut(&mut |t| self.concrete_term(t, args));
            }
            match &mut kind {
                ExprKind::Call { callee, ty_args, args: call_args } if self.typed.cix.contains_key(callee) => {
                    let op = self.typed.cix[callee];
                    let ty_args: Vec<TyId> = ty_args.iter().map(|t| self.concrete(*t, args)).collect();
                    kind = self.cix_call(body, op, &ty_args, std::mem::take(call_args));
                }
                ExprKind::Call { callee, ty_args, .. } | ExprKind::FnRef { def: callee, ty_args } => {
                    let concrete: Vec<TyId> = ty_args.iter().map(|t| self.concrete_keeping_exts(*t, args)).collect();
                    self.call_site = Some((self.program.def(body.owner).module, body.exprs[i].span));
                    *callee = self.resolve_callee(*callee, &concrete);
                    self.call_site = None;
                    ty_args.clear();
                }
                ExprKind::Tuple(elems) => {
                    let TyKind::Struct { def, .. } = *self.typed.types.kind(ty) else {
                        unreachable!("the type of a tuple value is the struct of its tuple type")
                    };
                    kind = ExprKind::StructInit { def, fields: std::mem::take(elems), clone: false };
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
                ExprKind::ConstArg(c) => kind = ExprKind::Lit(self.const_arg_lit(*c, args)),
                ExprKind::Repeat { count, .. } => {
                    if let TyKind::Array { len, .. } = self.typed.types.kind(ty) {
                        *count = *len;
                    }
                }
                ExprKind::Coerce { kind: Coercion::IntoUnion, expr } => kind = self.wrap_member(*expr, written[expr], ty),
                ExprKind::Coerce { kind: k, expr } => {
                    if let Some(wrapped) = self.wrap_set_value(body, *k, *expr, ty) {
                        kind = wrapped;
                    }
                }
                _ => {}
            }
            body.exprs[i].kind = kind;
        }
        self.check_function_conversions(body);
        self.adapt_functions(body);
        self.expand_clone_repeats(body, &written);
    }

    /// The literal of the value of the const argument `c` (a const parameter or arithmetic of them, D164) in the
    /// instance with the arguments `args`.
    fn const_arg_lit(&mut self, c: TyId, args: &[TyId]) -> Lit {
        let c = self.typed.types.subst(c, args);
        let v = self.typed.types.const_of(c).expect("the argument of a const parameter in an instance is a value");
        match v.kind {
            // two's complement, as the type checker stores negative literals
            ConstKind::Int => Lit::Int(v.value as u128),
            ConstKind::Bool => Lit::Bool(v.value != 0),
            ConstKind::Char => Lit::Char(v.value as u8),
        }
    }

    /// A call of the intrinsic `op` with the concrete type arguments `ty_args` and the arguments `args`: a constant
    /// for a type query of `cix.num`, else the intrinsic with its constant orderings (removed from the arguments;
    /// the type checker made sure they are constants).
    fn cix_call(&self, body: &Body, op: CixOp, ty_args: &[TyId], args: Vec<ExprId>) -> ExprKind {
        if op.is_type_query() {
            let ty = ty_args.first().map(|t| self.typed.types.kind(*t).clone());
            return ExprKind::Lit(type_query(op, ty.as_ref()));
        }
        let ordering_params = op.spec().orderings;
        let mut orderings = [AtomicOrdering::SeqCst; 2];
        for (slot, &param) in orderings.iter_mut().zip(ordering_params) {
            let arg = args.get(param).map(|a| &body.expr(*a).kind);
            *slot = arg.and_then(|a| constant_ordering(&self.program.defs, a)).unwrap_or(AtomicOrdering::SeqCst);
        }
        let values = args.into_iter().enumerate().filter(|(i, _)| !ordering_params.contains(i)).map(|(_, a)| a).collect();
        ExprKind::Intrinsic { kind: Intrinsic::Cix(CixCall { op, orderings }), args: values }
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

/// The value of the type query `op` of `cix.num` for the type `ty`.
fn type_query(op: CixOp, ty: Option<&TyKind>) -> Lit {
    let (bits, range, signed) = match ty {
        Some(TyKind::Int(i)) => (i.bits(), i.range(), i.is_signed()),
        Some(TyKind::Float(FloatTy::F32)) => (32, (0, 0), true),
        Some(TyKind::Float(FloatTy::F64)) => (64, (0, 0), true),
        _ => (0, (0, 0), false),
    };
    match op {
        CixOp::Bits => Lit::Int(bits as u128),
        // literals of negative values are stored in two's complement (as the type checker stores them)
        CixOp::MinValue => Lit::Int(range.0 as u128),
        CixOp::MaxValue => Lit::Int(range.1 as u128),
        _ => Lit::Bool(signed),
    }
}
