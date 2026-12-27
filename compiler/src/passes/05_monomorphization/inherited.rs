//! The functions that an `ext` type inherits from its representation (D150): for `ext P as C`, a call of a trait member for
//! `C` runs the function of `P`. The caller reads the outcome by the signature for `C`, where `Self` is `C`. The two store
//! the same values, but an error union `![Self] | u32` has the member `[C]` in one and `[P]` in the other, and the tag of a
//! member depends on the other members. So the function is called through an adapter that passes its error on as the
//! member that stands at the same place of the declared union.
//!
//! A union deeper in the signature, as in `[Result[u32, [Self] | u32]]`, can't be converted. Such a call is an error.

use std::collections::HashSet;

use super::Mono;
use super::glue::Builder;
use super::value_sets::push_local;
use super::value_types::{enum_parts, struct_parts};
use crate::datastructures::ir::hir::{Arm, BindingMode, ExprId, ExprKind, Handler, LocalKind, PatKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::FnSig;
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind};
use crate::utils::diag::Diag;

/// The type arguments of a trait member for the `ext` type and for its representation.
struct Readings<'a> {
    ext: &'a [TyId],
    repr: &'a [TyId],
}

/// Named types with their arguments in both readings.
type Visited = HashSet<(DefId, Vec<TyId>, Vec<TyId>)>;

impl Mono<'_> {
    /// The function to call for the member `member` of a trait with the type arguments `ext` (`Self` first, an `ext` type)
    /// where `f` implements it for `repr`, the same arguments with the representation as `Self`.
    pub(super) fn inherited_member(&mut self, member: DefId, ext: &[TyId], repr: &[TyId], f: DefId) -> DefId {
        let sig = self.generic.fns.get(&member).cloned().expect("the signature of a trait member");
        let readings = Readings { ext, repr };
        // only the union that is the error type itself is converted: everything else that the signature carries is searched
        // for another one, also the members of this union and an error type that is a single type
        let converted = sig.error_ty.and_then(|e| self.union_of_readings(e, &readings));
        let errors = match (&converted, sig.error_ty) {
            (Some(set), _) => set.values.clone(),
            (None, error) => error.into_iter().collect(),
        };
        let carried: Vec<TyId> = sig.params.iter().map(|p| p.ty).chain([sig.ret]).chain(errors).collect();
        if carried.into_iter().any(|ty| self.holds_other_union(ty, &readings, &mut Visited::new())) {
            self.report_other_union(member, ext, repr);
            return f;
        }
        match converted {
            Some(set) => self.inherited_adapter(member, &sig, &set, &readings, f),
            None => f,
        }
    }

    /// The generic error type `ty` if it is a union whose members differ between the readings.
    fn union_of_readings(&mut self, ty: TyId, readings: &Readings) -> Option<EnumSetTy> {
        let TyKind::EnumSet(set) = self.typed.types.kind(ty).clone() else { return None };
        set.values.iter().any(|v| self.reads_differ(*v, readings)).then_some(set)
    }

    fn reads_differ(&mut self, ty: TyId, readings: &Readings) -> bool {
        self.concrete_keeping_exts(ty, readings.ext) != self.concrete_keeping_exts(ty, readings.repr)
    }

    /// Whether the generic type `ty` has an error union in it, also in the fields of its structs and enums, whose members
    /// differ between the readings. `visited` holds the generic types whose fields were looked at, with their arguments in
    /// both readings: `Two[Self, C]` and `Two[C, Self]` are one type for `Self = C`, but not for the representation of `C`.
    /// Every kind of type is named here: one that is forgotten would let a value be read as another member.
    fn holds_other_union(&mut self, ty: TyId, readings: &Readings, visited: &mut Visited) -> bool {
        if !self.reads_differ(ty, readings) {
            return false;
        }
        let kind = self.typed.types.kind(ty).clone();
        match kind {
            // a member differs, as the union does
            TyKind::EnumSet(_) => true,
            TyKind::Struct { def, ref args } | TyKind::Enum { def, ref args } | TyKind::Ext { def, ref args } => {
                // a union that is an argument, as in `Result[T, E]`, has only the name of a parameter in the declaration
                args.iter().any(|a| self.holds_other_union(*a, readings, visited))
                    || self.declares_other_union(&kind, def, args, readings, visited)
            }
            TyKind::Result { .. }
            | TyKind::Tuple(_)
            | TyKind::Array { .. }
            | TyKind::Optional(_)
            | TyKind::Owner { .. }
            | TyKind::Buffer(_)
            | TyKind::Link { .. }
            | TyKind::Slice { .. }
            | TyKind::Raw { .. }
            | TyKind::Fn(_)
            | TyKind::Future(_)
            | TyKind::Sync { .. } => kind.components().into_iter().any(|part| self.holds_other_union(part, readings, visited)),
            // `Self`, of which both readings have the same values, or a parameter of a declaration, whose argument was looked
            // at where it is written
            TyKind::Param { .. } => false,
            // numbers, not types of values
            TyKind::ConstValue(_) | TyKind::ConstExpr { .. } => false,
            TyKind::Unit | TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Never => false,
            TyKind::IntVar(_) | TyKind::FloatVar(_) | TyKind::Error => unreachable!("a type in a checked signature"),
        }
    }

    /// [`Self::holds_other_union`] for what the declaration of the named type `kind` (`def` with `args`) stores.
    fn declares_other_union(
        &mut self,
        kind: &TyKind,
        def: DefId,
        args: &[TyId],
        readings: &Readings,
        visited: &mut Visited,
    ) -> bool {
        let ext: Vec<TyId> = args.iter().map(|a| self.concrete_keeping_exts(*a, readings.ext)).collect();
        let repr: Vec<TyId> = args.iter().map(|a| self.concrete_keeping_exts(*a, readings.repr)).collect();
        if !visited.insert((def, ext.clone(), repr.clone())) {
            return false;
        }
        let parts = match kind {
            TyKind::Ext { .. } => self.typed.exts.get(&def).map(|e| vec![e.repr]),
            TyKind::Struct { .. } => self.generic_structs.get(&def).map(struct_parts),
            _ => self.generic_enums.get(&def).map(enum_parts),
        };
        let parts = parts.expect("the declaration of a type with arguments");
        let readings = Readings { ext: &ext, repr: &repr };
        parts.into_iter().any(|part| self.holds_other_union(part, &readings, visited))
    }

    /// `f(..)` with the signature `sig` of the member for the `ext` type, whose error is converted from the union `set` as
    /// the representation reads it (created on first use).
    fn inherited_adapter(&mut self, member: DefId, sig: &FnSig, set: &EnumSetTy, readings: &Readings, f: DefId) -> DefId {
        let key = (member, readings.ext.to_vec());
        if let Some(d) = self.fn_instances.get(&key) {
            return *d;
        }
        let result = self.concrete_sig(sig, readings.repr).result;
        let sig = self.concrete_sig(sig, readings.ext);
        let (ret, to) = (sig.ret, sig.error_ty.expect("a member with an error union can fail"));
        let TyKind::Result { err: from, .. } = *self.typed.types.kind(result) else { unreachable!("it can fail") };
        let params: Vec<(String, TyId)> = sig.params.iter().map(|p| (p.name.clone(), p.ty)).collect();
        let receiver = sig.receiver;
        let name = self.instance_name(member, Some(readings.ext[0]), &[]);
        let inst = self.add_fn(member, name, sig);
        self.fn_instances.insert(key, inst);

        let mut b = Builder::new(inst, self.program.def(f).span);
        self.member_params(&mut b, readings.ext[0], receiver, params);
        let args = b.params_as_args();
        let call = b.expr(ExprKind::Call { callee: f, ty_args: vec![], args }, result);
        let span = self.program.def(f).span;
        let binding = push_local(&mut b.body, "<error>", from, LocalKind::Binding, span);
        let error = b.expr(ExprKind::Local(binding), from);
        let error = self.reread_error(&mut b, error, set, readings, to);
        let ok = b.expr(ExprKind::CallValue, ret);
        let value = b.expr(ExprKind::Handle { call, ok, handler: Handler::ForwardConverted { binding, error } }, ret);
        let body = b.finish(value);
        self.typed.bodies.insert(inst, body);
        inst
    }

    /// `match error { [P] v => [C] v, u32 v => u32 v, .. }`: the value `error` of the union `set` as the representation
    /// reads it, as the value of type `to` that the `ext` type reads.
    fn reread_error(&mut self, b: &mut Builder, error: ExprId, set: &EnumSetTy, readings: &Readings, to: TyId) -> ExprId {
        let from = b.expr_ty(error);
        let (Some(source), Some(target)) = (self.wrapper_of(from), self.wrapper_of(to)) else {
            unreachable!("a union of values is a wrapper enum")
        };
        let pairs: Vec<(TyId, TyId)> = set
            .values
            .iter()
            .map(|v| (self.concrete_keeping_exts(*v, readings.repr), self.concrete_keeping_exts(*v, readings.ext)))
            .collect();
        let mut arms = Vec::new();
        for (variant, written) in self.variants_as_written(source) {
            let member = written[0];
            // a member that the caller has too stays what it is: an atom, or `[P]` of `[Self] | [P]`
            let becomes = match self.wrapper_variant(target, member) {
                Some(same) => same,
                None => {
                    let (_, read) = pairs.iter().find(|(repr, _)| *repr == member).expect("a member of the declared union");
                    self.wrapper_variant(target, *read).expect("a member of the declared union")
                }
            };
            let value_ty = variant.fields[0];
            let local = b.local("value", value_ty, false, LocalKind::Binding);
            let binding = b.pat(PatKind::Binding { local, mode: BindingMode::Value }, value_ty);
            let pat = b.pat(PatKind::Variant { def: variant.def, fields: vec![binding] }, from);
            let value = b.expr(ExprKind::Local(local), value_ty);
            let body = b.expr(ExprKind::VariantInit { variant: becomes, fields: vec![value] }, to);
            arms.push(Arm { pat, guard: None, body });
        }
        b.expr(ExprKind::Match { scrutinee: error, arms }, to)
    }

    /// Reports a call of the inherited member `member` with a union in its signature that can't be converted.
    fn report_other_union(&mut self, member: DefId, ext: &[TyId], repr: &[TyId]) {
        let def = self.program.def(member).clone();
        let (module, span) = self.call_site.unwrap_or((def.module, def.span));
        let (ext, repr) = (self.ty_display(ext[0]), self.ty_display(repr[0]));
        let msg = format!("`{ext}` cannot use the function `{}` of `{repr}`", def.name);
        if self.diags.iter().any(|d| d.module == module && d.span == span && d.msg == msg) {
            return;
        }
        let d = Diag::error(module, span, msg)
            .label(def.module, def.span, "a part of this signature is an error union with `Self` in it")
            .note(format!(
                "`Self` is `{ext}` here and `{repr}` in that function: the unions have different members, and only the error \
                 type itself can be converted"
            ))
            .note("a union that is a type argument counts, too, also if no value of it is stored")
            .hint(format!("implement the trait for `{ext}` itself"));
        self.diags.push(d);
    }
}
