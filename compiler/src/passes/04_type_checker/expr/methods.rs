//! Method calls `e.m(args)` (`docs/language-reference/src/expr/calls.md#method-calls`): the receiver is dereferenced through
//! owners and links until a type is reached that has a method `m`, first among its inherent methods, then among the
//! methods of the traits in scope implemented for it (`docs/language-reference/src/items/traits.md#method-resolution`; for a type
//! parameter, the traits of its bounds). The receiver is passed as a link. Growable arrays have the built-in methods
//! `push` and `pop`; futures have none (they are consumed by `p->join()`, see `move_calls.rs`).

use super::Expect;
use super::concurrency::is_future_fn;
use super::memory::{is_builtin_receiver, is_sequence};
use super::overloads::Cand;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Coercion, ExprId, ExprKind, Intrinsic};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::FieldSig;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::ctors::CTOR_NAME;
use crate::utils::diag::Fix;

/// The fix that replaces the `.` at `dot` of a call of the consuming function `name` by `->` (D101).
fn move_call_fix(dot: Span, name: &str) -> Fix {
    Fix::replace(format!("replace `.` by `->`: `x->{name}(..)` moves `x` into `{name}`"), dot, "->")
}

/// The receiver of a method call after dereferencing: a place.
struct Receiver {
    place: ExprId,
    ty: TyId,
    /// the span of the receiver expression
    span: Span,
}

/// The method being called: its name and explicit type arguments.
struct MethodName<'a> {
    name: &'a ast::Ident,
    explicit: Vec<TyId>,
}

/// What a method name denotes for a receiver type (one step of the automatic dereferencing).
pub(in crate::passes::type_checker) enum MethodLookup {
    /// methods of the inherent impls (overloads of one name)
    Inherent(Vec<DefId>),
    /// the method `member` of a trait that is in scope and implemented for the type, or of a bound of a type
    /// parameter
    Trait(DefId),
    /// methods of several such traits (the call must name the trait)
    Ambiguous(Vec<DefId>),
    /// only associated functions of that name (which method syntax cannot call)
    AssocOnly,
    None,
}

/// How the lookup of a method continues on a receiver without the method (see [`Checker::receiver_step`]).
#[derive(Debug, Clone, Copy)]
pub(super) enum ReceiverStep {
    /// the target of an owner or link
    Deref(TyId),
    /// the slice of the elements of an array or growable array, or the read-only view of a mutable slice, which
    /// has the method
    Slice(TyId),
    /// the representation of an `ext` type
    Repr(TyId),
}

impl ReceiverStep {
    /// The type the lookup continues with.
    pub(super) fn ty(self) -> TyId {
        match self {
            ReceiverStep::Deref(t) | ReceiverStep::Slice(t) | ReceiverStep::Repr(t) => t,
        }
    }
}

/// A method-call expression as written: `receiver.name[T](args)` or `receiver->name[T](args)` (D101).
pub(super) struct MemberCall<'a> {
    pub(super) receiver: &'a ast::Expr,
    pub(super) op: ast::CallOp,
    pub(super) name: &'a ast::Ident,
    pub(super) type_args: &'a [ast::Type],
    pub(super) args: &'a [ast::Arg],
}

impl<'p> Checker<'p> {
    /// A method call `receiver.name(args)`, or a move call `receiver->name(args)` (`move_calls.rs`).
    pub(super) fn check_method_call(
        &mut self,
        call: MemberCall,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if call.op.moves {
            return self.check_move_call(call, ex, span, origin);
        }
        if let ast::ExprKind::FStr(parts) = &super::unparen(call.receiver).kind
            && call.name.name == "to_str"
            && call.args.is_empty()
        {
            return self.fstring_to_str(parts, span, origin);
        }
        let place = self.check_receiver(call.receiver);
        self.method_call_on(place, call, ex, span, origin)
    }

    /// The method call `call` on the checked receiver `place` (of the expression `call.receiver`): the receiver is
    /// dereferenced until a type with the method is reached.
    pub(super) fn method_call_on(
        &mut self,
        mut place: ExprId,
        call: MemberCall,
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let MemberCall { receiver, op, name, type_args, args } = call;
        let explicit: Vec<TyId> = type_args.iter().map(|t| self.lower_ty(t)).collect();
        let m = MethodName { name, explicit };
        loop {
            let ty = self.ety_default(place);
            let recv = Receiver { place, ty, span: receiver.span };
            let kind = self.kind_of(ty);
            match kind {
                TyKind::Error => return self.reject_call(args, span, origin),
                TyKind::Struct { def, .. } if name.name == "write" && Some(def) == self.lang.formatter => {
                    return self.formatter_write(place, args, span, origin);
                }
                TyKind::Struct { def, .. } if name.name == "alternate" && Some(def) == self.lang.formatter => {
                    return self.formatter_alternate(place, args, span, origin);
                }
                _ if name.name == "trace" && self.traces(place, ty) => {
                    return self.error_trace_method(place, name, args, span, origin);
                }
                TyKind::Buffer(elem) if matches!(name.name.as_str(), "push" | "pop" | "swap_remove") => {
                    return self.call_buffer_method(recv, elem, name, args, span, origin);
                }
                TyKind::Future(_) if is_future_fn(&name.name) => {
                    let msg = format!("`{}` is not a method: methods never consume their receiver", name.name);
                    let d = self
                        .err(name.span, msg)
                        .local_label(op.span, "`.` passes a link to the future")
                        .note(format!("`{}` consumes the future, so it takes the future itself", name.name))
                        .fix(move_call_fix(op.span, &name.name));
                    self.emit(d);
                    return self.reject_call(args, span, origin);
                }
                _ => {}
            }
            match self.lookup_method(ty, &name.name) {
                MethodLookup::Inherent(methods) => {
                    let before = self.diags.list.len();
                    let call = self.call_inherent_method(methods, recv, &m, args, ex, span, origin);
                    self.note_text_find(ty, name, args, before);
                    return call;
                }
                MethodLookup::Trait(member) => return self.call_trait_method(member, recv, &m, args, ex, span, origin),
                MethodLookup::Ambiguous(members) => {
                    self.report_ambiguous_trait_fn(&name.name, &members, name.span);
                    return self.reject_call(args, span, origin);
                }
                MethodLookup::AssocOnly => {
                    self.report_assoc_fn_as_method(ty, name, op.span);
                    return self.reject_call(args, span, origin);
                }
                MethodLookup::None => {}
            }
            match self.receiver_step(ty, &name.name) {
                Some(ReceiverStep::Deref(target)) => place = self.deref_expr(place, target),
                Some(ReceiverStep::Slice(slice)) => place = self.view_as_slice(place, slice, receiver.span, &name.name),
                Some(ReceiverStep::Repr(repr)) => place = self.reinterpret(place, repr),
                None => {
                    match kind {
                        TyKind::Struct { def, .. } if let Some(field) = self.fn_field(def, &name.name) => {
                            self.report_fn_field_call(ty, field, receiver.span, name);
                        }
                        _ => self.report_no_method(ty, name, receiver.span, !args.is_empty()),
                    }
                    return self.reject_call(args, span, origin);
                }
            }
        }
    }

    /// Where the lookup of the method `name` continues for a receiver of type `ty` that has no such method itself
    /// (one step of the automatic dereferencing); `None` if it ends there.
    pub(super) fn receiver_step(&mut self, ty: TyId, name: &str) -> Option<ReceiverStep> {
        let kind = self.kind_of(ty);
        match kind {
            TyKind::Owner { target, .. } | TyKind::Link { target, .. } => Some(ReceiverStep::Deref(target)),
            // an array or growable array has the methods of the slices of its elements, a mutable slice those of
            // the read-only slice (D198)
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) | TyKind::Slice { mutable: true, elem } => {
                self.slice_with_method(kind.clone(), elem, name).map(ReceiverStep::Slice)
            }
            // an `ext` type inherits the methods of its representation (D150), but not in place of its own ones
            TyKind::Ext { .. } if self.unmet_trait_with_method(ty, name).is_some() => None,
            TyKind::Ext { .. } => self.ext_repr(ty).map(ReceiverStep::Repr),
            _ => None,
        }
    }

    /// The slice type of elements `elem` that has a method `name` (of the standard library or of a trait implemented
    /// for the slice, `impl Hash for []char`), for a receiver of kind `kind`: the read-only slice `[]elem` first, then,
    /// for an array or growable array, `[]mut elem`.
    fn slice_with_method(&mut self, kind: TyKind, elem: TyId, name: &str) -> Option<TyId> {
        let views: &[bool] = if matches!(kind, TyKind::Slice { .. }) { &[false] } else { &[false, true] };
        for &mutable in views {
            let slice = self.types.intern(TyKind::Slice { mutable, elem });
            if self.has_method(slice, name) {
                return Some(slice);
            }
        }
        None
    }

    /// The receiver `place` viewed as the slice type `slice`: a slice of the array or growable array, or the
    /// read-only view of a mutable slice. A mutable slice needs a place that may be changed.
    fn view_as_slice(&mut self, place: ExprId, slice: TyId, span: Span, name: &str) -> ExprId {
        let kind = match self.kind_of(self.ety(place)) {
            TyKind::Slice { .. } => Coercion::LinkWeaken,
            _ => Coercion::ToSlice,
        };
        if matches!(self.kind_of(slice), TyKind::Slice { mutable: true, .. }) {
            let what = format!("cannot call the method `{name}` of `{}`, which changes the elements, on this place", self.ty_str(slice));
            self.require_mutable_place(place, span, &what);
        }
        self.add_derived_expr(ExprKind::Coerce { kind, expr: place }, slice, place)
    }

    /// The methods `name` of the built-in type `ty` declared by the standard library (`impl []char`,
    /// `impl[T: int] T`, D198): those whose impl covers `ty`.
    fn builtin_methods_named(&mut self, ty: TyId, name: &str) -> Vec<DefId> {
        self.builtin_fns_named(ty, name, true)
    }

    /// The functions `name` of the inherent impls of built-in types that cover `ty`: the methods (`methods`) or the
    /// associated functions (`u32::parse`). An impl covers `ty` if its self type matches `ty` and the type arguments
    /// this gives satisfy the bounds of the impl's parameters. Blanket impls are not among them: their methods are
    /// looked up last (`blanket_methods_named`).
    pub(super) fn builtin_fns_named(&mut self, ty: TyId, name: &str, methods: bool) -> Vec<DefId> {
        if !is_builtin_receiver(&self.kind_of(ty)) || self.left_out_for_text(ty, name) {
            return Vec::new();
        }
        let named: Vec<DefId> = self
            .std_impl_fns_named(name, methods)
            .into_iter()
            .filter(|f| !self.is_blanket_impl_fn(*f))
            .collect();
        named.into_iter().filter(|f| self.builtin_impl_covers(*f, ty)).collect()
    }

    /// The methods `name` of the standard library's blanket impls (`impl T: Ord + Copy`, D208) that cover `ty`. They
    /// are found after the type's own methods and the methods of its traits, so a type can always replace them. Links
    /// and owners are dereferenced instead, and sequences have the methods of their element slices (`a.max()`).
    fn blanket_methods_named(&mut self, ty: TyId, name: &str) -> Vec<DefId> {
        let kind = self.kind_of(ty);
        if is_sequence(&kind) || matches!(kind, TyKind::Link { .. } | TyKind::Owner { .. } | TyKind::Error) {
            return Vec::new();
        }
        let named: Vec<DefId> =
            self.std_impl_fns_named(name, true).into_iter().filter(|f| self.is_blanket_impl_fn(*f)).collect();
        named.into_iter().filter(|f| self.builtin_impl_covers(*f, ty)).collect()
    }

    /// The functions `name` of the standard library's impls of built-in types and type parameters: the methods
    /// (`methods`) or the associated functions.
    pub(in crate::passes::type_checker) fn std_impl_fns_named(&self, name: &str, methods: bool) -> Vec<DefId> {
        self.builtin_methods
            .iter()
            .copied()
            .filter(|f| self.program.def(*f).name == name && self.fns.get(f).is_some_and(|s| s.receiver.is_some() == methods))
            .collect()
    }

    /// Whether `f` belongs to a blanket impl: an impl for a type parameter bounded by traits but not by a numeric
    /// marker (`impl T: Ord + Copy`), whose methods belong to every type implementing those traits, structs included.
    pub(in crate::passes::type_checker) fn is_blanket_impl_fn(&mut self, f: DefId) -> bool {
        let Some(self_ty) = self.fns.get(&f).and_then(|s| s.self_ty) else { return false };
        let TyKind::Param { index, .. } = self.kind_of(self_ty) else { return false };
        let generics = self.generics_of(f);
        generics.params.get(index as usize).is_some_and(|p| self.lang.num.strongest(&p.bounds).is_none())
    }

    /// Whether the impl of the function `f` (of a built-in type) covers the type `ty`.
    fn builtin_impl_covers(&mut self, f: DefId, ty: TyId) -> bool {
        let Some(args) = self.impl_args_for(f, ty) else { return false };
        let generics = self.generics_of(f);
        let bounds: Vec<(TyId, DefId)> = generics.params[..generics.inherited]
            .iter()
            .zip(args)
            .flat_map(|(p, a)| p.bounds.iter().map(move |b| (a, *b)))
            .collect();
        bounds.into_iter().all(|(a, b)| self.implements(a, b))
    }

    /// The field `name` of the struct `def` if it holds a function pointer.
    fn fn_field(&self, def: DefId, name: &str) -> Option<FieldSig> {
        let field = self.structs.get(&def)?.fields.iter().find(|f| f.name == name)?;
        matches!(self.types.kind(field.ty), TyKind::Fn(_)).then(|| field.clone())
    }

    /// Reports `receiver.name(..)` where `name` is no method of `ty` but its field `field` holding a function
    /// pointer: the call of a field is written `(receiver.name)(..)`.
    fn report_fn_field_call(&mut self, ty: TyId, field: FieldSig, receiver: Span, name: &ast::Ident) {
        let (ts, fs) = (self.ty_str(ty), self.ty_str(field.ty));
        let access = Span::new(receiver.lo, name.span.hi);
        let text = self.program.module(self.module).source.get(access.lo..access.hi).unwrap_or_default().to_string();
        let d = self
            .err(name.span, format!("`{}` is a field of `{ts}`, not a method", name.name))
            .with_label(self.def_label(field.def, format!("the field `{}` holds a function pointer `{fs}`", name.name)))
            .note("`x.f(..)` calls the method `f`; a function pointer stored in a field is called through the field's value")
            .fix(Fix::replace(format!("call the function the field points to: `({text})(..)`"), access, format!("({text})")));
        self.emit(d);
    }

    /// Reports the call of the associated function `name` of `ty` as a method (with `.` at `dot`). One that takes
    /// `Self` by value is called with `->` (D101); a constructor (`init`) is called as `T(..)`, other associated
    /// functions as `T::f(..)`.
    fn report_assoc_fn_as_method(&mut self, ty: TyId, name: &ast::Ident, dot: Span) {
        let type_name = self.ty_str(ty);
        if let Some(f) = self.self_taking_fns(ty, &name.name).first() {
            let msg = format!(
                "`{}` takes `{}` by value and is not a method: methods never consume their receiver",
                name.name, type_name
            );
            let label =
                self.def_label(*f, format!("`{}` is declared here with `Self` as its first parameter", name.name));
            let d = self
                .err(name.span, msg)
                .with_label(label)
                .local_label(dot, "`.` passes a link to the value, but `->` moves it into the function")
                .fix(move_call_fix(dot, &name.name));
            self.emit(d);
            return;
        }
        let call = if name.name == CTOR_NAME {
            format!("{}(..)", type_name)
        } else {
            format!("{}::{}(..)", type_name, name.name)
        };
        let d = self
            .err(name.span, format!("`{}` is an associated function of `{}`, not a method", name.name, type_name))
            .note("only functions declared with a receiver (`.name(..)` or `mut.name(..)`) are methods")
            .hint(format!("call it as `{}`", call));
        self.emit(d);
    }

    /// A method of the inherent impls of the receiver's struct or enum: of those whose impl covers the receiver's
    /// instance (D131). The type arguments of the impl, found from the instance, lead the type arguments.
    // the parameters describe the call
    #[allow(clippy::too_many_arguments)]
    fn call_inherent_method(
        &mut self,
        methods: Vec<DefId>,
        recv: Receiver,
        m: &MethodName,
        args: &[ast::Arg],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let methods = self.check_visible_fns(&m.name.name, &methods, m.name.span, None);
        let mut cands: Vec<Cand> = Vec::new();
        for f in &methods {
            if let Some(mut known) = self.impl_args_for(*f, recv.ty) {
                known.extend(m.explicit.iter().copied());
                cands.push(self.cand_of(*f, false, &known, ex));
            }
        }
        if cands.is_empty() && !methods.is_empty() {
            self.report_uncovered_instance(&m.name.name, recv.ty, &methods, m.name.span);
            return self.reject_call(args, span, origin);
        }
        self.finish_method_call(&cands, recv, m, args, span, origin)
    }

    /// A method of a trait (in scope and implemented for the receiver's type, or a bound of a type parameter): the
    /// trait member with the receiver's type as `Self`.
    // the parameters describe the call
    #[allow(clippy::too_many_arguments)]
    fn call_trait_method(
        &mut self,
        member: DefId,
        recv: Receiver,
        m: &MethodName,
        args: &[ast::Arg],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if !m.explicit.is_empty() {
            let label = self.def_label(member, format!("`{}` is declared here without type parameters", m.name.name));
            let d = self
                .err(span, format!("the trait method `{}` has no type parameters", m.name.name))
                .with_label(label)
                .hint("remove the type arguments");
            self.emit(d);
        }
        let known = self.trait_member_args(member, recv.ty);
        let cand = self.cand_of(member, false, &known, ex);
        self.finish_method_call(&[cand], recv, m, args, span, origin)
    }

    /// Resolves the call among the methods `cands`, then links the receiver (`&place` or `&mut place`).
    fn finish_method_call(
        &mut self,
        cands: &[Cand],
        recv: Receiver,
        m: &MethodName,
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let name = &m.name.name;
        let Some(resolved) = self.resolve_overload(name, cands, args, span) else {
            return self.error_expr(span, origin);
        };
        let def = cands[resolved.cand].def;
        let mutable = self.fns[&def].receiver.unwrap_or(false);
        if mutable {
            let what = format!("cannot call the mutating method `{}` on this place", name);
            self.require_mutable_place(recv.place, recv.span, &what);
        }
        if self.points_into_inline_payload(recv.place) {
            let hint = "store the payload behind an owner (`?*T`)";
            self.report_inline_payload(recv.span, "a method receiver cannot be linked inside", hint);
        }
        self.check_unsafe_call(def, name, span);
        let link = self.link_to(recv.place, recv.ty, mutable);
        self.finish_call(def, resolved, vec![link], span, origin)
    }

    /// `b.push(x)`, `b.pop()` and `b.swap_remove(i)` of a growable array `b` (which must be a mutable place) with
    /// elements `elem`.
    fn call_buffer_method(
        &mut self,
        recv: Receiver,
        elem: TyId,
        name: &ast::Ident,
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        self.require_mutable_place(recv.place, recv.span, "cannot modify this growable array");
        let link = self.link_to(recv.place, recv.ty, true);
        if name.name == "push" {
            let cand = Cand::built_in("value", elem);
            let Some(resolved) = self.resolve_overload("push", &[cand], args, span) else {
                return self.error_expr(span, origin);
            };
            let unit = self.common.unit;
            let args = vec![link, resolved.args[0]];
            let call = self.add_expr(ExprKind::Intrinsic { kind: Intrinsic::Push, args }, unit, span, origin);
            return self.wrap_prelude(resolved.prelude, call);
        }
        if name.name == "swap_remove" {
            return self.call_swap_remove(link, elem, args, span, origin);
        }
        if !args.is_empty() {
            let d = self
                .err(span, "`pop` takes no arguments")
                .note("`pop` removes and returns the last element")
                .hint("write `a.pop()`");
            self.emit(d);
            self.check_args_unhinted(args);
        }
        let ot = self.types.optional(elem);
        self.add_expr(ExprKind::Intrinsic { kind: Intrinsic::Pop, args: vec![link] }, ot, span, origin)
    }

    /// `b.swap_remove(i)` for the link `link` to a growable array with elements `elem`: the call
    /// `std.prelude::buffer_swap_remove(link, i)`, which removes the element at `i` (moving the last one there) and
    /// returns it, `none` for `i` past the end.
    fn call_swap_remove(&mut self, link: ExprId, elem: TyId, args: &[ast::Arg], span: Span, origin: ast::NodeId) -> ExprId {
        let usize = self.common.usize;
        let cand = Cand::built_in("index", usize);
        let Some(resolved) = self.resolve_overload("swap_remove", &[cand], args, span) else {
            return self.error_expr(span, origin);
        };
        let Some(callee) = self.lang.buffer_swap_remove else { return self.error_expr(span, origin) };
        let ot = self.types.optional(elem);
        let call = ExprKind::Call { callee, ty_args: vec![elem], args: vec![link, resolved.args[0]] };
        let call = self.add_expr(call, ot, span, origin);
        self.wrap_prelude(resolved.prelude, call)
    }

    /// Whether a receiver of type `ty` has a method `name` (without dereferencing).
    pub(super) fn has_method(&mut self, ty: TyId, name: &str) -> bool {
        !matches!(self.lookup_method(ty, name), MethodLookup::None | MethodLookup::AssocOnly)
    }

    /// What `name` denotes as a method of a receiver of type `ty` (one step of the automatic dereferencing): the
    /// inherent methods first, then the methods of the traits
    /// (`docs/language-reference/src/items/traits.md#method-resolution`).
    pub(in crate::passes::type_checker) fn lookup_method(&mut self, ty: TyId, name: &str) -> MethodLookup {
        let builtin = self.builtin_methods_named(ty, name);
        if !builtin.is_empty() {
            return MethodLookup::Inherent(builtin);
        }
        let mut assoc_only = false;
        if let TyKind::Struct { def, .. } | TyKind::Enum { def, .. } | TyKind::Ext { def, .. } = self.kind_of(ty) {
            let fs = self.program.assoc_fns(def, name);
            let methods: Vec<DefId> =
                fs.iter().copied().filter(|f| self.fns.get(f).is_some_and(|s| s.receiver.is_some())).collect();
            if !methods.is_empty() {
                return MethodLookup::Inherent(methods);
            }
            assoc_only = !fs.is_empty();
        }
        let members = self.trait_members_named(ty, name, true);
        match members.as_slice() {
            [m] => MethodLookup::Trait(*m),
            [] => {
                let blanket = self.blanket_methods_named(ty, name);
                if !blanket.is_empty() {
                    MethodLookup::Inherent(blanket)
                } else if assoc_only || !self.trait_members_named(ty, name, false).is_empty() {
                    MethodLookup::AssocOnly
                } else {
                    MethodLookup::None
                }
            }
            _ => MethodLookup::Ambiguous(members),
        }
    }
}
