//! Instances of generic structs, enums and functions: creation on first use, with new definitions, signatures in
//! which the type arguments are substituted, and names that show the type arguments.

use super::{Job, MAX_TYPE_DEPTH, Mono};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::{CondExpr, Term};
use crate::datastructures::types::copying::Copying;
use crate::datastructures::types::def::{Def, DefId, DefKind, ModuleId};
use crate::datastructures::types::display::{ItemName, render_ty, with_type_args};
use crate::datastructures::types::sigs::{Destructor, EnumSig, FieldSig, FnSig, StructSig, VariantSig};
use crate::datastructures::types::ty::{EnumSetTy, FnTy, TupleTy, TyId, TyKind};
use crate::utils::diag::Diag;

impl Mono<'_> {
    /// `ty` with the type arguments `args` substituted, every `ext` type replaced by its representation and every
    /// generic struct or enum type replaced by its instance: the types the later passes see ([`super::value_types`]).
    pub(super) fn concrete(&mut self, ty: TyId, args: &[TyId]) -> TyId {
        let t = self.typed.types.subst(ty, args);
        self.value_ty(t)
    }

    /// [`Self::concrete`] that keeps the `ext` types: the type arguments that select the functions of trait members
    /// (an `ext` type has impls of its own, D150).
    pub(super) fn concrete_keeping_exts(&mut self, ty: TyId, args: &[TyId]) -> TyId {
        let t = self.typed.types.subst(ty, args);
        self.instantiate_types(t)
    }

    /// Replaces the generic struct and enum types in `ty` (whose type arguments are concrete) by their instances, and
    /// the tuple types by their structs ([`Self::tuple_struct`]).
    pub(super) fn instantiate_types(&mut self, ty: TyId) -> TyId {
        let kind = self.typed.types.kind(ty).clone();
        let new = match kind {
            TyKind::Struct { def, args } | TyKind::Enum { def, args } if !args.is_empty() => {
                let args: Vec<TyId> = args.iter().map(|a| self.instantiate_types(*a)).collect();
                let inst = self.adt_instance(def, args);
                match self.program.def(inst).kind {
                    DefKind::Enum => TyKind::Enum { def: inst, args: vec![] },
                    _ => TyKind::Struct { def: inst, args: vec![] },
                }
            }
            TyKind::Ext { def, args } => {
                TyKind::Ext { def, args: args.iter().map(|a| self.instantiate_types(*a)).collect() }
            }
            TyKind::Result { ok, err } => TyKind::Result { ok: self.instantiate_types(ok), err: self.instantiate_types(err) },
            // a set holding values is its wrapper enum (D228)
            TyKind::EnumSet(set) if self.set_holds_values(&set) => {
                let mut values: Vec<TyId> = set.values.iter().map(|v| self.instantiate_types(*v)).collect();
                values.sort();
                values.dedup();
                TyKind::Enum { def: self.set_wrapper(EnumSetTy { values, ..set }), args: vec![] }
            }
            TyKind::Array { elem, len } => {
                let len = self.concrete_len(len);
                TyKind::Array { elem: self.instantiate_types(elem), len }
            }
            TyKind::Tuple(tuple) => {
                let elems = tuple.iter().map(|e| self.instantiate_types(*e)).collect();
                TyKind::Struct { def: self.tuple_struct(tuple.with_elems(elems)), args: vec![] }
            }
            TyKind::Optional(t) => TyKind::Optional(self.instantiate_types(t)),
            TyKind::Owner { mutable, target } => TyKind::Owner { mutable, target: self.instantiate_types(target) },
            TyKind::Buffer(t) => TyKind::Buffer(self.instantiate_types(t)),
            TyKind::Future(t) => TyKind::Future(self.instantiate_types(t)),
            TyKind::Sync { writable, inner } => TyKind::Sync { writable, inner: self.instantiate_types(inner) },
            TyKind::Link { mutable, target } => TyKind::Link { mutable, target: self.instantiate_types(target) },
            TyKind::Slice { mutable, elem } => TyKind::Slice { mutable, elem: self.instantiate_types(elem) },
            TyKind::Raw { mutable, own, target } => TyKind::Raw { mutable, own, target: self.instantiate_types(target) },
            TyKind::Fn(f) => {
                let params = f.params.iter().map(|p| self.instantiate_types(*p)).collect();
                let ret = self.instantiate_types(f.ret);
                let error_ty = f.error_ty.map(|e| self.instantiate_types(e));
                let mut conds = f.conds;
                conds.iter_mut().flatten().for_each(|c| c.map_types(&mut |t| self.instantiate_types(t)));
                TyKind::Fn(FnTy { params, ret, error_ty, conds, ..f })
            }
            _ => return ty,
        };
        self.typed.types.intern(new)
    }

    /// The struct that represents the tuple type `tuple` with concrete element types, created on first use: it is
    /// named like the tuple type (`(u32, u1)`), its fields are the elements, named like them or `0`, `1`, .., and it
    /// is a copy type if every element is. It has no destructor: destroying it destroys the elements, and the rules for
    /// linear elements apply to them as to the fields of any struct.
    pub(super) fn tuple_struct(&mut self, tuple: TupleTy) -> DefId {
        if let Some(d) = self.tuple_structs.get(&tuple) {
            return *d;
        }
        let mut shown: Vec<String> = tuple.iter().map(|e| self.ty_display(*e)).collect();
        for (elem, name) in shown.iter_mut().zip(tuple.names()) {
            elem.push_str(&format!(" {name}"));
        }
        // tuple types belong to no module: the struct is attributed to the root module
        let def = Def {
            kind: DefKind::Struct,
            name: format!("({})", shown.join(", ")),
            module: ModuleId(0),
            parent: None,
            is_pub: true,
            span: Span::new(0, 0),
        };
        let inst = self.program.defs.add(def);
        self.tuple_structs.insert(tuple.clone(), inst);
        self.tuple_origin.insert(inst, tuple.clone());
        let mut fields = Vec::new();
        let types: Vec<TyId> = tuple.iter().map(|e| self.value_ty(*e)).collect();
        for (i, &ty) in types.iter().enumerate() {
            let name = tuple.shown_name(i);
            let field = Def { kind: DefKind::Field, name: name.clone(), parent: Some(inst), ..self.program.def(inst).clone() };
            let def = self.program.defs.add(field);
            fields.push(FieldSig { def, name, ty, is_pub: true, cond: None });
        }
        self.program.children.insert(inst, fields.iter().map(|f| f.def).collect());
        self.typed.structs.insert(inst, StructSig { fields, copying: Copying::Parts(types), destructor: None, is_tuple: true });
        inst
    }

    /// The signature `sig` of a generic function for the type arguments `args`.
    pub(super) fn concrete_sig(&mut self, sig: &FnSig, args: &[TyId]) -> FnSig {
        let mut out = sig.clone();
        for p in &mut out.params {
            p.ty = self.concrete(p.ty, args);
            if let Some(c) = &mut p.cond {
                self.concrete_cond(&mut c.expr, args);
            }
        }
        if let Some(c) = &mut out.postcondition {
            self.concrete_cond(&mut c.expr, args);
        }
        if let Some(m) = &mut out.decreases {
            m.term.visit_mut(&mut |t| self.concrete_term(t, args));
        }
        out.ret = self.concrete(sig.ret, args);
        out.error_ty = sig.error_ty.map(|e| self.concrete(e, args));
        out.result = self.concrete(sig.result, args);
        out.self_ty = sig.self_ty.map(|t| self.concrete(t, args));
        out
    }

    /// Rewrites the condition `c` for the type arguments `args`: the types of its terms become concrete, and every
    /// call of a `@pure` function (D213) calls the concrete function (the instance, or the implementation of a trait
    /// member), as the calls of bodies do.
    pub(super) fn concrete_cond(&mut self, c: &mut CondExpr, args: &[TyId]) {
        c.visit_terms_mut(&mut |t| self.concrete_term(t, args));
    }

    /// Rewrites the term `t` (not its subterms) for the type arguments `args`, as [`Self::concrete_cond`] does.
    pub(super) fn concrete_term(&mut self, t: &mut Term, args: &[TyId]) {
        match t {
            Term::Call { func, type_args, ty, .. } => {
                let concrete: Vec<TyId> = type_args.iter().map(|a| self.concrete_keeping_exts(*a, args)).collect();
                *func = self.resolve_callee(*func, &concrete);
                type_args.clear();
                *ty = self.concrete(*ty, args);
            }
            Term::Place { ty, .. }
            | Term::Ref { ty, .. }
            | Term::Arith { ty, .. }
            | Term::Int { ty, .. }
            | Term::Float { ty, .. } => *ty = self.concrete(*ty, args),
            Term::Bool(_) | Term::Char(_) => {}
        }
    }

    /// The display form of a concrete type (instances show their type arguments in their names).
    pub(super) fn ty_display(&self, ty: TyId) -> String {
        let types = &self.typed.types;
        render_ty(ty, &mut |t| types.kind(t).clone(), &|d| ItemName::of(self.program.def(d).name.clone()))
    }

    /// The nesting depth of a concrete type, counting the type arguments of instances and the elements of tuples.
    fn type_depth(&self, ty: TyId) -> usize {
        let inner = |t: &TyId| self.type_depth(*t);
        1 + match self.typed.types.kind(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
                let of_tuple = || self.tuple_origin.get(def).map(|tuple| &**tuple);
                let args = self.adt_origin.get(def).map(|(_, args)| args.as_slice()).or_else(of_tuple);
                args.map(|args| args.iter().map(inner).max().unwrap_or(0)).unwrap_or(0)
            }
            TyKind::Array { elem: t, .. }
            | TyKind::Optional(t)
            | TyKind::Owner { target: t, .. }
            | TyKind::Buffer(t)
            | TyKind::Future(t)
            | TyKind::Link { target: t, .. }
            | TyKind::Slice { elem: t, .. }
            | TyKind::Raw { target: t, .. } => inner(t),
            TyKind::Result { ok, err } => inner(ok).max(inner(err)),
            TyKind::Fn(f) => f.params.iter().chain(std::iter::once(&f.ret)).map(inner).max().unwrap_or(0),
            _ => 0,
        }
    }

    /// Reports type arguments nested beyond [`MAX_TYPE_DEPTH`] (runaway instantiation); `true` if they are.
    fn too_deep(&mut self, def: DefId, args: &[TyId]) -> bool {
        if args.iter().all(|a| self.type_depth(*a) <= MAX_TYPE_DEPTH) {
            return false;
        }
        let d = self.program.def(def);
        let (module, span, name) = (d.module, d.span, d.name.clone());
        if !self.diags.iter().any(|x| x.span == span && x.module == module) {
            self.diags.push(
                Diag::error(module, span, format!("instantiating `{}` does not terminate", name))
                    .note(format!(
                        "its type arguments grow without bound (nesting deeper than {}); a generic function must not \
                         call itself with ever larger type arguments",
                        MAX_TYPE_DEPTH
                    ))
                    .hint("call the function recursively with the same type arguments, or use a non-generic helper"),
            );
        }
        true
    }

    /// A new definition like `of`, named `name`, with the given kind and parent.
    fn new_def_like(&mut self, of: DefId, kind: DefKind, name: String, parent: Option<DefId>) -> DefId {
        let d = self.program.def(of);
        let def = Def { kind, name, module: d.module, parent, is_pub: d.is_pub, span: d.span };
        self.program.defs.add(def)
    }

    /// Records that the instance being rewritten needs the new instance of `def` for `args`.
    fn record_origin(&mut self, def: DefId, args: &[TyId]) {
        if let Some(from) = self.current.clone() {
            self.origins.insert((def, args.to_vec()), from);
        }
    }

    /// The instance of the generic struct or enum `def` for the concrete type arguments `args`.
    pub(super) fn adt_instance(&mut self, def: DefId, args: Vec<TyId>) -> DefId {
        if let Some(d) = self.adt_instances.get(&(def, args.clone())) {
            return *d;
        }
        if self.too_deep(def, &args) || self.rejects_const_args(def, &args) {
            return def;
        }
        self.record_origin(def, &args);
        let shown: Vec<String> = args.iter().map(|a| self.ty_display(*a)).collect();
        let name = with_type_args(&self.program.def(def).name, &shown.join(", "));
        let kind = self.program.def(def).kind;
        let parent = self.program.def(def).parent;
        let inst = self.new_def_like(def, kind, name, parent);
        self.adt_instances.insert((def, args.clone()), inst);
        self.adt_origin.insert(inst, (def, args.clone()));
        let outer = self.current.replace((def, args.clone()));
        if let Some(sig) = self.generic_structs.get(&def).cloned() {
            self.struct_instance(inst, &sig, &args);
        } else if let Some(sig) = self.generic_enums.get(&def).cloned() {
            self.enum_instance(inst, &sig, &args);
        }
        self.current = outer;
        inst
    }

    fn struct_instance(&mut self, inst: DefId, sig: &StructSig, args: &[TyId]) {
        // registered before the fields are instantiated: a field may refer to the struct itself (behind an owner)
        let copying = self.copying_instance(&sig.copying, args);
        self.typed.structs.insert(inst, StructSig { fields: vec![], copying: copying.clone(), destructor: None, is_tuple: false });
        let mut fields = Vec::new();
        for f in &sig.fields {
            let def = self.new_def_like(f.def, DefKind::Field, f.name.clone(), Some(inst));
            let ty = self.concrete(f.ty, args);
            fields.push(FieldSig { def, name: f.name.clone(), ty, is_pub: f.is_pub, cond: f.cond.clone() });
        }
        self.program.children.insert(inst, fields.iter().map(|f| f.def).collect());
        let destructor = self.adt_destructor(sig.destructor, &copying, args);
        self.typed.structs.insert(inst, StructSig { fields, copying, destructor, is_tuple: false });
    }

    fn enum_instance(&mut self, inst: DefId, sig: &EnumSig, args: &[TyId]) {
        let copying = self.copying_instance(&sig.copying, args);
        let incomplete = EnumSig { variants: vec![], repr: sig.repr, copying: copying.clone(), destructor: None };
        self.typed.enums.insert(inst, incomplete);
        let mut variants = Vec::new();
        for v in &sig.variants {
            let def = self.new_def_like(v.def, DefKind::Variant, v.name.clone(), Some(inst));
            let fields = v.fields.iter().map(|f| self.concrete(*f, args)).collect();
            variants.push(VariantSig { def, name: v.name.clone(), fields, field_names: v.field_names.clone(), discriminant: v.discriminant });
        }
        self.program.children.insert(inst, variants.iter().map(|v| v.def).collect());
        let destructor = self.adt_destructor(sig.destructor, &copying, args);
        self.typed.enums.insert(inst, EnumSig { variants, repr: sig.repr, copying, destructor });
    }

    /// `copying` of a generic struct or enum for the instance with the type arguments `args`. Whether they are copy types is
    /// not asked yet: a type may refer to itself behind a link, and then its instance is not complete.
    fn copying_instance(&mut self, copying: &Copying, args: &[TyId]) -> Copying {
        match copying {
            Copying::Where(params) => Copying::Where(params.iter().map(|p| self.concrete(*p, args)).collect()),
            Copying::Declared(params) => Copying::Declared(params.iter().map(|p| self.concrete(*p, args)).collect()),
            other => other.clone(),
        }
    }

    /// The destructor of the instance of a generic struct or enum for the type arguments `args`. An instance that is copied has
    /// none, although `@linear(T)` provides one for the instances that are linear.
    fn adt_destructor(&mut self, generic: Option<Destructor>, copying: &Copying, args: &[TyId]) -> Option<Destructor> {
        let destructor = generic?;
        let copied = match copying {
            Copying::Declared(_) => true,
            Copying::Where(conditions) => conditions.iter().all(|c| self.is_copy_value(*c)),
            Copying::Parts(_) | Copying::Never(_) => false,
        };
        (!copied).then(|| self.destructor_instance(destructor, args))
    }

    /// The destructor `d` of a generic struct or enum for the instance with the type arguments `args`. An implicit
    /// destructor and the error-path destructor are instantiated right away (destruction, or an error exit, runs them).
    /// An explicit destructor is instantiated only when it is called ([`Self::fn_instance`] records the instance then,
    /// see [`Self::record_destructor_instance`]): an instance whose explicit destructor would be rejected (e.g. the
    /// provided field-wise one of a linear struct with a linear type argument) is fine as long as its values are
    /// consumed otherwise. Until then, the destructor names the generic function.
    fn destructor_instance(&mut self, d: Destructor, args: &[TyId]) -> Destructor {
        let on_error = d.on_error.map(|m| self.fn_instance(m, args));
        let def = match d.implicit || d.on_error == Some(d.def) {
            true => self.fn_instance(d.def, args),
            false => self.fn_instances.get(&(d.def, args.to_vec())).copied().unwrap_or(d.def),
        };
        Destructor { def, on_error, ..d }
    }

    /// Records `inst`, the instance of `generic` for `args`, as the destructor of the instance of its struct or enum
    /// if `generic` is the explicit destructor of a generic struct or enum (see [`Self::destructor_instance`]).
    fn record_destructor_instance(&mut self, generic: DefId, args: &[TyId], inst: DefId) {
        let structs = self.generic_structs.iter().map(|(a, s)| (*a, s.destructor));
        let owner = structs
            .chain(self.generic_enums.iter().map(|(a, e)| (*a, e.destructor)))
            .find_map(|(adt, d)| d.filter(|d| d.def == generic && !d.implicit && d.on_error != Some(d.def)).map(|_| adt));
        let Some(adt_inst) = owner.and_then(|adt| self.adt_instances.get(&(adt, args.to_vec())).copied()) else {
            return;
        };
        let dtor = match self.typed.structs.get_mut(&adt_inst) {
            Some(s) => &mut s.destructor,
            None => &mut self.typed.enums.get_mut(&adt_inst).expect("an enum instance").destructor,
        };
        if let Some(d) = dtor {
            d.def = inst;
        }
    }

    /// The instance of the generic function `def` for the concrete type arguments `args` (`def` itself for a
    /// non-generic function). Its body is created later (`Mono::drain`).
    pub(super) fn fn_instance(&mut self, def: DefId, args: &[TyId]) -> DefId {
        if args.is_empty() {
            return def;
        }
        if let Some(d) = self.fn_instances.get(&(def, args.to_vec())) {
            return *d;
        }
        let Some(sig) = self.generic.fns.get(&def).cloned() else { return def };
        if self.too_deep(def, args) || self.rejects_const_args(def, args) {
            return def;
        }
        self.record_origin(def, args);
        let outer = self.current.replace((def, args.to_vec()));
        let sig = self.concrete_sig(&sig, args);
        self.current = outer;
        let inherited = self.generic.generics.get(&def).map(|g| g.inherited).unwrap_or(0);
        let name = self.instance_name(def, sig.self_ty, &args[inherited.min(args.len())..]);
        let inst = self.add_fn(def, name, sig);
        self.fn_instances.insert((def, args.to_vec()), inst);
        self.record_destructor_instance(def, args, inst);
        self.queue.push_back(Job { def: inst, generic: def, args: args.to_vec() });
        inst
    }

    /// A new concrete function like `of` with the given name and signature.
    pub(super) fn add_fn(&mut self, of: DefId, name: String, sig: FnSig) -> DefId {
        let kind = self.program.def(of).kind;
        let inst = self.new_def_like(of, kind, name, None);
        self.typed.fns.insert(inst, sig);
        inst
    }

    /// `Self::name[own args]`, e.g. `Stack[i32]::push`, `max[i32]`, `Point::lt`.
    pub(super) fn instance_name(&self, def: DefId, self_ty: Option<TyId>, own: &[TyId]) -> String {
        let mut name = self.program.def(def).name.clone();
        if let Some(st) = self_ty {
            name = format!("{}::{}", self.ty_display(st), name);
        }
        if !own.is_empty() {
            let shown: Vec<String> = own.iter().map(|a| self.ty_display(*a)).collect();
            name = format!("{}[{}]", name, shown.join(", "));
        }
        name
    }

}
