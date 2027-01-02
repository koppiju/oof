//! The error of a method call that finds no method on its receiver: "no method `m` on type `T`", with the hint that
//! fits the receiver. `len` of a sequence is a field; the methods of a built-in type come from the standard library;
//! and text may convert to an `@implicit` `ext` type of text that has the method (`"a/b".parent()` and
//! `@implicit ext []char as Path`). A method call is looked up on the receiver's own type only, never on the types it
//! converts to, so the hint shows how to convert first.

use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::ExtConversion;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::{Binding, ImplTarget, UnloadedTrait};
use crate::passes::type_checker::Checker;
use crate::utils::diag::{Diag, Fix};

use super::memory::is_builtin_receiver;

impl Checker<'_> {
    /// Reports that the receiver at `receiver` (of type `ty` after dereferencing) has no method `name`; `has_args`
    /// tells whether the call passes arguments.
    pub(super) fn report_no_method(&mut self, ty: TyId, name: &ast::Ident, receiver: Span, has_args: bool) {
        let ts = self.ty_str(ty);
        if let Some(tr) = self.unmet_trait_with_method(ty, name) {
            let d = self.err(name.span, format!("the trait bound `{ts}: {}` is not satisfied", self.program.def(tr).name));
            let d = self.unmet_trait_of_method(d, ty, tr, &name.name);
            return self.emit(d);
        }
        let kind = self.kind_of(ty);
        let declared = match kind {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
                Some(self.def_label(def, format!("`{ts}` is declared here")))
            }
            _ => None,
        };
        let d = self.err(name.span, format!("no method `{}` on type `{ts}`", name.name)).with_label_opt(declared);
        let is_text = self.is_text(ty);
        let is_sequence = matches!(kind, TyKind::Array { .. } | TyKind::Slice { .. } | TyKind::Buffer(_));
        let d = match self.former_int_method(d, ty, name) {
            Ok(d) => return self.emit(d),
            Err(d) => d,
        };
        let d = match self.former_float_method(d, ty, name) {
            Ok(d) => return self.emit(d),
            Err(d) => d,
        };
        let d = match if is_text { self.former_text_method(d, name) } else { Err(d) } {
            Ok(d) => return self.emit(d),
            Err(d) => d,
        };
        let d = if name.name == "len" && is_sequence {
            d.hint("`len` is a field: write `x.len`")
        } else if let Some(ext) = is_text.then(|| self.text_ext_with_method(&name.name)).flatten() {
            self.convert_text_hint(d, ext, &name.name, has_args, receiver)
        } else if let Some(tr) = self.unimported_trait_with_method(ty, name) {
            self.import_trait_hint(d, tr, &name.name, &ts)
        } else if let Some(tr) = self.unloaded_trait_with_method(ty, &name.name) {
            self.import_unloaded_trait_hint(d, &tr, &ts)
        } else if let Some(wrapper) = self.wrapper_with_method(ty, &name.name) {
            self.wrap_hint(d, wrapper, &name.name, &ts)
        } else if let Some((owner, makers)) = self.made_type_with_method(ty, &name.name) {
            self.make_first_hint(d, owner, &makers, &name.name, &ts)
        } else if let Some(tr) = self.unmet_derived_with_method(ty, &name.name) {
            self.explain_unmet(d, ty, tr).unwrap_or_else(|d| d)
        } else if is_builtin_receiver(&kind) {
            d.note(format!(
                "the methods of `{ts}` are those the standard library declares for it (in `std.str`, `std.array`, \
                 `std.num`, `std.bits`, `std.math` and `std.cmp`), and the methods of the traits it implements"
            ))
            .hint("check the spelling; the standard library reference lists the methods of every built-in type")
        } else if let Some((all, unmet)) = self.unmet_blanket_bounds(ty, &name.name) {
            d.note(format!(
                "`{}` is a method of every type implementing {all} (declared by the standard library for all of them), \
                 but `{ts}` does not implement {unmet}",
                name.name
            ))
            .hint(format!("implement {unmet} for `{ts}`, or declare the method in an `impl {ts}` block"))
        } else if matches!(kind, TyKind::Tuple(_)) {
            self.tuple_method_hint(d, ty, name, has_args, receiver)
        } else {
            d.note(format!("the methods of `{ts}` are declared in its `impl` blocks and in the traits it implements"))
                .hint(format!("check the spelling, or declare the method in an `impl {ts}` block"))
        };
        self.emit(d);
    }

    /// The note and hint for a method `name` (called with arguments if `has_args`) that the tuple type `ty` of the receiver
    /// at `receiver` lacks: a tuple with other element names may have it.
    fn tuple_method_hint(&mut self, d: Diag, ty: TyId, name: &ast::Ident, has_args: bool, receiver: Span) -> Diag {
        let ts = self.ty_str(ty);
        let in_scope = self.traits_in_scope(name.span);
        let name = &name.name;
        let has_method = |c: &mut Self, tr| in_scope.contains(&tr) && c.trait_member(tr, name).is_some();
        if let Some((renamed, tr)) = self.renamed_tuple_with(ty, has_method) {
            let (text, target) = (self.source_text(receiver), self.ty_str(renamed));
            let args = if has_args { ".." } else { "" };
            return d
                .note(self.renamed_tuple_note(renamed, tr, &ts))
                .hint(format!("convert the tuple first: `({} as {target}).{name}({args})`", text.trim()));
        }
        d.note(format!("the methods of the tuple type `{ts}` are those of the traits that are implemented for it"))
            .hint(format!("check the spelling, or declare the method in a trait and implement it: `impl Trait for {ts}`"))
    }

    /// A trait that is not in scope here, has a method `name` and is implemented for `ty` (the first by declaration
    /// order if several are). Only the traits of the loaded modules are considered here; those of the other library
    /// modules by [`Checker::unloaded_trait_with_method`].
    pub(super) fn unimported_trait_with_method(&mut self, ty: TyId, name: &ast::Ident) -> Option<DefId> {
        let ty = self.trait_hint_receiver(ty)?;
        let can_import = |t: DefId| self.program.def(t).is_pub || self.program.def(t).module == self.module;
        let mut traits: Vec<DefId> =
            self.traits.keys().copied().filter(|t| can_import(*t) && !self.sees_trait(*t, name.span)).collect();
        traits.sort();
        traits.into_iter().find(|tr| {
            let member = self.trait_member(*tr, &name.name);
            let is_method = member.is_some_and(|m| self.fns.get(&m).is_some_and(|s| s.receiver.is_some()));
            is_method && self.implements(ty, *tr)
        })
    }

    /// A trait of a library module the program does not load that has a method `name` and is implemented for `ty`
    /// in its module (see [`crate::passes::resolver::Program::unloaded_trait_with_method`]).
    fn unloaded_trait_with_method(&mut self, ty: TyId, name: &str) -> Option<UnloadedTrait> {
        let ty = self.trait_hint_receiver(ty)?;
        let target = match self.kind_of(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } | TyKind::Ext { def, .. } => {
                let d = self.program.def(def);
                ImplTarget::Named { module: self.program.module(d.module).name.clone(), name: d.name.clone() }
            }
            _ => ImplTarget::other(&self.ty_str_qualified(ty)),
        };
        self.program.unloaded_trait_with_method(name, &target)
    }

    /// The receiver type `ty` (resolved) if a trait to import may be named for it: not a type parameter (whose
    /// methods come from its bounds), a link or the error type.
    fn trait_hint_receiver(&mut self, ty: TyId) -> Option<TyId> {
        let ty = self.resolve(ty);
        let excluded = matches!(self.kind_of(ty), TyKind::Param { .. } | TyKind::Link { .. } | TyKind::Error);
        (!excluded).then_some(ty)
    }

    /// The note and fix of a method of the trait `tr` of a module the program does not load, which the receiver
    /// type (written `ts`) implements there: import the trait (which loads its module).
    fn import_unloaded_trait_hint(&self, d: Diag, tr: &UnloadedTrait, ts: &str) -> Diag {
        let (trait_name, module) = (&tr.name, &tr.module);
        d.note(format!(
            "`{ts}` implements the trait `{trait_name}` of the module `{module}`, but a trait's methods can be called \
             only where the trait is in scope, and this program does not use `{module}`"
        ))
        .fix(Fix {
            title: format!("import the trait: `{}`", tr.use_line()),
            edits: vec![self.program.import_line_edit(self.module, tr.use_line())],
        })
    }

    /// The label, note and fix of the method `name` of the trait `tr`, which the receiver type (written `ts`)
    /// implements but which is not in scope: import the trait.
    fn import_trait_hint(&mut self, d: Diag, tr: DefId, name: &str, ts: &str) -> Diag {
        let trait_name = self.program.def(tr).name.clone();
        let module = self.program.module(self.program.def(tr).module).display_name().to_string();
        let title = format!("import the trait: `{}`", self.program.use_line(tr));
        d.with_label(self.def_label(tr, format!("`{name}` is a method of the trait `{trait_name}`, declared here")))
            .note(format!(
                "`{ts}` implements the trait `{trait_name}` of the module `{module}`, but a trait's methods can be \
                 called only where the trait is in scope, and `{trait_name}` is not imported here"
            ))
            .fix(Fix { title, edits: vec![self.program.import_edit(self.module, tr)] })
    }

    /// For a method `name` of a blanket impl of the standard library (`impl T: Ord + Copy`, D208) that does not cover
    /// `ty`: the bounds of the impl and those `ty` does not satisfy, as text (`` `Ord` and `Copy` ``).
    fn unmet_blanket_bounds(&mut self, ty: TyId, name: &str) -> Option<(String, String)> {
        let f = self.std_impl_fns_named(name, true).into_iter().find(|f| self.is_blanket_impl_fn(*f))?;
        let self_ty = self.fns.get(&f).and_then(|s| s.self_ty)?;
        let TyKind::Param { index, .. } = self.kind_of(self_ty) else { return None };
        let bounds = self.generics_of(f).params.get(index as usize)?.bounds.clone();
        let unmet: Vec<DefId> = bounds.iter().copied().filter(|b| !self.implements(ty, *b)).collect();
        if unmet.is_empty() {
            return None;
        }
        let names = |defs: &[DefId]| -> String {
            let quoted: Vec<String> = defs.iter().map(|d| format!("`{}`", self.program.def(*d).name)).collect();
            quoted.join(" and ")
        };
        Some((names(&bounds), names(&unmet)))
    }

    /// A generic struct of a loaded module that wraps values like the receiver and has the method `name`: its
    /// constructor `init` takes one value of its type parameter, and `ty` satisfies that parameter's bounds
    /// (`BufReader[R: Read]` has `read_line`, which a `File` lacks). The first by declaration order.
    fn wrapper_with_method(&mut self, ty: TyId, name: &str) -> Option<DefId> {
        let ty = self.trait_hint_receiver(ty)?;
        let mut structs: Vec<DefId> = self.structs.keys().copied().collect();
        structs.sort();
        structs.into_iter().find(|s| {
            let has_method = self.program.assoc_fns(*s, name).iter().any(|f| self.fns.get(f).is_some_and(|f| f.receiver.is_some()));
            has_method && self.wrapped_param(*s).is_some_and(|bounds| bounds.iter().all(|b| self.implements(ty, *b)))
        })
    }

    /// The bounds of the type parameter of the generic struct `s` whose value its constructor `init` takes as its
    /// only parameter, if it has such a constructor.
    fn wrapped_param(&self, s: DefId) -> Option<Vec<DefId>> {
        let generics = self.item_generics.get(&s)?;
        let init = self.program.assoc_fns(s, super::super::ctors::CTOR_NAME);
        init.iter().find_map(|f| {
            let sig = self.fns.get(f)?;
            let [param] = sig.params.as_slice() else { return None };
            let TyKind::Param { index, .. } = self.types.kind(param.ty) else { return None };
            Some(generics.params.get(*index as usize)?.bounds.clone())
        })
    }

    /// The note and hint of the method `name` of the wrapper struct `wrapper`, which the receiver (of type `ts`) lacks:
    /// wrap the receiver first.
    fn wrap_hint(&mut self, d: Diag, wrapper: DefId, name: &str, ts: &str) -> Diag {
        let w = self.program.def(wrapper).name.clone();
        let module = self.program.module(self.program.def(wrapper).module).display_name().to_string();
        let back = match self.program.assoc_fns(wrapper, "into_inner").is_empty() {
            true => String::new(),
            false => "; `r->into_inner()` gives the value back".to_string(),
        };
        d.with_label(self.def_label(wrapper, format!("`{w}` is declared here")))
            .note(format!("`{name}` is a method of `{w}` of the module `{module}`, which can wrap a `{ts}`"))
            .hint(format!("wrap the value first: `mut r := {w}(x)`, then call `r.{name}(..)`{back}"))
    }

    /// A struct of a loaded module that has the public method `name` and public associated functions that make one
    /// from a value of type `ty` (`File` has `read_text` and is made from a `Path` by `File::open`, `File::create`
    /// and `File::append`, D219): the struct and those functions, by declaration order. This finds the methods that
    /// belong to a type made from the receiver rather than to the receiver itself.
    fn made_type_with_method(&mut self, ty: TyId, name: &str) -> Option<(DefId, Vec<DefId>)> {
        let ty = self.trait_hint_receiver(ty)?;
        let mut structs: Vec<DefId> = self.structs.keys().copied().collect();
        structs.sort();
        structs.into_iter().find_map(|s| {
            let methods = self.program.assoc_fns(s, name);
            let has_method = methods.iter().any(|f| self.is_pub_fn(*f, true));
            let makers: Vec<DefId> = (self.program.inherent_fns(s).into_iter())
                .filter(|f| self.is_pub_fn(*f, false) && self.makes_from(*f, s, ty))
                .collect();
            (has_method && !makers.is_empty()).then_some((s, makers))
        })
    }

    /// Whether `f` is a public function with a receiver (`method`) or without one.
    fn is_pub_fn(&self, f: DefId, method: bool) -> bool {
        self.program.def(f).is_pub && self.fns.get(&f).is_some_and(|sig| sig.receiver.is_some() == method)
    }

    /// Whether the associated function `f` takes exactly one value of type `from` (or of an `@implicit` `ext` type
    /// that `from` converts to: `Path` for text) and returns a value of the struct `s` (possibly failing).
    fn makes_from(&mut self, f: DefId, s: DefId, from: TyId) -> bool {
        let Some(sig) = self.fns.get(&f) else { return false };
        let (params, ret) = (sig.params.iter().map(|p| p.ty).collect::<Vec<_>>(), sig.ret);
        let returns_s = matches!(self.kind_of(ret), TyKind::Struct { def, .. } if def == s);
        returns_s && matches!(params.as_slice(), [p] if self.converts_implicitly(from, *p))
    }

    /// Whether a value of type `from` is accepted where `to` is expected without a written conversion: the same
    /// type, or an `@implicit` `ext` type of it.
    fn converts_implicitly(&mut self, from: TyId, to: TyId) -> bool {
        let to = self.resolve(to);
        if to == from {
            return true;
        }
        let implicit = match self.kind_of(to) {
            TyKind::Ext { def, .. } => self.exts.get(&def).is_some_and(|e| e.conversion == ExtConversion::Implicit),
            _ => false,
        };
        implicit && self.ext_repr(to) == Some(from)
    }

    /// The label, note and hint of the method `name` of the struct `owner`, which the receiver (of type `ts`) lacks
    /// but which `makers` make from it: make an `owner` first, and close it afterwards if it has a `close`.
    fn make_first_hint(&mut self, d: Diag, owner: DefId, makers: &[DefId], name: &str, ts: &str) -> Diag {
        let o = self.program.def(owner).name.clone();
        let method = self.program.assoc_fns(owner, name).into_iter().find(|f| self.is_pub_fn(*f, true));
        // the module that declares the method, which may extend a type of another module (D217)
        let module = self.program.def(method.unwrap_or(owner)).module;
        let module = self.program.module(module).display_name().to_string();
        let names: Vec<String> = makers.iter().map(|f| self.program.def(*f).name.clone()).collect();
        let fallible = self.fns.get(&makers[0]).is_some_and(|sig| sig.error_ty.is_some());
        let first = format!("`mut f := {o}::{}(x){}`", names[0], if fallible { "!" } else { "" });
        let others = match &names[1..] {
            [] => String::new(),
            rest => {
                let quoted: Vec<String> = rest.iter().map(|n| format!("`{o}::{n}`")).collect();
                format!(" (or {})", quoted.join(", "))
            }
        };
        let close = match self.program.assoc_fns(owner, "close").is_empty() {
            true => String::new(),
            false => ", and close it afterwards: `f->close()`".to_string(),
        };
        let d = match method {
            Some(m) => d.with_label(self.def_label(m, format!("`{name}` is declared here, as a method of `{o}`"))),
            None => d,
        };
        let from = (self.fns.get(&makers[0]).and_then(|sig| sig.params.first().map(|p| p.ty)))
            .map_or_else(|| ts.to_string(), |ty| self.ty_str(ty));
        d.note(format!(
            "`{name}` is a method of `{o}` (declared in `{module}`), not of `{ts}`; a `{o}` is made from a `{from}`"
        ))
        .hint(format!("make a `{o}` first, with {first}{others}, then call `f.{name}(..)`{close}"))
    }

    /// Whether `ty` is text: an array, slice or growable array of `char`.
    pub(in crate::passes::type_checker) fn is_text(&mut self, ty: TyId) -> bool {
        match self.kind_of(ty) {
            TyKind::Array { elem, .. } | TyKind::Slice { elem, .. } | TyKind::Buffer(elem) => {
                self.kind_of(elem) == TyKind::Char
            }
            _ => false,
        }
    }

    /// The `@implicit` `ext` type of text that has a method `name`, preferring one whose name is visible here.
    fn text_ext_with_method(&mut self, name: &str) -> Option<DefId> {
        let mut candidates: Vec<DefId> = (self.exts.iter())
            .filter(|(_, sig)| sig.conversion == ExtConversion::Implicit)
            .map(|(def, _)| *def)
            .collect();
        candidates.sort();
        candidates.retain(|def| {
            let ty = self.types.intern(TyKind::Ext { def: *def, args: vec![] });
            let text_repr = self.ext_repr(ty).is_some_and(|repr| self.is_text(repr));
            let methods = self.program.assoc_fns(*def, name);
            text_repr && methods.iter().any(|f| self.fns.get(f).is_some_and(|s| s.receiver.is_some()))
        });
        let visible = candidates.iter().copied().find(|def| self.names_def_here(*def));
        visible.or(candidates.first().copied())
    }

    /// Whether the name of the item `def` denotes it in the current module.
    fn names_def_here(&self, def: DefId) -> bool {
        self.program.lookup(self.module, &self.program.def(def).name) == Some(Binding::Def(def))
    }

    /// The label, note and hints of the method `name` of the `ext` type `ext`, called on text at `receiver` (with
    /// arguments if `has_args`): convert first, with a declaration or `as` (a fix), after importing the type if it is
    /// not visible.
    fn convert_text_hint(&mut self, d: Diag, ext: DefId, name: &str, has_args: bool, receiver: Span) -> Diag {
        let ext_name = self.program.def(ext).name.clone();
        let text = self.program.module(self.module).source[receiver.lo..receiver.hi].to_string();
        let local: String = ext_name.chars().take(1).flat_map(char::to_lowercase).collect();
        let args = if has_args { ".." } else { "" };
        let mut d = d
            .with_label(self.def_label(ext, format!("`{ext_name}` is declared here")))
            .note(format!(
                "a method is looked up on the receiver's own type, not on the types it converts to; text converts \
                 implicitly to `{ext_name}`, an `@implicit` `ext` type of text"
            ))
            .hint(format!(
                "`{name}` is a method of `{ext_name}`; convert first: `{ext_name} {local} = {text}` or \
                 `({text} as {ext_name}).{name}({args})`"
            ));
        if self.names_def_here(ext) {
            let fix = format!("convert to `{ext_name}` with `as`");
            d = d.fix(Fix::replace(fix, receiver, format!("({text} as {ext_name})")));
        } else {
            let module = self.program.module(self.program.def(ext).module).name.clone();
            d = d.hint(format!("import the type first: `use {module}::{{ {ext_name} }}`"));
        }
        d
    }
}
