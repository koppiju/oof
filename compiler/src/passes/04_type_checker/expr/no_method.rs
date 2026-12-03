//! The error of a method call that finds no method on its receiver: `no method `m` on type `T``, with the hint that
//! fits the receiver. `len` of a sequence is a field; the methods of a built-in type come from the standard library;
//! and text may convert to an `@implicit` `ext` type of text that has the method (`"a/b".parent()` and
//! `@implicit ext []char as Path`). A method call is looked up on the receiver's own type only, never on the types it
//! converts to, so the hint shows how to convert first.

use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::ExtConversion;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::passes::type_checker::Checker;
use crate::utils::diag::{Diag, Fix};

use super::memory::is_builtin_receiver;

impl Checker<'_> {
    /// Reports that the receiver at `receiver` (of type `ty` after dereferencing) has no method `name`; `has_args`
    /// tells whether the call passes arguments.
    pub(super) fn report_no_method(&mut self, ty: TyId, name: &ast::Ident, receiver: Span, has_args: bool) {
        let ts = self.ty_str(ty);
        let kind = self.kind_of(ty);
        let declared = match kind {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
                Some(self.def_label(def, format!("`{ts}` is declared here")))
            }
            _ => None,
        };
        let d = self.err(name.span, format!("no method `{}` on type `{ts}`", name.name)).with_label_opt(declared);
        let is_sequence = matches!(kind, TyKind::Array { .. } | TyKind::Slice { .. } | TyKind::Buffer(_));
        let d = if name.name == "len" && is_sequence {
            d.hint("`len` is a field: write `x.len`")
        } else if let Some(ext) = self.is_text(ty).then(|| self.text_ext_with_method(&name.name)).flatten() {
            self.convert_text_hint(d, ext, &name.name, has_args, receiver)
        } else if is_builtin_receiver(&kind) {
            d.note(format!(
                "the methods of `{ts}` are those the standard library declares for it (in `std.str`, `std.string`, \
                 `std.slice`, `std.mem`, `std.num`, `std.bits`, `std.math` and `std.cmp`), and the methods of the traits it \
                 implements"
            ))
            .hint("check the spelling; the standard library reference lists the methods of every built-in type")
        } else if let Some((all, unmet)) = self.unmet_blanket_bounds(ty, &name.name) {
            d.note(format!(
                "`{}` is a method of every type implementing {all} (declared by the standard library for all of them), \
                 but `{ts}` does not implement {unmet}",
                name.name
            ))
            .hint(format!("implement {unmet} for `{ts}`, or declare the method in an `impl {ts}` block"))
        } else {
            d.note(format!("the methods of `{ts}` are declared in its `impl` blocks and in the traits it implements"))
                .hint(format!("check the spelling, or declare the method in an `impl {ts}` block"))
        };
        self.emit(d);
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

    /// Whether `ty` is text: an array, slice or growable array of `char`.
    fn is_text(&mut self, ty: TyId) -> bool {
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
