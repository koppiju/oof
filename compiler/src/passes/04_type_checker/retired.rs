//! Functions of the library that were removed or changed their signature: a call written the old way is an error
//! that says what replaced the function and how the call is written now, with a fix where only the name changed.
//!
//! The table of the resolver (`resolver::retired_items`) lists the functions by module and name; the type checker consults it
//! when a call names a function a module no longer has ([`Checker::former_function`]) and when a call of a changed function fails to check
//! ([`Checker::note_changed_signature`]). Renamed and removed methods of the built-in types have tables of their
//! own ([`Checker::former_int_method`]), consulted when a method call finds no method.

use super::Checker;
use super::types::primitive;
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Binding;
use crate::passes::resolver::retired_items::{Change, MUL_ADD_WHY, retired};
use crate::utils::diag::{Diag, Fix};

/// The methods of the integer types (`std.num`) that were renamed, by their old names: the methods that return `none`
/// instead of panicking follow the `try_` convention of the library (D-2026-12-17c).
const RENAMED_INT_METHODS: &[(&str, &str)] = &[
    ("checked_add", "try_add"),
    ("checked_sub", "try_sub"),
    ("checked_mul", "try_mul"),
    ("checked_neg", "try_neg"),
    ("checked_div", "try_div"),
    ("checked_rem", "try_rem"),
    ("checked_shl", "try_shl"),
    ("checked_shr", "try_shr"),
    ("checked_abs", "try_abs"),
    ("checked_pow", "try_pow"),
];

/// The methods of the integer types (`std.num`) that were removed, each with what is written now for `x.name(y)`: their
/// result carried the wrapped value, which is easily taken for the exact one.
const REMOVED_INT_METHODS: &[(&str, &str)] = &[
    ("overflowing_add", "arith::add_overflow(x, y)` (`use cix.arith`)"),
    ("overflowing_sub", "arith::sub_overflow(x, y)` (`use cix.arith`)"),
    ("overflowing_mul", "arith::mul_overflow(x, y)` (`use cix.arith`)"),
    ("overflowing_pow", "x.wrapping_pow(y)` for the wrapped power"),
];

/// Why a removed method of the integer types is not found.
const REMOVED_INT_METHOD_WHY: &str = "the `overflowing_` methods of the integer types were removed: the `value` of \
                                      their result was the wrapped one, which looks like the exact result";

/// The method of every slice that text does not have: `copy` of `std.str` does the same.
const NOT_ON_TEXT: &str = "to_array";

/// The methods of text (`std.str`) that were removed, each with what is written now: text has the methods of every slice
/// for a single element.
const REMOVED_TEXT_METHODS: &[(&str, &str)] = &[
    ("find_char", "`t.index_of(&c)`, or `t.position(\":\")` for a text"),
    ("rfind_char", "`t.last_index_of(&c)`"),
];

/// Why a renamed method of the integer types is not found.
const RENAMED_INT_METHOD_WHY: &str = "the methods of the integer types that return `none` instead of panicking were \
                                      renamed after the `try_` convention of the standard library: `checked_add` is \
                                      `try_add` now, and so on for every `checked_` method";

/// The removed method of the floating point types, and how a call of it is written now.
const MUL_ADD: &str = "mul_add";
const MUL_ADD_METHOD_HINT: &str = "write `x.fma(b, c)` to round once, or `x * b + c` to round twice";

impl Checker<'_> {
    /// What became of the function the call path `path` names if its module removed it or replaced it by another one;
    /// `None` if it names no such function.
    pub(super) fn former_function(&mut self, path: &ast::Path) -> Option<Former> {
        let [prefix @ .., last] = path.segments.as_slice() else { return None };
        if prefix.is_empty() {
            return None;
        }
        if let [ty] = prefix
            && last.name == MUL_ADD
            && (matches!(primitive(&ty.name), Some(TyKind::Float(_))) || self.lookup_param(&ty.name).is_some())
        {
            return Some(Former::Removed { why: MUL_ADD_WHY, hint: MUL_ADD_METHOD_HINT.to_string() });
        }
        let module_path = ast::Path { segments: prefix.to_vec(), span: path.span };
        let Some(Binding::Module(m)) = self.program.resolve_path(self.module, &module_path) else { return None };
        let r = retired(self.program.module(m).display_name(), &last.name)?;
        let prefix: String = prefix.iter().map(|s| format!("{}::", s.name)).collect();
        match r.change {
            Change::Renamed(new) => {
                Some(Former::Renamed { why: r.why, callee: format!("{prefix}{new}") })
            }
            Change::Removed { hint } => Some(Former::Removed { why: r.why, hint: hint.replace("{}", &prefix) }),
            Change::Signature { .. } => None,
        }
    }

    /// Adds why and how to the first error a call of `fs` emitted (the errors from index `before` on) if the called
    /// function changed its signature: the call is probably written the old way.
    pub(super) fn note_changed_signature(&mut self, fs: &[DefId], before: usize) {
        let [f] = fs else { return };
        let def = self.program.def(*f);
        let Some(r) = retired(self.program.module(def.module).display_name(), &def.name) else { return };
        let Change::Signature { hint } = r.change else { return };
        if let Some(d) = self.diags.list.get_mut(before) {
            d.notes.push(r.why.to_string());
            d.notes.push(format!("hint: {hint}"));
        }
    }
}

impl Checker<'_> {
    /// `d`, the error that a value of type `ty` has no method `name`, with why and what to write instead if `name` is a
    /// method the integer types had: a fix renames a renamed one. `Err(d)` unchanged otherwise.
    pub(super) fn former_int_method(&mut self, d: Diag, ty: TyId, name: &ast::Ident) -> Result<Diag, Diag> {
        if !matches!(self.kind_of(ty), TyKind::Int(_)) {
            return Err(d);
        }
        let entry = |table: &[(&str, &'static str)]| table.iter().find(|(old, _)| *old == name.name).map(|(_, new)| *new);
        if let Some(new) = entry(RENAMED_INT_METHODS) {
            let fix = Fix::replace(format!("rename the method to `{new}`"), name.span, new.to_string());
            return Ok(d.note(RENAMED_INT_METHOD_WHY).fix(fix));
        }
        match entry(REMOVED_INT_METHODS) {
            Some(now) => Ok(d
                .note(REMOVED_INT_METHOD_WHY)
                .hint(format!("write `{now}, or `x.{}` for `none` on overflow", name.name.replace("overflowing", "try")))),
            None => Err(d),
        }
    }

    /// `d`, the error that a value of type `ty` has no method `name`, with why and what to write instead if `name` is
    /// `mul_add`, which the floating point types had; `Err(d)` unchanged otherwise.
    pub(super) fn former_float_method(&mut self, d: Diag, ty: TyId, name: &ast::Ident) -> Result<Diag, Diag> {
        if name.name != MUL_ADD || !matches!(self.kind_of(ty), TyKind::Float(_) | TyKind::Param { .. }) {
            return Err(d);
        }
        Ok(d.note(MUL_ADD_WHY).hint(MUL_ADD_METHOD_HINT))
    }
}

impl Checker<'_> {
    /// `d`, the error that text has no method `name`, with what to write instead if text had it; `Err(d)` unchanged
    /// otherwise.
    pub(super) fn former_text_method(&self, d: Diag, name: &ast::Ident) -> Result<Diag, Diag> {
        if name.name == NOT_ON_TEXT {
            let fix = Fix::replace("write `copy`", name.span, "copy");
            return Ok(d.note("a copy of a text is made with `copy`; `to_array` copies the elements of other slices").fix(fix));
        }
        match REMOVED_TEXT_METHODS.iter().find(|(old, _)| *old == name.name) {
            Some((old, now)) => Ok(d
                .note(format!("`{old}` was removed: text has the methods of every slice for a single element"))
                .hint(format!("write {now}"))),
            None => Err(d),
        }
    }

    /// Whether the method or function `name` of a slice impl of the library is left out for the type `ty`: a text has
    /// one name for its copy. (Generic code calls the method on a slice `[]T`, so it works for text too.)
    pub(super) fn left_out_for_text(&mut self, ty: TyId, name: &str) -> bool {
        name == NOT_ON_TEXT && self.is_text(ty)
    }

    /// Adds to the first error of a call of the method `name` on a value of type `ty` (the errors from index `before`
    /// on) that `find` with a text is `position` now: `find` takes a function, on text as on every slice.
    pub(super) fn note_text_find(&mut self, ty: TyId, name: &ast::Ident, args: &[ast::Arg], before: usize) {
        let takes_fn = matches!(args, [arg] if matches!(arg.value.kind, ast::ExprKind::Lambda { .. }));
        if name.name != "find" || takes_fn || self.diags.list.len() == before || !self.is_text(ty) {
            return;
        }
        let fix = Fix::replace("rename the method to `position`", name.span, "position");
        let d = self.diags.list.remove(before);
        let why = "`find` returns the first element for which a function holds; the position of a text in a text is \
                   returned by `position`";
        self.diags.list.insert(before, d.note(why).fix(fix));
    }
}

/// What became of a function that a module no longer has.
pub(super) enum Former {
    /// it was replaced: a call is written with the path `callee`, the module prefix as before (`heap::dealloc`)
    Renamed { why: &'static str, callee: String },
    /// it was removed
    Removed { why: &'static str, hint: String },
}

impl Former {
    /// `d`, the error about the unknown function written at `span`, with why it is gone and what to write instead: a
    /// fix renames a replaced one.
    pub(super) fn explain(self, d: Diag, span: Span) -> Diag {
        match self {
            Former::Renamed { why, callee } => {
                let title = format!("rename the call to `{callee}`");
                d.note(why).fix(Fix::replace(title, span, callee))
            }
            Former::Removed { why, hint } => d.note(why).hint(hint),
        }
    }
}
