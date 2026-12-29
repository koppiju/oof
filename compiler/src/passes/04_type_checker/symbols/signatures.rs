//! The declarations of symbols in source syntax (what hover shows) and their doc comments.

use crate::datastructures::types::conditions::{Condition, TermBase};
use crate::datastructures::ir::{ast, hir};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::display::{render_ty, render_ty_aliased};
use crate::datastructures::types::sigs::{Destructor, FieldSig, FnSig, Typed, VariantSig};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Program;
use crate::passes::type_checker::path_str;

/// Renders declarations with the types the type checker computed, under the alias names of `module` (D150).
pub(super) struct Signatures<'a> {
    pub program: &'a Program,
    pub typed: &'a Typed,
    /// the module whose declarations are rendered
    pub module: ModuleId,
}

impl<'a> Signatures<'a> {
    pub fn new(program: &'a Program, typed: &'a Typed, module: ModuleId) -> Signatures<'a> {
        Signatures { program, typed, module }
    }

    /// `ty` in source syntax, under the names of the aliases visible in `self.module`.
    pub fn ty(&self, ty: TyId) -> String {
        let (types, aliases) = (&self.typed.types, &self.typed.aliases);
        let alias_of = |t: TyId| aliases.name_of(types, self.module, t);
        render_ty_aliased(ty, &mut |t| types.kind(t).clone(), &|d| self.program.def(d).name.clone(), &alias_of)
    }

    /// `ty` in source syntax without alias names.
    pub fn plain_ty(&self, ty: TyId) -> String {
        render_ty(ty, &mut |t| self.typed.types.kind(t).clone(), &|d| self.program.def(d).name.clone())
    }

    /// `@copy struct Point(i32 x, i32 y = 0)`, `@linear struct File(i32 fd)`.
    pub fn struct_(&self, def: DefId, s: &ast::StructItem) -> String {
        let Some(sig) = self.typed.structs.get(&def) else { return format!("struct {}", s.name.name) };
        let fields = sig.fields.iter().enumerate();
        let fields: Vec<String> = fields.map(|(i, f)| format!("{}{}", self.field_decl(f), self.default(def, i))).collect();
        let (kind, note) = self.affinity(sig.is_copy, sig.destructor);
        format!("{kind}struct {}{}({}){note}", s.name.name, generics(&s.generics), fields.join(", "))
    }

    /// `@copy enum Color(Red, Green)`.
    pub fn enum_(&self, def: DefId, e: &ast::EnumItem) -> String {
        let Some(sig) = self.typed.enums.get(&def) else { return format!("enum {}", e.name.name) };
        let variants: Vec<&str> = sig.variants.iter().map(|v| v.name.as_str()).collect();
        let (kind, note) = self.affinity(sig.is_copy, sig.destructor);
        format!("{kind}enum {}{}({}){note}", e.name.name, generics(&e.generics), variants.join(", "))
    }

    /// The attribute of a struct or enum as written (`@copy `, none for an affine type, `@linear `; decided like
    /// `type_checker::affinity`) and a note for a type that is affine only inside its module (a private
    /// `@implicit` destructor).
    fn affinity(&self, is_copy: bool, destructor: Option<Destructor>) -> (&'static str, &'static str) {
        match destructor {
            _ if is_copy => ("@copy ", ""),
            None => ("", ""),
            Some(d) if !d.implicit => ("@linear ", ""),
            Some(d) if self.program.def(d.def).is_pub => ("", ""),
            Some(_) => ("@linear ", " // affine inside its module"),
        }
    }

    /// `Shape::Rect(f32 w, f32 h)`, `Shape::Circle(f32)`, `Color::Red = 0` (the discriminant of a C-like enum).
    pub fn variant(&self, enum_name: &str, enum_def: DefId, v: &VariantSig) -> String {
        let name = format!("{enum_name}::{}", v.name);
        let is_c_like = self.typed.enums.get(&enum_def).is_some_and(|e| !e.is_sum_type());
        if v.fields.is_empty() {
            return if is_c_like { format!("{name} = {}", v.discriminant) } else { name };
        }
        let fields: Vec<String> = match v.field_names.as_slice() {
            [] => v.fields.iter().map(|t| self.ty(*t)).collect(),
            names => {
                let fields = v.fields.iter().zip(names).enumerate();
                fields.map(|(i, (t, n))| format!("{} {n}{}", self.ty(*t), self.default(v.def, i))).collect()
            }
        };
        format!("{name}({})", fields.join(", "))
    }

    /// `pub u32 x`, `u32 hi: lo < hi`.
    pub fn field_decl(&self, f: &FieldSig) -> String {
        format!("{}{} {}{}", if f.is_pub { "pub " } else { "" }, self.ty(f.ty), f.name, cond(f.cond.as_ref()))
    }

    /// `unsafe u32 mut.get[T: Ord](T a, mut u32 n) !IoErr`, `u32 max(u32 a, u32 b) ensure max >= a`; an inferred
    /// error set (`!` alone, D249) is shown with a comment.
    pub fn function(&self, def: DefId, f: &ast::FnSig) -> String {
        let generics = generics(&f.generics);
        let Some(sig) = self.typed.fns.get(&def).or_else(|| self.typed.generic.fns.get(&def)) else {
            return format!("{}{generics}(..)", f.name.name);
        };
        let params = sig.params.iter().enumerate().map(|(i, p)| {
            let modifier = if p.mutable { "mut " } else { "" };
            format!("{modifier}{} {}{}{}", self.ty(p.ty), p.name, cond(p.cond.as_ref()), self.default(def, i))
        });
        let params: Vec<String> = params.collect();
        let receiver = match sig.receiver {
            Some(true) => "mut.",
            Some(false) => ".",
            None => "",
        };
        let error_ty = sig.error_ty.map(|e| format!(" !{}", self.ty(e))).unwrap_or_default();
        // a bare `!` shows the set inferred from the body (D249)
        let inferred = f.error_ty.as_ref().is_some_and(|t| matches!(t.kind, ast::TypeKind::InferredErrors));
        let note = if inferred { "  // inferred error set" } else { "" };
        let unsafe_ = if sig.is_unsafe { "unsafe " } else { "" };
        let ensure = postcondition(sig);
        let (ret, name) = (self.ty(sig.ret), &f.name.name);
        format!("{unsafe_}{ret} {receiver}{name}{generics}({}){error_ty}{ensure}{note}", params.join(", "))
    }

    /// ` = value` if the parameter or field `index` of `owner` has a default value.
    fn default(&self, owner: DefId, index: usize) -> String {
        self.typed.defaults.of(owner, index).map(|d| format!(" = {}", d.text)).unwrap_or_default()
    }

    /// `T MAX = max_value[T]()`: the associated constant `def` named `name` with its value `value` (D201).
    pub fn constant(&self, def: DefId, name: &str, value: &str) -> String {
        let sig = self.typed.fns.get(&def).or_else(|| self.typed.generic.fns.get(&def));
        let ty = sig.map(|s| self.ty(s.ret)).unwrap_or_else(|| "?".into());
        format!("{ty} {name} = {value}")
    }

    /// `mut u32 COUNT`.
    pub fn global(&self, def: DefId, s: &ast::StaticItem) -> String {
        let ty = self.typed.statics.get(&def).map(|(t, _)| self.ty(*t)).unwrap_or_else(|| "?".into());
        format!("{}{ty} {}{}", modifier(s.modifier), s.name.name, cond(self.typed.static_conds.get(&def)))
    }

    /// The variable `local` of `body`, which belongs to `owner`: `mut u32 x`, `sync Counter c`, `&mut List this`, and
    /// with its condition and default value `u32 x: x > 0 = 1`.
    pub fn local(&self, owner: DefId, body: &hir::Body, local: hir::LocalId) -> String {
        let l = body.local(local);
        let modifier = if l.sync { "sync " } else if l.mutable { "mut " } else { "" };
        // (a condition that a link carries is that of its target)
        let own = l.cond.as_deref().filter(|c| c.derefs == 0).map(|c| &c.cond);
        let declared = match own {
            Some(_) => Some(cond(own)),
            None => self.param_suffix(owner, body, local).or_else(|| self.lambda_param_cond(body, local)),
        };
        format!("{modifier}{} {}{}", self.ty(l.ty), l.name, declared.unwrap_or_default())
    }

    /// The condition and the default value of `local` if it is a parameter of the function `owner`: they are part of
    /// the signature, not of the variable. `None` for other variables and `this`.
    fn param_suffix(&self, owner: DefId, body: &hir::Body, local: hir::LocalId) -> Option<String> {
        let sig = self.typed.fns.get(&owner).or_else(|| self.typed.generic.fns.get(&owner))?;
        let position = body.params.iter().position(|p| *p == local)?;
        let index = position.checked_sub(usize::from(sig.receiver.is_some()))?;
        Some(format!("{}{}", cond(sig.params.get(index)?.cond.as_ref()), self.default(owner, index)))
    }

    /// The condition of `local` if it is a parameter of a lambda in `body` whose function type has one for it, with the
    /// names of the lambda's parameters.
    fn lambda_param_cond(&self, body: &hir::Body, local: hir::LocalId) -> Option<String> {
        let (params, position, ty) = body.exprs.iter().find_map(|e| match &e.kind {
            hir::ExprKind::Lambda { params, .. } => {
                params.iter().position(|p| *p == local).map(|position| (params, position, e.ty))
            }
            _ => None,
        })?;
        let TyKind::Fn(f) = self.typed.types.kind(ty) else { return None };
        let name = |b: &TermBase| match *b {
            TermBase::Arg(i) => params.get(i as usize).map(|p| body.local(*p).name.clone()).unwrap_or_default(),
            TermBase::Global(d) => self.program.def(d).name.clone(),
            TermBase::Var | TermBase::Result => String::new(),
        };
        let condition = f.conds.get(position)?.as_ref()?;
        Some(format!(": {}", condition.render(&name)))
    }
}

/// ` ensure cond` for a function with a postcondition (D214), ` assume cond` if it is checked at run time
/// (D-2026-12-21j).
fn postcondition(sig: &FnSig) -> String {
    let keyword = if sig.postcondition_checked { "assume" } else { "ensure" };
    sig.postcondition.as_ref().map(|c| format!(" {keyword} {}", c.text)).unwrap_or_default()
}

/// `: cond` for a parameter, variable or field with a condition (D86, D148, D240), as written.
fn cond(c: Option<&Condition>) -> String {
    c.map(|c| format!(": {}", c.text)).unwrap_or_default()
}

/// `trait Ord`, `trait Ord: Eq`, `trait IndexMut[K, V]: Index[K, V]` (the supertraits as written in `source`).
pub(super) fn trait_(source: &str, t: &ast::TraitItem) -> String {
    let supers: Vec<String> = t.supertraits.iter().map(|s| source.get(s.span.lo..s.span.hi).unwrap_or("?").to_string()).collect();
    let supers = if supers.is_empty() { String::new() } else { format!(": {}", supers.join(" + ")) };
    format!("trait {}{}{supers}", t.name.name, generics(&t.generics))
}

/// `impl List[T]`, `impl Ord for Point` (types as written in `source`, so with the bounds written in the header).
pub(super) fn impl_(source: &str, imp: &ast::ImplItem) -> String {
    let text = |span: Span| source.get(span.lo..span.hi).unwrap_or("?");
    let self_ty = text(imp.self_ty.span);
    match &imp.trait_ {
        Some(t) => format!("impl {} for {self_ty}", text(t.span)),
        None => format!("impl {self_ty}"),
    }
}

/// `[T: Ord + Clone, U]`, or nothing without type parameters.
fn generics(params: &[ast::GenericParam]) -> String {
    if params.is_empty() {
        return String::new();
    }
    let params: Vec<String> = params
        .iter()
        .map(|p| match p.bounds.as_slice() {
            [] => p.name.name.clone(),
            bounds => format!("{}: {}", p.name.name, bounds.iter().map(path_str).collect::<Vec<_>>().join(" + ")),
        })
        .collect();
    format!("[{}]", params.join(", "))
}

fn modifier(m: ast::DeclModifier) -> &'static str {
    match m {
        ast::DeclModifier::None => "",
        ast::DeclModifier::Mut => "mut ",
        ast::DeclModifier::Sync => "sync ",
    }
}

/// The doc comment of the declaration starting at byte `start` of `source`: the `///` lines directly before it,
/// without the markers (and one space after them). `None` if there are none.
pub(super) fn doc_comment(source: &str, start: usize) -> Option<String> {
    let before = source.get(..start)?;
    let line_start = before.rfind('\n').map_or(0, |i| i + 1);
    if !before[line_start..].trim().is_empty() {
        // the declaration does not start its line (`u32 x, u32 y`)
        return None;
    }
    let mut lines: Vec<&str> = before[..line_start]
        .lines()
        .rev()
        .map(str::trim)
        .take_while(|l| l.starts_with("///"))
        .map(|l| l.trim_start_matches("///"))
        .map(|l| l.strip_prefix(' ').unwrap_or(l))
        .collect();
    lines.reverse();
    (!lines.is_empty()).then(|| lines.join("\n"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn doc_comments_are_the_triple_slash_lines_before_a_declaration() {
        let src = "// plain\n/// Adds.\n///\n///  Twice.\nu32 add() {}\n\n/// gap\n\nu0 f() {}\nu32 x, /// no\nu32 y";
        assert_eq!(doc_comment(src, src.find("u32 add").unwrap()), Some("Adds.\n\n Twice.".into()));
        assert_eq!(doc_comment(src, src.find("u0 f").unwrap()), None);
        assert_eq!(doc_comment(src, 0), None);
        assert_eq!(doc_comment(src, src.find("u32 y").unwrap()), None, "the line before is not a doc comment");
        assert_eq!(doc_comment("  /// x\n  u0 g()", 10), Some("x".into()));
    }
}
