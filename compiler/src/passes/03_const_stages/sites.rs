//! The expressions that compile-time evaluation computes (*sites*), found in the syntax trees of the program's own
//! modules: the array lengths, repetition counts and values given for const parameters that call a function, the
//! initializers of immutable integer or `char` globals that call one, those of `u1` globals that the type checker does
//! not compute itself (`plain`), every initializer of a global declared `@const`, and the static assertions
//! `assert(cond)`. Constant expressions without calls stay with the type checker, which folds them itself.

use super::plain::is_plain_truth;
use super::units::{Refs, Units, has_call, idents};
use crate::datastructures::ir::ast::{self, Item, ItemKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::passes::parser::{ConstPosition, const_exprs};
use crate::passes::resolver::{ModuleData, Program};
use crate::utils::diag::Diag;

/// The index of a site in the list [`collect`] returns.
pub(super) type SiteId = usize;

/// How the value of a site is used, which decides the type it is computed in.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum SiteKind {
    /// an array length or repetition count
    Length,
    /// a value given for a const parameter
    ConstArg,
    /// the initializer of the global `name`, of the scalar type `ty`
    Global { name: String, ty: Scalar, required: bool },
    /// a static assertion
    Assert,
}

/// An integer type, `char` or `u1`, as a global's type is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct Scalar {
    pub(super) bytes: usize,
    pub(super) signed: bool,
    /// the type is `u1`
    truth: bool,
}

impl Scalar {
    pub(super) const U1: Scalar = Scalar { bytes: 1, signed: false, truth: true };

    /// The type `ty`, if it is written as the name of a scalar type.
    pub(super) fn written(ty: &ast::Type) -> Option<Scalar> {
        match &ty.kind {
            ast::TypeKind::Path { path, args } if path.segments.len() == 1 && args.is_empty() => {
                Scalar::named(&path.segments[0].name)
            }
            _ => None,
        }
    }

    /// The type named `name` if it is an integer type, `char` or `u1` (`usize` and `isize` have 8 bytes on every target
    /// the compiler builds for).
    fn named(name: &str) -> Option<Scalar> {
        let (signed, bits) = match name {
            "u1" => return Some(Scalar::U1),
            "char" => (false, "8"),
            "usize" | "isize" => (name == "isize", "64"),
            _ => (name.starts_with('i'), name.strip_prefix(['i', 'u'])?),
        };
        let bytes = match bits {
            "8" => 1,
            "16" => 2,
            "32" => 4,
            "64" => 8,
            _ => return None,
        };
        Some(Scalar { bytes, signed, truth: false })
    }

    /// The value of the little-endian `bytes` of this type.
    pub(super) fn decode(self, bytes: &[u8]) -> i128 {
        let mut word = [0u8; 16];
        let n = self.bytes.min(bytes.len());
        word[..n].copy_from_slice(&bytes[..n]);
        let v = u128::from_le_bytes(word);
        let shift = 128 - 8 * self.bytes as u32;
        if self.signed { ((v << shift) as i128) >> shift } else { v as i128 }
    }
}

/// An expression computed at compile time.
#[derive(Debug, Clone)]
pub(super) struct Site {
    pub(super) module: ModuleId,
    /// the expression (the condition of an assertion)
    pub(super) span: Span,
    pub(super) kind: SiteKind,
    /// the unit whose text contains it (none for an assertion)
    pub(super) owner: Option<usize>,
    /// the identifiers in the expression
    pub(super) idents: Vec<String>,
    /// what the expression refers to
    pub(super) refs: Refs,
}

impl Site {
    /// Whether the program is rejected if the site cannot be computed: everything but the initializer of a global
    /// without `@const`, which then runs at run time.
    pub(super) fn required(&self) -> bool {
        !matches!(self.kind, SiteKind::Global { required: false, .. })
    }

    /// The text of the function `name` that computes the site's value, before and after the copy of its expression:
    /// a length or const argument is computed as an `i64`, a global's value in the global's type.
    pub(super) fn function_around(&self, program: &Program, name: &str) -> (String, &'static str) {
        match &self.kind {
            SiteKind::Length | SiteKind::ConstArg => (format!("\ni64 {name}() {{ ("), ") as i64 }\n"),
            SiteKind::Global { .. } => (format!("\n{} {name}() {{ ", self.global_type_text(program)), " }\n"),
            SiteKind::Assert => (format!("\nu1 {name}() {{ "), " }\n"),
        }
    }

    /// The written type of the global whose initializer the site is.
    fn global_type_text(&self, program: &Program) -> String {
        let src = &program.module(self.module).source;
        let global = program.module(self.module).ast.items.iter().find_map(|i| match &i.kind {
            ItemKind::Static(s) if s.value.span == self.span => Some(s),
            _ => None,
        });
        global.map_or_else(|| "i64".to_string(), |s| src[s.ty.span.lo..s.ty.span.hi].to_string())
    }

    /// The value of the result bytes of the site's function.
    pub(super) fn decode(&self, bytes: &[u8]) -> i128 {
        match &self.kind {
            SiteKind::Length | SiteKind::ConstArg => Scalar { bytes: 8, signed: true, truth: false }.decode(bytes),
            SiteKind::Global { ty, .. } => ty.decode(bytes),
            SiteKind::Assert => Scalar::U1.decode(bytes),
        }
    }
}

/// The sites of the program's own modules, in source order, and the errors about globals declared `@const` whose
/// type compile-time evaluation does not compute.
pub(super) fn collect(program: &Program, units: &Units) -> (Vec<Site>, Vec<Diag>) {
    let (mut sites, mut diags) = (Vec::new(), Vec::new());
    for m in program.modules.iter().filter(|m| !m.is_library()) {
        let site = |span: Span, kind: SiteKind| Site {
            module: m.id,
            span,
            owner: if kind == SiteKind::Assert { None } else { units.owner(m.id, span) },
            kind,
            idents: idents(&m.source, span),
            refs: units.refs(program, m.id, span),
        };
        for (position, e) in const_exprs(&m.ast) {
            if !has_call(&m.source, e.span) {
                continue;
            }
            let kind = if position == ConstPosition::ConstArg { SiteKind::ConstArg } else { SiteKind::Length };
            let s = site(e.span, kind);
            // a length computed from the item's const parameters is the type checker's (D164)
            let generic = s.owner.is_some_and(|o| s.idents.iter().any(|n| units.units[o].generics.contains(n)));
            if !generic {
                sites.push(s);
            }
        }
        for item in &m.ast.items {
            match global_site(program, m, item) {
                Ok(Some((span, kind))) => sites.push(site(span, kind)),
                Ok(None) => {}
                Err(d) => diags.push(Diag { module: m.id, ..d }),
            }
        }
        sites.extend(m.ast.asserts.iter().map(|a| site(a.cond.span, SiteKind::Assert)));
    }
    (sites, diags)
}

/// The site of the initializer of `item` if it is a global that compile-time evaluation computes, or the error that
/// its type cannot be computed (for a global declared `@const`; the module of the error is filled in by the caller).
fn global_site(program: &Program, m: &ModuleData, item: &Item) -> Result<Option<(Span, SiteKind)>, Diag> {
    let ItemKind::Static(s) = &item.kind else { return Ok(None) };
    let required = item.attrs.iter().find(|a| a.name.name == "const");
    let constant = s.modifier == ast::DeclModifier::None && !item.attrs.iter().any(|a| a.name.name == "tls");
    let scalar = Scalar::written(&s.ty);
    let computed = |ty: Scalar| match ty {
        Scalar::U1 => !is_plain_truth(program, m.id, &s.value),
        _ => has_call(&m.source, s.value.span),
    };
    let name = s.name.name.clone();
    match (required, constant, scalar) {
        (Some(attr), false, _) => Err(super::report::mutable_const(attr.span, s)),
        (Some(attr), true, None) => Err(super::report::unsupported_const_type(attr.span, s)),
        (Some(_), true, Some(ty)) => Ok(Some((s.value.span, SiteKind::Global { name, ty, required: true }))),
        (None, true, Some(ty)) if computed(ty) => {
            Ok(Some((s.value.span, SiteKind::Global { name, ty, required: false })))
        }
        _ => Ok(None),
    }
}

#[cfg(test)]
mod tests {
    use super::Scalar;

    #[test]
    fn scalars_are_decoded_with_their_sign() {
        let i8_ = Scalar::named("i8").unwrap();
        assert_eq!(i8_.decode(&[0xff]), -1);
        assert_eq!(Scalar::named("u8").unwrap().decode(&[0xff]), 255);
        assert_eq!(Scalar::named("u64").unwrap().decode(&u64::MAX.to_le_bytes()), u64::MAX as i128);
        assert_eq!(Scalar::named("char").unwrap(), Scalar { bytes: 1, signed: false, truth: false });
        assert_eq!(Scalar::named("u1").unwrap().decode(&[1]), 1);
        assert!(Scalar::named("f64").is_none() && Scalar::named("u0").is_none());
    }
}
