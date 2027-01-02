//! Associated constants (D201) as hover and completion present them: a constant of a generic impl is shown for the
//! type it is named through (`u8 MAX = 255` for `u8::MAX`, declared `T MAX = max_value[T]()` in `impl[T: int] T`),
//! with its value where the type checker folds it.

use crate::datastructures::ir::hir::{self, ExprId, ExprKind};
use crate::datastructures::span::Span;
use crate::datastructures::symbols::SymbolId;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{FloatTy, TyKind};
use crate::passes::type_checker::{ConstantInstance, QueryScope, assoc_constant_instance};

use super::FileView;

/// An associated constant as shown for one type it is named through.
pub(super) struct ConstantView {
    /// the declaration for that type: `u8 MAX = 255`
    pub declaration: String,
    /// the type the constant is named through: `u8`
    pub owner: String,
}

impl ConstantView {
    /// What the constant is, in markdown: "*associated constant* of `u8`".
    pub fn kind_text(&self) -> String {
        format!("*associated constant* of `{}`", self.owner)
    }
}

impl FileView<'_> {
    /// The associated constant `def` (symbol `id`) named through the primitive type `through` (`u8` in `u8::`), or
    /// through the type of its impl if `through` is `None` (`Point::`).
    pub(super) fn constant_view(&self, id: SymbolId, def: DefId, through: Option<&str>) -> ConstantView {
        let typed = self.analysis.typed.as_ref();
        let scope = QueryScope { module: self.module, owner: None };
        let instance = typed.and_then(|t| assoc_constant_instance(&self.analysis.program, t, scope, def, through));
        let owner = through.map_or_else(|| self.impl_owner(id), str::to_string);
        ConstantView { declaration: self.constant_declaration(id, def, instance.as_ref()), owner }
    }

    /// The associated constant `def` (symbol `id`) as named by the use whose name spans `name`: with
    /// the type and the value of that use in the checked body, owned by the type written before `::`. `None` if no
    /// checked expression or pattern there uses the constant (its declaration, a use in code that was not checked).
    pub(super) fn constant_use_view(&self, id: SymbolId, def: DefId, name: Span) -> Option<ConstantView> {
        let body = self.body_at(name.lo)?;
        let contains = |span: Span| span.lo <= name.lo && name.hi <= span.hi;
        if let Some(c) = body.body.pattern_constants.iter().find(|c| c.def == def && contains(c.span)) {
            return Some(self.constant_named_at(id, def, (c.span, name), &ConstantInstance { ty: c.ty, value: c.value }));
        }
        let folded = |e: ExprId| body.body.folded_constants.iter().any(|(f, c)| *f == e && *c == def);
        let uses = body.body.written_exprs().filter(|(id, e)| {
            let names = matches!(e.kind, ExprKind::Call { callee, .. } if callee == def) || folded(*id);
            names && contains(e.span)
        });
        let (_, e) = uses.min_by_key(|(_, e)| e.span.hi - e.span.lo)?;
        let value = match &e.kind {
            ExprKind::Lit(lit) => Some(*lit),
            _ => None,
        };
        Some(self.constant_named_at(id, def, (e.span, name), &ConstantInstance { ty: e.ty, value }))
    }

    /// The constant `def` (symbol `id`) as its instance `instance`, named by the path at `path`, whose last segment is at
    /// `name`.
    fn constant_named_at(
        &self,
        id: SymbolId,
        def: DefId,
        (path, name): (Span, Span),
        instance: &ConstantInstance,
    ) -> ConstantView {
        let source = &self.analysis.program.module(self.module).source;
        let qualifier = source.get(path.lo..name.lo).unwrap_or_default().trim_end().trim_end_matches("::").trim();
        let owner = match qualifier {
            "" | "Self" => self.impl_owner(id),
            written => written.to_string(),
        };
        ConstantView { declaration: self.constant_declaration(id, def, Some(instance)), owner }
    }

    /// `u8 MAX = 255`: the constant `def` (symbol `id`) as an instance of it has it. A constant that is not folded
    /// shows its declaration if the instance has the declared type (`Point ORIGIN = Point(0, 0)`), otherwise its
    /// type and name.
    fn constant_declaration(&self, id: SymbolId, def: DefId, instance: Option<&ConstantInstance>) -> String {
        let name = &self.table().symbol(id).name;
        let typed = self.analysis.typed.as_ref();
        let declared = typed.and_then(|t| t.fns.get(&def).or_else(|| t.generic.fns.get(&def))).map(|s| s.ret);
        match instance {
            Some(ConstantInstance { ty, value: Some(lit) }) => {
                let kind = typed.map(|t| t.types.kind(*ty).clone()).unwrap_or(TyKind::Error);
                format!("{} {name} = {}", self.ty_text(*ty), literal_text(lit, &kind))
            }
            Some(ConstantInstance { ty, value: None }) if Some(*ty) != declared => format!("{} {name}", self.ty_text(*ty)),
            _ => self.signature(id),
        }
    }

    /// The self type of the impl that declares the constant `id`, as written in its header (`Point` of
    /// `impl Point`).
    fn impl_owner(&self, id: SymbolId) -> String {
        let parent = self.table().symbol(id).parent.map(|p| self.table().symbol(p).name.as_str());
        let header = parent.unwrap_or_default();
        header.strip_prefix("impl ").unwrap_or(header).to_string()
    }
}

/// The source form of the literal `lit` of a value of type `ty`: `255`, `-128`, `3.4028235e38`, `'a'`, `true`.
fn literal_text(lit: &hir::Lit, ty: &TyKind) -> String {
    match (lit, ty) {
        (hir::Lit::Int(v), TyKind::Int(it)) if it.is_signed() => (*v as i128).to_string(),
        (hir::Lit::Int(v), _) => v.to_string(),
        (hir::Lit::Float(v), TyKind::Float(FloatTy::F32)) => format!("{:?}", *v as f32),
        (hir::Lit::Float(v), _) => format!("{v:?}"),
        (hir::Lit::Bool(b), _) => b.to_string(),
        (hir::Lit::Char(c), _) => format!("'{}'", (*c as char).escape_default()),
        (hir::Lit::Unit, _) => "()".to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::types::ty::IntTy;

    #[test]
    fn literals_are_shown_in_source_form() {
        assert_eq!(literal_text(&hir::Lit::Int(255), &TyKind::Int(IntTy::U8)), "255");
        assert_eq!(literal_text(&hir::Lit::Int(-128i128 as u128), &TyKind::Int(IntTy::I8)), "-128");
        assert_eq!(literal_text(&hir::Lit::Float(f32::MAX as f64), &TyKind::Float(FloatTy::F32)), "3.4028235e38");
        assert_eq!(literal_text(&hir::Lit::Float(0.5), &TyKind::Float(FloatTy::F64)), "0.5");
        assert_eq!(literal_text(&hir::Lit::Char(b'\n'), &TyKind::Char), "'\\n'");
        assert_eq!(literal_text(&hir::Lit::Bool(true), &TyKind::Bool), "true");
    }
}
