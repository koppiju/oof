//! The type hints (`oof.inlayHints.types.enabled`, on by default): the types that the type checker infers where the
//! source leaves them out, shown where they would be written, so `x := 32` reads `i32 x := 32`. Clicking a hint
//! writes the type there.
//!
//! - A variable declared without a type (`x := e`, `mut x := e`, a `for` variable, a lambda parameter) gets its
//!   type before its name. A `for &x` variable gets the linked type (`for &T x` is the same declaration). The
//!   targets of `a, b := e` and `for (a, b) in ..` get one hint each, which cannot be clicked: unpacking has no
//!   place for types.
//! - A written type that leaves out inferred type arguments (`Map m = for ..`, `Set s = [1, 2]`) gets them after
//!   the type name: `[usize, [char]]`.
//!
//! Where the initializer names the type (`p := Point(1, 2)`, `s := Shape::Circle(1.0)`, `t := Instant::now()`),
//! the variable gets its hint only if `oof.inlayHints.types.whenObvious` is on (off by default, to keep the hints
//! few). Pattern bindings (`if some(x) = ..`, match arms), `catch e` and `lock .. as v` never get one (the pattern or
//! the place shows what they bind; hover shows their types). A long type is cut off with `…` (clicking still writes
//! the whole type, and the tooltip shows it).

use std::collections::HashMap;

use lsp_types::{InlayHint, InlayHintKind, InlayHintLabel, InlayHintTooltip, Position, Range, TextEdit};

use crate::datastructures::ir::ast::{Expr, ExprKind, Type, TypeKind};
use crate::datastructures::span::Span;
use crate::datastructures::symbols::Entity;
use crate::datastructures::types::ty::{TyId, TyKind};

use super::FileView;
use super::declarations::{Declaration, DeclarationKind, declarations};

/// The longest label of a type hint, in characters; longer types are cut off with `…`.
const MAX_LABEL: usize = 30;

impl FileView<'_> {
    /// The type hints of this file that lie in `range`, in source order; `when_obvious`: also for the variables
    /// whose initializer names their type.
    pub(super) fn type_hints(&self, range: Range, when_obvious: bool) -> Vec<InlayHint> {
        let types = self.local_types();
        let module = self.analysis.program.module(self.module);
        let mut hints = Vec::new();
        for d in declarations(&module.ast) {
            let Some(&ty) = types.get(&d.name.span) else { continue };
            match d.ty {
                None => hints.extend(self.inferred_type_hint(&d, ty, when_obvious)),
                Some(written) => self.missing_type_args(written, ty, &mut hints),
            }
        }
        hints.retain(|h| range.start <= h.position && h.position <= range.end);
        hints
    }

    /// The types of the variables declared in this file, by the spans of their names.
    fn local_types(&self) -> HashMap<Span, TyId> {
        let locals = self.table().symbols().filter(|(_, s)| s.module == self.module);
        locals
            .filter_map(|(id, s)| match self.table().entity(id) {
                Entity::Local { owner, local } => {
                    Some((s.name_span, self.typed_body(owner)?.locals[local.0 as usize].ty))
                }
                _ => None,
            })
            .collect()
    }

    /// The hint before the name of the variable `d`, declared without a type, whose type is `ty`; none if the
    /// initializer names the type, unless `when_obvious`.
    fn inferred_type_hint(&self, d: &Declaration, ty: TyId, when_obvious: bool) -> Option<InlayHint> {
        let ty = match (d.kind, self.kind(ty)) {
            (DeclarationKind::ForLink, TyKind::Link { target, .. }) => target,
            _ => ty,
        };
        if !when_obvious && d.init.is_some_and(|init| self.names_type(init, ty)) {
            return None;
        }
        let text = self.writable_ty_text(ty)?;
        let position = self.range(d.name.span)?.start;
        let insertable = d.kind != DeclarationKind::Unpacked;
        let tooltip = match insertable {
            true => format!("inferred type `{text}`: click to write it"),
            false => format!("inferred type `{text}` (the targets of an unpacking take no types)"),
        };
        Some(type_hint(position, &text, insertable.then(|| format!("{text} ")), tooltip, true))
    }

    /// The hints after the generic types in the written type `written` of a variable of type `ty` that leave out
    /// their type arguments (`Map` in `Map m = ..`): the inferred arguments, `[usize, [char]]`.
    fn missing_type_args(&self, written: &Type, ty: TyId, hints: &mut Vec<InlayHint>) {
        match (&written.kind, self.kind(ty)) {
            (TypeKind::Path { path, args }, kind) if args.is_empty() => {
                let Some(name) = path.segments.last() else { return };
                let Some(args) = self.type_args(ty, kind, &name.name) else { return };
                let Some(texts) = args.iter().map(|a| self.writable_ty_text(*a)).collect::<Option<Vec<_>>>() else {
                    return;
                };
                let Some(at) = self.range(written.span) else { return };
                let text = format!("[{}]", texts.join(", "));
                let tooltip = format!("inferred type arguments `{text}`: click to write them");
                hints.push(type_hint(at.end, &text, Some(text.clone()), tooltip, false));
            }
            (TypeKind::Path { args: written, .. }, TyKind::Struct { args, .. } | TyKind::Enum { args, .. })
                if written.len() == args.len() =>
            {
                written.iter().zip(args).for_each(|(w, t)| self.missing_type_args(w, t, hints));
            }
            (TypeKind::Optional(w), TyKind::Optional(t))
            | (TypeKind::Owner { target: w, .. }, TyKind::Owner { target: t, .. })
            | (TypeKind::Link { target: w, .. }, TyKind::Link { target: t, .. })
            | (TypeKind::Buffer(w), TyKind::Buffer(t))
            | (TypeKind::Slice { elem: w, .. }, TyKind::Slice { elem: t, .. })
            | (TypeKind::Array { elem: w, .. }, TyKind::Array { elem: t, .. })
            | (TypeKind::Sync(w), TyKind::Sync { inner: t, .. }) => self.missing_type_args(w, t, hints),
            (TypeKind::Tuple { elems: ws, .. }, TyKind::Tuple(ts)) if ws.len() == ts.len() => {
                ws.iter().zip(ts).for_each(|(w, t)| self.missing_type_args(w, t, hints));
            }
            _ => {}
        }
    }

    /// The type arguments of `ty` (of kind `kind`), written as `name` without them: those of the type alias `name`
    /// if `ty` is shown as that alias, else those of the struct, enum or `ext` type. `None` if there are none.
    fn type_args(&self, ty: TyId, kind: TyKind, name: &str) -> Option<Vec<TyId>> {
        let typed = self.analysis.typed.as_ref()?;
        let args = match (typed.aliases.name_of(&typed.types, self.module, ty), kind) {
            (Some((alias, args)), _) if alias == name => args,
            (_, TyKind::Struct { args, .. } | TyKind::Enum { args, .. } | TyKind::Ext { args, .. }) => args,
            _ => return None,
        };
        (!args.is_empty()).then_some(args)
    }

    /// Whether the initializer `init` names the type `ty`: a call of its constructor (`Point(1, 2)`), of a variant
    /// (`Shape::Circle(1.0)`) or of an associated function (`Map::new()`).
    fn names_type(&self, init: &Expr, ty: TyId) -> bool {
        let ExprKind::Call { callee, .. } = &init.kind else { return false };
        let ExprKind::Path { path, .. } = &callee.kind else { return false };
        let (TyKind::Struct { def, .. } | TyKind::Enum { def, .. }) = self.kind(ty) else { return false };
        let name = &self.analysis.program.def(def).name;
        path.segments.iter().any(|s| s.name == *name)
    }

    /// The source form of `ty` if it can be written: not if the type checker left a part of it open or erroneous
    /// (`{integer}`, `{error}`).
    fn writable_ty_text(&self, ty: TyId) -> Option<String> {
        let text = self.ty_text(ty);
        (!text.is_empty() && !text.contains('{')).then_some(text)
    }

    fn kind(&self, ty: TyId) -> TyKind {
        self.analysis.typed.as_ref().map_or(TyKind::Error, |typed| typed.types.kind(ty).clone())
    }
}

/// A type hint at `position` showing `text` (cut off if long), writing `insert` there when clicked (if given).
/// `before_name`: the hint precedes a name, so a space separates them.
fn type_hint(position: Position, text: &str, insert: Option<String>, tooltip: String, before_name: bool) -> InlayHint {
    InlayHint {
        position,
        label: InlayHintLabel::String(shorten(text)),
        kind: Some(InlayHintKind::TYPE),
        text_edits: insert.map(|new_text| vec![TextEdit { range: Range::new(position, position), new_text }]),
        tooltip: Some(InlayHintTooltip::String(tooltip)),
        padding_left: None,
        padding_right: before_name.then_some(true),
        data: None,
    }
}

/// `text`, cut off to [`MAX_LABEL`] characters with `…` at the end if it is longer.
fn shorten(text: &str) -> String {
    if text.chars().count() <= MAX_LABEL {
        return text.to_string();
    }
    let mut short: String = text.chars().take(MAX_LABEL - 1).collect();
    short.push('…');
    short
}

#[cfg(test)]
mod tests {
    use super::{MAX_LABEL, shorten};

    #[test]
    fn long_labels_are_cut_off() {
        assert_eq!(shorten("Map[usize, [char]]"), "Map[usize, [char]]");
        let long = "Map[usize, Map[[char], ?&Vec3[f64]]]";
        let short = shorten(long);
        assert_eq!(short.chars().count(), MAX_LABEL);
        assert_eq!(short, "Map[usize, Map[[char], ?&Vec3…");
        assert_eq!(shorten(&"é".repeat(40)).chars().count(), MAX_LABEL, "cut at characters, not bytes");
    }
}
