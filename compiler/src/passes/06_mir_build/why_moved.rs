//! Why the values of a type are moved, for errors about moved values: a struct or enum without an attribute is copied if it
//! can be, so a single field decides over it.

use super::TyCx;
use crate::datastructures::types::copying::{Copying, WhyMoved};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

/// A field of a struct or a payload of an enum.
struct Member {
    /// "field `name`", "the payload of `Some`"
    desc: String,
    /// the field or the variant
    def: DefId,
    ty: TyId,
}

impl TyCx<'_> {
    /// `d` with the reason why values of the type `ty` are moved, where the declaration does not make it obvious: it is a
    /// struct or enum declared `@affine`, or a single one of its fields prevents that it is copied. The types of the library
    /// are not explained: their fields are private.
    pub(super) fn explain_move(&self, d: Diag, ty: TyId) -> Diag {
        let (def, copying) = match self.kind(ty) {
            // a tuple has no declaration to point at; its type shows its elements, of which one may need the explanation
            TyKind::Struct { def, .. } if self.typed.structs.get(def).is_some_and(|s| s.is_tuple) => {
                let moved: Vec<TyId> = self.struct_def_fields(*def).into_iter().filter(|t| !self.is_copy(*t)).collect();
                return match moved[..] {
                    [only] => self.explain_move(d, only),
                    _ => d,
                };
            }
            TyKind::Struct { def, .. } => (*def, self.typed.structs.get(def).map(|s| &s.copying)),
            TyKind::Enum { def, .. } => (*def, self.typed.enums.get(def).map(|e| &e.copying)),
            TyKind::Optional(t) | TyKind::Array { elem: t, .. } => return self.explain_move(d, *t),
            _ => return d,
        };
        let decl = self.program.def(def);
        if self.program.module(decl.module).is_library() {
            return d;
        }
        let name = &decl.name;
        let members = self.members(def);
        let moved: Vec<usize> = match copying {
            Some(Copying::Never(WhyMoved::Affine)) => {
                return d.label(decl.module, decl.span, format!("`{name}` is declared `@affine`: its values are never copied"));
            }
            Some(Copying::Never(WhyMoved::Members(moved))) => moved.clone(),
            // an instance for a type argument that is no copy type
            Some(Copying::Where(_)) => (0..members.len()).filter(|i| !self.copied_silently(members[*i].ty)).collect(),
            _ => return d,
        };
        let [only] = moved[..] else { return d };
        let Some(Member { desc, def: member, ty }) = members.get(only) else { return d };
        let ty_str = self.ty_str(*ty);
        let at = self.program.def(*member);
        if self.is_copy(*ty) {
            return d
                .label(at.module, at.span, format!("{desc} has the type `{ty_str}`, which {}", self.handle_text(*ty)))
                .note(format!("a type with such a field is only copied if it is declared `@copy`, so `{name}` is moved"));
        }
        if members.len() == 1 {
            return d;
        }
        d.label(at.module, at.span, format!("`{name}` is only moved because of {desc}: `{ty_str}` is not a copy type"))
    }

    /// What keeps the copy type `ty`, or a part of it, from being copied silently, as the end of "a type which ...".
    fn handle_text(&self, ty: TyId) -> &'static str {
        match self.kind(ty) {
            TyKind::Raw { .. } => "is a raw pointer",
            TyKind::Link { .. } | TyKind::Slice { .. } => "gives write access",
            _ => "gives write access or stores a raw pointer",
        }
    }

    /// The fields of the struct, or the payloads of all variants of the enum, `def`.
    fn members(&self, def: DefId) -> Vec<Member> {
        if let Some(s) = self.typed.structs.get(&def) {
            return s.fields.iter().map(|f| Member { desc: format!("field `{}`", f.name), def: f.def, ty: f.ty }).collect();
        }
        let variants = self.typed.enums.get(&def).into_iter().flat_map(|e| &e.variants);
        let payloads = variants.flat_map(|v| {
            v.fields.iter().map(|ty| Member { desc: format!("the payload of `{}`", v.name), def: v.def, ty: *ty })
        });
        payloads.collect()
    }
}
