//! Why the values of a type are moved, for errors about moved values and unmet `Copy` bounds: a struct or enum without an
//! attribute is copied if it can be, so a single field decides over it.

use crate::datastructures::span::Span;
use crate::datastructures::types::copying::{Copying, WhyMoved};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::{EnumSig, StructSig};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;

/// How many types, each a field of the one before, are explained.
const MAX_DEPTH: usize = 3;

/// The types of a program, during type checking (which still infers them) or afterwards.
pub(crate) trait MoveWorld {
    fn program(&self) -> &Program;
    fn struct_sig(&self, def: DefId) -> Option<&StructSig>;
    fn enum_sig(&self, def: DefId) -> Option<&EnumSig>;
    fn kind_of(&mut self, ty: TyId) -> TyKind;
    /// the type `ty` of a member of a type with the arguments `args`
    fn member_ty(&mut self, ty: TyId, args: &[TyId]) -> TyId;
    fn is_copy(&mut self, ty: TyId) -> bool;
    /// whether a struct with a member of the type can be an inferred copy type
    fn copied_silently(&mut self, ty: TyId) -> bool;
    fn ty_text(&mut self, ty: TyId) -> String;
}

/// A field of a struct or a payload of an enum.
struct Member {
    /// "field `name`", "the payload of `Some`"
    desc: String,
    /// the field or the variant
    def: DefId,
    ty: TyId,
}

/// `d` with the reason why values of the type `ty` are moved, where the declaration does not make it obvious: it is a struct
/// or enum declared `@affine`, or a single one of its fields prevents that it is copied. The types of the library are not
/// explained: their fields are private.
pub(crate) fn explain_move(w: &mut impl MoveWorld, mut d: Diag, mut ty: TyId) -> Diag {
    for _ in 0..MAX_DEPTH {
        let (explained, member) = explain_type(w, d, ty);
        d = explained;
        let Some(member) = member else { break };
        ty = member;
    }
    d
}

/// Explains `ty`, and returns the type of the member that is the reason, if that may need an explanation, too.
fn explain_type(w: &mut impl MoveWorld, d: Diag, ty: TyId) -> (Diag, Option<TyId>) {
    let (def, args) = match w.kind_of(ty) {
        // a tuple has no declaration to point at; its type shows its elements, of which one may need the explanation
        TyKind::Tuple(elems) => return (d, only_moved(w, elems.to_vec())),
        TyKind::Struct { def, .. } if w.struct_sig(def).is_some_and(|s| s.is_tuple) => {
            let elems = members(w, def).into_iter().map(|m| m.ty).collect();
            return (d, only_moved(w, elems));
        }
        TyKind::Struct { def, args } | TyKind::Enum { def, args } => (def, args),
        TyKind::Optional(t) | TyKind::Array { elem: t, .. } => return (d, Some(t)),
        _ => return (d, None),
    };
    let (module, span, name) = place(w, def);
    if w.program().module(module).is_library() {
        return (d, None);
    }
    let members = members(w, def);
    let copying = w.struct_sig(def).map(|s| &s.copying).or_else(|| w.enum_sig(def).map(|e| &e.copying)).cloned();
    let moved: Vec<usize> = match copying {
        Some(Copying::Never(WhyMoved::Affine)) => {
            return (d.label(module, span, format!("`{name}` is declared `@affine`: its values are never copied")), None);
        }
        Some(Copying::Never(WhyMoved::Members(moved))) => moved,
        // moved for these type arguments
        Some(Copying::Where(_)) => (0..members.len())
            .filter(|i| {
                let ty = w.member_ty(members[*i].ty, &args);
                !w.copied_silently(ty)
            })
            .collect(),
        _ => return (d, None),
    };
    let [only] = moved[..] else { return (d, None) };
    let Some(Member { desc, def: member, ty }) = members.get(only) else { return (d, None) };
    let ty = w.member_ty(*ty, &args);
    let text = w.ty_text(ty);
    let (module, span, _) = place(w, *member);
    if w.is_copy(ty) {
        let handle = handle_text(&w.kind_of(ty));
        return (
            d.label(module, span, format!("{desc} has the type `{text}`, which {handle}"))
                .note(format!("a type with such a field is only copied if it is declared `@copy`, so `{name}` is moved")),
            None,
        );
    }
    let label = match members.len() {
        1 => format!("`{name}` is moved because {desc} is: `{text}` is not a copy type"),
        _ => format!("`{name}` is only moved because of {desc}: `{text}` is not a copy type"),
    };
    (d.label(module, span, label), Some(ty))
}

/// The only type of `elems` whose values are moved.
fn only_moved(w: &mut impl MoveWorld, elems: Vec<TyId>) -> Option<TyId> {
    let moved: Vec<TyId> = elems.into_iter().filter(|t| !w.is_copy(*t)).collect();
    match moved[..] {
        [only] => Some(only),
        _ => None,
    }
}

/// Where `def` is declared, and its name.
fn place(w: &impl MoveWorld, def: DefId) -> (ModuleId, Span, String) {
    let decl = w.program().def(def);
    (decl.module, decl.span, decl.name.clone())
}

/// What keeps a copy type of this kind, or a part of it, from being copied silently, as the end of "a type which ...".
fn handle_text(kind: &TyKind) -> &'static str {
    match kind {
        TyKind::Raw { .. } => "is a raw pointer",
        TyKind::Link { .. } | TyKind::Slice { .. } => "gives write access",
        _ => "gives write access or stores a raw pointer",
    }
}

/// The fields of the struct, or the payloads of all variants of the enum, `def`.
fn members(w: &impl MoveWorld, def: DefId) -> Vec<Member> {
    if let Some(s) = w.struct_sig(def) {
        return s.fields.iter().map(|f| Member { desc: format!("field `{}`", f.name), def: f.def, ty: f.ty }).collect();
    }
    let variants = w.enum_sig(def).into_iter().flat_map(|e| &e.variants);
    let payloads = variants
        .flat_map(|v| v.fields.iter().map(|ty| Member { desc: format!("the payload of `{}`", v.name), def: v.def, ty: *ty }));
    payloads.collect()
}
