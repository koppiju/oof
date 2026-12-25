//! The DWARF types of oof types, named as the program writes them (`[u32]`, `?Point`, `List[char]`), with the layout
//! of their C representation (`layout.rs`): what a debugger needs to show a value, and what the pretty printers
//! (`src/runtime/debug/`) recognize a value by.
//!
//! | oof type | DWARF type |
//! |---|---|
//! | integers, floats, `u1`, `char` | base type of the oof name |
//! | struct | structure with the fields by name |
//! | enum | structure: `tag` (an enumeration of the variant names) and, if a variant has a payload, the union `u` with a member per such variant (named like it: a structure of its fields) |
//! | `[T]`, `[]T` | structure `data`/`len`/`cap`, `ptr`/`len`, with `data`/`ptr` pointing to `T` |
//! | `?T` | structure `some`/`val`, or, where `none` is a null pointer, a typedef `?T` of the representation of `T` |
//! | `#T`, `*T`, thin `&T` | pointer to `T`, named like the type; a counted `&T` is a structure `ptr`/`root` |
//! | results | structure `err`/`val`/`e` |
//! | `[T; N]` | array of `N` elements (a typedef of the oof name) |

use std::collections::HashMap;

use super::{DebugInfo, Md, md_string};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::VariantSig;
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind};
use crate::passes::c_parts::{Cx, OptRepr};
use crate::passes::llvm::Ll;
use crate::passes::llvm::layout::Layouts;

/// The DWARF types made so far, by oof type (`None`: the type has no value).
#[derive(Debug, Default)]
pub(crate) struct DiTypes {
    by_ty: HashMap<TyId, Option<Md>>,
}

impl Ll<'_, '_> {
    /// The DWARF type of `ty` (`None` without debug information or for a type without a value).
    pub(crate) fn di_type(&mut self, ty: TyId) -> Option<Md> {
        let Ll { cx, layouts, debug, .. } = self;
        Builder { d: debug.as_mut()?, layouts, cx }.ty(ty)
    }
}

/// Makes the DWARF types of oof types.
struct Builder<'x, 'a> {
    d: &'x mut DebugInfo,
    layouts: &'x mut Layouts,
    cx: &'x Cx<'a>,
}

/// A member of a DWARF structure: its name, type and offset in bytes.
type Member = (String, Option<Md>, u64);

impl Builder<'_, '_> {
    fn ty(&mut self, ty: TyId) -> Option<Md> {
        if let Some(md) = self.d.types.by_ty.get(&ty) {
            return md.clone();
        }
        if self.cx.is_zst(ty) {
            self.d.types.by_ty.insert(ty, None);
            return None;
        }
        // reserved first, so that a type that refers to itself (through a pointer) finds it
        let md = self.d.reserve();
        self.d.types.by_ty.insert(ty, Some(md.clone()));
        let text = self.describe(ty, &md);
        self.d.set(&md, text);
        Some(md)
    }

    /// The text of the node `md` describing `ty`.
    fn describe(&mut self, ty: TyId, md: &Md) -> String {
        let name = self.cx.ty_text(ty);
        // at most `Layout::MAX_SIZE` bytes, so the bits fit
        let bits = self.layouts.repr(self.cx, ty).layout().size * 8;
        match self.cx.kind(ty).clone() {
            TyKind::Bool => base(&name, 8, "DW_ATE_boolean"),
            TyKind::Char => base(&name, 8, "DW_ATE_unsigned_char"),
            TyKind::Int(i) => base(&name, bits, if i.is_signed() { "DW_ATE_signed" } else { "DW_ATE_unsigned" }),
            TyKind::Float(FloatTy::F32 | FloatTy::F64) | TyKind::FloatVar(_) => base(&name, bits, "DW_ATE_float"),
            TyKind::EnumSet(_) => base(&name, bits, "DW_ATE_unsigned"),
            TyKind::IntVar(_) | TyKind::Param { .. } | TyKind::ConstValue(_) | TyKind::ConstExpr { .. } | TyKind::Error => base(&name, bits, "DW_ATE_signed"),
            TyKind::Owner { target, .. } | TyKind::Raw { target, .. } => {
                let target = self.ty(target);
                self.named_pointer(&name, target)
            }
            TyKind::Link { target, .. } if self.cx.is_thin_link(ty) => {
                let target = self.ty(target);
                self.named_pointer(&name, target)
            }
            TyKind::Link { target, .. } => {
                let (ptr, root) = (self.element_pointer(target), self.void_ptr());
                let members = self.members(ty, [("ptr", Some(ptr)), ("root", Some(root))]);
                structure(&name, bits, &members, self.d, md)
            }
            TyKind::Fn(_) => {
                let signature = self.d.node("!DISubroutineType(types: !{null})");
                self.named_pointer(&name, Some(signature))
            }
            TyKind::Future(_) => self.named_pointer(&name, None),
            TyKind::Slice { elem, .. } => {
                let ptr = self.element_pointer(elem);
                let (root, len) = (self.void_ptr(), self.usize());
                let members = self.members(ty, [("ptr", Some(ptr)), ("root", Some(root)), ("len", Some(len))]);
                structure(&name, bits, &members, self.d, md)
            }
            TyKind::Buffer(elem) => {
                let data = self.element_pointer(elem);
                let len = self.usize();
                let members = self.members(ty, [("data", Some(data)), ("len", Some(len.clone())), ("cap", Some(len))]);
                structure(&name, bits, &members, self.d, md)
            }
            TyKind::Sync { inner, .. } => typedef(&name, self.ty(inner)),
            TyKind::Optional(inner) => match self.cx.opt_repr(inner) {
                OptRepr::Ptr | OptRepr::Fat => typedef(&name, self.ty(inner)),
                OptRepr::Tagged => {
                    let (some, val) = (self.u1(), self.ty(inner));
                    let members = self.members(ty, [("some", Some(some)), ("val", val)]);
                    structure(&name, bits, &members, self.d, md)
                }
            },
            TyKind::Struct { def, .. } => {
                let fields = self.cx.typed.structs.get(&def).map(|s| s.fields.clone()).unwrap_or_default();
                let mut members = Vec::new();
                for (i, field) in fields.iter().enumerate() {
                    if let Some(offset) = self.layouts.member(self.cx, ty, &format!("f{i}")) {
                        members.push((field.name.clone(), self.ty(field.ty), offset));
                    }
                }
                structure(&name, bits, &members, self.d, md)
            }
            TyKind::Array { elem, len } => match (self.ty(elem), len.value()) {
                (Some(elem), len) if len > 0 => {
                    let array = self.d.node(format!(
                        "!DICompositeType(tag: DW_TAG_array_type, baseType: {elem}, size: {bits}, \
                         elements: !{{!DISubrange(count: {len})}})"
                    ));
                    typedef(&name, Some(array))
                }
                _ => structure(&name, bits, &[], self.d, md),
            },
            TyKind::Enum { def, .. } => self.enumeration(ty, def, &name, bits, md),
            TyKind::Result { ok, err } => {
                let (word, val) = (self.u32(), self.ty(ok));
                let carried = self.cx.typed.types.error_word(err).is_none().then(|| self.ty(err)).flatten();
                let members = self.members(ty, [("err", Some(word)), ("val", val), ("e", carried)]);
                structure(&name, bits, &members, self.d, md)
            }
            TyKind::Unit | TyKind::Never | TyKind::Ext { .. } | TyKind::Tuple(_) => {
                base(&name, bits.max(8), "DW_ATE_unsigned")
            }
        }
    }

    /// The members of the aggregate `ty` among `named` (C member, type) that it has, at their offsets.
    fn members<const N: usize>(&mut self, ty: TyId, named: [(&str, Option<Md>); N]) -> Vec<Member> {
        named
            .into_iter()
            .filter_map(|(name, md)| Some((name.to_string(), md, self.layouts.member(self.cx, ty, name)?)))
            .collect()
    }

    /// An enum: the structure of the tag and the union of the payloads.
    fn enumeration(&mut self, ty: TyId, def: DefId, name: &str, bits: u64, md: &Md) -> String {
        let Some(sig) = self.cx.typed.enums.get(&def).cloned() else { return structure(name, bits, &[], self.d, md) };
        let repr = self.ty(sig.repr);
        let repr_bits = self.layouts.repr(self.cx, sig.repr).layout().size * 8;
        let enumerator =
            |v: &VariantSig| format!("!DIEnumerator(name: {}, value: {})", md_string(&v.name), v.discriminant);
        let enumerators: Vec<String> = sig.variants.iter().map(enumerator).collect();
        let base_type = repr.map(|r| format!("baseType: {r}, ")).unwrap_or_default();
        let tag = self.d.node(format!(
            "!DICompositeType(tag: DW_TAG_enumeration_type, name: {}, {base_type}size: {repr_bits}, elements: !{{{}}})",
            md_string(&format!("{name}::<variant>")),
            enumerators.join(", ")
        ));
        let mut members: Vec<Member> = vec![("tag".to_string(), Some(tag), 0)];
        // the payload of every variant that has one, at its offset in the union
        let mut variants = Vec::new();
        for (vi, v) in sig.variants.iter().enumerate() {
            let mut fields = Vec::new();
            for (fi, f) in v.fields.iter().enumerate() {
                if let Some(offset) = self.layouts.member(self.cx, ty, &format!("u.v{vi}.f{fi}")) {
                    let field_name = v.field_names.get(fi).cloned().unwrap_or_else(|| fi.to_string());
                    fields.push((field_name, self.ty(*f), offset));
                }
            }
            if !fields.is_empty() {
                variants.push((v.name.clone(), fields));
            }
        }
        let Some(union_offset) = variants.iter().filter_map(|(_, fields)| fields.first().map(|f| f.2)).min() else {
            return structure(name, bits, &members, self.d, md);
        };
        let union_md = self.d.reserve();
        let union_bits = bits - union_offset * 8;
        let mut cases = Vec::new();
        for (variant, fields) in variants {
            let relative: Vec<Member> = fields.into_iter().map(|(n, t, o)| (n, t, o - union_offset)).collect();
            let payload_md = self.d.reserve();
            let payload = structure(&format!("{name}::{variant}"), union_bits, &relative, self.d, &payload_md);
            self.d.set(&payload_md, payload);
            cases.push((variant, Some(payload_md), 0));
        }
        let union = composite("DW_TAG_union_type", "", union_bits, &cases, self.d, &union_md);
        self.d.set(&union_md, union);
        members.push(("u".to_string(), Some(union_md), union_offset));
        structure(name, bits, &members, self.d, md)
    }

    /// A pointer to `target` under the oof name of its type (a typedef: DWARF debuggers ignore the names of pointer
    /// types).
    fn named_pointer(&mut self, name: &str, target: Option<Md>) -> String {
        let ptr = self.d.node(pointer(target));
        typedef(name, Some(ptr))
    }

    /// A pointer to the elements of type `elem` of a slice or growable array (or to the target of a link).
    fn element_pointer(&mut self, elem: TyId) -> Md {
        let target = self.ty(elem);
        let text = pointer(target);
        self.d.node(text)
    }

    fn void_ptr(&mut self) -> Md {
        self.d.node(pointer(None))
    }

    fn usize(&mut self) -> Md {
        self.d.node(base("usize", 64, "DW_ATE_unsigned"))
    }

    fn u32(&mut self) -> Md {
        self.d.node(base("u32", 32, "DW_ATE_unsigned"))
    }

    fn u1(&mut self) -> Md {
        self.d.node(base("u1", 8, "DW_ATE_boolean"))
    }
}

/// A base type.
fn base(name: &str, bits: u64, encoding: &str) -> String {
    format!("!DIBasicType(name: {}, size: {bits}, encoding: {encoding})", md_string(name))
}

/// A pointer to `target` (`None`: to `void`).
fn pointer(target: Option<Md>) -> String {
    let base = target.unwrap_or_else(|| "null".to_string());
    format!("!DIDerivedType(tag: DW_TAG_pointer_type, baseType: {base}, size: 64)")
}

/// The type `target` under the name `name`.
fn typedef(name: &str, target: Option<Md>) -> String {
    let base = target.unwrap_or_else(|| "null".to_string());
    format!("!DIDerivedType(tag: DW_TAG_typedef, name: {}, baseType: {base})", md_string(name))
}

/// A structure `md` named `name` of `bits` bits with the `members`.
fn structure(name: &str, bits: u64, members: &[Member], d: &mut DebugInfo, md: &Md) -> String {
    composite("DW_TAG_structure_type", name, bits, members, d, md)
}

/// A structure or union `md` (`tag`).
fn composite(tag: &str, name: &str, bits: u64, members: &[Member], d: &mut DebugInfo, md: &Md) -> String {
    let elements: Vec<Md> = members
        .iter()
        .map(|(member, ty, offset)| {
            let base = ty.clone().unwrap_or_else(|| "null".to_string());
            d.node(format!(
                "!DIDerivedType(tag: DW_TAG_member, name: {}, scope: {md}, baseType: {base}, offset: {})",
                md_string(member),
                offset * 8
            ))
        })
        .collect();
    let name = if name.is_empty() { String::new() } else { format!("name: {}, ", md_string(name)) };
    format!("distinct !DICompositeType(tag: {tag}, {name}size: {bits}, elements: !{{{}}})", elements.join(", "))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pointers_to_nothing_are_void_pointers() {
        assert_eq!(pointer(None), "!DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 64)");
        assert_eq!(pointer(Some("!3".into())), "!DIDerivedType(tag: DW_TAG_pointer_type, baseType: !3, size: 64)");
    }

    #[test]
    fn members_are_placed_in_bits() {
        let mut d = DebugInfo::default();
        let md = d.reserve();
        let text = structure("P", 64, &[("x".into(), None, 0), ("y".into(), None, 4)], &mut d, &md);
        let start = "distinct !DICompositeType(tag: DW_TAG_structure_type, name: \"P\", size: 64";
        assert!(text.starts_with(start), "{text}");
        assert!(d.text().is_empty(), "no compile unit, no metadata section");
        assert!(d.nodes[2].contains("name: \"y\", scope: !10, baseType: null, offset: 32"), "{:?}", d.nodes);
    }
}
