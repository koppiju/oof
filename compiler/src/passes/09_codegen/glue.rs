//! The part of glue functions (per-type C functions taking the value as `T *p`) that visits the values stored
//! inline in a value: shared by the destruction-phase glue and the ownership glue.

use std::fmt::Write as _;

use super::Cx;
use super::types::OptRepr;
use crate::datastructures::types::ty::{TyId, TyKind};

/// A value stored inline in the value `*p` of a glue function.
pub(crate) struct Part<'s> {
    pub ty: TyId,
    /// C pointer expression to the part
    pub ptr: &'s str,
    /// C expression of the header of the root containing the part
    pub root: &'s str,
    /// indentation of the statements for the part
    pub indent: &'s str,
}

/// Writes the statements for one part into the buffer.
pub(crate) type VisitPart<'v, 'a> = dyn FnMut(&mut Cx<'a>, &mut String, Part) + 'v;

impl<'a> Cx<'a> {
    /// Appends to `b` the statements `visit` produces for the parts of a value `*p` of type `ty`: the payload of a
    /// tagged optional, the contents of shared-mutable storage, the elements of a growable array (whose root is the element
    /// buffer), the fields of a struct, the fields of the variant an enum holds, and the elements of an array.
    pub(crate) fn visit_parts(&mut self, ty: TyId, b: &mut String, visit: &mut VisitPart<'_, 'a>) {
        match self.kind(ty).clone() {
            TyKind::Optional(inner) if self.opt_repr(inner) == OptRepr::Tagged => {
                let mut inner_b = String::new();
                visit(self, &mut inner_b, Part { ty: inner, ptr: "&p->val", root: "root", indent: "        " });
                if !inner_b.is_empty() {
                    let _ = write!(b, "    if (p->some) {{\n{inner_b}    }}\n");
                }
            }
            TyKind::Smu(inner) => visit(self, b, Part { ty: inner, ptr: "p", root: "root", indent: "    " }),
            TyKind::Buffer(elem) if !self.is_zst(elem) => {
                let ecty = self.cty(elem);
                let mut inner_b = String::new();
                let root = self.storage_root(elem, "p->data");
                visit(self, &mut inner_b, Part { ty: elem, ptr: "&d[i]", root: &root, indent: "        " });
                if !inner_b.is_empty() {
                    let _ = write!(
                        b,
                        "    {ecty} *d = ({ecty} *)p->data;\n    for (uint64_t i = 0; i < p->len; i++) {{\n{inner_b}    }}\n"
                    );
                }
            }
            TyKind::Struct { def, .. } => {
                let Some(sig) = self.typed.structs.get(&def) else { return };
                for (i, field) in sig.fields.iter().enumerate() {
                    let ptr = format!("&p->f{i}");
                    visit(self, b, Part { ty: field.ty, ptr: &ptr, root: "root", indent: "    " });
                }
            }
            TyKind::Enum { def, .. } => {
                let Some(sig) = self.typed.enums.get(&def) else { return };
                b.push_str("    switch (p->tag) {\n");
                for (vi, v) in sig.variants.iter().enumerate() {
                    let mut inner_b = String::new();
                    for (fi, f) in v.fields.iter().enumerate() {
                        let ptr = format!("&p->u.v{vi}.f{fi}");
                        visit(self, &mut inner_b, Part { ty: *f, ptr: &ptr, root: "root", indent: "        " });
                    }
                    if !inner_b.is_empty() {
                        let _ = write!(b, "    case {}:\n{inner_b}        break;\n", v.discriminant);
                    }
                }
                b.push_str("    default: break;\n    }\n");
            }
            TyKind::Array { elem, len } if len > 0 => {
                let mut inner_b = String::new();
                visit(self, &mut inner_b, Part { ty: elem, ptr: "&p->a[i]", root: "root", indent: "        " });
                if !inner_b.is_empty() {
                    let _ = write!(b, "    for (uint64_t i = 0; i < {len}; i++) {{\n{inner_b}    }}\n");
                }
            }
            _ => {}
        }
    }
}
