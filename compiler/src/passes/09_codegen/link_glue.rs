//! Link-count glue: `void oof_retain_N(T *p)` retains every link stored (by value) in a value of type `T`.
//!
//! A copy of a value that stores links needs one retain per copied link. MIR construction names the links of
//! structs and arrays individually, but not those in enum payloads and inline optionals, whose presence depends on
//! the variant held at run time; their retains name the whole value, and this glue visits the parts that are
//! present (the releases are part of the destruction glue, `destruction.rs`).

use std::fmt::Write as _;

use super::Cx;
use super::types::OptRepr;
use crate::datastructures::types::ty::{TyId, TyKind};

impl<'a> Cx<'a> {
    /// The C statement retaining the links stored in the value `*ptr` of type `ty` (empty if it stores none).
    pub(crate) fn retain_links(&mut self, ty: TyId, ptr: &str) -> String {
        match self.kind(ty) {
            TyKind::Link { target, .. } if self.link_repr.is_thin(*target) => String::new(),
            TyKind::Link { target, .. } => format!("oofrt_retain{}(*({ptr}));", self.atomic_suffix(*target)),
            TyKind::Slice { elem, .. } => {
                let elem = *elem;
                let link = self.fat_link(&format!("({ptr})->ptr"), &format!("({ptr})->root"));
                format!("oofrt_retain{}({link});", self.atomic_suffix(elem))
            }
            TyKind::Optional(inner) if self.opt_repr(*inner) == OptRepr::Fat => {
                let inner = *inner;
                self.retain_links(inner, ptr)
            }
            _ if self.is_zst(ty) || !self.stores_counted_links(ty, false) => String::new(),
            _ => {
                let g = self.retain_glue(ty);
                format!("{g}({ptr});")
            }
        }
    }

    /// Name of the retain glue of `ty`, requesting its emission.
    fn retain_glue(&mut self, ty: TyId) -> String {
        if let Some(name) = self.retain_names.get(&ty) {
            return name.clone();
        }
        let name = format!("oof_retain_{}", ty.0);
        let cty = self.cty_ref(ty);
        let _ = writeln!(self.glue_protos, "static void {name}({cty} *p);");
        self.retain_names.insert(ty, name.clone());
        self.retain_queue.push(ty);
        name
    }

    /// Emits the body of the retain glue of `ty`.
    pub(crate) fn gen_retain_glue(&mut self, ty: TyId) {
        let name = self.retain_names[&ty].clone();
        let cty = self.cty(ty);
        let mut b = String::new();
        self.visit_parts(ty, &mut b, &mut |cx, b, part| {
            let s = cx.retain_links(part.ty, part.ptr);
            if !s.is_empty() {
                let _ = writeln!(b, "{}{s}", part.indent);
            }
        });
        let _ = writeln!(self.glue_bodies, "static void {name}({cty} *p) {{\n{b}}}\n");
    }
}
