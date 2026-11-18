//! Destruction glue: per-type C functions destroying values.
//!
//! - `oof_destroy_N(T *p, oofrt_header *root)` destroys a value completely (user destructors, then the owned
//!   objects); used for unelaborated drops.

use std::fmt::Write as _;

use super::Cx;
use super::types::OptRepr;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

impl<'a> Cx<'a> {
    /// Whether destroying a value of the type does anything (beyond releasing links).
    pub(crate) fn needs_drop(&self, ty: TyId) -> bool {
        match self.kind(ty) {
            TyKind::Owner(_) | TyKind::Buffer(_) => true,
            TyKind::Smu(inner) => self.needs_drop(*inner),
            TyKind::Struct { def, .. } => match self.typed.structs.get(def) {
                Some(sig) => sig.destructor.is_some() || sig.fields.iter().any(|f| self.needs_drop(f.ty)),
                None => false,
            },
            TyKind::Enum { def, .. } => match self.typed.enums.get(def) {
                Some(sig) => {
                    sig.destructor.is_some() || sig.variants.iter().any(|v| v.fields.iter().any(|f| self.needs_drop(*f)))
                }
                None => false,
            },
            TyKind::Array { elem, len } => *len > 0 && self.needs_drop(*elem),
            TyKind::Optional(inner) => self.needs_drop(*inner),
            _ => false,
        }
    }

    /// Name of the destroy glue `void oof_destroy_N(T *p, oofrt_header *root)` of a type.
    pub(crate) fn glue(&mut self, ty: TyId) -> String {
        if let Some(name) = self.glue_names.get(&ty) {
            return name.clone();
        }
        let name = format!("oof_destroy_{}", ty.0);
        let cty = self.cty_ref(ty);
        let _ = writeln!(self.glue_protos, "static void {name}({cty} *p, oofrt_header *root);");
        self.glue_names.insert(ty, name.clone());
        self.glue_queue.push(ty);
        name
    }

    /// Emits the body of the destroy glue of `ty`.
    pub(crate) fn gen_glue(&mut self, ty: TyId) {
        let name = self.glue_names[&ty].clone();
        let cty = self.cty(ty);
        let mut b = String::new();
        match self.kind(ty).clone() {
            TyKind::Owner(target) => self.owner_glue(&mut b, target),
            TyKind::Smu(inner) => {
                let g = self.glue(inner);
                let _ = writeln!(b, "    {g}(p, root);");
            }
            TyKind::Buffer(elem) => {
                if self.needs_drop(elem) {
                    let ecty = self.cty(elem);
                    let g = self.glue(elem);
                    let _ = writeln!(b, "    {ecty} *d = ({ecty} *)p->data;");
                    let _ = writeln!(b, "    for (uint64_t i = 0; i < p->len; i++) {g}(&d[i], oof_hdr(p->data));");
                }
                let _ = writeln!(b, "    oofrt_buffer_free(p);");
            }
            TyKind::Optional(inner) => match self.opt_repr(inner) {
                OptRepr::Ptr => {
                    if let TyKind::Owner(target) = self.kind(inner).clone() {
                        self.owner_glue(&mut b, target);
                    }
                }
                OptRepr::Fat => {}
                OptRepr::Tagged => {
                    if self.needs_drop(inner) {
                        let g = self.glue(inner);
                        let _ = writeln!(b, "    if (p->some) {g}(&p->val, root);");
                    }
                }
            },
            TyKind::Struct { def, .. } => {
                if let Some(sig) = self.typed.structs.get(&def) {
                    self.destructor_call(&mut b, def);
                    for (i, field) in sig.fields.iter().enumerate() {
                        if self.needs_drop(field.ty) {
                            let g = self.glue(field.ty);
                            let _ = writeln!(b, "    {g}(&p->f{i}, root);");
                        }
                    }
                }
            }
            TyKind::Enum { def, .. } => {
                if let Some(sig) = self.typed.enums.get(&def) {
                    self.destructor_call(&mut b, def);
                    let _ = writeln!(b, "    switch (p->tag) {{");
                    for (vi, v) in sig.variants.iter().enumerate() {
                        let drops: Vec<(usize, TyId)> =
                            v.fields.iter().copied().enumerate().filter(|(_, f)| self.needs_drop(*f)).collect();
                        if drops.is_empty() {
                            continue;
                        }
                        let _ = writeln!(b, "    case {}:", v.discriminant);
                        for (fi, f) in drops {
                            let g = self.glue(f);
                            let _ = writeln!(b, "        {g}(&p->u.v{vi}.f{fi}, root);");
                        }
                        let _ = writeln!(b, "        break;");
                    }
                    let _ = writeln!(b, "    default: break;\n    }}");
                }
            }
            TyKind::Array { elem, len } if len > 0 && self.needs_drop(elem) => {
                let g = self.glue(elem);
                let _ = writeln!(b, "    for (uint64_t i = 0; i < {len}; i++) {g}(&p->a[i], root);");
            }
            _ => {}
        }
        let _ = writeln!(
            self.glue_bodies,
            "static void {name}({cty} *p, oofrt_header *root) {{\n    (void)root;\n{b}}}\n"
        );
    }

    /// The call of the implicit destructor of the struct or enum `def` (if any) on the complete value `*p`.
    fn destructor_call(&mut self, b: &mut String, def: DefId) {
        self.destructor_call_on(b, def, "(*p)", &[]);
    }

    /// The call of the implicit destructor of the struct or enum `def` (if any) on the value `value` (a C lvalue,
    /// passed by value), with the availability mask of its fields: field `i` is unavailable if the C condition
    /// `moved[i]` holds (missing entries: available), and a non-optional owner field also if it is null (moved
    /// out through a link, D34).
    pub(crate) fn destructor_call_on(&mut self, b: &mut String, def: DefId, value: &str, moved: &[Option<String>]) {
        let Some(dtor) = self.typed.implicit_destructor(def) else { return };
        let f = self.fn_name(dtor);
        let field_tys: Vec<TyId> =
            self.typed.structs.get(&def).map(|s| s.fields.iter().map(|f| f.ty).collect()).unwrap_or_default();
        let mut bits = Vec::new();
        for (i, ty) in field_tys.into_iter().enumerate() {
            let mut conds: Vec<String> = moved.get(i).cloned().flatten().into_iter().collect();
            if matches!(self.kind(ty), TyKind::Owner(_)) {
                conds.push(format!("{value}.f{i} == NULL"));
            }
            if !conds.is_empty() {
                bits.push(format!("((uint64_t)({}) << {})", conds.join(" || "), avail_bit(i as u32)));
            }
        }
        let mask = match bits.is_empty() {
            true => "~(uint64_t)0".to_string(),
            false => format!("~({})", bits.join(" | ")),
        };
        let _ = writeln!(b, "    {f}({value}, {mask});");
    }

    /// Destroys the object an owner `*p` points to (if any) and frees it.
    fn owner_glue(&mut self, b: &mut String, target: TyId) {
        let tcty = self.cty_ref(target);
        let _ = writeln!(b, "    {tcty} *o = *p;");
        let _ = writeln!(b, "    if (o) {{");
        if self.needs_drop(target) {
            let g = self.glue(target);
            let _ = writeln!(b, "        {g}(o, oofrt_header_of(o));");
        }
        let _ = writeln!(b, "        oofrt_free(o);\n        *p = NULL;\n    }}");
    }
}

/// The availability bit of field `i` (in the header's mask of fields moved out through links, and in the mask
/// passed to a destructor): fields from index 63 on share bit 63.
pub(crate) fn avail_bit(i: u32) -> u32 {
    i.min(63)
}
