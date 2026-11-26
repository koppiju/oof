//! Destruction glue: per-type C functions destroying values.
//!
//! - `oof_destroy_N(T *p, oofrt_header *root)` destroys a value completely (user destructors, then the owned
//!   objects); used for unelaborated drops.
//! - `oof_<phase>_N(T *p, oofrt_header *root, const oofrt_site *site)` performs one phase of the destruction-group
//!   protocol (book: `hbc/destruction.md`, "The protocol") on a value: `hooks` (user destructors, parents before
//!   children), `release` (link counts of the links stored in the group), `check` (lifetime check `L` of every heap
//!   root in the group, with the site of the group's check) and `free`.

use std::fmt::Write as _;

use super::Cx;
use super::glue::Part;
use super::types::OptRepr;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

/// Phases of the destruction-group protocol.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Phase {
    /// user destructors, parents before children
    Hooks,
    /// release the counts of all links stored in the group
    Release,
    /// lifetime check of every heap root in the group
    Check,
    /// free all heap roots
    Free,
}

impl Phase {
    /// All phases, in protocol order.
    pub(crate) const ALL: [Phase; 4] = [Phase::Hooks, Phase::Release, Phase::Check, Phase::Free];

    pub(crate) fn name(self) -> &'static str {
        match self {
            Phase::Hooks => "hooks",
            Phase::Release => "release",
            Phase::Check => "check",
            Phase::Free => "free",
        }
    }
}

impl<'a> Cx<'a> {
    /// Whether destroying a value of the type does anything (beyond releasing links).
    pub(crate) fn needs_drop(&self, ty: TyId) -> bool {
        match self.kind(ty) {
            TyKind::Owner { .. } | TyKind::Buffer(_) => true,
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
            TyKind::Owner { target, .. } => self.owner_glue(&mut b, target),
            TyKind::Smu(inner) => {
                let g = self.glue(inner);
                let _ = writeln!(b, "    {g}(p, root);");
            }
            TyKind::Buffer(elem) => {
                if self.needs_drop(elem) {
                    let ecty = self.cty(elem);
                    let g = self.glue(elem);
                    let _ = writeln!(b, "    {ecty} *d = ({ecty} *)p->data;");
                    let root = self.storage_root(elem, "p->data");
                    let _ = writeln!(b, "    for (uint64_t i = 0; i < p->len; i++) {g}(&d[i], {root});");
                }
                let _ = writeln!(b, "    {}", self.buffer_free_call(elem, "p"));
            }
            TyKind::Optional(inner) => match self.opt_repr(inner) {
                OptRepr::Ptr => {
                    if let TyKind::Owner { target, .. } = self.kind(inner).clone() {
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
                    let mut parts = String::new();
                    for (i, field) in sig.fields.iter().enumerate() {
                        if self.needs_drop(field.ty) {
                            let g = self.glue(field.ty);
                            let _ = writeln!(parts, "    {g}(&p->f{i}, root);");
                        }
                    }
                    self.destructor_then_parts(&mut b, def, &parts);
                }
            }
            TyKind::Enum { def, .. } => {
                if let Some(sig) = self.typed.enums.get(&def) {
                    let mut parts = String::new();
                    let _ = writeln!(parts, "    switch (p->tag) {{");
                    for (vi, v) in sig.variants.iter().enumerate() {
                        let drops: Vec<(usize, TyId)> =
                            v.fields.iter().copied().enumerate().filter(|(_, f)| self.needs_drop(*f)).collect();
                        if drops.is_empty() {
                            continue;
                        }
                        let _ = writeln!(parts, "    case {}:", v.discriminant);
                        for (fi, f) in drops {
                            let g = self.glue(f);
                            let _ = writeln!(parts, "        {g}(&p->u.v{vi}.f{fi}, root);");
                        }
                        let _ = writeln!(parts, "        break;");
                    }
                    let _ = writeln!(parts, "    default: break;\n    }}");
                    self.destructor_then_parts(&mut b, def, &parts);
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

    /// The call of the implicit destructor of the struct or enum `def` (if any) on the complete value `*p`, followed
    /// by `parts` (the code for the parts of the value), which is skipped if the destructor unpacks its receiver.
    fn destructor_then_parts(&mut self, b: &mut String, def: DefId, parts: &str) {
        if self.typed.implicit_destructor(def).is_none() {
            b.push_str(parts);
            return;
        }
        b.push_str("    bool oof_done = false;\n");
        self.destructor_call_on(b, def, "(*p)", &[], "&oof_done");
        if !parts.is_empty() {
            let _ = write!(b, "    if (!oof_done) {{\n{parts}    }}\n");
        }
    }

    /// The call of the implicit destructor of the struct or enum `def` (if any) on the value `value` (a C lvalue,
    /// passed by value and by address, see `symbols::ORIGINAL_PARAM`), with the availability mask of its fields:
    /// field `i` is unavailable if the C condition `moved[i]` holds (missing entries: available); `unpacked` is the
    /// address of the flag the destructor sets if it unpacks its receiver (`symbols::UNPACKED_PARAM`).
    pub(crate) fn destructor_call_on(
        &mut self,
        b: &mut String,
        def: DefId,
        value: &str,
        moved: &[Option<String>],
        unpacked: &str,
    ) {
        let Some(dtor) = self.typed.implicit_destructor(def) else { return };
        let f = self.fn_name(dtor);
        let bits: Vec<String> = moved
            .iter()
            .enumerate()
            .filter_map(|(i, cond)| Some(format!("((uint64_t)({}) << {})", cond.as_ref()?, avail_bit(i as u32))))
            .collect();
        let mask = match bits.is_empty() {
            true => "~(uint64_t)0".to_string(),
            false => format!("~({})", bits.join(" | ")),
        };
        let _ = writeln!(b, "    {f}({value}, {mask}, &{value}, {unpacked});");
    }

    /// Destroys the object an owner `*p` points to (if any) and frees it.
    fn owner_glue(&mut self, b: &mut String, target: TyId) {
        let tcty = self.cty_ref(target);
        let _ = writeln!(b, "    {tcty} *o = *p;");
        let _ = writeln!(b, "    if (o) {{");
        if self.needs_drop(target) {
            let g = self.glue(target);
            let root = self.object_root(target, "o");
            let _ = writeln!(b, "        {g}(o, {root});");
        }
        let _ = writeln!(b, "        {}\n        *p = NULL;\n    }}", self.free_call(target, "o"));
    }

    /// Whether `phase` does anything for a value of the type: running user destructors (`hooks`), releasing
    /// stored counted links (`release`; thin links are never counted), checking or freeing owned heap roots
    /// (`check`, `free`).
    pub(crate) fn phase_needed(&self, phase: Phase, ty: TyId) -> bool {
        let typed = self.typed;
        match phase {
            Phase::Hooks => self.tcx().reaches(ty, true, &|k| match k {
                TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => typed.destructor(*def).is_some(),
                _ => false,
            }),
            Phase::Release => self.stores_counted_links(ty, true),
            Phase::Check | Phase::Free => self.tcx().needs_check(ty),
        }
    }

    /// Name of the glue `void oof_<phase>_N(T *p, oofrt_header *root, const oofrt_site *site)`, or `None`
    /// if the phase does nothing for the type.
    pub(crate) fn phase_glue(&mut self, phase: Phase, ty: TyId) -> Option<String> {
        if self.is_zst(ty) || !self.phase_needed(phase, ty) {
            return None;
        }
        if let Some(name) = self.phase_names.get(&(phase, ty)) {
            return Some(name.clone());
        }
        let name = format!("oof_{}_{}", phase.name(), ty.0);
        let cty = self.cty_ref(ty);
        let _ = writeln!(self.glue_protos, "static void {name}({cty} *p, oofrt_header *root, const oofrt_site *site);");
        self.phase_names.insert((phase, ty), name.clone());
        self.phase_queue.push((phase, ty));
        Some(name)
    }

    /// The call of the phase glue for one part of a value (nothing if the phase does nothing for it).
    fn phase_part(&mut self, b: &mut String, phase: Phase, part: Part) {
        if let Some(g) = self.phase_glue(phase, part.ty) {
            let _ = writeln!(b, "{}{g}({}, {}, site);", part.indent, part.ptr, part.root);
        }
    }

    /// Emits the body of the glue of `phase` for `ty`.
    pub(crate) fn gen_phase_glue(&mut self, phase: Phase, ty: TyId) {
        let name = self.phase_names[&(phase, ty)].clone();
        let cty = self.cty(ty);
        let mut b = String::new();
        let kind = self.kind(ty).clone();
        let owner_target = match &kind {
            TyKind::Owner { target: t, .. } => Some(*t),
            TyKind::Optional(i) => match self.kind(*i) {
                TyKind::Owner { target: t, .. } => Some(*t),
                _ => None,
            },
            _ => None,
        };
        let sfx = self.atomic_suffix(self.link_target(ty));
        let release_link = format!("    oofrt_release{sfx}(*p);\n");
        let release_slice = |cx: &mut Self| format!("    oofrt_release{sfx}({});\n", cx.fat_link("p->ptr", "p->root"));
        if let Some(target) = owner_target {
            let tcty = self.cty_ref(target);
            let _ = writeln!(b, "    {tcty} *o = *p;\n    if (o) {{");
            let header = self.object_header(target, "o");
            let root = header.as_deref().unwrap_or("NULL");
            self.phase_part(&mut b, phase, Part { ty: target, ptr: "o", root, indent: "        " });
            match (phase, &header) {
                (Phase::Check, Some(h)) => {
                    let sfx = self.atomic_suffix(target);
                    let _ = writeln!(b, "        oofrt_check_unlinked{sfx}({h}, site);");
                }
                (Phase::Free, _) => {
                    let _ = writeln!(b, "        {}\n        *p = NULL;", self.free_call(target, "o"));
                }
                _ => {}
            }
            b.push_str("    }\n");
        } else {
            match kind {
                TyKind::Link { .. } if phase == Phase::Release => b.push_str(&release_link),
                TyKind::Slice { .. } if phase == Phase::Release => b.push_str(&release_slice(self)),
                TyKind::Optional(inner) if phase == Phase::Release && self.opt_repr(inner) == OptRepr::Fat => {
                    match self.kind(inner) {
                        TyKind::Link { .. } => b.push_str(&release_link),
                        _ => b.push_str(&release_slice(self)),
                    }
                }
                TyKind::Struct { def, .. } | TyKind::Enum { def, .. } if phase == Phase::Hooks => {
                    let mut parts = String::new();
                    self.visit_parts(ty, &mut parts, &mut |cx, b, part| cx.phase_part(b, phase, part));
                    self.destructor_then_parts(&mut b, def, &parts);
                }
                TyKind::Buffer(elem) => {
                    self.visit_parts(ty, &mut b, &mut |cx, b, part| cx.phase_part(b, phase, part));
                    match phase {
                        Phase::Check => {
                            let sfx = self.atomic_suffix(elem);
                            let storage = self.storage_root(elem, "p->data");
                            let _ = writeln!(b, "    oofrt_check_unlinked{sfx}({storage}, site);");
                        }
                        Phase::Free => {
                            let _ = writeln!(b, "    {}", self.buffer_free_call(elem, "p"));
                        }
                        _ => {}
                    }
                }
                _ => self.visit_parts(ty, &mut b, &mut |cx, b, part| cx.phase_part(b, phase, part)),
            }
        }
        let _ = writeln!(
            self.glue_bodies,
            "static void {name}({cty} *p, oofrt_header *root, const oofrt_site *site) {{\n    (void)root; (void)site;\n{b}}}\n"
        );
    }
}

/// The availability bit of field `i` in the mask passed to a destructor: fields from index 63 on share bit 63.
pub(crate) fn avail_bit(i: u32) -> u32 {
    i.min(63)
}
