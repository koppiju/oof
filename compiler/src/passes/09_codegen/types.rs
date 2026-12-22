//! C representation of oof types (see the table in the module documentation of `codegen`).
//!
//! Type definitions are emitted on demand, in dependency order: [`Cx::cty`] emits the definition of a type
//! before returning its name; types used only behind pointers are forward-declared and queued
//! (`pending_types`), so that recursive types work.

use std::fmt::Write as _;

use super::Cx;
use crate::datastructures::layout::Metadata;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{FloatTy, IntTy, TyId, TyKind};

/// How `?T` is represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum OptRepr {
    /// nullable C pointer (`?*T`, `?fn`, optional thin links)
    Ptr,
    /// fat link / slice with `ptr == NULL` as `none`
    Fat,
    /// `struct { bool some; T val; }`
    Tagged,
}

/// C type of an integer type.
pub(crate) fn int_cty(i: IntTy) -> &'static str {
    match i {
        IntTy::U8 => "uint8_t",
        IntTy::U16 => "uint16_t",
        IntTy::U32 => "uint32_t",
        IntTy::U64 | IntTy::Usize => "uint64_t",
        IntTy::I8 => "int8_t",
        IntTy::I16 => "int16_t",
        IntTy::I32 => "int32_t",
        IntTy::I64 | IntTy::Isize => "int64_t",
    }
}

impl<'a> Cx<'a> {
    pub(crate) fn kind(&self, ty: TyId) -> &'a TyKind {
        self.typed.types.kind(ty)
    }

    /// Types without a C value (`u0`, never): no locals, fields or parameters.
    pub(crate) fn is_zst(&self, ty: TyId) -> bool {
        self.tcx().is_zst(ty)
    }

    /// The representation of `?inner`.
    pub(crate) fn opt_repr(&self, inner: TyId) -> OptRepr {
        match self.kind(inner) {
            TyKind::Owner { .. } | TyKind::Fn(_) => OptRepr::Ptr,
            TyKind::Link { target, .. } if self.link_repr.is_thin(*target) => OptRepr::Ptr,
            TyKind::Link { .. } | TyKind::Slice { .. } => OptRepr::Fat,
            _ => OptRepr::Tagged,
        }
    }

    fn fwd_struct(&mut self, tag: &str) {
        if self.fwd_done.insert(tag.to_string()) {
            let _ = writeln!(self.fwd, "struct {tag};");
        }
    }

    /// C type of a value of type `ty`; ensures its definition is emitted (before any use in the output).
    pub(crate) fn cty(&mut self, ty: TyId) -> String {
        self.cty_inner(ty, true)
    }

    /// C type of `ty` used as a pointer target: the definition is not needed right away.
    pub(crate) fn cty_ref(&mut self, ty: TyId) -> String {
        if self.is_zst(ty) {
            return "void".to_string();
        }
        self.cty_inner(ty, false)
    }

    fn cty_inner(&mut self, ty: TyId, define: bool) -> String {
        let kind = self.kind(ty);
        match kind {
            TyKind::Unit | TyKind::Never => "void".to_string(),
            TyKind::Bool => "bool".to_string(),
            TyKind::Char => "uint8_t".to_string(),
            TyKind::Int(i) => int_cty(*i).to_string(),
            TyKind::Float(FloatTy::F32) => "float".to_string(),
            TyKind::Float(FloatTy::F64) => "double".to_string(),
            TyKind::IntVar(_) => "int64_t".to_string(),
            TyKind::FloatVar(_) => "double".to_string(),
            TyKind::EnumSet(_) => "uint32_t".to_string(),
            TyKind::Result { ok, err } => {
                let (ok, err) = (*ok, *err);
                self.fallible_cty(ok, err, define)
            }
            TyKind::Param { .. } | TyKind::ConstValue(_) | TyKind::ConstExpr { .. } | TyKind::Error => "int64_t".to_string(),
            TyKind::Ext { .. } => unreachable!("monomorphization erases `ext` types"),
            TyKind::Tuple(_) => unreachable!("monomorphization replaces tuple types by structs"),
            TyKind::Struct { def, .. } => {
                let def = *def;
                let tag = format!("oof_S_{}", def.0);
                self.fwd_struct(&tag);
                if define {
                    self.define_struct(def, &tag);
                } else {
                    self.pending_types.push(ty);
                }
                format!("struct {tag}")
            }
            TyKind::Enum { def, .. } => {
                let def = *def;
                let tag = format!("oof_E_{}", def.0);
                self.fwd_struct(&tag);
                if define {
                    self.define_enum(def, &tag);
                } else {
                    self.pending_types.push(ty);
                }
                format!("struct {tag}")
            }
            TyKind::Array { elem, len } => {
                let (elem, len) = (*elem, len.value());
                let tag = format!("oof_T_{}", ty.0);
                self.fwd_struct(&tag);
                if define {
                    self.define(&tag, |cx| {
                        if len == 0 || cx.is_zst(elem) {
                            "    char _dummy;\n".to_string()
                        } else {
                            format!("    {} a[{len}];\n", cx.cty(elem))
                        }
                    });
                } else {
                    self.pending_types.push(ty);
                }
                format!("struct {tag}")
            }
            TyKind::Optional(inner) => {
                let inner = *inner;
                match self.opt_repr(inner) {
                    OptRepr::Ptr | OptRepr::Fat => self.cty_inner(inner, define),
                    OptRepr::Tagged => {
                        let tag = format!("oof_T_{}", ty.0);
                        self.fwd_struct(&tag);
                        if define {
                            self.define(&tag, |cx| {
                                let mut s = "    bool some;\n".to_string();
                                if !cx.is_zst(inner) {
                                    let _ = writeln!(s, "    {} val;", cx.cty(inner));
                                }
                                s
                            });
                        } else {
                            self.pending_types.push(ty);
                        }
                        format!("struct {tag}")
                    }
                }
            }
            TyKind::Owner { target, .. } | TyKind::Raw { target, .. } => {
                let t = *target;
                format!("{}*", self.cty_ref(t))
            }
            TyKind::Buffer(elem) => {
                let elem = *elem;
                if !self.is_zst(elem) {
                    self.pending_types.push(elem);
                }
                "oofrt_buffer".to_string()
            }
            TyKind::Link { target, .. } if self.link_repr.is_thin(*target) => {
                let t = *target;
                format!("{}*", self.cty_ref(t))
            }
            TyKind::Link { target, .. } => {
                let t = *target;
                if !self.is_zst(t) {
                    self.pending_types.push(t);
                }
                "oofrt_link".to_string()
            }
            TyKind::Slice { elem, .. } => {
                let elem = *elem;
                let tag = format!("oof_slice_{}", elem.0);
                self.fwd_struct(&tag);
                // only needs the element type behind a pointer
                self.define(&tag, |cx| {
                    let root = match cx.headers.metadata() {
                        Metadata::Header => "    oofrt_header* root;\n",
                        Metadata::Table => "",
                    };
                    format!("    {}* ptr;\n{root}    uint64_t len;\n", cx.cty_ref(elem))
                });
                format!("struct {tag}")
            }
            // a future is the handle of the task running its context (runtime: `oofrt_task`)
            TyKind::Future(_) => "oofrt_task *".to_string(),
            // shared-mutable storage is laid out like its contents (its lock lives in the root's header)
            TyKind::Sync { inner, .. } => {
                let inner = *inner;
                self.cty_inner(inner, define)
            }
            TyKind::Fn(fty) => {
                let fty = fty.clone();
                let name = format!("oof_T_{}", ty.0);
                if !self.defined.contains(&name) && self.in_progress.insert(name.clone()) {
                    let ret = match fty.error_ty {
                        Some(err) => self.fallible_cty(fty.ret, err, false),
                        None if self.is_zst(fty.ret) => "void".to_string(),
                        None => self.cty_ref_value(fty.ret),
                    };
                    let mut params = Vec::new();
                    for p in &fty.params {
                        if !self.is_zst(*p) {
                            params.push(self.cty_ref_value(*p));
                        }
                    }
                    let params = if params.is_empty() { "void".to_string() } else { params.join(", ") };
                    let _ = writeln!(self.defs, "typedef {ret} (*{name})({params});");
                    self.in_progress.remove(&name);
                    self.defined.insert(name.clone());
                }
                name
            }
        }
    }

    /// `struct oof_F_<value> { uint32_t err; T val; }`: the result of a fallible function returning `value` (one C type
    /// per value type, whatever the error type). With `define`, the definition is emitted right away.
    pub(crate) fn fallible_cty(&mut self, value: TyId, error: TyId, define: bool) -> String {
        // an error carried as its variant id needs no storage of its own: one struct per value type (D228)
        let carried = self.typed.types.error_word(error).is_none().then_some(error);
        let tag = match carried {
            None => format!("oof_F_{}", value.0),
            Some(e) => format!("oof_R_{}_{}", value.0, e.0),
        };
        self.fwd_struct(&tag);
        if define {
            self.define(&tag, |cx| {
                let mut fields = Vec::new();
                if !cx.is_zst(value) {
                    fields.push(format!("{} val;", cx.cty(value)));
                }
                if let Some(e) = carried.filter(|e| !cx.is_zst(*e)) {
                    fields.push(format!("{} e;", cx.cty(e)));
                }
                // the value of a success and the error of a failure share their storage
                match fields.as_slice() {
                    [a, b] => format!("    uint32_t err;\n    union {{ {a} {b} }};\n"),
                    _ => fields.iter().fold("    uint32_t err;\n".to_string(), |s, f| format!("{s}    {f}\n")),
                }
            });
        } else {
            self.pending_fallible.push((value, error));
        }
        format!("struct {tag}")
    }

    /// The error type of the result type `ty` if a failed outcome holds the error as a value next to its word (D228:
    /// any error type but enum sets and enums without payloads); `None` if the word carries it.
    pub(crate) fn carried_error_value(&self, ty: TyId) -> Option<TyId> {
        match self.kind(ty) {
            TyKind::Result { err, .. } if self.typed.types.error_word(*err).is_none() => Some(*err),
            _ => None,
        }
    }

    /// `ty` as the program writes it, for messages of the generated code.
    pub(crate) fn ty_text(&self, ty: TyId) -> String {
        crate::datastructures::types::display::render_ty(ty, &mut |t| self.kind(t).clone(), &|d| {
            self.program.def(d).name.clone()
        })
    }

    /// C type of a by-value type in a position that does not need its definition yet (function
    /// pointer parameters), but whose definition must eventually be emitted.
    fn cty_ref_value(&mut self, ty: TyId) -> String {
        let s = self.cty_inner(ty, false);
        self.pending_types.push(ty);
        s
    }

    /// Emits `struct tag { body };` once; `body` is computed (and its dependencies emitted) first.
    fn define(&mut self, tag: &str, body: impl FnOnce(&mut Self) -> String) {
        if self.defined.contains(tag) || !self.in_progress.insert(tag.to_string()) {
            return;
        }
        let body = body(self);
        let _ = writeln!(self.defs, "struct {tag} {{\n{body}}};");
        self.in_progress.remove(tag);
        self.defined.insert(tag.to_string());
    }

    fn define_struct(&mut self, def: DefId, tag: &str) {
        self.define(tag, |cx| {
            let mut s = String::new();
            if let Some(sig) = cx.typed.structs.get(&def) {
                for (i, f) in sig.fields.iter().enumerate() {
                    if cx.is_zst(f.ty) {
                        continue;
                    }
                    let _ = writeln!(s, "    {} f{i}; /* {} */", cx.cty(f.ty), f.name);
                }
            }
            if s.is_empty() {
                s.push_str("    char _dummy;\n");
            }
            s
        });
    }

    fn define_enum(&mut self, def: DefId, tag: &str) {
        self.define(tag, |cx| {
            let Some(sig) = cx.typed.enums.get(&def) else {
                return "    int64_t tag;\n".to_string();
            };
            let mut s = format!("    {} tag;\n", cx.cty(sig.repr));
            let mut union = String::new();
            for (vi, v) in sig.variants.iter().enumerate() {
                let mut fields = String::new();
                for (fi, f) in v.fields.iter().enumerate() {
                    if cx.is_zst(*f) {
                        continue;
                    }
                    let _ = writeln!(fields, "            {} f{fi};", cx.cty(*f));
                }
                if !fields.is_empty() {
                    let _ = writeln!(union, "        struct {{\n{fields}        }} v{vi}; /* {} */", v.name);
                }
            }
            if !union.is_empty() {
                let _ = writeln!(s, "    union {{\n{union}    }} u;");
            }
            s
        })
    }

    /// Ensures the definition of a struct or enum given by its `DefId`, returns its C type.
    pub(crate) fn adt_cty(&mut self, def: DefId) -> String {
        if self.typed.enums.contains_key(&def) {
            let tag = format!("oof_E_{}", def.0);
            self.fwd_struct(&tag);
            self.define_enum(def, &tag);
            format!("struct {tag}")
        } else {
            let tag = format!("oof_S_{}", def.0);
            self.fwd_struct(&tag);
            self.define_struct(def, &tag);
            format!("struct {tag}")
        }
    }
}
