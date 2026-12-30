//! Program-level code for concurrency (`docs/language-reference/src/concurrency.md`): which roots need atomic bookkeeping, the
//! environments and entry functions of contexts, and the isolation glue of the check `T`.
//!
//! **Atomic bookkeeping.** Link counts and view states are updated with atomic operations exactly for the roots of the
//! *shared types* (`hbc::concurrency::shared_types`, decided with hybrid borrow checking): the types of the roots that
//! tasks may link into (with the values around a linked part) and of shared-mutable storage, closed under the types
//! stored in them (fields, payloads, elements, owner and link targets). Every other root is only ever accessed by one
//! thread at a time — it is reachable from another thread only through a moved (isolated) value, whose transfer is
//! ordered by the start and join of the thread — so its bookkeeping stays plain. A root of a shared type is reached
//! through places and links whose types are parts of its type, hence also shared: all threads use the same (atomic)
//! operations on it.
//!
//! **Contexts.** Every lifted function `F` gets an environment `struct oof_ctx_N { params; result; }` and an entry
//! function `oof_ctx_run_N(void *env)` that calls `F` with the parameters and stores its value (runtime:
//! `oofrt_task_new`).
//!
//! **Isolation glue** `oof_iso_N(T *p, oofrt_iso *iso)` reports every heap root the value owns (through owners and
//! growable arrays) and the root of every link stored in it to the runtime (`oofrt_iso_root`, `oofrt_iso_link`),
//! which then decides isolation (`oofrt_iso_finish`). Shared-mutable objects owned by the value are neither
//! reported nor entered: their contents are reachable from other threads only under their lock.

use std::fmt::Write as _;

use super::work_list::StepOf;
use super::{Cx, stack_usage};
use super::units::{DataDef, DataLinkage, INTERNAL};
use crate::datastructures::ir::mir;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};

impl<'a> Cx<'a> {
    /// Whether roots containing a place of type `ty` (or the targets of links to it) need atomic bookkeeping.
    pub(crate) fn atomic(&self, ty: TyId) -> bool {
        self.shared.contains(&ty)
    }

    /// The suffix selecting the atomic variant of a link-count operation on `ty` (`oofrt_retain` / `_atomic`).
    pub(crate) fn atomic_suffix(&self, ty: TyId) -> &'static str {
        if self.atomic(ty) { "_atomic" } else { "" }
    }

    /// The target type of the links a link or slice type (or an optional of one) stores.
    pub(crate) fn link_target(&self, ty: TyId) -> TyId {
        match self.kind(ty) {
            TyKind::Link { target, .. } => *target,
            TyKind::Slice { elem, .. } => *elem,
            TyKind::Optional(inner) => self.link_target(*inner),
            _ => ty,
        }
    }

    /// The names of the environment struct and of the entry function of the context lifted into `func`, emitting
    /// them on first use.
    pub(crate) fn context_env(&mut self, func: DefId) -> (String, String) {
        let env = format!("oof_ctx_{}", func.0);
        let run = stack_usage::context_entry(func);
        if !self.ctx_done.insert(func) {
            return (env, run);
        }
        let body: &mir::Body = &self.bodies[&func];
        let ret = body.local(mir::RETURN_PLACE).ty;
        let params: Vec<(u32, TyId)> = body.args().map(|a| (a.0, body.local(a).ty)).collect();
        let mut fields = String::new();
        let mut call_args = Vec::new();
        for (i, ty) in params {
            if self.is_zst(ty) {
                continue;
            }
            let cty = self.cty(ty);
            let _ = writeln!(fields, "    {cty} a{i};");
            call_args.push(format!("e->a{i}"));
        }
        let call = format!("{}({})", self.fn_name(func), call_args.join(", "));
        let store = if self.is_zst(ret) {
            format!("{call};")
        } else {
            let cty = self.cty(ret);
            let _ = writeln!(fields, "    {cty} result;");
            format!("e->result = {call};")
        };
        // the environment is a type every unit that starts the context needs; the entry is glue
        let _ = writeln!(self.defs, "struct {env} {{\n    char unused;\n{fields}}};");
        let entry = format!("{INTERNAL} void {run}(void *p)");
        let _ = writeln!(self.glue_protos, "{entry};");
        self.define_glue(format!("{entry} {{\n    struct {env} *e = p;\n    (void)e;\n    {store}\n}}\n"));
        // the stack the context needs: 0 (unknown) unless the build links the bound it computed. Only its address is
        // taken here (`oofrt_task_stack`): a C compiler may fold the initializer of a weak constant into reads in its
        // own unit.
        let bound = format!("const size_t {}", stack_usage::context_symbol(func));
        self.define_data(DataDef { decl: bound, init: Some("0".into()), linkage: DataLinkage::Weak });
        (env, run)
    }

    /// Whether a value of the type can be connected by links with other storage (it owns heap objects or stores
    /// links): only then has it an isolation glue.
    pub(crate) fn needs_isolation_glue(&self, ty: TyId) -> bool {
        !self.is_zst(ty)
            && self.tcx().reaches(ty, true, &|k| {
                matches!(k, TyKind::Owner { .. } | TyKind::Buffer(_) | TyKind::Link { .. } | TyKind::Slice { .. })
            })
    }

    /// The C statement reporting the value `*ptr` of type `ty` to the isolation check `iso` (empty if there is
    /// nothing to report).
    pub(crate) fn isolation_walk(&mut self, ty: TyId, ptr: &str, iso: &str) -> String {
        if !self.needs_isolation_glue(ty) {
            return String::new();
        }
        let g = self.isolation_glue(ty);
        if !self.defers(StepOf::Isolation, ty) {
            return format!("{g}({ptr}, {iso});");
        }
        let step = format!("{g}_step");
        let cty = self.cty_ref(ty);
        let item = self.work_trampoline(&step, &format!("{step}(({cty} *)p, (oofrt_iso *)aux);"));
        Self::push_work(&item, ptr, iso, "NULL")
    }

    fn isolation_glue(&mut self, ty: TyId) -> String {
        if let Some(name) = self.iso_names.get(&ty) {
            return name.clone();
        }
        let name = format!("oof_iso_{}", ty.0);
        let cty = self.cty_ref(ty);
        let _ = writeln!(self.glue_protos, "{INTERNAL} void {name}({cty} *p, oofrt_iso *iso);");
        if self.is_recursive(ty) {
            let _ = writeln!(self.glue_protos, "{INTERNAL} void {name}_step({cty} *p, oofrt_iso *iso);");
        }
        self.iso_names.insert(ty, name.clone());
        self.iso_queue.push(ty);
        name
    }

    /// Emits the isolation glue of `ty`; for a recursive type, an entry and a step that defers the nested recursive
    /// values to the work list (`work_list.rs`): the check collects roots and links, in any order.
    pub(crate) fn gen_isolation_glue(&mut self, ty: TyId) {
        let name = self.iso_names[&ty].clone();
        let cty = self.cty(ty);
        let params = format!("{cty} *p, oofrt_iso *iso");
        if self.is_recursive(ty) {
            let body = self.generating_step(StepOf::Isolation, |cx| cx.isolation_body(ty));
            self.emit_split_glue(&name, &format!("{name}_step"), &params, "p, iso", &format!("    (void)iso;\n{body}"));
        } else {
            let body = self.isolation_body(ty);
            self.define_glue(format!("{INTERNAL} void {name}({params}) {{\n    (void)iso;\n{body}}}\n"));
        }
    }

    /// The statements of the isolation glue of `ty` (on the value `*p`).
    fn isolation_body(&mut self, ty: TyId) -> String {
        let mut b = String::new();
        match self.kind(ty).clone() {
            TyKind::Link { .. } | TyKind::Slice { .. } => {
                let _ = writeln!(b, "    oofrt_iso_link(iso, {});", self.link_root(ty, "(*p)"));
            }
            TyKind::Optional(inner) if matches!(self.kind(inner), TyKind::Link { .. } | TyKind::Slice { .. }) => {
                let _ = writeln!(b, "    oofrt_iso_link(iso, {});", self.link_root(ty, "(*p)"));
            }
            TyKind::Owner { target, .. } => self.isolation_owned(&mut b, target),
            TyKind::Optional(inner) if matches!(self.kind(inner), TyKind::Owner { .. }) => {
                if let TyKind::Owner { target, .. } = self.kind(inner).clone() {
                    self.isolation_owned(&mut b, target);
                }
            }
            TyKind::Buffer(elem) => {
                let storage = self.storage_root(elem, "p->data");
                let _ = writeln!(b, "    if (!p->data) return;\n    oofrt_iso_root(iso, {storage});");
                if self.needs_isolation_glue(elem) {
                    let ecty = self.cty(elem);
                    let walk = self.isolation_walk(elem, "&d[i]", "iso");
                    let _ = writeln!(b, "    {ecty} *d = ({ecty} *)p->data;\n    for (uint64_t i = 0; i < p->len; i++) {walk}");
                }
            }
            // the contents of shared-mutable storage are not part of the value's subtree
            TyKind::Sync { .. } => {}
            _ => self.visit_parts(ty, &mut b, &mut |cx, b, part| {
                let s = cx.isolation_walk(part.ty, part.ptr, "iso");
                if !s.is_empty() {
                    let _ = writeln!(b, "{}{s}", part.indent);
                }
            }),
        }
        b
    }

    /// The statements of the isolation glue of an owner `*p` with target type `target`.
    fn isolation_owned(&mut self, b: &mut String, target: TyId) {
        if matches!(self.kind(target), TyKind::Sync { .. }) || self.is_zst(target) {
            return;
        }
        let tcty = self.cty_ref(target);
        let walk = self.isolation_walk(target, "o", "iso");
        let root = self.object_root(target, "o");
        let _ = writeln!(b, "    {tcty} *o = *p;\n    if (!o) return;");
        let _ = writeln!(b, "    oofrt_iso_root(iso, {root});\n    {walk}");
    }
}
