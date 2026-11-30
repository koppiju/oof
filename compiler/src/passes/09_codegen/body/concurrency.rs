//! Context starts, joins, cancellation and the locks of shared-mutable storage (runtime: `oofrt_task_*`,
//! `oofrt_lock`).

use std::fmt::Write as _;

use super::{FnCx, PlaceC};
use crate::datastructures::ir::hir::{CaptureMode, Intrinsic};
use crate::datastructures::ir::mir::{Operand, Origin, Place, Spawn};
use crate::datastructures::types::ty::TyKind;
use crate::passes::codegen::{Cx, stack_usage};

impl Cx<'_> {
    /// `d = spawn F(args)`: allocates the context's environment, stores the arguments into it, checks the isolation of
    /// the values the context may reach (`T`), registers its views (`a`) and starts its thread.
    pub(super) fn spawn(&mut self, f: &mut FnCx, s: &Spawn, args: &[Operand], d: &PlaceC, origin: Origin) -> String {
        let (env, run) = self.context_env(s.func);
        let body = &self.bodies[&s.func];
        let params: Vec<(u32, _)> = body.args().map(|a| (a.0, body.local(a).ty)).collect();
        let mut out = format!("{{ struct {env} *e = oofrt_env_alloc(sizeof(struct {env}));");
        for ((i, ty), op) in params.iter().zip(args) {
            if !self.is_zst(*ty) {
                let v = self.operand(f, op, Some(*ty));
                let _ = write!(out, " e->a{i} = {v};");
            }
        }
        let result = if self.is_zst(body.local(crate::datastructures::ir::mir::RETURN_PLACE).ty) {
            "NULL".to_string()
        } else {
            "&e->result".to_string()
        };
        let _ = write!(out, " oofrt_task *t = oofrt_task_new({run}, e, {result});");
        let _ = write!(out, " oofrt_task_stack(t, {});", stack_usage::context_symbol(s.func));
        for ((i, ty), a) in params.iter().zip(&s.args) {
            if let Some(id) = a.isolation {
                let site = self.site(id, f.module, origin.span.lo);
                let (value, own_root) = match self.kind(*ty).clone() {
                    TyKind::Link { target, .. } => {
                        let tcty = self.cty_ref(target);
                        (self.isolation_walk(target, &format!("(({tcty} *)e->a{i}.ptr)"), "&iso"), format!("e->a{i}.root"))
                    }
                    _ => (self.isolation_walk(*ty, &format!("&e->a{i}"), "&iso"), "NULL".to_string()),
                };
                let _ = write!(out, " {{ oofrt_iso iso = {{.self = {own_root}}}; {value} oofrt_iso_finish(&iso, &{site}); }}");
            }
            if let Some(id) = a.view {
                let site = self.site(id, f.module, origin.span.lo);
                let exclusive = a.mode == CaptureMode::Write;
                let _ = write!(out, " oofrt_task_view(t, e->a{i}.root, {exclusive}, &{site});");
            }
        }
        let _ = write!(out, " oofrt_task_start(t); {} = t; }}", d.expr);
        out
    }

    /// `Promise::join(p)` / `Promise::cancel(p)`: waits for the context (after requesting cancellation), moves its
    /// value into `d` and frees the context.
    pub(super) fn join(&mut self, f: &FnCx, kind: Intrinsic, args: &[Operand], d: &PlaceC) -> String {
        let Some(p) = args.first() else { return String::new() };
        let pty = self.operand_ty(f, p);
        let t = self.operand(f, p, pty);
        let wait = if kind == Intrinsic::Cancel { "oofrt_task_cancel" } else { "oofrt_task_join" };
        let value = match self.place_ty(d) {
            Some(ty) if !self.is_zst(ty) => {
                let cty = self.cty(ty);
                format!(" {} = *({cty} *)oofrt_task_result(t);", d.expr)
            }
            _ => String::new(),
        };
        format!("{{ oofrt_task *t = {t}; {wait}(t);{value} oofrt_task_free(t); }}")
    }

    /// The arguments of `oofrt_lock` / `oofrt_unlock` for the targets of a `lock` block on shared-mutable storage:
    /// the root headers, the modes and their number.
    pub(super) fn lock_args(&mut self, f: &FnCx, targets: &[(Place, bool)]) -> String {
        let roots: Vec<String> = targets.iter().map(|(p, _)| self.root_of(f, p)).collect();
        let modes: Vec<String> = targets.iter().map(|(_, m)| m.to_string()).collect();
        format!("(oofrt_header *[]){{{}}}, (bool[]){{{}}}, {}", roots.join(", "), modes.join(", "), targets.len())
    }
}
