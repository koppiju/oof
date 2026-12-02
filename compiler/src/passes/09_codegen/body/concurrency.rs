//! Context starts, joins, cancellation and the locks of shared-mutable storage (runtime: `oofrt_task_*`,
//! `oofrt_lock`).

use std::fmt::Write as _;

use super::{FnCx, PlaceC};
use crate::datastructures::ir::hir::{CaptureMode, Intrinsic};
use crate::datastructures::ir::mir::{InstrId, Operand, Origin, Place, Projection, Rvalue, Spawn};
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

    /// The acquisition of the locks of a `lock` block. A block whose locks hybrid borrow checking erased acquires
    /// nothing (it is only counted as a held lock if a deadlock check of the program reads the count); a single
    /// lock takes the inlined fast path. The runtime records the key of the last lock acquired (the greatest in the
    /// lock order) for the lock-order checks; erased targets keep their place in it.
    pub(super) fn lock(&mut self, f: &FnCx, id: InstrId, targets: &[(Place, bool)], site: &str) -> String {
        let erased = f.body.locks.erased.get(&id).cloned().unwrap_or_default();
        let raises = erased.iter().map(|p| {
            let (root, level) = (self.root_of(f, p), self.lock_level(f, p));
            format!(" oofrt_hold_key({level}, {root});")
        });
        let raises: String = raises.collect();
        let acquire = match targets {
            [] if f.body.locks.count_erased => format!("oofrt_hold(); /* {site} */"),
            [] => format!("/* lock erased: {site} */"),
            [(p, exclusive)] => {
                let (root, level) = (self.root_of(f, p), self.lock_level(f, p));
                format!("oofrt_lock1({root}, {exclusive}, {level}, &{site});")
            }
            _ => {
                let levels: Vec<String> = targets.iter().map(|(p, _)| self.lock_level(f, p)).collect();
                let levels = format!("(uint32_t[]){{{}}}", levels.join(", "));
                format!("oofrt_lock({}, {levels}, &{site});", self.lock_args(f, targets))
            }
        };
        acquire + &raises
    }

    /// The lock-order check `D` before the acquisition of the locks of the `targets` (D142): each must come after
    /// the locks the thread holds.
    pub(super) fn check_lock_order(&mut self, f: &FnCx, targets: &[Place], site: &str) -> String {
        let checks: Vec<String> = targets
            .iter()
            .map(|p| {
                let (root, level) = (self.root_of(f, p), self.lock_level(f, p));
                format!("oofrt_check_lock_order({level}, {root}, &{site});")
            })
            .collect();
        checks.join(" ")
    }

    /// The level of the lock of the shared-mutable target `p` in the lock order (`mir::LockOrder`): the level of a
    /// global named directly; for a target reached through a link, the level of the linked global it is (compared
    /// by root address) or else `OOFRT_LEVEL_UNNAMED`, which is the level of all other storage.
    fn lock_level(&mut self, f: &FnCx, p: &Place) -> String {
        let order = f.body.locks.order.clone();
        if !p.has_deref() {
            return match p.global.and_then(|g| order.levels.get(&g)) {
                Some(level) => level.to_string(),
                None => "OOFRT_LEVEL_UNNAMED".to_string(),
            };
        }
        let root = self.root_of(f, p);
        let mut out = "OOFRT_LEVEL_UNNAMED".to_string();
        for g in order.linked.iter().rev() {
            let global = self.root_of(f, &Place::global(*g));
            let level = order.levels.get(g).copied().unwrap_or(0);
            out = format!("({root} == {global} ? {level}u : {out})");
        }
        out
    }

    /// The release of the locks of a `lock` block (see [`Self::lock`]).
    pub(super) fn unlock(&mut self, f: &FnCx, targets: &[(Place, bool)]) -> String {
        match targets {
            [] if f.body.locks.count_erased => "oofrt_unhold();".to_string(),
            [] => String::new(),
            [(p, exclusive)] => format!("oofrt_unlock1({}, {exclusive});", self.root_of(f, p)),
            _ => format!("oofrt_unlock({});", self.lock_args(f, targets)),
        }
    }

    /// The code of an assignment in a `lock` block that is one atomic access to a shared-mutable global
    /// (`mir::LockLowering::atomic`); `None` for every other assignment.
    ///
    /// - The binding of the block links to a private cell instead of the global. A read block loads the cell from
    ///   the global once, here: the block reads one value, as it would under the lock.
    /// - The assignment of a write block through the binding runs on the cell inside a compare-and-swap loop: the
    ///   cell starts with the value last seen in the global, and the result is stored only if the global still
    ///   holds that value. The assignment reads nothing else that another thread may change, so repeating it is
    ///   not observable; a panic in it (overflow) happens for a value the global did hold.
    pub(super) fn atomic_access(&mut self, f: &mut FnCx, dest: &Place, rv: &Rvalue, origin: Origin) -> Option<String> {
        if let (Some(l), Rvalue::Link { place, .. }) = (dest.whole_local(), rv)
            && let Some(lock) = f.body.locks.atomic.get(&l)
        {
            let global = self.place(f, place);
            let cty = self.cty(self.place_ty(&global)?);
            let cell = format!("oof_cell_{}", l.0);
            let load = match lock.write {
                true => String::new(),
                false => format!(" {cell} = __atomic_load_n(&{}, __ATOMIC_SEQ_CST);", global.expr),
            };
            let dst = self.place(f, dest);
            let dty = self.place_ty(&dst)?;
            let link = self.make_link(f, dty, PlaceC { expr: cell.clone(), ..global });
            return Some(format!("{cty} {cell};{load} {} = {link};", dst.expr));
        }
        let cell_of = |p: &Place| {
            (p.global.is_none() && p.projection == [Projection::Deref]).then_some(p.local)
        };
        let l = cell_of(dest)?;
        let lock = f.body.locks.atomic.get(&l).filter(|lock| lock.write)?;
        let global = self.place(f, &Place::global(lock.global));
        let cty = self.cty(self.place_ty(&global)?);
        let cell = format!("oof_cell_{}", l.0);
        let assign = self.assign(f, dest, rv, origin);
        Some(format!(
            "{{ {cty} *oof_p = &{}; {cty} oof_seen = __atomic_load_n(oof_p, __ATOMIC_RELAXED); \
             do {{ {cell} = oof_seen; {assign} }} while (!__atomic_compare_exchange_n(oof_p, &oof_seen, {cell}, 1, \
             __ATOMIC_SEQ_CST, __ATOMIC_RELAXED)); }}",
            global.expr
        ))
    }

    /// The arguments of `oofrt_lock` / `oofrt_unlock` for the targets of a `lock` block on shared-mutable storage:
    /// the root headers, the modes and their number.
    pub(super) fn lock_args(&mut self, f: &FnCx, targets: &[(Place, bool)]) -> String {
        let roots: Vec<String> = targets.iter().map(|(p, _)| self.root_of(f, p)).collect();
        let modes: Vec<String> = targets.iter().map(|(_, m)| m.to_string()).collect();
        format!("(oofrt_header *[]){{{}}}, (bool[]){{{}}}, {}", roots.join(", "), modes.join(", "), targets.len())
    }
}
