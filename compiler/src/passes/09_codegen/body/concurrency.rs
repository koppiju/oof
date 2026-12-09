//! Context starts, joins, cancellation and the locks of shared-mutable storage (runtime: `oofrt_task_*`,
//! `oofrt_lock`).

use std::fmt::Write as _;

use super::{FnCx, PlaceC};
use crate::datastructures::ir::hir::{CaptureMode, Intrinsic};
use crate::datastructures::ir::mir::{
    InnerMode, InnerTarget, InstrId, Local, LockMode, Operand, Origin, Place, Projection, Rvalue, Spawn, Statement,
    StatementKind, TaskThread,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyKind;
use crate::passes::codegen::{Cx, stack_usage};

impl Cx<'_> {
    /// `d = spawn F(args)`: allocates the context's environment, stores the arguments into it, checks the isolation of
    /// the values the context may reach (`T`), registers its views (`a`) and starts its thread, or queues it on its
    /// executor, whose handle is the argument after those of `F` (D232).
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
        let _ = write!(out, " oofrt_task_stack(t, &{});", stack_usage::context_symbol(s.func));
        for ((i, ty), a) in params.iter().zip(&s.args) {
            let arg = format!("e->a{i}");
            if let Some(id) = a.isolation {
                let site = self.site(id, f.module, origin.span.lo);
                let (value, own_root) = match self.kind(*ty).clone() {
                    TyKind::Link { target, .. } => {
                        let tcty = self.cty_ref(target);
                        let (address, root) = (self.link_address(*ty, &arg), self.link_root(*ty, &arg));
                        (self.isolation_walk(target, &format!("(({tcty} *){address})"), "&iso"), root)
                    }
                    _ => (self.isolation_walk(*ty, &format!("&e->a{i}"), "&iso"), "NULL".to_string()),
                };
                let _ = write!(out, " {{ oofrt_iso iso = {{.self = {own_root}}}; {value} oofrt_iso_finish(&iso, &{site}); }}");
            }
            if let Some(id) = a.view {
                let site = self.site(id, f.module, origin.span.lo);
                let exclusive = a.mode == CaptureMode::Write;
                let _ = write!(out, " oofrt_task_view(t, {}, {exclusive}, &{site});", self.link_root(*ty, &arg));
            }
        }
        let start = match s.thread {
            TaskThread::Own => "oofrt_task_start(t);".to_string(),
            TaskThread::Pool | TaskThread::Serial => {
                format!("oofrt_task_submit(t, {});", self.operand(f, &args[params.len()], None))
            }
        };
        let _ = write!(out, " {start} {} = t; }}", d.expr);
        out
    }

    /// `Future::join(p)` / `Future::cancel(p)`: waits for the context (after requesting cancellation), moves its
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
    pub(super) fn lock(&mut self, f: &FnCx, id: InstrId, targets: &[(Place, LockMode)], site: &str) -> String {
        let erased = f.body.locks.erased.get(&id).cloned().unwrap_or_default();
        let raises = erased.iter().map(|p| {
            let (root, level) = (self.root_of(f, p), self.lock_level(f, p));
            format!(" oofrt_hold_key({level}, {root});")
        });
        let raises: String = raises.collect();
        let acquire = match targets {
            [] if f.body.locks.count_erased => format!("oofrt_hold(); /* {site} */"),
            [] => format!("/* lock erased: {site} */"),
            [(p, mode)] => {
                let (root, level) = (self.root_of(f, p), self.lock_level(f, p));
                format!("oofrt_lock1({root}, {}, {level}, &{site});", lock_mode(*mode))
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

    /// The access check `A` before the acquisition of the locks of a block that writes: the two targets of each of
    /// the `pairs` are different roots.
    pub(super) fn check_distinct_locks(&mut self, f: &FnCx, pairs: &[(Place, Place)], site: &str) -> String {
        let checks: Vec<String> = pairs
            .iter()
            .map(|(a, b)| format!("oofrt_check_distinct_locks({}, {}, &{site});", self.root_of(f, a), self.root_of(f, b)))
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
    pub(super) fn unlock(&mut self, f: &FnCx, targets: &[(Place, LockMode)]) -> String {
        match targets {
            [] if f.body.locks.count_erased => "oofrt_unhold();".to_string(),
            [] => String::new(),
            [(p, mode)] => format!("oofrt_unlock1({}, {});", self.root_of(f, p), lock_mode(*mode)),
            _ => format!("oofrt_unlock({});", self.lock_args(f, targets)),
        }
    }

    /// The code of an assignment in a `lock` block that is one atomic access to a shared-mutable global
    /// (`mir::LockLowering::atomic`); `None` for every other assignment. `rest` are the statements of the basic
    /// block after the assignment.
    ///
    /// - The binding of the block links to a private cell instead of the global. A read block loads the cell from
    ///   the global once, here: the block reads one value, as it would under the lock.
    /// - The *update* of a write block — its statements from the first read through the binding up to the
    ///   assignment through the binding — runs on the cell inside a compare-and-swap loop: the cell starts with
    ///   the value last seen in the global, and the result is stored only if the global still holds that value.
    ///   The update reads nothing else that another thread may change and assigns every local once before reading
    ///   it (hybrid borrow checking checks the shape), so repeating it is not observable; a panic in it (overflow,
    ///   division) happens for a value the global did hold.
    pub(super) fn atomic_access(
        &mut self,
        f: &mut FnCx,
        dest: &Place,
        rv: &Rvalue,
        origin: Origin,
        rest: &[Statement],
    ) -> Option<String> {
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
        let assign = |cx: &mut Self, f: &mut FnCx| cx.assign(f, dest, rv, origin);
        // the assignment through the binding ends the update
        if let Some(l) = cell_of(dest)
            && let Some(lock) = f.body.locks.atomic.get(&l).filter(|lock| lock.write)
        {
            let start = match f.update.take() == Some(l) {
                true => String::new(),
                false => self.update_start(f, l, lock.global)?,
            };
            return Some(format!("{start}{} {}", assign(self, f), update_end(l)));
        }
        // a read through the binding of a write block before its assignment starts the update
        if f.update.is_none()
            && let Some(l) = rv.operands().into_iter().filter_map(Operand::place).find_map(cell_of)
            && let Some(lock) = f.body.locks.atomic.get(&l).filter(|lock| lock.write)
            && rest.iter().any(|st| matches!(&st.kind, StatementKind::Assign(d, _) if cell_of(d) == Some(l)))
        {
            let start = self.update_start(f, l, lock.global)?;
            f.update = Some(l);
            return Some(format!("{start}{}", assign(self, f)));
        }
        None
    }

    /// The start of the compare-and-swap loop of the update through the binding `l` of the global `g`.
    fn update_start(&mut self, f: &FnCx, l: Local, g: DefId) -> Option<String> {
        let global = self.place(f, &Place::global(g));
        let cty = self.cty(self.place_ty(&global)?);
        Some(format!(
            "{{ {cty} *oof_p = &{}; {cty} oof_seen = __atomic_load_n(oof_p, __ATOMIC_RELAXED); \
             do {{ oof_cell_{} = oof_seen; ",
            global.expr, l.0
        ))
    }

    /// The arguments of `oofrt_lock` / `oofrt_unlock` for the targets of a `lock` block on shared-mutable storage:
    /// the root headers, the modes and their number.
    pub(super) fn lock_args(&mut self, f: &FnCx, targets: &[(Place, LockMode)]) -> String {
        let roots: Vec<String> = targets.iter().map(|(p, _)| self.root_of(f, p)).collect();
        let modes: Vec<&str> = targets.iter().map(|(_, m)| lock_mode(*m)).collect();
        let (roots, modes) = (roots.join(", "), modes.join(", "));
        format!("(oofrt_header *[]){{{roots}}}, (oofrt_lock_mode[]){{{modes}}}, {}", targets.len())
    }

    /// The intention mark of an inner lock (D142) on the place `place` inside the root `root`.
    pub(super) fn inner_mark(&mut self, f: &FnCx, root: &Place, place: &Place, depth: u32, write: bool) -> String {
        let root = self.place(f, root).expr;
        let (addr, size) = self.inner_range(f, place);
        format!("oofrt_inner_mark(&({root}), {addr}, {size}, {depth}u, {write});")
    }

    /// The acquisition of the inner locks (D142) of a `lock` block inside the root `root`.
    pub(super) fn inner_lock(&mut self, f: &FnCx, root: &Place, targets: &[InnerTarget], site: &str) -> String {
        let root = self.place(f, root).expr;
        let (mut addrs, mut sizes, mut depths, mut modes) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for t in targets {
            let (addr, size) = self.inner_range(f, &t.place);
            addrs.push(addr);
            sizes.push(size);
            depths.push(format!("{}u", t.depth));
            modes.push(match t.mode {
                InnerMode::Read => "OOFRT_INNER_S",
                InnerMode::Write => "OOFRT_INNER_X",
                InnerMode::Intention(false) => "OOFRT_INNER_IS",
                InnerMode::Intention(true) => "OOFRT_INNER_IX",
            });
        }
        format!(
            "oofrt_inner_lock(&({root}), {}, (void *const[]){{{}}}, (size_t[]){{{}}}, (uint32_t[]){{{}}}, \
             (uint8_t[]){{{}}}, &{site});",
            targets.len(),
            addrs.join(", "),
            sizes.join(", "),
            depths.join(", "),
            modes.join(", ")
        )
    }

    /// The release of the inner locks (D142) of a `lock` block inside the root `root`.
    pub(super) fn inner_unlock(&mut self, f: &FnCx, root: &Place) -> String {
        format!("oofrt_inner_exit(&({}));", self.place(f, root).expr)
    }

    /// The address and size of the place `p` in the side table of its root: a place without bytes has none.
    fn inner_range(&mut self, f: &FnCx, p: &Place) -> (String, String) {
        let pc = self.place(f, p);
        match self.place_ty(&pc) {
            Some(t) if !self.is_zst(t) => (format!("(void *)&({})", pc.expr), format!("sizeof({})", pc.expr)),
            _ => ("NULL".to_string(), "0".to_string()),
        }
    }
}

/// The runtime's name of a lock mode.
fn lock_mode(mode: LockMode) -> &'static str {
    match mode {
        LockMode::Read => "OOFRT_LOCK_READ",
        LockMode::Write => "OOFRT_LOCK_WRITE",
        LockMode::Frame => "OOFRT_LOCK_FRAME",
    }
}

/// The binding whose target the place is (`(*l)`): the private cell of an atomically lowered `lock` block if `l` is
/// the binding of one.
fn cell_of(p: &Place) -> Option<Local> {
    (p.global.is_none() && p.projection == [Projection::Deref]).then_some(p.local)
}

/// The end of the compare-and-swap loop of the update through the binding `l` (see [`Cx::update_start`]).
fn update_end(l: Local) -> String {
    format!(
        "}} while (!__atomic_compare_exchange_n(oof_p, &oof_seen, oof_cell_{}, 1, __ATOMIC_SEQ_CST, \
         __ATOMIC_RELAXED)); }}",
        l.0
    )
}
