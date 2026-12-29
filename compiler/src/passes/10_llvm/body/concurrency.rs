//! Context starts, joins and the locks of shared-mutable storage. Each operation is a sequence of runtime calls, made
//! by a helper of the bridge from the values and headers the IR computes.

use std::fmt::Write as _;

use super::FnLl;
use super::operands::Op;
use crate::datastructures::ir::hir::{CaptureMode, Intrinsic};
use super::PlaceLl;
use crate::datastructures::ir::mir::{
    InnerMode, InnerTarget, InstrId, Local, LockMode, Operand, Origin, Place, Projection, RETURN_PLACE, Rvalue, Spawn,
    Statement, StatementKind, TaskThread,
};
use crate::passes::llvm::ir::Scalar;
use crate::passes::llvm::layout::Repr;
use crate::datastructures::types::ty::TyKind;
use crate::passes::c_parts::stack_usage;
use crate::passes::llvm::ir::Value;
use crate::passes::llvm::{Gen, Ll};

/// The runtime's name of a lock mode.
fn lock_mode(mode: LockMode) -> &'static str {
    match mode {
        LockMode::Read => "OOFRT_LOCK_READ",
        LockMode::Write => "OOFRT_LOCK_WRITE",
        LockMode::Frame => "OOFRT_LOCK_FRAME",
    }
}

/// The C parameters `oofrt_header *<prefix><i>` of `n` root headers.
fn root_params(prefix: &str, n: usize) -> Vec<(String, String)> {
    (0..n).map(|i| ("oofrt_header *".to_string(), format!("{prefix}{i}"))).collect()
}

impl Ll<'_, '_> {
    /// Runs the C statements `body` over the parameters `params` (owned names) bound to `args` in a helper.
    fn helper_owned(&mut self, f: &mut FnLl, params: &[(String, String)], body: &str, args: &[Value]) {
        let params: Vec<(String, &str)> = params.iter().map(|(t, n)| (t.clone(), n.as_str())).collect();
        self.call_helper(&mut f.b, &params, body, args);
    }

    /// The header of the root containing each of `places`.
    fn roots(&mut self, f: &mut FnLl, places: &[&Place]) -> Gen<Vec<Value>> {
        let mut roots = Vec::new();
        for p in places {
            let p = self.place(f, p)?;
            roots.push(self.root_value(&mut f.b, &p.root));
        }
        Ok(roots)
    }

    /// `d = spawn F(args)`: allocates the context's environment, stores the arguments into it, checks the isolation of
    /// the values the context may reach (`T`), registers its views (`a`) and starts its thread or queues it on its
    /// executor (the argument after those of `F`, D232).
    pub(crate) fn spawn(&mut self, f: &mut FnLl, s: &Spawn, args: &[Operand], dest: &Place, origin: Origin) -> Gen<()> {
        let (env, run) = self.cx.context_env(s.func);
        let body = &self.cx.bodies[&s.func];
        let params: Vec<(u32, _)> = body.args().map(|a| (a.0, body.local(a).ty)).collect();
        let returns = !self.cx.is_zst(body.local(RETURN_PLACE).ty);
        let mut decls = Vec::new();
        let mut values = Vec::new();
        let mut code = format!("struct {env} *e = oofrt_env_alloc(sizeof(struct {env}));");
        for ((i, ty), op) in params.iter().zip(args) {
            if self.cx.is_zst(*ty) {
                continue;
            }
            let v = self.operand(f, op, Some(*ty))?;
            values.push(self.spill(f, *ty, v));
            decls.push((format!("{} *", self.cx.cty(*ty)), format!("a{i}")));
            let _ = write!(code, " e->a{i} = *a{i};");
        }
        let result = if returns { "&e->result" } else { "NULL" };
        let _ = write!(code, " oofrt_task *t = oofrt_task_new({run}, e, {result});");
        let _ = write!(code, " oofrt_task_stack(t, &{});", stack_usage::context_symbol(s.func));
        for ((i, ty), a) in params.iter().zip(&s.args) {
            let arg = format!("e->a{i}");
            if let Some(id) = a.isolation {
                let site = self.cx.site(id, f.module, origin.span.lo);
                let (value, own_root) = match self.cx.kind(*ty).clone() {
                    TyKind::Link { target, .. } => {
                        let tcty = self.cx.cty_ref(target);
                        let (address, root) = (self.cx.link_address(*ty, &arg), self.cx.link_root(*ty, &arg));
                        (self.cx.isolation_walk(target, &format!("(({tcty} *){address})"), "&iso"), root)
                    }
                    _ => (self.cx.isolation_walk(*ty, &format!("&e->a{i}"), "&iso"), "NULL".to_string()),
                };
                let _ = write!(code, " {{ oofrt_iso iso = {{.self = {own_root}}}; {value} oofrt_iso_finish(&iso, &{site}); }}");
            }
            if let Some(id) = a.view {
                let site = self.cx.site(id, f.module, origin.span.lo);
                let exclusive = a.mode == CaptureMode::Write;
                let _ = write!(code, " oofrt_task_view(t, {}, {exclusive}, &{site});", self.cx.link_root(*ty, &arg));
            }
        }
        match s.thread {
            TaskThread::Own => code.push_str(" oofrt_task_start(t);"),
            TaskThread::Pool | TaskThread::Serial => {
                let executor = args.get(params.len()).ok_or("a task without its executor")?;
                let (v, ty) = self.operand_typed(f, executor, None)?;
                let ty = ty.ok_or("an executor of unknown type")?;
                values.push(self.spill(f, ty, v));
                decls.push((format!("{} *", self.cx.cty(ty)), "x".to_string()));
                code.push_str(" oofrt_task_submit(t, *x);");
            }
        }
        let d = self.place(f, dest)?;
        decls.push(("oofrt_task **".to_string(), "out".to_string()));
        values.push(d.addr);
        code.push_str(" *out = t;");
        self.helper_owned(f, &decls, &code, &values);
        Ok(())
    }

    /// `Future::join(p)` / `Future::cancel(p)`: waits for the context (after requesting cancellation), moves its
    /// value into `dest` and frees the context.
    pub(crate) fn join(&mut self, f: &mut FnLl, kind: Intrinsic, args: &[Operand], dest: &Place) -> Gen<()> {
        let Some(p) = args.first() else { return Ok(()) };
        let t = self.operand(f, p, None)?;
        let Op::Scalar(t) = t else { return Err("a future that is not a pointer".into()) };
        let wait = if kind == Intrinsic::Cancel { "oofrt_task_cancel" } else { "oofrt_task_join" };
        let d = self.place(f, dest)?;
        let mut params = vec![("oofrt_task *".to_string(), "t".to_string())];
        let mut values = vec![t];
        let mut code = format!("{wait}(t);");
        if let Some(ty) = d.sized().filter(|t| !self.cx.is_zst(*t)) {
            let cty = self.cx.cty(ty);
            params.push((format!("{cty} *"), "d".to_string()));
            values.push(d.addr.clone());
            let _ = write!(code, " *d = *({cty} *)oofrt_task_result(t);");
        }
        code.push_str(" oofrt_task_free(t);");
        self.helper_owned(f, &params, &code, &values);
        if let Some(ty) = d.sized().filter(|_| dest.may_be_payload()) {
            self.payload_written(f, &d.addr, ty);
        }
        Ok(())
    }

    /// The level of the lock of the shared-mutable target `p` in the lock order, as a C expression over the name of
    /// its root header `root` (`lock_level`).
    fn lock_level(&self, f: &FnLl, p: &Place, root: &str) -> String {
        let order = &f.body.locks.order;
        if !p.has_explicit_deref() {
            return match p.global.and_then(|g| order.levels.get(&g)) {
                Some(level) => level.to_string(),
                None => "OOFRT_LEVEL_UNNAMED".to_string(),
            };
        }
        let mut out = "OOFRT_LEVEL_UNNAMED".to_string();
        for g in order.linked.iter().rev() {
            let global = match self.cx.typed.sync_statics.contains(g) {
                true => self.cx.global_root(*g),
                false => "NULL".to_string(),
            };
            let level = order.levels.get(g).copied().unwrap_or(0);
            out = format!("({root} == {global} ? {level}u : {out})");
        }
        out
    }

    /// The acquisition of the locks of a `lock` block (`lock`): nothing if hybrid borrow checking erased them (a
    /// held lock is counted if a deadlock check reads the count); erased targets keep their place in the lock order.
    pub(crate) fn lock(&mut self, f: &mut FnLl, id: InstrId, targets: &[(Place, LockMode)], site: &Value) -> Gen<()> {
        let site_name = "site";
        let erased = f.body.locks.erased.get(&id).cloned().unwrap_or_default();
        let target_places: Vec<&Place> = targets.iter().map(|(p, _)| p).collect();
        let mut roots = self.roots(f, &target_places)?;
        roots.extend(self.roots(f, &erased.iter().collect::<Vec<_>>())?);
        let mut params = root_params("r", targets.len());
        params.extend(root_params("e", erased.len()));
        let mut code = match targets {
            [] if f.body.locks.count_erased => "oofrt_hold();".to_string(),
            [] => String::new(),
            [(p, mode)] => {
                format!("oofrt_lock1(r0, {}, {}, {site_name});", lock_mode(*mode), self.lock_level(f, p, "r0"))
            }
            _ => {
                let levels: Vec<String> = targets.iter().enumerate().map(|(i, (p, _))| self.lock_level(f, p, &format!("r{i}"))).collect();
                let levels = format!("(uint32_t[]){{{}}}", levels.join(", "));
                format!("oofrt_lock({}, {levels}, {site_name});", lock_args(targets))
            }
        };
        for (i, p) in erased.iter().enumerate() {
            let _ = write!(code, " oofrt_hold_key({}, e{i});", self.lock_level(f, p, &format!("e{i}")));
        }
        if code.is_empty() {
            return Ok(());
        }
        params.push(("const oofrt_site *".to_string(), site_name.to_string()));
        roots.push(site.clone());
        self.helper_owned(f, &params, &code, &roots);
        Ok(())
    }

    /// The lock-order check `D` before the acquisition of the locks of the `targets` (`check_lock_order`).
    pub(crate) fn check_lock_order(&mut self, f: &mut FnLl, targets: &[Place], site: &Value) -> Gen<()> {
        let mut roots = self.roots(f, &targets.iter().collect::<Vec<_>>())?;
        let mut params = root_params("r", targets.len());
        let checks: Vec<String> = targets
            .iter()
            .enumerate()
            .map(|(i, p)| format!("oofrt_check_lock_order({}, r{i}, site);", self.lock_level(f, p, &format!("r{i}"))))
            .collect();
        params.push(("const oofrt_site *".to_string(), "site".to_string()));
        roots.push(site.clone());
        self.helper_owned(f, &params, &checks.join(" "), &roots);
        Ok(())
    }

    /// The deadlock check `D` that the frame lock on the root of `opened` is the last lock the thread holds.
    pub(crate) fn check_opened_root(&mut self, f: &mut FnLl, opened: &Place, site: &Value) -> Gen<()> {
        let mut values = self.roots(f, &[opened])?;
        values.push(site.clone());
        self.rt(&mut f.b, "oofrt_check_opened_root", &values);
        Ok(())
    }

    /// The deadlock check `D` that the place `opened` comes after the place `beside` in the same storage.
    pub(crate) fn check_opened_element(&mut self, f: &mut FnLl, opened: &Place, beside: &Place, site: &Value) -> Gen<()> {
        let (opened, beside) = (self.place(f, opened)?.addr, self.place(f, beside)?.addr);
        self.rt(&mut f.b, "oofrt_check_opened_element", &[opened, beside, site.clone()]);
        Ok(())
    }

    /// The access check `A` that the targets of each of the `pairs` are different roots (`check_distinct_locks`).
    pub(crate) fn check_distinct_locks(&mut self, f: &mut FnLl, pairs: &[(Place, Place)], site: &Value) -> Gen<()> {
        for (a, b) in pairs {
            let mut roots = self.roots(f, &[a, b])?;
            roots.push(site.clone());
            self.rt(&mut f.b, "oofrt_check_distinct_locks", &roots);
        }
        Ok(())
    }

    /// The release of the locks of a `lock` block (`unlock`).
    pub(crate) fn unlock(&mut self, f: &mut FnLl, targets: &[(Place, LockMode)]) -> Gen<()> {
        let places: Vec<&Place> = targets.iter().map(|(p, _)| p).collect();
        let roots = self.roots(f, &places)?;
        let code = match targets {
            [] if f.body.locks.count_erased => "oofrt_unhold();".to_string(),
            [] => return Ok(()),
            [(_, mode)] => format!("oofrt_unlock1(r0, {});", lock_mode(*mode)),
            _ => format!("oofrt_unlock({});", lock_args(targets)),
        };
        let params = root_params("r", targets.len());
        self.helper_owned(f, &params, &code, &roots);
        Ok(())
    }

    /// The address and size of the place `p` in the side table of its root (a place without bytes has none).
    fn inner_range(&mut self, f: &mut FnLl, p: &Place) -> Gen<(Value, u64)> {
        let pl = self.place(f, p)?;
        Ok(match pl.sized().filter(|t| !self.cx.is_zst(*t)) {
            Some(t) => (pl.addr, self.layouts.layout(self.cx, t).size),
            None => (Value::null(), 0),
        })
    }

    /// The intention mark of an inner lock (D142) on the place `place` inside the root `root` (`inner_mark`).
    pub(crate) fn inner_mark(&mut self, f: &mut FnLl, root: &Place, place: &Place, depth: u32, write: bool) -> Gen<()> {
        let root = self.place(f, root)?.addr;
        let (addr, size) = self.inner_range(f, place)?;
        let params = [("void *".to_string(), "root".to_string()), ("void *".to_string(), "a".to_string())];
        let code = format!("oofrt_inner_mark(root, a, {size}, {depth}u, {write});");
        self.helper_owned(f, &params, &code, &[root, addr]);
        Ok(())
    }

    /// The acquisition of the inner locks (D142) of a `lock` block inside the root `root` (`inner_lock`).
    pub(crate) fn inner_lock(&mut self, f: &mut FnLl, root: &Place, targets: &[InnerTarget], site: &Value) -> Gen<()> {
        let root = self.place(f, root)?.addr;
        let mut params = vec![("void *".to_string(), "root".to_string())];
        let mut values = vec![root];
        let (mut addrs, mut sizes, mut depths, mut modes) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for (i, t) in targets.iter().enumerate() {
            let (addr, size) = self.inner_range(f, &t.place)?;
            params.push(("void *".to_string(), format!("a{i}")));
            values.push(addr);
            addrs.push(format!("a{i}"));
            sizes.push(size.to_string());
            depths.push(format!("{}u", t.depth));
            modes.push(match t.mode {
                InnerMode::Read => "OOFRT_INNER_S",
                InnerMode::Write => "OOFRT_INNER_X",
                InnerMode::Intention(false) => "OOFRT_INNER_IS",
                InnerMode::Intention(true) => "OOFRT_INNER_IX",
            });
        }
        params.push(("const oofrt_site *".to_string(), "site".to_string()));
        values.push(site.clone());
        let code = format!(
            "oofrt_inner_lock(root, {}, (void *const[]){{{}}}, (size_t[]){{{}}}, (uint32_t[]){{{}}}, (uint8_t[]){{{}}}, site);",
            targets.len(),
            addrs.join(", "),
            sizes.join(", "),
            depths.join(", "),
            modes.join(", ")
        );
        self.helper_owned(f, &params, &code, &values);
        Ok(())
    }

    /// The release of the inner locks (D142) of a `lock` block inside the root `root` (`inner_unlock`).
    pub(crate) fn inner_unlock(&mut self, f: &mut FnLl, root: &Place) -> Gen<()> {
        let root = self.place(f, root)?.addr;
        self.helper_owned(f, &[("void *".to_string(), "root".to_string())], "oofrt_inner_exit(root);", &[root]);
        Ok(())
    }
}

/// The compare-and-swap loop of the update of a write block lowered to one atomic access (`atomic_access`).
#[derive(Debug, Clone)]
pub(crate) struct Update {
    /// the binding of the block
    binding: Local,
    /// the address of the global
    global: Value,
    /// the value last seen in the global (stack storage)
    seen: Value,
    /// the integer type of the global's bits
    bits: Scalar,
    /// the block that starts an attempt
    retry: String,
}

/// The binding whose target the place is (`(*l)`): the private cell of an atomically lowered `lock` block if `l` is
/// the binding of one.
fn cell_of(p: &Place) -> Option<Local> {
    (p.global.is_none() && p.projection == [Projection::Deref]).then_some(p.local)
}

impl Ll<'_, '_> {
    /// The code of an assignment in a `lock` block that is one atomic access to a shared-mutable global
    /// (`mir::LockLowering::atomic`); `false` for every other assignment, which the
    /// caller generates. `rest` are the statements of the basic block after the assignment.
    ///
    /// The binding links to a private cell instead of the global (a read block loads the cell once, here); the
    /// *update* of a write block — its statements from the first read through the binding up to the assignment
    /// through it — runs on the cell in a compare-and-swap loop.
    pub(crate) fn atomic_access(&mut self, f: &mut FnLl, dest: &Place, rv: &Rvalue, origin: Origin, rest: &[Statement]) -> Gen<bool> {
        let atomic = &f.body.locks.atomic;
        if let (Some(l), Rvalue::Link { place, .. }) = (dest.whole_local(), rv)
            && let Some(lock) = atomic.get(&l).cloned()
        {
            let global = self.place(f, place)?;
            let gty = global.sized().ok_or("an atomic access to an unsized place")?;
            let bits = self.atomic_bits(gty)?;
            let cell = self.temp(f, gty);
            if !lock.write {
                let v = f.b.value(bits, format!("load atomic {}, ptr {} seq_cst, align {}", bits.name(), global.addr.text, bits.bytes()));
                f.b.store(&v, &cell);
            }
            f.cells.insert(l, cell.clone());
            let d = self.place(f, dest)?;
            let dty = d.sized().ok_or("a binding of unsized type")?;
            let link = self.make_link(f, dty, PlaceLl { addr: cell, ..global })?;
            self.write(f, &d.addr, dty, &link);
            return Ok(true);
        }
        // the assignment through the binding ends the update
        if let Some(l) = cell_of(dest)
            && let Some(lock) = atomic.get(&l).cloned().filter(|lock| lock.write)
        {
            if f.update.as_ref().is_none_or(|u| u.binding != l) {
                self.update_start(f, l, lock.global)?;
            }
            self.assign(f, dest, rv, origin)?;
            self.update_end(f, l)?;
            return Ok(true);
        }
        // a read through the binding of a write block before its assignment starts the update
        if f.update.is_none()
            && let Some(l) = rv.operands().into_iter().filter_map(Operand::place).find_map(cell_of)
            && let Some(lock) = atomic.get(&l).cloned().filter(|lock| lock.write)
            && rest.iter().any(|st| matches!(&st.kind, StatementKind::Assign(d, _) if cell_of(d) == Some(l)))
        {
            self.update_start(f, l, lock.global)?;
            self.assign(f, dest, rv, origin)?;
            return Ok(true);
        }
        Ok(false)
    }

    /// The integer type of the bits of a one-word global accessed atomically.
    fn atomic_bits(&mut self, ty: crate::datastructures::types::ty::TyId) -> Gen<Scalar> {
        match self.repr(ty) {
            Repr::Scalar(s) => Ok(Scalar::int(s.ty.in_memory().bytes() as u32 * 8)),
            _ => Err("an atomic access to a global that is not one word".into()),
        }
    }

    /// The start of the compare-and-swap loop of the update through the binding `l` of the global `g`: the value
    /// seen in the global, copied into the cell at the start of every attempt.
    fn update_start(&mut self, f: &mut FnLl, l: Local, g: crate::datastructures::types::def::DefId) -> Gen<()> {
        let global = self.place(f, &Place::global(g))?;
        let gty = global.sized().ok_or("an atomic access to an unsized place")?;
        let bits = self.atomic_bits(gty)?;
        let seen = f.b.alloca(bits.bytes(), bits.bytes());
        let first = f.b.value(bits, format!("load atomic {}, ptr {} monotonic, align {}", bits.name(), global.addr.text, bits.bytes()));
        f.b.store(&first, &seen);
        let retry = f.b.fresh_label("update");
        f.b.br(&retry);
        f.b.label(&retry);
        let cell = f.cells.get(&l).cloned().ok_or("an update before the binding of its block")?;
        let current = f.b.load(bits, &seen);
        f.b.store(&current, &cell);
        f.update = Some(Update { binding: l, global: global.addr, seen, bits, retry });
        Ok(())
    }

    /// The end of the update through the binding `l`: the cell is stored into the global if it still holds the value
    /// seen, else the update runs again on the value found.
    fn update_end(&mut self, f: &mut FnLl, l: Local) -> Gen<()> {
        let Update { global, seen, bits, retry, .. } = f.update.take().filter(|u| u.binding == l).ok_or("an update without start")?;
        let cell = f.cells.get(&l).cloned().ok_or("an update without its cell")?;
        let (new, expected) = (f.b.load(bits, &cell), f.b.load(bits, &seen));
        let t = bits.name();
        let pair = f.b.fresh();
        f.b.emit(format!(
            "{pair} = cmpxchg weak ptr {}, {t} {}, {t} {} seq_cst monotonic, align {}",
            global.text,
            expected.text,
            new.text,
            bits.bytes()
        ));
        let found = f.b.value(bits, format!("extractvalue {{ {t}, i1 }} {pair}, 0"));
        let stored = f.b.value(Scalar::I1, format!("extractvalue {{ {t}, i1 }} {pair}, 1"));
        f.b.store(&found, &seen);
        let done = f.b.fresh_label("update.done");
        f.b.cond_br(&stored, &done, &retry);
        f.b.label(&done);
        Ok(())
    }
}

/// The arguments of `oofrt_lock` / `oofrt_unlock` for the targets of a `lock` block, whose root headers are the
/// parameters `r<i>`: the roots, the modes and their number (`lock_args`).
fn lock_args(targets: &[(Place, LockMode)]) -> String {
    let roots: Vec<String> = (0..targets.len()).map(|i| format!("r{i}")).collect();
    let modes: Vec<&str> = targets.iter().map(|(_, m)| lock_mode(*m)).collect();
    format!("(oofrt_header *[]){{{}}}, (oofrt_lock_mode[]){{{}}}, {}", roots.join(", "), modes.join(", "), targets.len())
}
