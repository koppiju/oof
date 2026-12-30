//! Terminators: control flow, calls and returns; the program's entry (globals, entry hooks, `main`) and the calls
//! the runtime makes into the program.

use std::rc::Rc;

use super::operands::get_u64;
use super::{DestructorArgs, Machine, OrFault, ReturnTo};
use crate::datastructures::ir::mir::{
    Body, BlockId, Callee, Const, Lent, Local, Operand, Place, RETURN_PLACE, Terminator, TerminatorKind,
};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::layout::Member;
use crate::interpreter::limits::{Run, Stop};
use crate::interpreter::memory::Addr;
use crate::interpreter::values::{Val, truncate};

impl<'a> Machine<'a> {
    /// Executes the terminator of the current block.
    pub(crate) fn terminator(&mut self, term: &'a Terminator) -> Run<()> {
        let span = term.origin.span;
        match &term.kind {
            TerminatorKind::Goto(b) => self.goto(*b),
            TerminatorKind::If { cond, then, else_ } => {
                let c = self.operand(cond, Some(self.typed.common.bool))?;
                self.goto(if c.bits() != 0 { *then } else { *else_ });
            }
            TerminatorKind::Switch { value, targets, otherwise } => {
                let target = self.switch_target(value, targets, *otherwise)?;
                self.goto(target);
            }
            TerminatorKind::Call { callee, args, destination, target, lent } => {
                let return_to = ReturnTo { destination, target: *target };
                self.call(callee, (args, lent), return_to, span)?;
            }
            TerminatorKind::Return => self.return_from_frame()?,
            TerminatorKind::Panic(msg) => return Err(self.panic_at(msg, span)),
            TerminatorKind::PanicError { error, call, traced, text } => {
                return Err(self.panic_error(error, call.as_deref(), *traced, text.as_ref(), span)?);
            }
            TerminatorKind::Unreachable => {
                return Err(self.fault(crate::interpreter::memory::Fault("reached code the compiler marked unreachable".into())));
            }
        }
        Ok(())
    }

    /// The block a `switch` on `value` continues with.
    fn switch_target(&mut self, value: &Operand, targets: &[(u128, BlockId)], otherwise: BlockId) -> Run<BlockId> {
        let (v, ty) = self.operand_typed(value, None)?;
        let (bits, scalar) = match ty.map(|t| (t, self.layouts.kind(t))) {
            Some((t, TyKind::Enum { def, .. })) => {
                let def = *def;
                let tag = self.layouts.enum_tag(def);
                (self.tag_of(t, def, &v) as u64, tag)
            }
            Some((t, _)) => (v.bits(), self.layouts.scalar(t).unwrap_or(crate::interpreter::layout::ScalarTy::U64)),
            None => (v.bits(), crate::interpreter::layout::ScalarTy::U64),
        };
        let bits = truncate(bits, scalar);
        let hit = targets.iter().find(|(val, _)| truncate(*val as u64, scalar) == bits);
        Ok(hit.map_or(otherwise, |(_, b)| *b))
    }

    /// `destination = callee(args)`, continuing at `return_to.target`.
    fn call(&mut self, callee: &'a Callee, (args, lent): (&'a [Operand], &[Lent]), return_to: ReturnTo<'a>, span: Span) -> Run<()> {
        let def = match callee {
            Callee::Fn(def) => *def,
            Callee::Indirect(op) => {
                let fp = self.operand(op, None)?;
                self.mem.function(Addr(fp.bits())).or_fault(self)?
            }
            Callee::Intrinsic { kind: kind @ (Intrinsic::Join | Intrinsic::Cancel), .. } => {
                // a join that waits keeps the call: it runs again on the task's next turn
                if self.join(*kind == Intrinsic::Cancel, args, return_to.destination)? {
                    self.goto(return_to.target);
                }
                return Ok(());
            }
            Callee::Intrinsic { kind, site } => {
                self.intrinsic(*kind, *site, args, return_to.destination)?;
                self.goto(return_to.target);
                return Ok(());
            }
            Callee::Spawn(s) => {
                self.spawn(s, args, return_to.destination)?;
                self.goto(return_to.target);
                return Ok(());
            }
        };
        if self.implicit_destructors.contains(&def) {
            return Err(self.unsupported("a direct call of an implicit destructor"));
        }
        let Some(body) = self.bodies.get(&def) else {
            let values = self.arguments(def, args)?;
            let result = self.call_extern(def, &values, span)?;
            self.store_result(return_to.destination, result)?;
            self.goto(return_to.target);
            return Ok(());
        };
        if !self.layouts.cx.stack_needs.is_empty() {
            self.check_stack_need(BlockId(self.frame().block as u32), args)?;
        }
        // (the claims of static proofs are tested where a call enters its frame: not on the fast path)
        if body.lending_flags.is_empty() && self.proofs.is_none() && self.follower.is_none() {
            let caller = Rc::clone(&self.frame().layout);
            if let Some(fast_args) = &caller.fast.call_args[self.frame().block]
                && self.fast_enter(body, fast_args, return_to)?
            {
                return Ok(());
            }
        }
        // the argument values go through a buffer the machine keeps: a call allocates nothing for them
        let mut values = std::mem::take(&mut self.argument_buffer);
        values.clear();
        self.arguments_for(def, Some(body), args, &mut values)?;
        let lending = match body.lending_flags.is_empty() {
            true => Vec::new(),
            false => body.lending_flags.iter().copied().zip(lent.iter().map(|l| self.lent(l))).collect(),
        };
        self.enter(body, &values, Some(return_to))?;
        self.argument_buffer = values;
        self.frame_mut().lending = lending;
        Ok(())
    }

    /// The value of a lending flag in the current frame (D193): a constant, or the flag the caller passed with a
    /// parameter (none: not lent).
    pub(crate) fn lent(&self, lent: &Lent) -> bool {
        match lent {
            Lent::No => false,
            Lent::Yes => true,
            Lent::IfLent(p) => self.frame().lending.iter().any(|(l, set)| l == p && *set),
        }
    }

    /// The values of the arguments of a call of `def`, each converted to its parameter's type.
    pub(crate) fn arguments(&mut self, def: DefId, args: &[Operand]) -> Run<Vec<Val>> {
        let mut values = Vec::with_capacity(args.len());
        self.arguments_into(def, args, &mut values)?;
        Ok(values)
    }

    /// Appends the values of the arguments of a call of `def` to `values`, as [`Machine::arguments`] gives them.
    fn arguments_into(&mut self, def: DefId, args: &[Operand], values: &mut Vec<Val>) -> Run<()> {
        self.arguments_for(def, self.bodies.get(&def), args, values)
    }

    /// [`Self::arguments_into`] for the function `def` with the body `body` (none for an extern).
    fn arguments_for(&mut self, def: DefId, body: Option<&Body>, args: &[Operand], values: &mut Vec<Val>) -> Run<()> {
        let sig = if body.is_none() { self.typed.fns.get(&def) } else { None };
        for (i, a) in args.iter().enumerate() {
            let pty = match body {
                Some(b) => (i < b.arg_count).then(|| b.local(Local(i as u32 + 1)).ty),
                None => sig.and_then(|s| s.params.get(i)).map(|p| p.ty),
            };
            let (v, from) = self.operand_typed(a, pty)?;
            values.push(match pty {
                Some(p) => self.scalar_as(v, from, p),
                None => v,
            });
        }
        Ok(())
    }

    /// The parameter types of the function `def`.
    pub(crate) fn param_types(&self, def: DefId) -> Vec<TyId> {
        match self.bodies.get(&def) {
            Some(b) => b.args().map(|a| b.local(a).ty).collect(),
            None => self.typed.fns.get(&def).map(|s| s.params.iter().map(|p| p.ty).collect()).unwrap_or_default(),
        }
    }

    /// Enters `body` with the argument values `args` (the result goes to `return_to`, or for a frame the runtime
    /// started, to [`Machine::returned`]).
    pub(crate) fn enter(&mut self, body: &'a crate::datastructures::ir::mir::Body, args: &[Val], return_to: Option<ReturnTo<'a>>) -> Run<()> {
        let called = return_to.is_some();
        self.push_frame(body, return_to)?;
        for (arg, v) in body.args().zip(args) {
            let ty = body.local(arg).ty;
            let addr = self.local_addr(arg);
            self.write(addr, ty, v)?;
        }
        if called { self.proofs_at_entry(body) } else { Ok(()) }
    }

    /// Stores the result `v` of a call into the caller's `destination` (nothing if it has no value).
    pub(crate) fn store_result(&mut self, destination: &Place, v: Val) -> Run<()> {
        let d = self.place(destination)?;
        match d.sized() {
            Some(ty) if !self.layouts.is_zst(ty) => self.write_to_place(destination, d.addr, ty, v),
            _ => Ok(()),
        }
    }

    /// `return`: pops the frame and hands its result to the caller.
    fn return_from_frame(&mut self) -> Run<()> {
        if self.proofs.is_some() {
            self.proofs_at_return(self.frame().body)?;
        } else if self.fast_return() {
            return Ok(());
        }
        let ret_ty = self.frame().body.local(RETURN_PLACE).ty;
        let addr = self.local_addr(RETURN_PLACE);
        let value = self.read(ret_ty, addr)?;
        let frame = self.pop_frame();
        match frame.return_to {
            Some(ReturnTo { destination, target }) => {
                self.store_result(destination, value)?;
                self.goto(target);
            }
            None => self.returned = Some((value, frame.destructor)),
        }
        Ok(())
    }

    /// Calls the function `def` from the runtime with the argument values `args` and runs it to its return; its
    /// result, and the state of the destructor arguments `destructor` (for an implicit destructor) at its end.
    /// Afterwards the statement that needed the call goes on: if one of its checks fails, the message names the place
    /// of that statement, not one in `def`.
    pub(crate) fn call_nested(&mut self, def: DefId, args: Vec<Val>, destructor: Option<DestructorArgs>) -> Run<(Val, Option<DestructorArgs>)> {
        let Some(body) = self.bodies.get(&def) else { return Err(self.unsupported("a runtime call of a function without body")) };
        let (depth, span) = (self.frames.len(), self.span);
        self.enter(body, &args, None)?;
        if let Some(f) = self.frames.last_mut() {
            f.destructor = destructor;
        }
        if destructor.is_some() {
            self.receiver_is_a_copy();
        }
        let task = self.current;
        self.tasks[task].nested += 1;
        self.nested_runs += 1;
        let result = self.run_until(depth);
        self.tasks[task].nested -= 1;
        self.nested_runs -= 1;
        result?;
        self.span = span;
        Ok(self.returned.take().expect("the frame returned"))
    }

    /// Runs the program: initializes the globals, runs the entry hooks in use and `main` (with the tasks it starts),
    /// and destroys the globals. Returns the exit status (`main`'s result, 0 for a `main` without one).
    pub(crate) fn run_program(&mut self) -> Run<i32> {
        let Some(main) = self.typed.main else { return Err(Stop::Unsupported("a program without `main`".into())) };
        self.init_globals()?;
        for hook in self.entry_hooks() {
            let args = match self.param_types(hook).len() {
                0 => Vec::new(),
                // `receive_args(argc, argv)`: the arguments reach the program through the host instead
                _ => vec![Val::Scalar(0), Val::Scalar(0)],
            };
            self.call_nested(hook, args, None)?;
        }
        let Some(body) = self.bodies.get(&main) else { return Err(Stop::Unsupported("`main` without a body".into())) };
        self.enter(body, &[], None)?;
        self.run_tasks(&|m: &Self| m.tasks[0].state == super::scheduler::TaskState::Done)?;
        let (status, _) = self.returned.take().expect("`main` returned");
        self.audit_at_exit()?;
        self.drop_globals()?;
        Ok(match status {
            Val::Scalar(bits) => i32::from(bits as u8),
            _ => 0,
        })
    }

    /// Runs the initializers of the globals in their initialization order (`@tls` ones after the others, as the main
    /// thread runs them).
    pub(super) fn init_globals(&mut self) -> Run<()> {
        self.init_globals_of(false)?;
        self.init_globals_of(true)
    }

    /// Initializes the `@tls` globals of a task that starts.
    pub(crate) fn init_tls_globals(&mut self) -> Run<()> {
        self.init_globals_of(true)
    }

    /// Runs the initializers of one group of globals: the `@tls` ones (`tls`, of the running task) or the others.
    fn init_globals_of(&mut self, tls: bool) -> Run<()> {
        for def in self.globals_in_order(tls) {
            self.init_global(def)?;
        }
        Ok(())
    }

    /// Runs the initializer of the global `def` (none for a folded constant) and stores its value.
    pub(crate) fn init_global(&mut self, def: DefId) -> Run<()> {
        if self.typed.static_consts.contains_key(&def) || !self.bodies.contains_key(&def) {
            return Ok(());
        }
        let (v, _) = self.call_nested(def, Vec::new(), None)?;
        let ty = self.global_ty(def);
        if !self.layouts.is_zst(ty) {
            let addr = self.global_addr(def)?;
            self.write(addr, ty, &v)?;
        }
        Ok(())
    }

    /// Destroys the globals in the reverse initialization order (`@tls` ones first).
    fn drop_globals(&mut self) -> Run<()> {
        self.drop_globals_of(true)?;
        self.drop_globals_of(false)
    }

    /// Destroys the `@tls` globals of a task that ends.
    pub(crate) fn drop_tls_globals(&mut self) -> Run<()> {
        self.drop_globals_of(true)
    }

    /// Destroys one group of globals in the reverse initialization order.
    fn drop_globals_of(&mut self, tls: bool) -> Run<()> {
        for def in self.globals_in_order(tls).into_iter().rev() {
            let ty = self.global_ty(def);
            if self.layouts.needs_drop(ty) {
                let addr = self.global_addr(def)?;
                self.drop_in_place(addr, ty)?;
            }
        }
        Ok(())
    }

    /// The globals of one group in the initialization order: the `@tls` ones (`tls`) or the others.
    fn globals_in_order(&self, tls: bool) -> Vec<DefId> {
        self.typed.init_order.iter().copied().filter(|d| self.typed.tls_statics.contains(d) == tls).collect()
    }

    /// The entry hooks to run before `main` (`@entry_hook`): those of the modules of which the program runs other
    /// code, in the order of the modules (as `c_parts::globals` chooses them).
    fn entry_hooks(&self) -> Vec<DefId> {
        let known = |d: &DefId| (d.0 as usize) < self.program.defs.len();
        let mut hooks: Vec<DefId> = self.typed.fns.iter().filter(|(_, s)| s.entry_hook).map(|(d, _)| *d).collect();
        hooks.retain(|h| {
            let module = self.program.def(*h).module;
            self.bodies.keys().filter(|d| known(d)).any(|d| d != h && self.program.def(*d).module == module)
        });
        hooks.sort_by_key(|h| (self.program.def(*h).module, *h));
        hooks
    }

    /// The panic naming the error `error` (`errors.md#panics`), as `oofrt_panic_error_text` writes it.
    fn panic_error(&mut self, error: &Operand, call: Option<&str>, traced: bool, text: Option<&Operand>, span: Span) -> Run<Stop> {
        let error_ty = match error {
            Operand::Const(Const::VariantId(_)) => None,
            _ => self.operand_typed(error, None)?.1,
        };
        let held = error_ty.filter(|t| self.typed.types.error_word(*t).is_none());
        let (name, value, traced_id) = match held {
            Some(ty) => {
                let value = match text {
                    Some(t) => Some(self.text_of(t)?),
                    None => None,
                };
                (format!("of type `{}`", self.layouts.ty_text(ty)), value, u32::MAX)
            }
            None => {
                let id = self.operand(error, None)?.bits() as u32;
                (self.variant_name(id, true), None, id)
            }
        };

        let (sep, value) = match &value {
            Some(v) => (": ", String::from_utf8_lossy(&v[..v.len().min(256)]).into_owned()),
            None => ("", String::new()),
        };
        let (file, line, col) = crate::utils::items::location(self.program, self.frame().module, span.lo);
        let trace = if traced && traced_id != 0 { self.panic_trace(traced_id) } else { String::new() };
        Ok(Stop::Panic(match call {
            Some(callee) => format!("panic: unhandled error {name} from call to {callee}{sep}{value}\n  at {file}:{line}:{col}\n{trace}"),
            None => format!("panic: error {name}{sep}{value}\n  at {file}:{line}:{col}\n{trace}"),
        }))
    }

    /// The bytes of the growable array of `char`s an operand holds.
    fn text_of(&mut self, op: &Operand) -> Run<Vec<u8>> {
        let (v, ty) = self.operand_typed(op, None)?;
        let (Val::Bytes(b), Some(ty)) = (&v, ty) else { return Err(self.unsupported("the text of an error")) };
        self.text_in(b, ty)
    }

    /// The bytes of the growable array of `char`s of the type `ty` whose representation is `bytes`.
    pub(crate) fn text_in(&mut self, bytes: &[u8], ty: TyId) -> Run<Vec<u8>> {
        let data = Addr(get_u64(bytes, self.layouts.member(ty, Member::Data)));
        let len = get_u64(bytes, self.layouts.member(ty, Member::Len));
        self.mem.read(data, len).map(<[u8]>::to_vec).or_fault(self)
    }

    /// The name of the variant with the variant id `id` (`?` for none): qualified by its enum (`Enum::V`) or not.
    pub(crate) fn variant_name(&self, id: u32, qualified: bool) -> String {
        let Some(def) = id.checked_sub(1).and_then(|i| self.typed.variant_ids.ids.get(i as usize)) else {
            return "?".to_string();
        };
        let d = self.program.def(*def);
        match (qualified, d.parent) {
            (true, Some(set)) => format!("{}::{}", self.program.def(set).name, d.name),
            (true, None) => format!("?::{}", d.name),
            (false, _) => d.name.clone(),
        }
    }
}
