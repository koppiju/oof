//! Terminators and calls.

use super::FnLl;
use super::operands::Op;
use crate::datastructures::ir::mir::{
    BasicBlock, Callee, Const, Lent, Operand, Origin, Place, TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::llvm::abi::Arg;
use crate::passes::llvm::body::arith::convert;
use crate::passes::llvm::ir::{Scalar, Value};
use crate::passes::llvm::layout::Repr;
use crate::passes::llvm::{Gen, Ll};

impl Ll<'_, '_> {
    /// The terminator of a block.
    pub(crate) fn terminator(&mut self, f: &mut FnLl, block: &BasicBlock) -> Gen<()> {
        let term = &block.terminator;
        let origin = term.origin;
        match &term.kind {
            TerminatorKind::Goto(b) => {
                self.enter_bulk_loop(f, *b)?;
                f.b.br(&format!("bb{}", b.0));
            }
            TerminatorKind::If { cond, then, else_ } => {
                let c = self.operand(f, cond, Some(self.cx.typed.common.bool))?.scalar()?;
                let c = convert(&mut f.b, &c, false, Scalar::I1);
                f.b.cond_br(&c, &format!("bb{}", then.0), &format!("bb{}", else_.0));
            }
            TerminatorKind::Switch { value, targets, otherwise } => self.switch(f, value, targets, otherwise.0)?,
            TerminatorKind::Call { callee, args, destination, target, lent } => {
                self.stack_need(f, args)?;
                self.pin_begin(f)?;
                self.call(f, callee, args, lent, destination, origin)?;
                self.pin_end(f);
                f.b.br(&format!("bb{}", target.0));
            }
            TerminatorKind::Return => {
                self.end_frame(f);
                match self.return_value(f) {
                    Some(v) => f.b.terminate(format!("ret {}", v.typed())),
                    None => f.b.terminate("ret void"),
                }
            }
            TerminatorKind::Panic(msg) => self.panic(f, msg, origin),
            TerminatorKind::PanicError { error, call, traced, text } => {
                self.panic_error(f, error, call.as_deref(), *traced, text.as_ref(), origin)?
            }
            TerminatorKind::Unreachable => f.b.terminate("unreachable"),
        }
        Ok(())
    }

    /// `switch` on an integer value (the tag of an enum).
    fn switch(&mut self, f: &mut FnLl, value: &Operand, targets: &[(u128, crate::datastructures::ir::mir::BlockId)], otherwise: u32) -> Gen<()> {
        let (v, ty) = self.operand_typed(f, value, None)?;
        let v = match ty.map(|t| (t, self.cx.kind(t).clone())) {
            Some((t, TyKind::Enum { def, .. })) => {
                let Op::Address(addr) = v else { return Err("an enum value that is not in memory".into()) };
                let repr = self.cx.typed.enums.get(&def).map(|s| s.repr).ok_or("an unknown enum")?;
                let tag = self.repr(repr).scalar().ok_or("an enum tag that is not an integer")?;
                self.load_member(f, &addr, t, "tag", tag)
            }
            _ => v.scalar()?,
        };
        let mut seen = std::collections::HashSet::new();
        let cases: Vec<String> = targets
            .iter()
            .filter_map(|(val, target)| {
                let c = Value::int(v.ty, *val as u64 as i64 as i128);
                seen.insert(c.text.clone()).then(|| format!("{}, label %bb{}", c.typed(), target.0))
            })
            .collect();
        f.b.terminate(format!("switch {}, label %bb{otherwise} [ {} ]", v.typed(), cases.join(" ")));
        Ok(())
    }

    /// Before the call that ends the current block: the start of a pinned window (`hbc::pins`) pins the address held
    /// in the window's link.
    fn pin_begin(&mut self, f: &mut FnLl) -> Gen<()> {
        for (k, w) in f.body.pinned.iter().enumerate() {
            if w.first.0 as usize == f.block {
                let pin = f.local(w.pin).cloned().ok_or("a pin without value")?;
                let addr = f.b.load(Scalar::Ptr, &pin);
                let state = f.pins[k].clone();
                let params = [("void *".to_string(), "s"), ("const void *".to_string(), "a")];
                let body = "_Static_assert(sizeof(oofrt_pin_state) <= 64, \"pin state\"); \
                            *(oofrt_pin_state *)s = oofrt_pin_begin(a);";
                self.call_helper(&mut f.b, &params, body, &[state, addr]);
            }
        }
        Ok(())
    }

    /// After the call that ends the current block: the end of a pinned window applies the netted count updates.
    fn pin_end(&mut self, f: &mut FnLl) {
        for (k, w) in f.body.pinned.iter().enumerate() {
            if w.last.0 as usize == f.block {
                let state = f.pins[k].clone();
                let params = [("void *".to_string(), "s")];
                self.call_helper(&mut f.b, &params, "oofrt_pin_end(*(oofrt_pin_state *)s);", &[state]);
            }
        }
    }

    /// `dest = callee(args)` (values without storage omitted), with the lending flags `lent` of the callee's flagged
    /// parameters.
    fn call(&mut self, f: &mut FnLl, callee: &Callee, args: &[Operand], lent: &[Lent], dest: &Place, origin: Origin) -> Gen<()> {
        let (abi, param_tys, flags, mut values) = match callee {
            Callee::Intrinsic { kind, site } => return self.intrinsic(f, *kind, *site, args, dest, origin),
            Callee::Spawn(s) => return self.spawn(f, s, args, dest, origin),
            Callee::Fn(def) => {
                if self.cx.typed.implicit_destructor_owner(*def).is_some() {
                    return Err("a direct call of an implicit destructor".into());
                }
                let abi = self.fn_abi(*def)?;
                let (tys, flags) = match self.cx.bodies.get(def) {
                    Some(b) => (b.args().map(|a| b.local(a).ty).collect(), b.lending_flags.len()),
                    None => (self.cx.typed.fns[def].params.iter().map(|p| p.ty).collect(), 0),
                };
                (abi, tys, flags, Vec::new())
            }
            Callee::Indirect(op) => {
                let (fp, fn_ty) = self.operand_typed(f, op, None)?;
                let fn_ty = fn_ty.ok_or("a call through a value of unknown type")?;
                let fp = fp.scalar()?;
                let result = self.place(f, dest)?.sized().ok_or("a call into an unsized place")?;
                let abi = self.indirect_call(fn_ty, result, &fp)?;
                let tys = match self.cx.kind(fn_ty) {
                    TyKind::Fn(fty) => fty.params.clone(),
                    _ => Vec::new(),
                };
                // an adapter takes the pointer first
                let leading = if abi.callee == fp.text { Vec::new() } else { vec![Arg::Scalar(fp)] };
                (abi, tys, 0, leading)
            }
        };
        for (i, a) in args.iter().enumerate() {
            let pty = param_tys.get(i).copied();
            if pty.is_some_and(|t| self.cx.is_zst(t)) {
                continue;
            }
            let (v, ty) = self.operand_typed(f, a, pty)?;
            match v {
                Op::Zst => {}
                Op::Scalar(s) => {
                    let want = pty.and_then(|t| self.repr(t).scalar()).unwrap_or(s.ty);
                    let signed = ty.is_some_and(|t| self.is_signed(t));
                    values.push(Arg::Scalar(convert(&mut f.b, &s, signed, want)));
                }
                Op::Address(addr) => values.push(Arg::Address(addr)),
            }
        }
        // a flag the call does not pass is cleared: the callee then checks its accesses against all views
        for i in 0..flags {
            let flag = match lent.get(i).unwrap_or(&Lent::No) {
                Lent::No => Value::bool(false),
                Lent::Yes => Value::bool(true),
                Lent::IfLent(p) => f.lending.get(p).cloned().ok_or("a lending flag of an unflagged parameter")?,
            };
            values.push(Arg::Scalar(flag));
        }
        if values.len() != abi.params.len() {
            return Err("a call whose arguments do not match the callee's parameters".into());
        }
        // an aggregate result goes straight into its destination when nothing else can reach that during the call
        // (the callee's result address is `noalias`); otherwise into a temporary, copied after the call
        let d = self.place(f, dest)?;
        let dest_size = d.sized().map(|t| self.layouts.layout(self.cx, t).size);
        let direct = matches!(&abi.ret, Repr::Aggregate(l) if dest_size == Some(l.size)) && self.writable_by_call(f, dest, args);
        let result = match abi.ret {
            Repr::Aggregate(_) if direct => Some(d.addr.clone()),
            Repr::Aggregate(l) => Some(f.b.alloca(l.size, l.align)),
            _ => None,
        };
        let returned = abi.call(&mut f.b, &values, result.as_ref());
        if direct {
            return Ok(());
        }
        let Some(dty) = d.sized() else { return Ok(()) };
        let result = match (returned, result) {
            (Some(v), _) => {
                let to = self.repr(dty).scalar().unwrap_or(v.ty);
                Op::Scalar(convert(&mut f.b, &v, false, to))
            }
            (None, Some(tmp)) => Op::Address(tmp),
            (None, None) => Op::Zst,
        };
        self.write_to_place(f, dest, &d.addr, dty, &result);
        Ok(())
    }

    /// Whether a call can write its aggregate result straight into `dest`: a whole local of the function (no part
    /// of one, no global) whose address the function never takes, that is no root kept in a frame nor the cell of a
    /// `lock` binding, and that no argument of the call (`args`) names. Nothing but the callee's result address then
    /// reaches the local during the call.
    fn writable_by_call(&self, f: &FnLl, dest: &Place, args: &[Operand]) -> bool {
        let local = dest.local;
        dest.global.is_none()
            && dest.projection.is_empty()
            && !f.addressed.contains(&local)
            && !f.frames.contains_key(&local)
            && !f.cells.contains_key(&local)
            && !args.iter().filter_map(Operand::place).any(|p| p.global.is_none() && p.local == local)
    }

    /// A panic naming the error `error` (`errors.md#panics`): by its variant name, or by its type if it is held as a
    /// value (D228), with its text.
    fn panic_error(
        &mut self,
        f: &mut FnLl,
        error: &Operand,
        call: Option<&str>,
        traced: bool,
        text: Option<&Operand>,
        origin: Origin,
    ) -> Gen<()> {
        let (file, line, col) = self.cx.location(f.module, origin.span.lo);
        let file = Value::ptr(self.module.c_str(file.as_bytes()));
        let callee = match call {
            Some(c) => Value::ptr(self.module.c_str(c.as_bytes())),
            None => Value::null(),
        };
        let (line, col) = (Value::int(Scalar::I32, line as i128), Value::int(Scalar::I32, col as i128));
        if let Some(ty) = self.held_error_ty(f, error)? {
            let name = format!("of type `{}`", self.cx.ty_text(ty));
            let name = Value::ptr(self.module.c_str(name.as_bytes()));
            let traced_id = Value::int(Scalar::I32, if traced { u32::MAX as i128 } else { 0 });
            // the text of the error, a `[char]` (D228)
            let (data, len) = match text {
                Some(t) => {
                    let (v, ty) = self.operand_typed(f, t, None)?;
                    let (Op::Address(buf), Some(ty)) = (v, ty) else { return Err("the text of an error".into()) };
                    (self.load_member(f, &buf, ty, "data", Scalar::Ptr), self.load_member(f, &buf, ty, "len", Scalar::I64))
                }
                None => (Value::null(), Value::int(Scalar::I64, 0)),
            };
            let args = [traced_id, name, data, len, callee, file, line, col];
            self.rt(&mut f.b, "oofrt_panic_error_text", &args);
            return Ok(());
        }
        let names = self.cx.error_names(true);
        let names = Value::ptr(self.module.data(names, false));
        let e = self.operand(f, error, None)?.scalar()?;
        let index = f.b.int_cast(&e, Scalar::I64, false);
        let slot = f.b.element(&names, &index, 8);
        let name = f.b.load(Scalar::Ptr, &slot);
        // the runtime prints the trace of the error unless it is a new one (id 0: none)
        let traced_id = if traced { e.clone() } else { Value::int(Scalar::I32, 0) };
        self.rt(&mut f.b, "oofrt_panic_error", &[traced_id, name, callee, file, line, col]);
        Ok(())
    }

    /// The type of the error `error` of a panic if it is held as a value (D228), not as a variant id.
    fn held_error_ty(&mut self, f: &mut FnLl, error: &Operand) -> Gen<Option<TyId>> {
        if let Operand::Const(Const::VariantId(_)) = error {
            return Ok(None);
        }
        let ty = self.operand_ty(f, error)?;
        Ok(ty.filter(|t| self.cx.typed.types.error_word(*t).is_none()))
    }
}
