//! Terminators and calls.

use std::fmt::Write as _;

use super::{FnCx, lent_expr, local_expr};
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Callee, Const, Lent, Operand, Origin, Place, RETURN_PLACE, TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::codegen::{Cx, c_str, stack_usage};

impl Cx<'_> {
    /// The C statement of a block's terminator.
    pub(super) fn terminator(&mut self, f: &mut FnCx, block: &BasicBlock) {
        let term = &block.terminator;
        let origin = term.origin;
        let code = match &term.kind {
            TerminatorKind::Goto(b) => format!("goto bb{};", b.0),
            TerminatorKind::If { cond, then, else_ } => {
                let c = self.operand(f, cond, Some(self.typed.common.bool));
                format!("if ({c}) goto bb{}; else goto bb{};", then.0, else_.0)
            }
            TerminatorKind::Switch { value, targets, otherwise } => {
                let ty = self.operand_ty(f, value);
                let mut v = self.operand(f, value, ty);
                let cty = match ty {
                    Some(t) => {
                        if let TyKind::Enum { .. } = self.kind(t) {
                            v = format!("({v}).tag");
                            "int64_t".to_string()
                        } else {
                            self.cty(t)
                        }
                    }
                    None => "uint64_t".to_string(),
                };
                let mut s = format!("switch ({v}) {{");
                for (val, target) in targets {
                    let _ = write!(s, " case ({cty})UINT64_C({}): goto bb{};", *val as u64, target.0);
                }
                let _ = write!(s, " default: goto bb{}; }}", otherwise.0);
                s
            }
            TerminatorKind::Call { callee, args, destination, target, lent } => {
                let need = self.stack_need(f, args);
                let call = self.call(f, callee, args, lent, destination, origin);
                let (begin, end) = self.pinned_window(f);
                format!("{need}{begin}{call}{end} goto bb{};", target.0)
            }
            TerminatorKind::Return => {
                let mut s = self.end_frame(f);
                if self.is_zst(f.body.local(RETURN_PLACE).ty) {
                    s.push_str("return;");
                } else {
                    let _ = write!(s, "return {};", local_expr(f, RETURN_PLACE));
                }
                s
            }
            TerminatorKind::Panic(msg) => format!("{};", self.panic_call(f, msg, origin)),
            // an error that is no variant id is named by its type (D228)
            TerminatorKind::PanicError { error, call, traced, text }
                if let Some(ty) = self.held_error_ty(f, error) =>
            {
                let name = c_str(format!("of type `{}`", self.ty_text(ty)).as_bytes());
                let callee = call.as_ref().map(|c| c_str(c.as_bytes())).unwrap_or_else(|| "NULL".into());
                let (file, line, col) = self.location(f.module, origin.span.lo);
                let traced_id = if *traced { "OOFRT_TRACE_VALUE" } else { "0" };
                let file = c_str(file.as_bytes());
                // the text of the error, a `[char]` (D228)
                let (data, len) = match text {
                    Some(t) => {
                        let ty = self.operand_ty(f, t);
                        let v = self.operand(f, t, ty);
                        (format!("(const uint8_t *)({v}).data"), format!("({v}).len"))
                    }
                    None => ("NULL".to_string(), "0".to_string()),
                };
                format!("oofrt_panic_error_text({traced_id}, {name}, {data}, {len}, {callee}, {file}, {line}, {col});")
            }
            TerminatorKind::PanicError { error, call, traced, .. } => {
                let names = self.error_names(true);
                let e = self.operand(f, error, None);
                let callee = call.as_ref().map(|c| c_str(c.as_bytes())).unwrap_or_else(|| "NULL".into());
                let (file, line, col) = self.location(f.module, origin.span.lo);
                // the runtime prints the trace of the error unless it is a new one (id 0: none)
                let traced_id = if *traced { e.clone() } else { "0".to_string() };
                let file = c_str(file.as_bytes());
                format!("oofrt_panic_error({traced_id}, {names}[{e}], {callee}, {file}, {line}, {col});")
            }
            TerminatorKind::Unreachable => "__builtin_unreachable();".to_string(),
        };
        let _ = writeln!(f.out, "    {code}");
    }

    /// The C code before and after the call that ends the current block if a pinned window (`hbc::pins`) starts
    /// or ends with it: the start pins the address of the window's link, the end applies the updates netted
    /// meanwhile.
    fn pinned_window(&mut self, f: &FnCx) -> (String, String) {
        let block = BlockId(f.at.0 as u32);
        let (mut begin, mut end) = (String::new(), String::new());
        for (k, w) in f.body.pinned.iter().enumerate() {
            if w.first == block {
                let pin = local_expr(f, w.pin);
                begin = format!("oof_pin_{k} = oofrt_pin_begin((const void *){pin}); ");
            }
            if w.last == block {
                end = format!(" oofrt_pin_end(oof_pin_{k});");
            }
        }
        (begin, end)
    }

    /// `dest = callee(args);` (zero-sized arguments and results omitted), followed by the lending flags `lent` of the
    /// callee's flagged parameters.
    pub(super) fn call(
        &mut self,
        f: &mut FnCx,
        callee: &Callee,
        args: &[Operand],
        lent: &[Lent],
        dest: &Place,
        origin: Origin,
    ) -> String {
        let d = self.place(f, dest);
        let dty = self.place_ty(&d);
        let dest_zst = dty.map(|t| self.is_zst(t)).unwrap_or(true);
        let callee_expr = match callee {
            Callee::Intrinsic { kind, site } => return self.intrinsic(f, *kind, *site, args, &d, origin),
            Callee::Spawn(s) => return self.spawn(f, s, args, &d, origin),
            Callee::Fn(def) => self.fn_name(*def),
            Callee::Indirect(op) => {
                let v = self.operand(f, op, None);
                format!("({v})")
            }
        };
        // expected parameter types (for `none` constants)
        let param_tys: Vec<TyId> = match callee {
            Callee::Fn(def) => match self.bodies.get(def) {
                Some(b) => b.args().map(|a| b.local(a).ty).collect(),
                None => self.typed.fns.get(def).map(|s| s.params.iter().map(|p| p.ty).collect()).unwrap_or_default(),
            },
            _ => Vec::new(),
        };
        let mut vals = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let pty = param_tys.get(i).copied();
            if pty.map(|t| self.is_zst(t)).unwrap_or(false) || self.is_zst_operand(f, a) {
                continue;
            }
            vals.push(self.operand(f, a, pty));
        }
        // a flag the call does not pass is cleared: the callee then checks its accesses against all views
        let flags = match callee {
            Callee::Fn(def) => self.bodies.get(def).map_or(0, |b| b.lending_flags.len()),
            _ => 0,
        };
        vals.extend((0..flags).map(|i| lent_expr(lent.get(i).unwrap_or(&Lent::No))));
        let call = format!("{callee_expr}({})", vals.join(", "));
        if dest_zst { format!("{call};") } else { format!("{} = {call};", d.expr) }
    }

    /// The type of the error `error` of a panic if it is held as a value (D228), not as a variant id.
    fn held_error_ty(&mut self, f: &FnCx, error: &Operand) -> Option<TyId> {
        if let Operand::Const(Const::VariantId(_)) = error {
            return None;
        }
        self.operand_ty(f, error).filter(|t| self.typed.types.error_word(*t).is_none())
    }

    /// The stack check before the call of the current block if it enters a recursion bounded by the input
    /// (`oofrt_stack_need`, `hbc::stack`): the length of the sequence and the position behind the link argument.
    fn stack_need(&mut self, f: &FnCx, args: &[Operand]) -> String {
        let Some((k, _, check)) = self.stack_needs.get(&(f.body.owner, f.at.0 as u32)).cloned() else {
            return String::new();
        };
        let Some(link) = args.get(check.arg).and_then(Operand::place) else { return String::new() };
        let seq = self.place(f, &check.seq_place(link));
        let len = self.len_expr(f, seq);
        let pos = self.operand(f, &Operand::Copy(check.pos_place(link)), None);
        let site = Cx::stack_need_site(&check);
        let budget = stack_usage::need_budget_symbol(k);
        format!(
            "oofrt_stack_need((uintptr_t)__builtin_frame_address(0), (uint64_t)({len}), (uint64_t)({pos}), {budget}, \
             &{site}); "
        )
    }
}
