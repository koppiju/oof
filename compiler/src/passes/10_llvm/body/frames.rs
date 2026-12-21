//! Variables stored as roots (the C backend's `_N_r`, `headers.rs`): their storage, their metadata when their
//! storage starts and ends, and the stack check of a function.

use super::FnLl;
use crate::datastructures::ir::mir::{Local, Operand};
use crate::passes::codegen::{Cx, stack_usage};
use crate::passes::llvm::Gen;
use crate::passes::llvm::body::arith::convert;
use crate::datastructures::layout::Metadata;
use crate::passes::llvm::Ll;
use crate::passes::llvm::ir::{Scalar, Value};
use crate::passes::llvm::layout::Layout;

/// The header words of a variable stored as a root, as the runtime initializes them (`OOFRT_FRAME_HEADER`,
/// `OOFRT_SMU_FRAME_HEADER`): no links, no views (unlocked shared-mutable storage), the frame-root marker as owner.
fn frame_header(sync: bool) -> [i128; 3] {
    let unlocked: i128 = if sync { (1i128 << 30) << 32 } else { 0 };
    [0, unlocked, 1]
}

/// The layout of the storage of a variable of layout `value` stored as a root (`struct { oofrt_frame_header h; T v;
/// }` with headers, `struct { _Alignas(OOFRT_GRANULE) T v; }` with the metadata in a table) and the offset of its
/// value.
pub(crate) fn frame_storage(metadata: Metadata, value: Layout) -> (Layout, u64) {
    let (header, align) = match metadata {
        Metadata::Header => (24, value.align.max(8)),
        Metadata::Table => (0, value.align.max(16)),
    };
    let offset = (header as u64).next_multiple_of(value.align.max(1));
    (Layout { size: (offset + value.size.max(1)).next_multiple_of(align), align }, offset)
}

impl Ll<'_, '_> {
    /// Gives the locals stored as roots their initial metadata.
    pub(crate) fn init_frames(&mut self, f: &mut FnLl) {
        let locals: Vec<Local> = f.frames.keys().copied().collect();
        for l in locals {
            self.frame_reset(f, l);
        }
    }

    /// Gives the local `l` stored as a root its initial metadata again (its storage starts anew).
    pub(crate) fn frame_reset(&mut self, f: &mut FnLl, l: Local) {
        let start = f.frames[&l].clone();
        let sync = f.body.local(l).sync;
        match self.cx.headers.metadata() {
            Metadata::Header => {
                for (k, word) in frame_header(sync).into_iter().enumerate() {
                    let at = f.b.offset(&start, 8 * k as u64);
                    f.b.store(&Value::int(Scalar::I64, word), &at);
                }
            }
            Metadata::Table => {
                let size = self.frame_size(f, l);
                let args = [start, Value::int(Scalar::I64, size as i128), Value::bool(sync), Value::bool(true)];
                self.rt(&mut f.b, "oofrt_variable_enter", &args);
            }
        }
    }

    /// The size of the storage of the local `l` stored as a root.
    fn frame_size(&mut self, f: &FnLl, l: Local) -> u64 {
        let layout = self.repr(f.body.local(l).ty).layout();
        frame_storage(self.cx.headers.metadata(), layout).0.size
    }

    /// Takes the storage of the local `l` out of the exposed objects when it ends, if the program exposes any
    /// (the C backend's `forget_frame`).
    pub(crate) fn forget_frame(&mut self, f: &mut FnLl, l: Local) {
        if !(self.cx.exposes && self.cx.headers.metadata() == Metadata::Header) || !f.frames.contains_key(&l) {
            return;
        }
        let value = f.local(l).cloned().expect("a root has a value");
        let root = f.frames[&l].clone();
        self.rt(&mut f.b, "oofrt_forget", &[value, root]);
    }

    /// Ends the storage of the locals stored as roots when the function returns.
    pub(crate) fn end_frame(&mut self, f: &mut FnLl) {
        let locals: Vec<Local> = f.frames.keys().copied().collect();
        for l in locals {
            self.forget_frame(f, l);
            if self.cx.headers.metadata() == Metadata::Table {
                let start = f.frames[&l].clone();
                self.rt(&mut f.b, "oofrt_root_leave", &[start]);
            }
        }
    }

    /// The stack check of a function that checks the stack when it is entered (`OOFRT_STACK_CHECK`): the frame
    /// address against the limit of the thread, the slow path in the runtime.
    pub(crate) fn stack_check(&mut self, f: &mut FnLl, reported: usize) {
        let site = self.cx.stack_site(f.body.owner, f.module, reported);
        let site = Value::ptr(self.module.data(&site, false));
        let limit = Value::ptr(self.module.data("oofrt_stack_limit", true));
        let frame = f.b.value(Scalar::Ptr, "call ptr @llvm.frameaddress.p0(i32 0)");
        let frame = f.b.value(Scalar::I64, format!("ptrtoint ptr {} to i64", frame.text));
        let limit = f.b.load(Scalar::I64, &limit);
        let low = f.b.value(Scalar::I1, format!("icmp ult i64 {}, {}", frame.text, limit.text));
        let (slow, ok) = (f.b.fresh_label("stack.slow"), f.b.fresh_label("stack.ok"));
        f.b.cond_br(&low, &slow, &ok);
        f.b.label(&slow);
        self.rt(&mut f.b, "oofrt_stack_slow", &[frame, site]);
        f.b.br(&ok);
        f.b.label(&ok);
    }

    /// The stack check before the call of the current block if it enters a recursion bounded by the input
    /// (`oofrt_stack_need`, `hbc::stack`): the length of the sequence and the position behind the link argument.
    pub(crate) fn stack_need(&mut self, f: &mut FnLl, args: &[Operand]) -> Gen<()> {
        let Some((k, _, check)) = self.cx.stack_needs.get(&(f.body.owner, f.block as u32)).cloned() else {
            return Ok(());
        };
        let Some(link) = args.get(check.arg).and_then(Operand::place) else { return Ok(()) };
        let seq = self.place(f, &check.seq_place(link))?;
        let len = self.len(f, seq)?;
        let pos = self.operand(f, &Operand::Copy(check.pos_place(link)), None)?.scalar()?;
        let pos = convert(&mut f.b, &pos, false, Scalar::I64);
        let site = Cx::stack_need_site(&check);
        let site = Value::ptr(self.module.data(&site, false));
        let budget = Value::ptr(self.module.data(&stack_usage::need_budget_symbol(k), false));
        let frame = f.b.value(Scalar::Ptr, "call ptr @llvm.frameaddress.p0(i32 0)");
        let frame = f.b.value(Scalar::I64, format!("ptrtoint ptr {} to i64", frame.text));
        self.rt(&mut f.b, "oofrt_stack_need", &[frame, len, pos, budget, site]);
        Ok(())
    }

}
