//! The iterations of a loop that copies or repeats plain data ([`BulkLoop`]), made at once where the loop is entered:
//! one growth of the array, one `memcpy` or a loop that does nothing but store the value (which LLVM turns into a
//! `memset` or vectorizes), one update of the length. The counter is at its limit then, so the loop ends when its
//! header tests it.

use super::FnLl;
use super::intrinsics::Growth;
use super::operands::Op;
use crate::datastructures::ir::mir::{BlockId, Operand, Place};
use crate::datastructures::types::ty::TyId;
use crate::passes::llvm::bulk_loops::{BulkLoop, BulkSource, BulkTarget};
use crate::passes::llvm::ir::{Scalar, Value};
use crate::passes::llvm::{Gen, Ll};

/// The end of the branch that closes a loop storing a value: it asks LLVM to vectorize it (`Module::part`).
const VECTORIZE: &str = "!llvm.loop !3";

/// The number of elements from which on a call of `memcpy` is faster than a loop that only loads and stores them. (A
/// loop of pushes is slower from the first element on.)
const FEW: u64 = 8;

/// The iterations a bulk loop makes at once: `count` of them (an `i64`, at least one), from the counter `first` on.
struct Rounds {
    first: Value,
    count: Value,
}

/// Where they store their elements of type `elem` with `size` bytes: from the address `to` on.
struct Stored {
    to: Value,
    elem: TyId,
    size: u64,
}

/// `bytes` bytes of memory from the address `start` on.
struct Range {
    start: Value,
    bytes: Value,
}

/// The size of `count` elements of `size` bytes.
fn bytes_of(f: &mut FnLl, count: &Value, size: u64) -> Value {
    if size == 1 { count.clone() } else { f.b.value(Scalar::I64, format!("mul i64 {}, {size}", count.text)) }
}

/// Goes on only if the two ranges have no byte in common, else jumps to `header`.
fn require_apart(f: &mut FnLl, a: &Range, b: &Range, header: &str) {
    let [a_end, b_end] = [a, b].map(|range| f.b.element(&range.start, &range.bytes, 1));
    let before = f.b.value(Scalar::I1, format!("icmp ule ptr {}, {}", a_end.text, b.start.text));
    let after = f.b.value(Scalar::I1, format!("icmp ule ptr {}, {}", b_end.text, a.start.text));
    let apart = f.b.value(Scalar::I1, format!("or i1 {}, {}", before.text, after.text));
    let copy = f.b.fresh_label("apart");
    f.b.cond_br(&apart, &copy, header);
    f.b.label(&copy);
}

impl Ll<'_, '_> {
    /// Before a jump from the current block to `header`: makes the iterations of the loop at once if it is a bulk loop
    /// that the jump enters.
    pub(crate) fn enter_bulk_loop(&mut self, f: &mut FnLl, header: BlockId) -> Gen<()> {
        let Some(bulk) = f.bulk_loops.get(&header).filter(|l| !l.blocks.contains(&BlockId(f.block as u32))).cloned()
        else {
            return Ok(());
        };
        let counter = f.local(bulk.counter).cloned().ok_or("a loop counter without value")?;
        let ty = f.body.local(bulk.counter).ty;
        let first = self.operand(f, &Operand::Copy(Place::local(bulk.counter)), Some(ty))?.scalar()?;
        let limit = self.operand(f, &bulk.limit, Some(ty))?.scalar()?;
        let (less, max) = if self.is_signed(ty) { ("slt", "smax") } else { ("ult", "umax") };
        let runs = f.b.value(Scalar::I1, format!("icmp {less} {}, {}", first.typed(), limit.text));
        let (start, done, header) = (f.b.fresh_label("bulk"), f.b.fresh_label("bulk.done"), format!("bb{}", header.0));
        f.b.cond_br(&runs, &start, &done);
        f.b.label(&start);
        // (as an unsigned number, the difference fits into the type of a signed counter as well)
        let count = f.b.value(first.ty, format!("sub {}, {}", limit.typed(), first.text));
        let count = f.b.int_cast(&count, Scalar::I64, false);
        let index = f.b.int_cast(&first, Scalar::I64, self.is_signed(ty));
        self.bulk_store(f, &bulk, &Rounds { first: index, count }, &header)?;
        f.b.label(&done);
        // the counter is at the limit, or was beyond it: LLVM sees in this form that the loop never runs, and removes
        // it
        let int = first.ty.name();
        self.module.intrinsic(&format!("declare {int} @llvm.{max}.{int}({int}, {int})"));
        let last = f.b.value(first.ty, format!("call {int} @llvm.{max}.{int}({}, {})", first.typed(), limit.typed()));
        f.b.store(&last, &counter);
        Ok(())
    }

    /// Stores the elements of the iterations `rounds` of `bulk`; jumps to `header` without any effect where the
    /// elements read may be stored to or relocated, or where the loop is faster.
    fn bulk_store(&mut self, f: &mut FnLl, bulk: &BulkLoop, rounds: &Rounds, header: &str) -> Gen<()> {
        match &bulk.target {
            BulkTarget::Elements(element) => {
                let to = self.place(f, element)?;
                let elem = to.sized().ok_or("an element without a size")?;
                let stored = self.stored(to.addr, elem);
                let read = self.read_range(f, &bulk.source, rounds, stored.size)?;
                if let Some(read) = &read {
                    let few = f.b.value(Scalar::I1, format!("icmp ult i64 {}, {FEW}", rounds.count.text));
                    let many = f.b.fresh_label("many");
                    f.b.cond_br(&few, header, &many);
                    f.b.label(&many);
                    let written = Range { start: stored.to.clone(), bytes: read.bytes.clone() };
                    require_apart(f, read, &written, header);
                }
                self.store_elements(f, &stored, &rounds.count, &bulk.source, read)
            }
            BulkTarget::Push { array, site, origin } => {
                let array = self.place(f, array)?;
                let (buf, buffer, elem, holder) = self.buffer_handle(f, array)?;
                let site = self.relocation_site(f, *site, *origin);
                let size = self.layouts.layout(self.cx, elem).size;
                // the growth frees the old storage, so the source has to be found and compared with it before. This
                // includes the part beyond the length, to which the loop appends elements that it may read later
                let read = self.read_range(f, &bulk.source, rounds, size)?;
                if let Some(read) = &read {
                    let start = self.load_member(f, &buf, buffer, "data", Scalar::Ptr);
                    let cap = self.load_member(f, &buf, buffer, "cap", Scalar::I64);
                    let storage = Range { start, bytes: bytes_of(f, &cap, size) };
                    require_apart(f, read, &storage, header);
                }
                let len = self.make_room(f, (&buf, buffer), &rounds.count, &Growth { elem, holder: &holder, site });
                let data = self.load_member(f, &buf, buffer, "data", Scalar::Ptr);
                let end = f.b.element(&data, &len, size);
                let stored = self.stored(end, elem);
                self.store_elements(f, &stored, &rounds.count, &bulk.source, read)?;
                let grown = f.b.value(Scalar::I64, format!("add i64 {}, {}", len.text, rounds.count.text));
                self.store_member(f, &buf, buffer, "len", &grown);
                Ok(())
            }
        }
    }

    fn stored(&mut self, to: Value, elem: TyId) -> Stored {
        Stored { to, elem, size: self.layouts.layout(self.cx, elem).size }
    }

    /// The memory that the iterations `rounds` read their elements of `size` bytes from; `None` if they repeat a value.
    fn read_range(&mut self, f: &mut FnLl, source: &BulkSource, rounds: &Rounds, size: u64) -> Gen<Option<Range>> {
        let start = match source {
            BulkSource::Elements(element) => self.place(f, element)?.addr,
            BulkSource::Behind(pointer) => {
                let pointer = self.operand(f, &Operand::Copy(Place::local(*pointer)), None)?.scalar()?;
                f.b.element(&pointer, &rounds.first, size)
            }
            BulkSource::Value(_) => return Ok(None),
        };
        Ok(Some(Range { start, bytes: bytes_of(f, &rounds.count, size) }))
    }

    /// Stores the `count` elements of `source`, which lie in `read` unless it is one value, to `stored`.
    fn store_elements(
        &mut self,
        f: &mut FnLl,
        stored: &Stored,
        count: &Value,
        source: &BulkSource,
        read: Option<Range>,
    ) -> Gen<()> {
        match (source, read) {
            (BulkSource::Value(value), _) => {
                let value = self.operand(f, value, Some(stored.elem))?;
                self.repeat_value(f, stored, count, &value);
            }
            (_, Some(Range { start, bytes })) => f.b.emit(format!(
                "call void @llvm.memcpy.p0.p0.i64(ptr {}, ptr {}, i64 {}, i1 false)",
                stored.to.text, start.text, bytes.text
            )),
            (_, None) => return Err("elements that are read from nowhere".into()),
        }
        Ok(())
    }

    /// Stores `value` to each of the `count` elements `stored`.
    fn repeat_value(&mut self, f: &mut FnLl, stored: &Stored, count: &Value, value: &Op) {
        let next = f.b.alloca(8, 8);
        f.b.store(&Value::int(Scalar::I64, 0), &next);
        let (repeat, done) = (f.b.fresh_label("repeat"), f.b.fresh_label("repeated"));
        f.b.label(&repeat);
        let i = f.b.load(Scalar::I64, &next);
        let slot = f.b.element(&stored.to, &i, stored.size);
        self.write(f, &slot, stored.elem, value);
        let i = f.b.value(Scalar::I64, format!("add nuw i64 {}, 1", i.text));
        f.b.store(&i, &next);
        let more = f.b.value(Scalar::I1, format!("icmp ult i64 {}, {}", i.text, count.text));
        f.b.terminate(format!("br i1 {}, label %{repeat}, label %{done}, {VECTORIZE}", more.text));
        f.b.label(&done);
    }
}
