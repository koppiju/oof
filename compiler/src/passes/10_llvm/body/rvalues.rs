//! Assignments of rvalues. An rvalue that builds an aggregate from parts builds it in a temporary first, so that
//! reading its operands never sees a part of the destination already written (the C backend's compound literals
//! have the same semantics).

use super::operands::Op;
use super::{FnLl, PlaceLl, PlaceTy, Root};
use crate::datastructures::ir::mir::{AggregateKind, ErrorExit, Operand, Origin, Place, Rvalue};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::llvm::ir::{Scalar, Value};
use crate::passes::llvm::layout::Repr;
use crate::passes::llvm::{Gen, Ll};

impl Ll<'_, '_> {
    /// `place = rv`.
    pub(crate) fn assign(&mut self, f: &mut FnLl, place: &Place, rv: &Rvalue, origin: Origin) -> Gen<()> {
        let d = self.place(f, place)?;
        let Some(dty) = d.sized() else { return Err("an assignment to an unsized place".into()) };
        if self.cx.is_zst(dty) {
            return Ok(());
        }
        let dst = d.addr;
        let v = match rv {
            Rvalue::Use(op) => match self.operand_typed(f, op, Some(dty))? {
                (v @ Op::Scalar(_), from) => Op::Scalar(self.scalar_as(f, v, from, dty)?),
                (v, _) => v,
            },
            Rvalue::Link { place, .. } => {
                let p = self.place(f, place)?;
                self.make_link(f, dty, p)?
            }
            Rvalue::RawAddr { place, .. } => Op::Scalar(self.raw_addr(f, place)?),
            Rvalue::Unary(op, a) => self.unary(f, dty, *op, a, origin)?,
            Rvalue::Binary(op, a, b) => self.binary(f, dty, *op, a, b, Some(origin))?,
            Rvalue::UncheckedBinary(op, a, b) => self.binary(f, dty, *op, a, b, None)?,
            Rvalue::Overflows(op, a, b) => self.overflows(f, dty, *op, a, b)?,
            Rvalue::Cast(op, to) => {
                let (v, from) = self.operand_typed(f, op, None)?;
                self.cast(f, from, *to, v)?
            }
            Rvalue::Some(op) => {
                let inner = match self.cx.kind(dty) {
                    TyKind::Optional(i) => Some(*i),
                    _ => None,
                };
                let v = self.operand(f, op, inner)?;
                let tmp = self.temp(f, dty);
                self.store_some(f, dty, &tmp, &v)?;
                Op::Address(tmp)
            }
            Rvalue::Aggregate(kind, ops) => Op::Address(self.aggregate(f, dty, kind, ops)?),
            Rvalue::Repeat(op, n) => return self.repeat(f, &dst, dty, op, *n),
            Rvalue::New(op) => Op::Scalar(self.new_owner(f, dty, op)?),
            Rvalue::NewBuffer => {
                let tmp = self.temp(f, dty);
                let size = self.layouts.layout(self.cx, dty).size;
                f.b.zero(&tmp, size);
                Op::Address(tmp)
            }
            Rvalue::SizeOf(t) => Op::Scalar(Value::int(Scalar::I64, self.layouts.layout(self.cx, *t).size as i128)),
            Rvalue::Len(p) => {
                let p = self.place(f, p)?;
                Op::Scalar(self.len(f, p)?)
            }
            Rvalue::IsSome(p) => {
                let p = self.place(f, p)?;
                match p.sized() {
                    Some(t) => Op::Scalar(self.is_some(f, t, &p.addr)),
                    None => Op::Scalar(Value::bool(true)),
                }
            }
            Rvalue::SliceOf { place, lo, hi, checked, .. } => {
                let bounds = SliceBounds { lo, hi: hi.as_ref(), checked: *checked };
                Op::Address(self.slice_of(f, dty, place, bounds, origin)?)
            }
            Rvalue::Failure(error, exit) => return self.failure(f, &dst, dty, error, *exit, origin),
            Rvalue::Discriminant(p) => Op::Scalar(self.discriminant(f, dty, p)?),
        };
        self.write_to_place(f, place, &dst, dty, &v);
        Ok(())
    }

    /// The address of a place's storage, as a raw pointer.
    fn raw_addr(&mut self, f: &mut FnLl, place: &Place) -> Gen<Value> {
        let p = self.place(f, place)?;
        Ok(match &p.ty {
            PlaceTy::Ty(_) | PlaceTy::Variant { .. } => p.addr,
            PlaceTy::SliceTarget { slice, fat, .. } => self.load_member(f, fat, *slice, "ptr", Scalar::Ptr),
            PlaceTy::BufferTarget { buffer, buf, .. } => self.load_member(f, buf, *buffer, "data", Scalar::Ptr),
        })
    }

    /// The value of type `dty` (a link, slice, or optional of those) linking to the place `p` (`make_link`).
    pub(crate) fn make_link(&mut self, f: &mut FnLl, dty: TyId, p: PlaceLl) -> Gen<Op> {
        let p = self.with_exposed_root(p);
        let target_kind = match self.cx.kind(dty).clone() {
            TyKind::Optional(i) => self.cx.kind(i).clone(),
            k => k,
        };
        let root = p.root.clone();
        let TyKind::Slice { .. } = target_kind else {
            return Ok(match &p.ty {
                PlaceTy::Ty(_) | PlaceTy::Variant { .. } => self.new_link(f, dty, p.addr.clone(), &root),
                PlaceTy::SliceTarget { slice, elem, fat } => {
                    let data = self.load_member(f, fat, *slice, "ptr", Scalar::Ptr);
                    let root = self.slice_root(*slice, *elem, fat.clone());
                    self.new_link(f, dty, data, &root)
                }
                PlaceTy::BufferTarget { buf, .. } => self.new_link(f, dty, buf.clone(), &root),
            });
        };
        let p = self.autoderef_to_seq(f, p)?;
        let one = Value::int(Scalar::I64, 1);
        Ok(match &p.ty {
            PlaceTy::SliceTarget { fat, .. } => Op::Address(fat.clone()),
            PlaceTy::BufferTarget { buffer, elem, buf } => Op::Address(self.buffer_slice(f, dty, *buffer, *elem, buf)),
            PlaceTy::Ty(t) => match self.cx.kind(*t).clone() {
                TyKind::Array { len, .. } => {
                    let len = Value::int(Scalar::I64, len as i128);
                    Op::Address(self.slice_value(f, dty, &p.addr, &p.root, &len))
                }
                TyKind::Slice { .. } => Op::Address(p.addr.clone()),
                TyKind::Buffer(elem) => Op::Address(self.buffer_slice(f, dty, *t, elem, &p.addr)),
                _ => Op::Address(self.slice_value(f, dty, &p.addr, &root, &one)),
            },
            PlaceTy::Variant { .. } => Op::Address(self.slice_value(f, dty, &p.addr, &root, &one)),
        })
    }

    /// A temporary holding the slice of type `ty` of `len` elements at `ptr` in the root `root`.
    fn slice_value(&mut self, f: &mut FnLl, ty: TyId, ptr: &Value, root: &Root, len: &Value) -> Value {
        let tmp = self.temp(f, ty);
        self.new_slice(f, ty, &tmp, ptr, root, len);
        tmp
    }

    /// A temporary holding the slice of type `ty` of all elements of the growable array (of type `buffer`, with
    /// elements of type `elem`) whose handle is at `buf`: its root is the element storage.
    fn buffer_slice(&mut self, f: &mut FnLl, ty: TyId, buffer: TyId, elem: TyId, buf: &Value) -> Value {
        let data = self.load_member(f, buf, buffer, "data", Scalar::Ptr);
        let len = self.load_member(f, buf, buffer, "len", Scalar::I64);
        let root = self.storage_root(buffer, elem, buf.clone());
        self.slice_value(f, ty, &data, &root, &len)
    }

    /// A temporary holding the struct, array or enum variant value built from `ops`.
    fn aggregate(&mut self, f: &mut FnLl, dty: TyId, kind: &AggregateKind, ops: &[Operand]) -> Gen<Value> {
        let tmp = self.temp(f, dty);
        let size = self.layouts.layout(self.cx, dty).size;
        f.b.zero(&tmp, size);
        match kind {
            AggregateKind::Struct(def) => {
                let fields = self.cx.tcx().struct_def_fields(*def);
                for (i, op) in ops.iter().enumerate() {
                    let fty = fields.get(i).copied().ok_or("a struct value with too many fields")?;
                    let v = self.operand(f, op, Some(fty))?;
                    let at = self.member(f, &tmp, dty, fty, &format!("f{i}"));
                    self.write(f, &at, fty, &v);
                }
            }
            AggregateKind::Array(_) => {
                let TyKind::Array { elem, .. } = self.cx.kind(dty).clone() else { return Err("an array value of another type".into()) };
                let esize = self.layouts.layout(self.cx, elem).size;
                for (i, op) in ops.iter().enumerate() {
                    let v = self.operand(f, op, Some(elem))?;
                    let at = f.b.offset(&tmp, esize * i as u64);
                    self.write(f, &at, elem, &v);
                }
            }
            AggregateKind::Variant(vdef) => {
                let parent = self.cx.program.def(*vdef).parent.ok_or("a variant without enum")?;
                let sig = self.cx.typed.enums.get(&parent).ok_or("a variant of an unknown enum")?.clone();
                let (vi, v) = sig.variants.iter().enumerate().find(|(_, v)| v.def == *vdef).ok_or("an unknown variant")?;
                let tag = self.repr(sig.repr).scalar().ok_or("an enum tag that is not an integer")?;
                self.store_member(f, &tmp, dty, "tag", &Value::int(tag, v.discriminant));
                for (i, op) in ops.iter().enumerate() {
                    let fty = v.fields.get(i).copied().ok_or("a variant value with too many fields")?;
                    let value = self.operand(f, op, Some(fty))?;
                    let at = self.member(f, &tmp, dty, fty, &format!("u.v{vi}.f{i}"));
                    self.write(f, &at, fty, &value);
                }
            }
        }
        Ok(tmp)
    }

    /// `dst = [op; n]`: the array of `n` copies of the value, in a loop.
    fn repeat(&mut self, f: &mut FnLl, dst: &Value, dty: TyId, op: &Operand, n: u64) -> Gen<()> {
        let TyKind::Array { elem, .. } = self.cx.kind(dty).clone() else { return Err("a repetition into a non-array".into()) };
        if self.cx.is_zst(elem) || n == 0 {
            return Ok(());
        }
        let v = self.operand(f, op, Some(elem))?;
        let v = match v {
            // the element is read once, before the array is written
            Op::Address(a) => {
                let tmp = self.temp(f, elem);
                let size = self.layouts.layout(self.cx, elem).size;
                f.b.memcpy(&tmp, &a, size);
                Op::Address(tmp)
            }
            other => other,
        };
        let esize = self.layouts.layout(self.cx, elem).size;
        let counter = f.b.alloca(8, 8);
        f.b.store(&Value::int(Scalar::I64, 0), &counter);
        let (head, body, done) = (f.b.fresh_label("rep.head"), f.b.fresh_label("rep.body"), f.b.fresh_label("rep.done"));
        f.b.br(&head);
        f.b.label(&head);
        let i = f.b.load(Scalar::I64, &counter);
        let more = f.b.value(Scalar::I1, format!("icmp ult i64 {}, {n}", i.text));
        f.b.cond_br(&more, &body, &done);
        f.b.label(&body);
        let at = f.b.element(dst, &i, esize);
        self.write(f, &at, elem, &v);
        let next = f.b.value(Scalar::I64, format!("add i64 {}, 1", i.text));
        f.b.store(&next, &counter);
        f.b.br(&head);
        f.b.label(&done);
        Ok(())
    }

    /// `new op`: allocates the value on the heap; the result is the owner (of type `dty`, an owner or optional
    /// owner).
    fn new_owner(&mut self, f: &mut FnLl, dty: TyId, op: &Operand) -> Gen<Value> {
        let target = match self.cx.kind(dty).clone() {
            TyKind::Owner { target, .. } => target,
            TyKind::Optional(i) => match self.cx.kind(i) {
                TyKind::Owner { target, .. } => *target,
                _ => return Err("`new` into a non-owner".into()),
            },
            _ => return Err("`new` into a non-owner".into()),
        };
        let v = self.operand(f, op, Some(target))?;
        let layout = self.layouts.layout(self.cx, target);
        let (size, align) = if self.cx.is_zst(target) { (0, 1) } else { (layout.size, layout.align) };
        let (size, align) = (Value::int(Scalar::I64, size as i128), Value::int(Scalar::I64, align as i128));
        let object = if self.cx.headers.start_root(target) {
            self.rt(&mut f.b, "oofrt_alloc_start", &[size, align])
        } else {
            let words = Value::int(Scalar::I32, self.cx.headers.object(target).words() as i128);
            self.rt(&mut f.b, "oofrt_alloc", &[size, align, words])
        };
        let object = object.expect("an allocation");
        self.write(f, &object, target, &v);
        // shared-mutable storage starts unlocked
        if matches!(self.cx.kind(target), TyKind::Sync { .. }) {
            self.rt(&mut f.b, "oofrt_init_smu", std::slice::from_ref(&object));
        }
        Ok(object)
    }

    /// A temporary holding `place[lo..hi]`, the slice of type `dty`, checking `lo <= hi <= len` unless the bounds
    /// analysis proved it.
    fn slice_of(&mut self, f: &mut FnLl, dty: TyId, place: &Place, bounds: SliceBounds, origin: Origin) -> Gen<Value> {
        let p = self.place(f, place)?;
        let whole = self.make_link(f, dty, p)?;
        let Op::Address(whole) = whole else { return Err("a slice of another value".into()) };
        let TyKind::Slice { elem, .. } = self.cx.kind(dty).clone() else { return Err("a slice of another type".into()) };
        let tmp = self.temp(f, dty);
        let size = self.layouts.layout(self.cx, dty).size;
        f.b.memcpy(&tmp, &whole, size);
        let usize_ = self.cx.typed.common.usize;
        let lo = self.operand(f, bounds.lo, Some(usize_))?.scalar()?;
        let len = self.load_member(f, &tmp, dty, "len", Scalar::I64);
        let hi = match bounds.hi {
            Some(h) => self.operand(f, h, Some(usize_))?.scalar()?,
            None => len.clone(),
        };
        if bounds.checked {
            let inverted = f.b.value(Scalar::I1, format!("icmp ugt i64 {}, {}", lo.text, hi.text));
            let beyond = f.b.value(Scalar::I1, format!("icmp ugt i64 {}, {}", hi.text, len.text));
            let bad = f.b.value(Scalar::I1, format!("or i1 {}, {}", inverted.text, beyond.text));
            self.panic_if(f, &bad, "slice out of bounds", origin);
        }
        // the element size of the C pointer arithmetic (GNU C counts `void *` in bytes)
        let esize = self.layouts.layout(self.cx, elem).size.max(1);
        let data = self.load_member(f, &tmp, dty, "ptr", Scalar::Ptr);
        let data = f.b.element(&data, &lo, esize);
        self.store_member(f, &tmp, dty, "ptr", &data);
        let count = f.b.value(Scalar::I64, format!("sub i64 {}, {}", hi.text, lo.text));
        self.store_member(f, &tmp, dty, "len", &count);
        Ok(tmp)
    }

    /// `dst = failure(error)`: the result `dst` (of type `dty`) of a fallible function fails with `error`, leaving it
    /// at `exit`, which the error trace records.
    fn failure(&mut self, f: &mut FnLl, dst: &Value, dty: TyId, error: &Operand, exit: ErrorExit, origin: Origin) -> Gen<()> {
        let e = self.operand(f, error, None)?;
        match self.cx.carried_error_value(dty) {
            // the error word is the variant id
            None => {
                let word = e.scalar()?;
                self.store_member(f, dst, dty, "err", &word);
                self.trace_exit(f, exit, &word, origin);
            }
            // the word is 1, the error value is stored next to it (D228); the trace knows it by its key
            Some(error_ty) => {
                self.store_member(f, dst, dty, "err", &Value::int(Scalar::I32, 1));
                if !self.cx.is_zst(error_ty) {
                    let at = self.member(f, dst, dty, error_ty, "e");
                    self.write(f, &at, error_ty, &e);
                }
                self.trace_exit(f, exit, &Value::int(Scalar::I32, u32::MAX as i128), origin);
            }
        }
        Ok(())
    }

    /// Records the exit `exit` of the error `error` (an `i32`) at `origin` in the error trace (D227), if the program
    /// records traces.
    fn trace_exit(&mut self, f: &mut FnLl, exit: ErrorExit, error: &Value, origin: Origin) {
        if let Some((record, site)) = self.cx.trace_site(exit, f.body.owner, f.module, origin) {
            self.rt(&mut f.b, record, &[error.clone(), Value::int(Scalar::I32, site as i128)]);
        }
    }

    /// `discriminant(p)` as a value of type `dty`: the tag of an enum, the error word of a result, whether an
    /// optional is set.
    fn discriminant(&mut self, f: &mut FnLl, dty: TyId, place: &Place) -> Gen<Value> {
        let p = self.place(f, place)?;
        let to = self.repr(dty).scalar().ok_or("a discriminant of an aggregate type")?;
        let Some(ty) = p.sized() else { return Err("the discriminant of an unsized place".into()) };
        let signed = self.is_signed(dty);
        match self.cx.kind(ty).clone() {
            TyKind::Enum { def, .. } => {
                let repr = self.cx.typed.enums.get(&def).map(|s| s.repr).ok_or("an unknown enum")?;
                let tag_ty = self.repr(repr).scalar().ok_or("an enum tag that is not an integer")?;
                let tag = self.load_member(f, &p.addr, ty, "tag", tag_ty);
                let from_signed = self.is_signed(repr);
                Ok(f.b.int_cast(&tag, to, from_signed))
            }
            TyKind::Result { .. } => {
                let err = self.load_member(f, &p.addr, ty, "err", Scalar::I32);
                Ok(f.b.int_cast(&err, to, false))
            }
            TyKind::Optional(_) => {
                let some = self.is_some(f, ty, &p.addr);
                Ok(f.b.int_cast(&some, to, false))
            }
            _ => match self.read(f, ty, &p.addr) {
                Op::Scalar(v) => Ok(f.b.int_cast(&v, to, signed)),
                _ => Err("the discriminant of an aggregate".into()),
            },
        }
    }

    /// Whether `ty` is a signed integer type.
    pub(crate) fn is_signed(&self, ty: TyId) -> bool {
        matches!(self.cx.kind(ty), TyKind::Int(i) if i.is_signed()) || matches!(self.cx.kind(ty), TyKind::IntVar(_))
    }

    /// The value of a scalar operand converted to the scalar type of `ty` the way C converts it on assignment.
    pub(crate) fn scalar_as(&mut self, f: &mut FnLl, v: Op, from: Option<TyId>, ty: TyId) -> Gen<Value> {
        let to = match self.repr(ty) {
            Repr::Scalar(s) => s.ty,
            _ => return Err("a scalar conversion to an aggregate".into()),
        };
        let v = v.scalar()?;
        if v.ty == to {
            return Ok(v);
        }
        let signed = from.is_some_and(|t| self.is_signed(t));
        Ok(f.b.int_cast(&v, to, signed))
    }
}

/// The bounds of a slice rvalue: `hi` is the length if absent; `checked` unless the bounds analysis proved
/// `lo <= hi <= len`.
struct SliceBounds<'o> {
    lo: &'o Operand,
    hi: Option<&'o Operand>,
    checked: bool,
}
