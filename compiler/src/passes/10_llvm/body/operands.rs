//! Operands, constants and optional values.

use super::{FnLl, PlaceTy, Root};
use crate::datastructures::ir::mir::{Const, Operand, Place};
use crate::datastructures::layout::Metadata;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::c_parts::{EMPTY_BUFFER, OptRepr};
use crate::passes::llvm::ir::{Scalar, Value};
use crate::passes::llvm::layout::Repr;
use crate::passes::llvm::{Gen, Ll};

/// The value of an operand: a scalar, the address of an aggregate (the place it is read from, or a temporary), or
/// nothing.
#[derive(Debug, Clone)]
pub(crate) enum Op {
    Zst,
    Scalar(Value),
    Address(Value),
}

impl Op {
    /// The scalar of a scalar operand.
    pub(crate) fn scalar(self) -> Gen<Value> {
        match self {
            Op::Scalar(v) => Ok(v),
            _ => Err("an aggregate where a scalar is expected".into()),
        }
    }
}

impl Ll<'_, '_> {
    /// The type of a constant (`None` for function and payload-free variant constants).
    pub(crate) fn const_ty(&self, c: &Const) -> Option<TyId> {
        let common = &self.cx.typed.common;
        match c {
            Const::Int { ty, .. } | Const::Float { ty, .. } | Const::Str { ty, .. } | Const::EmptySequence { ty } => {
                Some(*ty)
            }
            Const::Bool(_) => Some(common.bool),
            Const::Char(_) => Some(common.char),
            Const::Unit => Some(common.unit),
            Const::None { ty } => matches!(self.cx.kind(*ty), TyKind::Optional(_)).then_some(*ty),
            Const::VariantId(_) => Some(common.u32),
            Const::Fn(_) | Const::Def(_) => None,
        }
    }

    /// The value of an operand and its type, if known; `expected` is the type of the destination if known (for
    /// `none`).
    pub(crate) fn operand_typed(&mut self, f: &mut FnLl, op: &Operand, expected: Option<TyId>) -> Gen<(Op, Option<TyId>)> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                if let Some(c) = self.folded_global(p) {
                    return Ok((self.constant(f, &c, expected)?, self.const_ty(&c)));
                }
                let p = self.place(f, p)?;
                match &p.ty {
                    PlaceTy::Ty(t) => Ok((self.read(f, *t, &p.addr), Some(*t))),
                    PlaceTy::SliceTarget { slice, fat, .. } => Ok((Op::Address(fat.clone()), Some(*slice))),
                    PlaceTy::BufferTarget { buffer, buf, .. } => Ok((Op::Address(buf.clone()), Some(*buffer))),
                    PlaceTy::Variant { .. } => Ok((Op::Address(p.addr.clone()), None)),
                }
            }
            Operand::Const(c) => Ok((self.constant(f, c, expected)?, self.const_ty(c))),
        }
    }

    /// The value of the constant global that `place` is, if the type checker folded it (`Typed::static_consts`): it is
    /// not loaded, so a global that is only read is no data that the functions need.
    fn folded_global(&self, place: &Place) -> Option<Const> {
        let global = place.global.filter(|_| place.projection.is_empty())?;
        let value = *self.cx.typed.static_consts.get(&global)?;
        Some(Const::Int { value: value as u128, ty: self.cx.global(global) })
    }

    /// The value of an operand.
    pub(crate) fn operand(&mut self, f: &mut FnLl, op: &Operand, expected: Option<TyId>) -> Gen<Op> {
        Ok(self.operand_typed(f, op, expected)?.0)
    }

    /// The type of an operand, if known.
    pub(crate) fn operand_ty(&mut self, f: &mut FnLl, op: &Operand) -> Gen<Option<TyId>> {
        match op {
            Operand::Const(c) => Ok(self.const_ty(c)),
            _ => Ok(self.operand_typed(f, op, None)?.1),
        }
    }

    /// The value of type `ty` at `addr`: loaded if it is a scalar.
    pub(crate) fn read(&mut self, f: &mut FnLl, ty: TyId, addr: &Value) -> Op {
        match self.repr(ty) {
            Repr::Zst => Op::Zst,
            Repr::Scalar(s) => Op::Scalar(f.b.load(s.ty, addr)),
            Repr::Aggregate(_) => {
                self.layouts.layout(self.cx, ty);
                Op::Address(addr.clone())
            }
        }
    }

    /// Stores the value `v` of type `ty` to `dst`.
    pub(crate) fn write(&mut self, f: &mut FnLl, dst: &Value, ty: TyId, v: &Op) {
        match v {
            Op::Zst => {}
            Op::Scalar(s) => f.b.store(s, dst),
            Op::Address(src) => {
                let size = self.layouts.layout(self.cx, ty).size;
                f.b.memcpy(dst, src, size);
            }
        }
    }

    /// Stores `v` of type `ty` into the place `place` of the program, whose address is `at`.
    pub(crate) fn write_to_place(&mut self, f: &mut FnLl, place: &Place, at: &Value, ty: TyId, v: &Op) {
        self.write(f, at, ty, v);
        if place.may_be_payload() {
            self.payload_written(f, at, ty);
        }
    }

    /// Stores `v` of type `ty` at `dst`, which may be the payload of an optional.
    pub(crate) fn write_payload(&mut self, f: &mut FnLl, dst: &Value, ty: TyId, v: &Op) {
        self.write(f, dst, ty, v);
        self.payload_written(f, dst, ty);
    }

    /// Fresh stack storage for a value of type `ty`.
    pub(crate) fn temp(&mut self, f: &mut FnLl, ty: TyId) -> Value {
        let l = self.layouts.layout(self.cx, ty);
        f.b.alloca(l.size, l.align)
    }

    /// The value of a constant (`expected`: the type of the destination, for `none`).
    pub(crate) fn constant(&mut self, f: &mut FnLl, c: &Const, expected: Option<TyId>) -> Gen<Op> {
        Ok(match c {
            Const::Int { value, ty } => match self.repr(*ty) {
                Repr::Scalar(s) if s.ty.is_float() => Op::Scalar(Value::float(s.ty, *value as u64 as f64)),
                Repr::Scalar(s) if s.ty == Scalar::Ptr && *value == 0 => Op::Scalar(Value::null()),
                Repr::Scalar(s) if s.ty == Scalar::Ptr => {
                    Op::Scalar(Value::ptr(format!("inttoptr (i64 {} to ptr)", *value as u64 as i64)))
                }
                Repr::Scalar(s) => Op::Scalar(Value::int(s.ty, *value as u64 as i128)),
                _ => return Err("an integer constant of an aggregate type".into()),
            },
            Const::Float { value, ty } => match self.repr(*ty) {
                Repr::Scalar(s) if s.ty.is_float() => Op::Scalar(Value::float(s.ty, *value)),
                _ => return Err("a float constant of another type".into()),
            },
            Const::Bool(b) => Op::Scalar(Value::bool(*b)),
            Const::Char(c) => Op::Scalar(Value::int(Scalar::I8, *c as i128)),
            Const::Unit => Op::Zst,
            Const::Str { bytes, ty } => self.string(f, bytes, *ty),
            Const::EmptySequence { ty } => self.empty_sequence(f, *ty),
            Const::Fn(d) => Op::Scalar(self.function_value(*d)?),
            Const::VariantId(d) => Op::Scalar(Value::int(Scalar::I32, self.cx.typed.variant_ids.code(*d) as i128)),
            Const::Def(d) => self.def_constant(f, *d, expected)?,
            Const::None { ty } => {
                let opt = match expected {
                    Some(e) if matches!(self.cx.kind(e), TyKind::Optional(_)) => e,
                    _ => *ty,
                };
                match self.repr(opt) {
                    Repr::Aggregate(l) => {
                        let tmp = self.temp(f, opt);
                        f.b.zero(&tmp, l.size);
                        Op::Address(tmp)
                    }
                    _ => Op::Scalar(Value::null()),
                }
            }
        })
    }

    /// A string literal in static storage (the data of the C parts): the slice `[]char` of it, or the link
    /// `&[char; N]` to it, without root.
    fn string(&mut self, f: &mut FnLl, bytes: &[u8], ty: TyId) -> Op {
        let name = self.cx.string_literal(bytes);
        let data = Value::ptr(self.module.data(&name, false));
        match self.cx.kind(ty) {
            TyKind::Slice { .. } => {
                let tmp = self.temp(f, ty);
                self.new_slice(f, ty, &tmp, &data, &Root::Null, &Value::int(Scalar::I64, bytes.len() as i128));
                Op::Address(tmp)
            }
            _ => self.new_link(f, ty, data, &Root::Null),
        }
    }

    /// The empty list `[]` of type `ty` without storage: the empty slice (no elements, no root), or the uncounted link
    /// `&[T]` to the static empty growable array of the runtime.
    fn empty_sequence(&mut self, f: &mut FnLl, ty: TyId) -> Op {
        match self.cx.kind(ty) {
            TyKind::Slice { .. } => {
                let tmp = self.temp(f, ty);
                self.new_slice(f, ty, &tmp, &Value::null(), &Root::Null, &Value::int(Scalar::I64, 0));
                Op::Address(tmp)
            }
            _ => {
                let buffer = Value::ptr(self.module.data(EMPTY_BUFFER, false));
                self.new_link(f, ty, buffer, &Root::Null)
            }
        }
    }

    /// The constant of a payload-free variant (an enum value with its tag) or of another definition (its number).
    fn def_constant(&mut self, f: &mut FnLl, d: DefId, expected: Option<TyId>) -> Gen<Op> {
        let number = || Op::Scalar(Value::int(Scalar::I32, d.0 as i128));
        if (d.0 as usize) >= self.cx.program.defs.len() {
            return Ok(number());
        }
        let def = self.cx.program.def(d);
        let (DefKind::Variant, Some(parent)) = (def.kind, def.parent) else { return Ok(number()) };
        let sig = self.cx.typed.enums.get(&parent).ok_or("a variant of an unknown enum")?.clone();
        let disc = sig.variants.iter().find(|v| v.def == d).map(|v| v.discriminant).unwrap_or(0);
        let enum_ty = |t: &TyId| matches!(self.cx.kind(*t), TyKind::Enum { def, .. } if *def == parent);
        let ty = expected
            .filter(enum_ty)
            .or_else(|| self.cx.typed.types.find(&TyKind::Enum { def: parent, args: Vec::new() }))
            .ok_or("the type of a variant's enum")?;
        let tmp = self.temp(f, ty);
        let size = self.layouts.layout(self.cx, ty).size;
        f.b.zero(&tmp, size);
        let tag = self.repr(sig.repr).scalar().ok_or("an enum tag that is not an integer")?;
        self.store_member(f, &tmp, ty, "tag", &Value::int(tag, disc));
        Ok(Op::Address(tmp))
    }

    /// The C function pointer of the function `d`: the C entry point of a function with a body, the symbol of an
    /// `extern` function.
    pub(crate) fn function_value(&mut self, d: DefId) -> Gen<Value> {
        if self.cx.bodies.contains_key(&d) {
            let name = self.cx.fn_name(d);
            let abi = self.fn_abi(d)?;
            if abi.internal {
                // the adapter in the bridge; its C signature does not matter for its address
                self.module.declare(&name, crate::passes::llvm::module::Callee { ret: None, params: vec![], noreturn: false });
            }
            return Ok(Value::ptr(crate::passes::llvm::ir::global(&name)));
        }
        let abi = self.fn_abi(d)?;
        if abi.internal {
            return Err("the address of an `extern` function that takes or returns aggregates".into());
        }
        Ok(Value::ptr(abi.callee))
    }

    /// The link of type `ty` (or optional link type) to the address `addr` in the root `root`: a pointer if links of
    /// the type are thin, else `oofrt_link { ptr, root }` in a temporary.
    pub(crate) fn new_link(&mut self, f: &mut FnLl, ty: TyId, addr: Value, root: &Root) -> Op {
        if self.cx.is_thin_link(ty) {
            return Op::Scalar(addr);
        }
        let link = match self.cx.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        let root = self.root_value(&mut f.b, root);
        let tmp = self.temp(f, link);
        self.store_member(f, &tmp, link, "ptr", &addr);
        self.store_member(f, &tmp, link, "root", &root);
        Op::Address(tmp)
    }

    /// Writes the slice of type `ty` of `len` elements at `ptr` in the root `root` to `dst`.
    pub(crate) fn new_slice(&mut self, f: &mut FnLl, ty: TyId, dst: &Value, ptr: &Value, root: &Root, len: &Value) {
        let slice = match self.cx.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        self.store_member(f, dst, slice, "ptr", ptr);
        if self.cx.headers.metadata() == Metadata::Header {
            let root = self.root_value(&mut f.b, root);
            self.store_member(f, dst, slice, "root", &root);
        }
        self.store_member(f, dst, slice, "len", len);
    }

    /// Stores `none` of the optional type `opt` to `dst`.
    pub(crate) fn store_none(&mut self, f: &mut FnLl, opt: TyId, dst: &Value) {
        match self.repr(opt) {
            Repr::Aggregate(l) => f.b.zero(dst, l.size),
            Repr::Scalar(_) => f.b.store(&Value::null(), dst),
            Repr::Zst => {}
        }
    }

    /// Stores `some(v)` of the optional type `opt` (`v` of its payload type) to `dst`.
    pub(crate) fn store_some(&mut self, f: &mut FnLl, opt: TyId, dst: &Value, v: &Op) -> Gen<()> {
        let TyKind::Optional(inner) = self.cx.kind(opt).clone() else { return Err("`some` of a value that is not optional".into()) };
        match self.cx.opt_repr(inner) {
            OptRepr::Ptr | OptRepr::Fat => self.write_payload(f, dst, inner, v),
            OptRepr::Tagged => {
                self.store_member(f, dst, opt, "some", &Value::bool(true));
                if self.repr(inner) != Repr::Zst {
                    let val = self.member(f, dst, opt, inner, "val");
                    self.write(f, &val, inner, v);
                }
            }
        }
        Ok(())
    }

    /// After a value of type `ty` was stored at `dst`, which may be the payload of an optional: a slice that points
    /// nowhere gets the address of the runtime's static empty buffer. A slice without elements may have a null pointer
    /// (the empty list `[]`, a view of a growable array that never allocated, a slice from C), and a null pointer is
    /// how `none` of `?[]T` is stored: without this, the optional would read as `none`. The buffer has no header and
    /// the slice no elements, so nothing is counted against it or read or written through it.
    pub(crate) fn payload_written(&mut self, f: &mut FnLl, dst: &Value, ty: TyId) {
        if !matches!(self.cx.kind(ty), TyKind::Slice { .. }) {
            return;
        }
        let p = self.load_member(f, dst, ty, "ptr", Scalar::Ptr);
        let buffer = Value::ptr(self.module.data(EMPTY_BUFFER, false));
        let missing = f.b.value(Scalar::I1, format!("icmp eq ptr {}, null", p.text));
        let ptr = f.b.value(Scalar::Ptr, format!("select i1 {}, ptr {}, ptr {}", missing.text, buffer.text, p.text));
        self.store_member(f, dst, ty, "ptr", &ptr);
    }

    /// Whether the optional value of type `opt` at `addr` holds `some` (an `i1`).
    pub(crate) fn is_some(&mut self, f: &mut FnLl, opt: TyId, addr: &Value) -> Value {
        let TyKind::Optional(inner) = self.cx.kind(opt).clone() else { return Value::bool(true) };
        match self.cx.opt_repr(inner) {
            OptRepr::Ptr => {
                let p = f.b.load(Scalar::Ptr, addr);
                f.b.value(Scalar::I1, format!("icmp ne ptr {}, null", p.text))
            }
            OptRepr::Fat => {
                let p = self.load_member(f, addr, inner, "ptr", Scalar::Ptr);
                f.b.value(Scalar::I1, format!("icmp ne ptr {}, null", p.text))
            }
            OptRepr::Tagged => self.load_member(f, addr, opt, "some", Scalar::I1),
        }
    }

    /// The address of the payload of the optional value of type `opt` at `addr` (known to be `some`).
    pub(crate) fn payload(&mut self, f: &mut FnLl, opt: TyId, addr: &Value) -> (Value, TyId) {
        let TyKind::Optional(inner) = self.cx.kind(opt).clone() else { return (addr.clone(), opt) };
        match self.cx.opt_repr(inner) {
            OptRepr::Ptr | OptRepr::Fat => (addr.clone(), inner),
            OptRepr::Tagged => (self.member(f, addr, opt, inner, "val"), inner),
        }
    }

    /// The address of the operand's value: an aggregate's own, or stack storage a scalar is stored to.
    pub(crate) fn spill(&mut self, f: &mut FnLl, ty: TyId, v: Op) -> Value {
        match v {
            Op::Address(a) => a,
            Op::Scalar(s) => {
                let tmp = self.temp(f, ty);
                f.b.store(&s, &tmp);
                tmp
            }
            Op::Zst => Value::null(),
        }
    }
}
