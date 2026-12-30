//! The fast path of the most frequent statements: copies between scalar locals and integer arithmetic on them,
//! decoded once per body ([`decode_body`]) into [`Fast`] operations on frame offsets. Executing one reads and writes
//! the bytes of the running task's stack directly, without resolving places, operand types and layouts again; the
//! result is the one the general path computes (`rvalues.rs`, `arith.rs`), which runs every other statement.

use super::{Machine, OrFault, PlaceTy, ReturnTo};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{
    Body, Callee, Const, Local, Operand, Place, Projection, RETURN_PLACE, Rvalue, Statement, StatementKind, TerminatorKind,
};
use crate::datastructures::types::ty::{Common, TyId, TyKind};
use crate::interpreter::layout::{Class, Member, ScalarTy, TypeLayouts};
use crate::interpreter::memory::Addr;
use crate::interpreter::limits::Run;
use crate::interpreter::values::{convert, float_bits, truncate};

/// A scalar local of the frame: its offset and its scalar type.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) struct Slot {
    offset: u64,
    ty: ScalarTy,
}

/// An operand of a fast operation: a scalar local, the bits of a constant, or a projected place (operand `which`
/// of the rvalue, 0 or 1) whose type the decoder found to be the scalar type `tid` (the place is evaluated by the
/// general path; if its type is not `tid` after all, the statement runs on the general path).
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Src {
    Local(Slot),
    Imm(u64),
    Place { which: u8, tid: TyId, ty: ScalarTy },
    /// the scalar element `seq[index]` of a local array, slice or growable array (`places::project`, `Index`)
    Elem { seq: Seq, index: Index, size: u64, ty: ScalarTy },
}

/// Where the elements of a local sequence lie: in the frame (an array at the offset), or in the storage whose
/// address the member at `member` of the local at `offset` holds (a slice's `ptr`, a growable array's `data`).
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Seq {
    Array { offset: u64 },
    Stored { offset: u64, member: u64 },
}

/// An index: a `usize` local at its frame offset, or a constant.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Index {
    Local(u64),
    Const(u64),
}

/// A statement as the fast path executes it.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(crate) enum Fast {
    /// a statement without effect (`StorageDead`, obligations, ...): passed over, no step of its own
    Skip,
    /// a statement the general path executes
    Slow,
    /// `dst = src`, converted from the scalar type `from` if it differs from the destination's
    Copy { dst: Slot, src: Src, from: ScalarTy },
    /// `dst = a op b` on integers of type `ty` (`bty`: the type of `b`), checked (overflow, division by zero, shift
    /// amounts) unless `unchecked`
    Int { dst: Slot, op: BinOp, a: Src, b: Src, ty: ScalarTy, bty: ScalarTy, unchecked: bool },
}

/// What the fast path knows about a body: the fast operation of every statement and the arguments of the direct
/// call ending every block (by block), and the slots of its parameters.
#[derive(Debug, Default)]
pub(crate) struct FastBody {
    pub(crate) statements: Vec<Vec<Fast>>,
    /// the arguments of the call ending each block, if it calls a function directly with only scalar locals and
    /// constants
    pub(crate) call_args: Vec<Option<CallArgs>>,
    /// the slot of every local that is a scalar with storage, by local
    pub(crate) slots: Vec<Option<Slot>>,
    /// the slots of the parameters, if all of them are scalar locals with storage
    pub(crate) params: Option<Box<[Slot]>>,
}

/// The arguments of a call on the fast path, each with its scalar type.
pub(crate) type CallArgs = Box<[(Src, ScalarTy)]>;

/// What the decoder must know about a body and its run.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Flags {
    /// no local of the body is stored as a root (then `StorageLive` has no effect)
    pub(crate) rootless: bool,
    /// the obligations of the body are evaluated
    pub(crate) watched: bool,
    /// the run audits the link counts: a local that can hold a counted link is no slot of the fast path, so every
    /// store and move of a link takes the general path, which tells the audit
    pub(crate) audited: bool,
}

/// Decodes `body` for the fast path (`offsets`: of its locals in the frame).
pub(crate) fn decode_body(
    (layouts, common): (&mut TypeLayouts, &Common),
    body: &Body,
    offsets: &[Option<u64>],
    Flags { rootless, watched, audited }: Flags,
) -> FastBody {
    let mut d = Decoder { layouts, common, body, offsets, watched, audited };
    let statements = body.blocks.iter().map(|bb| bb.statements.iter().map(|st| d.statement(&st.kind, rootless)).collect()).collect();
    let call_args = body.blocks.iter().map(|bb| d.call_args(&bb.terminator.kind)).collect();
    let slots: Vec<Option<Slot>> = (0..body.locals.len()).map(|l| d.slot(&Place::local(Local(l as u32)))).collect();
    let params = body.args().map(|l| slots[l.0 as usize]).collect();
    FastBody { statements, call_args, slots, params }
}

struct Decoder<'l, 'a, 'b> {
    layouts: &'l mut TypeLayouts<'a>,
    common: &'b Common,
    body: &'b Body,
    offsets: &'b [Option<u64>],
    watched: bool,
    audited: bool,
}

impl Decoder<'_, '_, '_> {
    /// The fast operation of a statement. A statement has no effect when interpreted if it ends or starts the
    /// storage of a local (a local's storage is the frame's for the whole call) or is an obligation (hybrid borrow
    /// checking has discharged it, unless the run watches it).
    fn statement(&mut self, kind: &StatementKind, rootless: bool) -> Fast {
        match kind {
            StatementKind::CondObligation(_) if self.watched => Fast::Slow,
            StatementKind::StorageDead(_)
            | StatementKind::EmptyObligation(_)
            | StatementKind::CondObligation(_)
            | StatementKind::Nop => Fast::Skip,
            // only a local stored as a root starts anew
            StatementKind::StorageLive(_) if rootless => Fast::Skip,
            StatementKind::Assign(place, rv) => self.assign(place, rv).unwrap_or(Fast::Slow),
            _ => Fast::Slow,
        }
    }

    fn assign(&mut self, place: &Place, rv: &Rvalue) -> Option<Fast> {
        let dst = self.slot(place)?;
        match rv {
            // moving the receiver of an implicit destructor unpacks it (`rvalues::receiver_unpacked`)
            Rvalue::Use(Operand::Move(p)) if p.local == Local(1) && p.projection.is_empty() => None,
            // moving a value out of raw memory vacates its place (`rvalues::vacated_place`)
            Rvalue::Use(Operand::Move(p)) if self.layouts.cx.tcx().is_raw_target(&self.body.locals, p) => None,
            Rvalue::Use(op) => {
                let (src, from) = self.operand(op, 0)?;
                Some(Fast::Copy { dst, src, from })
            }
            Rvalue::Binary(op, a, b) | Rvalue::UncheckedBinary(op, a, b) if *op != BinOp::Coalesce => {
                // the operand types as `arith::operands` finds them: a constant takes the type of the other operand
                let (ta, tb) = (self.operand_ty(a), self.operand_ty(b));
                let aty = ta.or(tb)?;
                if !matches!(self.layouts.kind(aty), TyKind::Int(_)) {
                    return None;
                }
                let ty = self.layouts.scalar(aty).filter(|s| matches!(s.class, Class::Signed | Class::Unsigned))?;
                let bty = self.layouts.scalar(tb.unwrap_or(aty)).unwrap_or(ty);
                let (a, _) = self.operand(a, 0)?;
                let (b, _) = self.operand(b, 1)?;
                let unchecked = matches!(rv, Rvalue::UncheckedBinary(..));
                Some(Fast::Int { dst, op: *op, a, b, ty, bty, unchecked })
            }
            _ => None,
        }
    }

    /// The arguments of a direct call if each is a scalar local or a constant.
    fn call_args(&mut self, kind: &TerminatorKind) -> Option<CallArgs> {
        let TerminatorKind::Call { callee: Callee::Fn(_), args, .. } = kind else { return None };
        args.iter()
            .map(|a| match a {
                Operand::Copy(p) | Operand::Move(p) if !p.projection.is_empty() => None,
                _ => self.operand(a, 0),
            })
            .collect()
    }

    /// The element source of a place `seq[index]` of a local sequence with scalar elements of type `ty`.
    fn element(&mut self, place: &Place, ty: ScalarTy) -> Option<Src> {
        let [proj @ (Projection::Index(_) | Projection::ConstIndex(_))] = place.projection.as_slice() else { return None };
        let index = match proj {
            Projection::Index(l) => Index::Local(self.offsets.get(l.0 as usize).copied().flatten()?),
            Projection::ConstIndex(c) => Index::Const(*c),
            _ => return None,
        };
        let seq_ty = self.body.local(place.local).ty;
        let offset = self.offsets.get(place.local.0 as usize).copied().flatten()?;
        let (seq, elem) = match self.layouts.kind(seq_ty) {
            TyKind::Array { elem, .. } => (Seq::Array { offset }, *elem),
            TyKind::Slice { elem, .. } => (Seq::Stored { offset, member: self.layouts.member(seq_ty, Member::Ptr) }, *elem),
            TyKind::Buffer(elem) => (Seq::Stored { offset, member: self.layouts.member(seq_ty, Member::Data) }, *elem),
            _ => return None,
        };
        Some(Src::Elem { seq, index, size: self.layouts.size(elem), ty })
    }

    /// The slot of a place that is a scalar local with storage (in an audited run: one that holds no counted link).
    fn slot(&mut self, place: &Place) -> Option<Slot> {
        if place.global.is_some() || !place.projection.is_empty() {
            return None;
        }
        let offset = self.offsets.get(place.local.0 as usize).copied().flatten()?;
        let local = self.body.local(place.local).ty;
        if self.audited && self.layouts.stores_counted_links(local) {
            return None;
        }
        let ty = self.layouts.scalar(local)?;
        Some(Slot { offset, ty })
    }

    /// The type of an operand as the general path finds it (`Operand::typed`): a place's, or a typed constant's.
    fn operand_ty(&mut self, op: &Operand) -> Option<TyId> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => self.place_ty(p),
            Operand::Const(Const::Int { ty, .. } | Const::Float { ty, .. }) => Some(*ty),
            Operand::Const(Const::Bool(_)) => Some(self.common.bool),
            Operand::Const(Const::Char(_)) => Some(self.common.char),
            _ => None,
        }
    }

    /// The type of a place of a local, following the projections as `places::project` does (`None` for a global
    /// or a projection the decoder does not follow).
    fn place_ty(&mut self, place: &Place) -> Option<TyId> {
        if place.global.is_some() {
            return None;
        }
        let mut ty = self.body.local(place.local).ty;
        for proj in &place.projection {
            ty = self.projected_ty(ty, proj)?;
        }
        Some(ty)
    }

    /// The type of a place of type `ty` projected by `proj` (pointers are dereferenced implicitly).
    fn projected_ty(&mut self, ty: TyId, proj: &Projection) -> Option<TyId> {
        let kind = self.layouts.kind(ty);
        match (proj, kind) {
            (Projection::Deref, TyKind::Owner { target, .. } | TyKind::Raw { target, .. } | TyKind::Link { target, .. }) => {
                Some(*target)
            }
            (Projection::Field(i), TyKind::Struct { def, .. }) => self.layouts.struct_field(*def, *i as usize),
            (Projection::Index(_) | Projection::ConstIndex(_), TyKind::Array { elem, .. } | TyKind::Slice { elem, .. } | TyKind::Buffer(elem)) => {
                Some(*elem)
            }
            (Projection::Field(_) | Projection::Index(_) | Projection::ConstIndex(_), TyKind::Owner { .. } | TyKind::Raw { .. } | TyKind::Link { .. }) => {
                let target = self.projected_ty(ty, &Projection::Deref)?;
                self.projected_ty(target, proj)
            }
            _ => None,
        }
    }

    /// The source of operand `which` of an rvalue with its scalar type: a scalar local, a projected place of a
    /// scalar type, or a numeric, boolean or character constant (its bits as `operands::constant` computes them).
    fn operand(&mut self, op: &Operand, which: u8) -> Option<(Src, ScalarTy)> {
        match op {
            Operand::Copy(p) | Operand::Move(p) if p.projection.is_empty() => self.slot(p).map(|s| (Src::Local(s), s.ty)),
            Operand::Copy(p) | Operand::Move(p) => {
                let tid = self.place_ty(p)?;
                let ty = self.layouts.scalar(tid)?;
                let src = self.element(p, ty).unwrap_or(Src::Place { which, tid, ty });
                Some((src, ty))
            }
            Operand::Const(Const::Int { value, ty }) => {
                let s = self.layouts.scalar(*ty)?;
                let bits = match s.class {
                    Class::Float => float_bits(*value as u64 as f64, s),
                    _ => truncate(*value as u64, s),
                };
                Some((Src::Imm(bits), s))
            }
            Operand::Const(Const::Float { value, ty }) => {
                let s = self.layouts.scalar(*ty)?;
                Some((Src::Imm(float_bits(*value, s)), s))
            }
            Operand::Const(Const::Bool(b)) => Some((Src::Imm(u64::from(*b)), self.layouts.scalar(self.common.bool)?)),
            Operand::Const(Const::Char(c)) => Some((Src::Imm(u64::from(*c)), self.layouts.scalar(self.common.char)?)),
            _ => None,
        }
    }
}

impl<'a> Machine<'a> {
    /// Executes the fast operation `op` of the statement `st` of the current frame; `false` if an operand turned out
    /// not to have the type the decoder found (nothing is written then; the general path runs the statement).
    #[inline]
    pub(crate) fn fast(&mut self, op: &Fast, st: &Statement) -> Run<bool> {
        let base = self.frame().base;
        match op {
            Fast::Copy { dst, src, from } => {
                let Some(bits) = self.src(base, src, st)? else { return Ok(false) };
                let bits = if *from == dst.ty { bits } else { convert(bits, *from, dst.ty) };
                self.mem.set_stack_uint(base + dst.offset, dst.ty.size, bits);
            }
            Fast::Int { dst, op, a, b, ty, bty, unchecked } => {
                let Some(a) = self.src(base, a, st)? else { return Ok(false) };
                let Some(b) = self.src(base, b, st)? else { return Ok(false) };
                let span = if *unchecked { None } else { Some(st.origin.span) };
                let r = self.int_op(*op, a, b, *ty, *bty, span)?.unwrap_or(0);
                self.mem.set_stack_uint(base + dst.offset, dst.ty.size, r);
            }
            Fast::Skip | Fast::Slow => unreachable!("not a fast operation"),
        }
        Ok(true)
    }

    /// Calls `body` with the arguments `args` (decoded from the call) if its parameters are scalar slots: the
    /// argument bits go from the caller's frame into the new frame's parameters, converted to their types. `false`
    /// (nothing done) if the parameters are no scalar slots.
    pub(crate) fn fast_enter(&mut self, body: &'a Body, args: &[(Src, ScalarTy)], return_to: ReturnTo<'a>) -> Run<bool> {
        let layout = self.frame_layout(body);
        let Some(params) = layout.fast.params.as_deref().filter(|p| p.len() == args.len()) else { return Ok(false) };
        let base = self.frame().base;
        let mut bits = std::mem::take(&mut self.argument_bits);
        bits.clear();
        bits.extend(args.iter().map(|(src, _)| match *src {
            Src::Local(s) => self.mem.stack_uint(base + s.offset, s.ty.size),
            Src::Imm(b) => b,
            Src::Place { .. } | Src::Elem { .. } => unreachable!("call arguments are locals or constants"),
        }));
        self.push_frame(body, Some(return_to))?;
        let new_base = self.frame().base;
        for ((param, (_, from)), b) in params.iter().zip(args).zip(&bits) {
            let b = if *from == param.ty { *b } else { convert(*b, *from, param.ty) };
            self.mem.set_stack_uint(new_base + param.offset, param.ty.size, b);
        }
        self.argument_bits = bits;
        Ok(true)
    }

    /// `return` of a frame with a scalar result to a caller whose destination is a scalar local: the result's
    /// bits are stored into it as the general path stores them (truncated to its size). `false` (nothing done)
    /// otherwise.
    pub(crate) fn fast_return(&mut self) -> bool {
        let f = self.frame();
        let Some(ReturnTo { destination, target }) = f.return_to else { return false };
        let Some(ret) = f.layout.fast.slots[RETURN_PLACE.0 as usize] else { return false };
        if destination.global.is_some() || !destination.projection.is_empty() {
            return false;
        }
        let bits = self.mem.stack_uint(f.base + ret.offset, ret.ty.size);
        let caller = &self.frames[self.frames.len() - 2];
        let Some(dst) = caller.layout.fast.slots.get(destination.local.0 as usize).copied().flatten() else { return false };
        let at = caller.base + dst.offset;
        self.pop_frame();
        self.mem.set_stack_uint(at, dst.ty.size, bits);
        self.goto(target);
        true
    }

    /// The bits of the operand `src` of the statement `st` (none: a projected place of another type).
    #[inline]
    fn src(&mut self, base: u64, src: &Src, st: &Statement) -> Run<Option<u64>> {
        match *src {
            Src::Local(s) => Ok(Some(self.mem.stack_uint(base + s.offset, s.ty.size))),
            Src::Imm(bits) => Ok(Some(bits)),
            Src::Elem { seq, index, size, ty } => {
                let i = match index {
                    Index::Local(offset) => self.mem.stack_uint(base + offset, 8),
                    Index::Const(c) => c,
                };
                let start = match seq {
                    Seq::Array { offset } => Addr::new(self.mem.stack(), base + offset),
                    Seq::Stored { offset, member } => Addr(self.mem.stack_uint(base + offset + member, 8)),
                };
                self.mem.read_uint(start.offset_by(i.wrapping_mul(size)), ty.size).map(Some).or_fault(self)
            }
            Src::Place { which, tid, ty } => {
                let Some(place) = rvalue_place(st, which) else { return Ok(None) };
                let p = self.place(place)?;
                match p.ty {
                    PlaceTy::Ty(t) if t == tid => self.mem.read_uint(p.addr, ty.size).map(Some).or_fault(self),
                    _ => Ok(None),
                }
            }
        }
    }
}

/// The place of operand `which` of the rvalue assigned by `st`.
fn rvalue_place(st: &Statement, which: u8) -> Option<&Place> {
    let StatementKind::Assign(_, rv) = &st.kind else { return None };
    let op = match (rv, which) {
        (Rvalue::Use(op), 0) => op,
        (Rvalue::Binary(_, a, _) | Rvalue::UncheckedBinary(_, a, _), 0) => a,
        (Rvalue::Binary(_, _, b) | Rvalue::UncheckedBinary(_, _, b), _) => b,
        _ => return None,
    };
    op.place()
}
