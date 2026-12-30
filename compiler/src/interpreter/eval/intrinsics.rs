//! Intrinsics: printing (f-strings), length, growable-array operations, `replace` and `swap`
//! (`passes::llvm::body::intrinsics`).

use super::format::{fmt_bool, fmt_float, fmt_i64, fmt_str, fmt_u64, runtime_spec};
use super::{Machine, OrFault};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Const, InstrId, Operand, Place};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::interpreter::layout::Member;
use crate::interpreter::host::Stream;
use crate::interpreter::host::files::Code;
use crate::interpreter::layout::{Class, ScalarTy};
use crate::interpreter::limits::Run;
use crate::interpreter::memory::{Addr, AllocKind};
use crate::interpreter::values::{Val, float_value, int_value, truncate};
use crate::utils::format_spec::{FormatSpec, Piece, Radix, pieces};

/// Where a value of a print goes: the sink of the formatter, and whether a variant is written in the alternate form
/// without asking for it in its specification (for the values of a derived `Fmt`).
#[derive(Debug, Clone, Copy)]
struct Sink {
    sink: u64,
    alternate: bool,
}

/// The sink markers of the runtime (`OOFRT_STDERR_SINK` and the sinks of the `try_` prints); 0 is standard output,
/// any other value a text buffer.
const STDERR_SINK: u64 = 1;
const STDOUT_TRY_SINK: u64 = 2;
const STDERR_TRY_SINK: u64 = 3;

impl<'a> Machine<'a> {
    /// The intrinsic call `i(args)` storing its result into `dest`.
    pub(crate) fn intrinsic(&mut self, i: Intrinsic, site: Option<InstrId>, args: &[Operand], dest: &Place) -> Run<()> {
        match i {
            Intrinsic::Print | Intrinsic::Println => self.print(args, i == Intrinsic::Println),
            Intrinsic::Len => {
                let Some(p) = args.first().and_then(Operand::place) else { return Ok(()) };
                let p = self.place(p)?;
                let len = self.len(p)?;
                self.store_result(dest, Val::Scalar(len))
            }
            Intrinsic::Push => self.push(args, site.or(self.frame().last_r_site)),
            Intrinsic::Pop => self.pop(args, dest, site),
            Intrinsic::Reserve => self.reserve(args, dest, site.or(self.frame().last_r_site)),
            Intrinsic::Replace => self.replace(args, dest),
            Intrinsic::Swap => self.swap(args),
            Intrinsic::Cancelled => {
                self.only_at_run_time(|| "asks whether its task is cancelled")?;
                self.store_result(dest, Val::bool(self.cancelled()))
            }
            // the call itself runs them (`calls.rs`): a join may wait
            Intrinsic::Join | Intrinsic::Cancel => unreachable!("joins are calls of their own"),
            // MIR construction lowers them to tests of checks (runtime operations); `ignore` to a leak, the operations
            // on the target of a raw pointer to statements
            Intrinsic::Unlinked | Intrinsic::Owns | Intrinsic::Unviewed | Intrinsic::Unlocked => Ok(()),
            Intrinsic::Ignore | Intrinsic::InPlace(_) => Ok(()),
            Intrinsic::Cix(call) => self.cix(call, args, dest),
        }
    }

    /// Writes `bytes` to the sink `sink`: standard output or error, or a text buffer.
    pub(crate) fn out(&mut self, sink: u64, bytes: &[u8]) -> Run<()> {
        match sink {
            // a `try_` print to a stream the program closed fails (`Invalid`, as `EBADF`), and once one failed the
            // `try_` prints write nothing until the error is read
            STDOUT_TRY_SINK | STDERR_TRY_SINK if self.streams.print_error != 0 => {}
            STDOUT_TRY_SINK | STDERR_TRY_SINK if self.streams.is_closed(if sink == STDOUT_TRY_SINK { 1 } else { 2 }) => {
                self.streams.print_error = -(Code::Invalid as i64);
            }
            0 | STDOUT_TRY_SINK => self.host.write(Stream::Stdout, bytes),
            STDERR_SINK | STDERR_TRY_SINK => self.host.write(Stream::Stderr, bytes),
            handle => {
                let Some(text) = self.texts.get_mut(handle) else {
                    return Err(self.fault(crate::interpreter::memory::Fault(format!(
                        "a formatter writes to {handle:#x}, which is no text buffer"
                    ))));
                };
                text.extend_from_slice(bytes);
            }
        }
        Ok(())
    }

    /// `Print(f, template, values..)` / `Println(..)` (D115): writes the pieces of the template to the sink of the
    /// formatter `f`, each hole by the next value.
    fn print(&mut self, args: &[Operand], newline: bool) -> Run<()> {
        let (Some(formatter), Some(Operand::Const(Const::Str { bytes: template, .. }))) = (args.first(), args.get(1)) else {
            return Err(self.unsupported("a malformed print"));
        };
        let (fv, fty) = self.operand_typed(formatter, None)?;
        let (Val::Bytes(fb), Some(fty)) = (&fv, fty) else { return Err(self.unsupported("a formatter that is not in memory")) };
        let sink = super::operands::get_u64(fb, self.layouts.field_offset(fty, 0));
        let alternate = fb[self.layouts.field_offset(fty, 1) as usize] != 0;
        let out = Sink { sink, alternate: false };
        let mut values = args[2..].iter();
        for piece in pieces(template) {
            match piece {
                Piece::Text(t) => self.out(out.sink, &t)?,
                Piece::Hole(spec) => {
                    let Some(v) = values.next() else { continue };
                    self.format_operand(out, v, &spec)?;
                }
                Piece::Nested => {
                    let Some(v) = values.next() else { continue };
                    self.format_operand(Sink { alternate, ..out }, v, &FormatSpec::default())?;
                }
            }
        }
        if newline {
            self.out(out.sink, b"\n")?;
        }
        Ok(())
    }

    /// Writes the value `a` to `out` as `spec` says.
    fn format_operand(&mut self, out: Sink, a: &Operand, spec: &FormatSpec) -> Run<()> {
        // a constant variant of an enum with variant ids (the operand has no type of its own)
        if let Operand::Const(Const::Def(d)) = a
            && self.typed.variant_ids.ids.binary_search(d).is_ok()
        {
            return self.format_variant_name(out, self.typed.variant_ids.code(*d), spec);
        }
        let (v, ty) = self.operand_typed(a, None)?;
        self.format_value(out, v, ty, spec)
    }

    /// Writes the value `v` of type `ty` to `out`; links and owners are written as their targets.
    fn format_value(&mut self, out: Sink, v: Val, ty: Option<TyId>, spec: &FormatSpec) -> Run<()> {
        let rspec = runtime_spec(spec);
        let rspec = rspec.as_ref();
        let Some(ty) = ty else { return self.out(out.sink, &fmt_i64(v.bits() as i64, rspec)) };
        let scalar = self.layouts.scalar(ty);
        let text = match self.layouts.kind(ty) {
            TyKind::Link { target, .. } => {
                let target = *target;
                let addr = self.link_target(ty, &v);
                let tv = self.read(target, addr)?;
                return self.format_value(out, tv, Some(target), spec);
            }
            TyKind::Owner { target, .. } => {
                let target = *target;
                let tv = self.read(target, Addr(v.bits()))?;
                return self.format_value(out, tv, Some(target), spec);
            }
            // another radix writes the bits of a signed number (as Rust does)
            TyKind::Int(_) => {
                let s = scalar.unwrap_or(ScalarTy::I64);
                match s.class {
                    Class::Signed if !spec.has_radix() => fmt_i64(int_value(v.bits(), s) as i64, rspec),
                    _ => fmt_u64(truncate(v.bits(), s), rspec),
                }
            }
            TyKind::Float(_) => {
                let s = scalar.unwrap_or(ScalarTy::I64);
                fmt_float(float_value(v.bits(), s), s.size == 4, rspec)
            }
            // the address in hex with the prefix; the target is never read
            TyKind::Raw { .. } => {
                self.show_address(v.bits())?;
                let hex = FormatSpec { radix: Radix::Hex, alternate: true, ..*spec };
                fmt_u64(v.bits(), runtime_spec(&hex).as_ref())
            }
            TyKind::Bool => fmt_bool(v.bits() != 0, rspec),
            TyKind::Char => fmt_str(&[v.bits() as u8], rspec),
            TyKind::Slice { elem, .. } if matches!(self.layouts.kind(*elem), TyKind::Char) => {
                let (ptr, len) = self.slice_parts(ty, &v);
                let bytes = self.mem.read(ptr, len).or_fault(self)?.to_vec();
                fmt_str(&bytes, rspec)
            }
            TyKind::EnumSet(_) => return self.format_variant_name(out, v.bits() as u32, spec),
            // a plain enum with the provided `Fmt` like a variant, by its variant id (D228)
            TyKind::Enum { def, .. } if self.typed.has_variant_ids(*def) => {
                let def = *def;
                let tag = self.tag_of(ty, def, &v);
                return self.format_variant_name(out, self.variant_id(def, tag), spec);
            }
            // the type checker admits no other values
            _ => {
                let s = scalar.unwrap_or(ScalarTy::I64);
                fmt_i64(int_value(v.bits(), ScalarTy { class: Class::Signed, ..s }) as i64, rspec)
            }
        };
        self.out(out.sink, &text)
    }

    /// Writes the plain enum variant with the variant id `id` by its name, or in the alternate form by its qualified
    /// name (D154), padded like a string.
    fn format_variant_name(&mut self, out: Sink, id: u32, spec: &FormatSpec) -> Run<()> {
        let name = self.variant_name(id, spec.alternate || out.alternate);
        let padding = runtime_spec(&FormatSpec { alternate: false, ..*spec });
        self.out(out.sink, &fmt_str(name.as_bytes(), padding.as_ref()))
    }

    /// `push(&mut buf, v)`: makes room for one more element and appends the value.
    fn push(&mut self, args: &[Operand], site: Option<InstrId>) -> Run<()> {
        let (Some(p), Some(v)) = (args.first().and_then(Operand::place), args.get(1)) else {
            return Err(self.unsupported("a malformed push"));
        };
        let p = self.place(p)?;
        let (buf, buffer, elem) = self.buffer_handle(p)?;
        // the value is read before the array may move (it may be one of its elements)
        let value = self.operand(v, Some(elem))?;
        self.grow(buf, (buffer, elem), 1, false, site)?;
        let len = self.read_member_u64(buf, buffer, Member::Len)?;
        let data = self.read_member_addr(buf, buffer, Member::Data)?;
        let size = self.layouts.size(elem);
        self.write(data.offset_by(len * size), elem, &value)?;
        self.write_member_u64(buf, buffer, Member::Len, len + 1)
    }

    /// `dest = buffer_reserve(&mut buf, n)`: room for `n` more elements; whether there was memory for them.
    fn reserve(&mut self, args: &[Operand], dest: &Place, site: Option<InstrId>) -> Run<()> {
        let (Some(p), Some(n)) = (args.first().and_then(Operand::place), args.get(1)) else {
            return Err(self.unsupported("a malformed buffer_reserve"));
        };
        let p = self.place(p)?;
        let (buf, buffer, elem) = self.buffer_handle(p)?;
        let extra = self.operand(n, Some(self.typed.common.usize))?.bits();
        let grown = self.grow(buf, (buffer, elem), extra, true, site)?;
        self.store_result(dest, Val::bool(grown))
    }

    /// Makes room for `extra` more elements in the growable array of type `buffer` whose handle is at `buf`, as
    /// `oofrt_buffer_grow` does: doubling the capacity (at least 4, at least what is needed), moving the elements.
    /// More than `PTRDIFF_MAX` bytes, or more than the heap limit, is no memory left: `fallible` growth returns false
    /// then and leaves the array unchanged; otherwise no memory panics as natively, and the heap limit stops the run.
    fn grow(&mut self, buf: Addr, (buffer, elem): (TyId, TyId), extra: u64, fallible: bool, site: Option<InstrId>) -> Run<bool> {
        let len = self.read_member_u64(buf, buffer, Member::Len)?;
        let cap = self.read_member_u64(buf, buffer, Member::Cap)?;
        if extra <= cap - len {
            return Ok(true);
        }
        let elem_size = self.layouts.size(elem);
        let limit = i64::MAX as u64 / elem_size.max(1);
        if extra > limit - len {
            return if fallible { Ok(false) } else { Err(self.out_of_memory()) };
        }
        let need = len + extra;
        let doubled = if cap == 0 { 4 } else if cap > limit / 2 { limit } else { cap * 2 };
        let new_cap = doubled.max(need).min(limit);
        let bytes = new_cap * elem_size;
        if fallible {
            if !self.heap_has_room(bytes)? {
                return Ok(false);
            }
        } else {
            self.check_heap(bytes)?;
        }
        let old = self.read_member_addr(buf, buffer, Member::Data)?;
        // the relocation check (`oofrt_buffer_grow`), unless hybrid borrow checking proved it
        if let Some(site) = site {
            self.check_root_unlinked(self.roots.root_at(old), site)?;
        }
        let data = self.mem.alloc(AllocKind::Heap, bytes).or_fault(self)?;
        self.enter_storage(data, elem);
        if !old.is_null() {
            self.mem.copy(data, old, len * elem_size).or_fault(self)?;
            self.free_heap(old)?;
        }
        self.write_member_u64(buf, buffer, Member::Data, data.0)?;
        self.write_member_u64(buf, buffer, Member::Cap, new_cap)?;
        Ok(true)
    }

    /// `pop(&mut buf)`: the last element as `some`, removed, or `none`.
    fn pop(&mut self, args: &[Operand], dest: &Place, site: Option<InstrId>) -> Run<()> {
        let Some(p) = args.first().and_then(Operand::place) else { return Ok(()) };
        let p = self.place(p)?;
        let (buf, buffer, elem) = self.buffer_handle(p)?;
        let len = self.read_member_u64(buf, buffer, Member::Len)?;
        // the relocation check of a removal: no link may point into the element storage (no site: proven)
        if let Some(site) = site.filter(|_| len > 0) {
            let data = self.read_member_addr(buf, buffer, Member::Data)?;
            self.check_root_unlinked(self.roots.root_at(data), site)?;
        }
        let d = self.place(dest)?;
        let Some(dty) = d.sized().filter(|t| !self.layouts.is_zst(*t)) else {
            if len > 0 {
                self.write_member_u64(buf, buffer, Member::Len, len - 1)?;
            }
            return Ok(());
        };
        if len == 0 {
            let none = self.zero_value(dty);
            return self.write(d.addr, dty, &none);
        }
        self.write_member_u64(buf, buffer, Member::Len, len - 1)?;
        let data = self.read_member_addr(buf, buffer, Member::Data)?;
        let size = self.layouts.size(elem);
        let last = data.offset_by((len - 1) * size);
        let value = self.read(elem, last)?;
        self.links_moved_out(last, elem);
        let some = self.some_value(dty, value)?;
        self.write(d.addr, dty, &some)
    }

    /// `replace(&mut place, v)`: the old value of the link's target into `dest`, the new one into the target.
    fn replace(&mut self, args: &[Operand], dest: &Place) -> Run<()> {
        let (Some(l), Some(v)) = (args.first(), args.get(1)) else { return Err(self.unsupported("a malformed replace")) };
        let (lv, lty) = self.operand_typed(l, None)?;
        let Some(TyKind::Link { target, .. }) = lty.map(|t| self.layouts.kind(t)) else {
            return Err(self.unsupported("a replace through a non-link"));
        };
        let (target, lty) = (*target, lty.expect("a typed link"));
        let new = self.operand(v, Some(target))?;
        let at = self.link_target(lty, &lv);
        let old = self.read(target, at)?;
        self.store_result(dest, old)?;
        self.write_payload(at, target, new)
    }

    /// `swap(&mut a, &mut b)`: exchanges the targets of the links.
    fn swap(&mut self, args: &[Operand]) -> Run<()> {
        let (Some(a), Some(b)) = (args.first(), args.get(1)) else { return Err(self.unsupported("a malformed swap")) };
        let (va, aty) = self.operand_typed(a, None)?;
        let Some(TyKind::Link { target, .. }) = aty.map(|t| self.layouts.kind(t)) else {
            return Err(self.unsupported("a swap through a non-link"));
        };
        let (target, aty) = (*target, aty.expect("a typed link"));
        let vb = self.operand(b, Some(aty))?;
        let (pa, pb) = (self.link_target(aty, &va), self.link_target(aty, &vb));
        let (x, y) = (self.read(target, pa)?, self.read(target, pb)?);
        self.write_payload(pa, target, y)?;
        self.write_payload(pb, target, x)
    }
}
