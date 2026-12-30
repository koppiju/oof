//! Intrinsics: printing, length, growable-array operations, `replace` and `swap`.

use super::FnLl;
use super::places::Root;
use super::operands::Op;
use crate::datastructures::cix::CixCall;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Const, InstrId, Operand, Origin, Place};
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind};
use crate::passes::c_parts::c_spec;
use crate::passes::llvm::ir::{Scalar, Value};
use crate::passes::llvm::{Gen, Ll};
use crate::utils::format_spec::{FormatSpec, Piece, Radix, pieces};

/// Where a value of a `Print` goes: the sink of the formatter, and whether a variant is written in the alternate form
/// without asking for it in its specification (an `i1`; for the values of a derived `Fmt`).
struct Sink {
    sink: Value,
    alternate: Value,
}

/// How the element storage of a growable array grows.
pub(crate) struct Growth<'r> {
    pub(crate) elem: TyId,
    /// the root the array's handle lies in
    pub(crate) holder: &'r Root,
    /// the site of the relocation check (`null`: it is proven)
    pub(crate) site: Value,
}

impl Ll<'_, '_> {
    /// The intrinsic call `i(args)` storing its result into `dest` (`isite`: the site of the relocation check of
    /// `push` or `pop`, if it was not proven).
    pub(crate) fn intrinsic(
        &mut self,
        f: &mut FnLl,
        i: Intrinsic,
        isite: Option<InstrId>,
        args: &[Operand],
        dest: &Place,
        origin: Origin,
    ) -> Gen<()> {
        match i {
            Intrinsic::Print | Intrinsic::Println => self.print(f, args, i == Intrinsic::Println),
            Intrinsic::Len => {
                let Some(p) = args.first().and_then(Operand::place) else { return Ok(()) };
                let p = self.place(f, p)?;
                let len = self.len(f, p)?;
                self.store_result(f, dest, Op::Scalar(len))
            }
            Intrinsic::Push => self.push(f, isite, args, origin),
            Intrinsic::Pop => self.pop(f, isite, args, dest, origin),
            Intrinsic::Reserve => self.reserve(f, isite, args, dest, origin),
            Intrinsic::Replace => self.replace(f, args, dest),
            Intrinsic::Swap => self.swap(f, args),
            Intrinsic::Cancelled => {
                let v = self.rt(&mut f.b, "oofrt_cancelled", &[]).expect("a flag");
                self.store_result(f, dest, Op::Scalar(v))
            }
            // MIR construction lowers them to tests of checks (runtime operations); `ignore` is lowered to a leak, the
            // operations on the target of a raw pointer to statements
            Intrinsic::Unlinked | Intrinsic::Owns | Intrinsic::Unviewed | Intrinsic::Unlocked => Ok(()),
            Intrinsic::Ignore | Intrinsic::InPlace(_) => Ok(()),
            Intrinsic::Join | Intrinsic::Cancel => self.join(f, i, args, dest),
            Intrinsic::Cix(call) => self.cix(f, call, args, dest),
        }
    }

    /// The `cix` intrinsic call `call(args)` storing its result into `dest`: the C statement for it
    /// (`Cx::cix_code`), run in a helper on the arguments (each in memory) and the destination.
    fn cix(&mut self, f: &mut FnLl, call: CixCall, args: &[Operand], dest: &Place) -> Gen<()> {
        let mut tys = Vec::new();
        for a in args {
            tys.push(self.operand_ty(f, a)?);
        }
        let d = self.place(f, dest)?;
        let dty = d.sized().filter(|t| !self.cx.is_zst(*t));
        // an operand of unknown type (a constant) takes the type of the first typed operand, or of the result
        let common = tys.iter().flatten().next().copied().or(dty);
        let mut params = Vec::new();
        let mut values = Vec::new();
        let mut vals = Vec::new();
        for (i, (a, t)) in args.iter().zip(&tys).enumerate() {
            let ty = t.or(common).ok_or("an intrinsic argument of unknown type")?;
            if self.cx.is_zst(ty) {
                return Err("an intrinsic argument without value".into());
            }
            let v = self.operand(f, a, Some(ty))?;
            values.push(self.spill(f, ty, v));
            params.push((format!("{} *", self.cx.cty(ty)), format!("a{i}")));
            vals.push(format!("(*a{i})"));
        }
        if let Some(dty) = dty {
            params.push((format!("{} *", self.cx.cty(dty)), "d".to_string()));
            values.push(d.addr);
        }
        let code = self.cx.cix_code(call, &tys, dty, &vals, "(*d)");
        let params: Vec<(String, &str)> = params.iter().map(|(t, n)| (t.clone(), n.as_str())).collect();
        self.call_helper(&mut f.b, &params, &code, &values);
        Ok(())
    }

    /// Stores the result `v` of an intrinsic into `dest` (nothing if it has no value).
    fn store_result(&mut self, f: &mut FnLl, dest: &Place, v: Op) -> Gen<()> {
        let d = self.place(f, dest)?;
        if let Some(ty) = d.sized() {
            self.write_to_place(f, dest, &d.addr, ty, &v);
        }
        Ok(())
    }

    /// `Print(f, template, values..)` / `Println(..)` (D115): writes the pieces of the template to the sink of the
    /// formatter `f`, each hole by the next value.
    fn print(&mut self, f: &mut FnLl, args: &[Operand], newline: bool) -> Gen<()> {
        let (Some(formatter), Some(Operand::Const(Const::Str { bytes: template, .. }))) = (args.first(), args.get(1)) else {
            return Err("a malformed print".into());
        };
        let (fv, fty) = self.operand_typed(f, formatter, None)?;
        let (Op::Address(fa), Some(fty)) = (fv, fty) else { return Err("a formatter that is not in memory".into()) };
        let sink = self.load_member(f, &fa, fty, "f0", Scalar::Ptr);
        let out = Sink { sink, alternate: Value::int(Scalar::I1, 0) };
        let mut values = args[2..].iter();
        for piece in pieces(template) {
            match piece {
                Piece::Text(t) => self.out_text(f, &out, &t),
                Piece::Hole(spec) => {
                    let Some(v) = values.next() else { continue };
                    self.format_operand(f, &out, v, &spec)?;
                }
                Piece::Nested => {
                    let Some(v) = values.next() else { continue };
                    let alternate = self.load_member(f, &fa, fty, "f1", Scalar::I1);
                    self.format_operand(f, &Sink { sink: out.sink.clone(), alternate }, v, &FormatSpec::default())?;
                }
            }
        }
        if newline {
            self.out_text(f, &out, b"\n");
        }
        Ok(())
    }

    /// Writes `text` to the sink.
    fn out_text(&mut self, f: &mut FnLl, out: &Sink, text: &[u8]) {
        let s = Value::ptr(self.module.c_str(text));
        self.rt(&mut f.b, "oofrt_out", &[out.sink.clone(), s, Value::int(Scalar::I64, text.len() as i128)]);
    }

    /// The format specification `spec` as a pointer to a constant of the bridge (`null` for the default one).
    fn spec(&mut self, spec: &FormatSpec) -> Value {
        let c = c_spec(spec);
        match c.strip_prefix("&(oofrt_spec)") {
            Some(init) => {
                let name = self.bridge.constant("const oofrt_spec", init);
                Value::ptr(self.module.data(&name, false))
            }
            None => Value::null(),
        }
    }

    /// Writes the value `a` to `out` as `spec` says.
    fn format_operand(&mut self, f: &mut FnLl, out: &Sink, a: &Operand, spec: &FormatSpec) -> Gen<()> {
        // a constant variant of an enum with variant ids (the operand has no type of its own)
        if let Operand::Const(Const::Def(d)) = a
            && self.cx.typed.variant_ids.ids.binary_search(d).is_ok()
        {
            let id = Value::int(Scalar::I32, self.cx.typed.variant_ids.code(*d) as i128);
            self.format_variant_name(f, out, &id, spec);
            return Ok(());
        }
        let (v, ty) = self.operand_typed(f, a, None)?;
        self.format_value(f, out, v, ty, spec)
    }

    /// Writes the value `v` of type `ty` to `out`; links and owners are written as their targets.
    fn format_value(&mut self, f: &mut FnLl, out: &Sink, v: Op, ty: Option<TyId>, spec: &FormatSpec) -> Gen<()> {
        let kind = ty.map(|t| self.cx.kind(t).clone());
        let sink = out.sink.clone();
        let spec_v = self.spec(spec);
        let wide = |f: &mut FnLl, v: Op, signed: bool| -> Gen<Value> { Ok(f.b.int_cast(&v.scalar()?, Scalar::I64, signed)) };
        match kind {
            Some(TyKind::Link { target, .. }) => {
                let addr = self.op_link_address(f, ty.unwrap_or(target), &v);
                let target_v = self.read(f, target, &addr);
                self.format_value(f, out, target_v, Some(target), spec)?;
            }
            Some(TyKind::Owner { target, .. }) => {
                let addr = v.scalar()?;
                let target_v = self.read(f, target, &addr);
                self.format_value(f, out, target_v, Some(target), spec)?;
            }
            // another radix writes the bits of a signed number (as Rust does)
            Some(TyKind::Int(i)) if i.is_signed() && spec.has_radix() => {
                let x = wide(f, v, false)?;
                self.rt(&mut f.b, "oofrt_fmt_u64", &[sink, x, spec_v]);
            }
            Some(TyKind::Int(i)) => {
                let x = wide(f, v, i.is_signed())?;
                let name = if i.is_signed() { "oofrt_fmt_i64" } else { "oofrt_fmt_u64" };
                self.rt(&mut f.b, name, &[sink, x, spec_v]);
            }
            Some(TyKind::Float(FloatTy::F32)) => _ = self.rt(&mut f.b, "oofrt_fmt_f32", &[sink, v.scalar()?, spec_v]),
            Some(TyKind::Float(FloatTy::F64)) => _ = self.rt(&mut f.b, "oofrt_fmt_f64", &[sink, v.scalar()?, spec_v]),
            // the address in hex with the prefix, `0x7ffc5a1e2b40` (`0x0` for null); the target is never read
            Some(TyKind::Raw { .. }) => {
                let hex = self.spec(&FormatSpec { radix: Radix::Hex, alternate: true, ..*spec });
                let x = f.b.value(Scalar::I64, format!("ptrtoint ptr {} to i64", v.scalar()?.text));
                self.rt(&mut f.b, "oofrt_fmt_u64", &[sink, x, hex]);
            }
            Some(TyKind::Bool) => _ = self.rt(&mut f.b, "oofrt_fmt_bool", &[sink, v.scalar()?, spec_v]),
            Some(TyKind::Char) => _ = self.rt(&mut f.b, "oofrt_fmt_char", &[sink, v.scalar()?, spec_v]),
            Some(TyKind::Slice { elem, .. }) if matches!(self.cx.kind(elem), TyKind::Char) => {
                let Op::Address(addr) = v else { return Err("a slice that is not in memory".into()) };
                let slice = ty.expect("a typed slice");
                let ptr = self.load_member(f, &addr, slice, "ptr", Scalar::Ptr);
                let len = self.load_member(f, &addr, slice, "len", Scalar::I64);
                self.rt(&mut f.b, "oofrt_fmt_str", &[sink, ptr, len, spec_v]);
            }
            Some(TyKind::EnumSet(_)) => self.format_variant_name(f, out, &v.scalar()?, spec),
            // a plain enum with the provided `Fmt` like a variant, by its variant id (D228)
            Some(TyKind::Enum { def, .. }) if self.cx.typed.has_variant_ids(def) => {
                let enum_ty = ty.expect("a typed enum");
                let addr = self.spill(f, enum_ty, v);
                let id = self.variant_id_of(f, enum_ty, def, &addr);
                self.format_variant_name(f, out, &id, spec);
            }
            // the type checker admits no other values
            _ => {
                let x = wide(f, v, true)?;
                self.rt(&mut f.b, "oofrt_fmt_i64", &[sink, x, spec_v]);
            }
        }
        Ok(())
    }

    /// Writes the plain enum variant with the variant id `id` (an `i32`) by its name, or in the alternate form by
    /// its qualified name (D154), padded like a string.
    fn format_variant_name(&mut self, f: &mut FnLl, out: &Sink, id: &Value, spec: &FormatSpec) {
        let qualified = self.cx.error_names(true);
        let qualified = Value::ptr(self.module.data(qualified, false));
        let names = if spec.alternate {
            qualified
        } else {
            let plain = self.cx.error_names(false);
            let plain = Value::ptr(self.module.data(plain, false));
            let text = format!("select i1 {}, ptr {}, ptr {}", out.alternate.text, qualified.text, plain.text);
            f.b.value(Scalar::Ptr, text)
        };
        let index = f.b.int_cast(id, Scalar::I64, false);
        let slot = f.b.element(&names, &index, 8);
        let name = f.b.load(Scalar::Ptr, &slot);
        let padding = self.spec(&FormatSpec { alternate: false, ..*spec });
        self.rt(&mut f.b, "oofrt_fmt_cstr", &[out.sink.clone(), name, padding]);
    }

    /// The site of the relocation check a growable array operation reports (`null` if it was proven).
    pub(crate) fn relocation_site(&mut self, f: &mut FnLl, isite: Option<InstrId>, origin: Origin) -> Value {
        let name = match (isite, f.last_r_site.clone()) {
            (Some(id), _) => Some(self.cx.site(id, f.module, origin.span.lo)),
            (None, last) => last,
        };
        name.map_or_else(Value::null, |n| Value::ptr(self.module.data(&n, false)))
    }

    /// `push(&mut buf, v)`: makes room for one more element (checking the relocation, `R`) and appends the value.
    fn push(&mut self, f: &mut FnLl, isite: Option<InstrId>, args: &[Operand], origin: Origin) -> Gen<()> {
        let (Some(p), Some(v)) = (args.first().and_then(Operand::place), args.get(1)) else { return Err("a malformed push".into()) };
        let p = self.place(f, p)?;
        let (buf, buffer, elem, holder) = self.buffer_handle(f, p)?;
        let site = self.relocation_site(f, isite, origin);
        let zst = self.cx.is_zst(elem);
        // the value is read before the array may move (it may be one of its elements)
        let value = match self.operand(f, v, Some(elem))? {
            Op::Address(a) => {
                let tmp = self.temp(f, elem);
                let size = self.layouts.layout(self.cx, elem).size;
                f.b.memcpy(&tmp, &a, size);
                Op::Address(tmp)
            }
            other => other,
        };
        let layout = self.layouts.layout(self.cx, elem);
        let grow = Growth { elem, holder: &holder, site };
        let len = self.make_room(f, (&buf, buffer), &Value::int(Scalar::I64, 1), &grow);
        if !zst {
            let data = self.load_member(f, &buf, buffer, "data", Scalar::Ptr);
            let slot = f.b.element(&data, &len, layout.size);
            self.write(f, &slot, elem, &value);
        }
        let grown = f.b.value(Scalar::I64, format!("add i64 {}, 1", len.text));
        self.store_member(f, &buf, buffer, "len", &grown);
        Ok(())
    }

    /// `dest = buffer_reserve(&mut buf, n)`: room for `n` more elements (checking the relocation, `R`), whether that
    /// succeeded; no memory left is a `false`, not a panic.
    fn reserve(&mut self, f: &mut FnLl, isite: Option<InstrId>, args: &[Operand], dest: &Place, origin: Origin) -> Gen<()> {
        let (Some(p), Some(n)) = (args.first().and_then(Operand::place), args.get(1)) else {
            return Err("a malformed buffer_reserve".into());
        };
        let p = self.place(f, p)?;
        let (buf, _, elem, holder) = self.buffer_handle(f, p)?;
        let site = self.relocation_site(f, isite, origin);
        let extra = self.operand(f, n, Some(self.cx.typed.common.usize))?.scalar()?;
        let mut args = vec![buf, extra];
        args.extend(self.growth_args(f, &Growth { elem, holder: &holder, site }));
        let grown = self.rt(&mut f.b, "oofrt_buffer_try_reserve", &args).expect("a flag");
        self.store_result(f, dest, Op::Scalar(grown))
    }

    /// Makes room for `extra` more elements in the growable array of type `buffer` whose handle is at `buf`, and
    /// returns its length. The runtime is only called where the storage has to grow.
    pub(crate) fn make_room(
        &mut self,
        f: &mut FnLl,
        (buf, buffer): (&Value, TyId),
        extra: &Value,
        growth: &Growth,
    ) -> Value {
        let len = self.load_member(f, buf, buffer, "len", Scalar::I64);
        let cap = self.load_member(f, buf, buffer, "cap", Scalar::I64);
        let room = f.b.value(Scalar::I64, format!("sub i64 {}, {}", cap.text, len.text));
        let full = f.b.value(Scalar::I1, format!("icmp ult i64 {}, {}", room.text, extra.text));
        let (grow, ready) = (f.b.fresh_label("grow"), f.b.fresh_label("room"));
        f.b.terminate(format!("br i1 {}, label %{grow}, label %{ready}, !prof !0", full.text));
        f.b.label(&grow);
        let mut args = vec![buf.clone(), extra.clone()];
        args.extend(self.growth_args(f, growth));
        self.rt(&mut f.b, "oofrt_buffer_reserve", &args);
        f.b.label(&ready);
        len
    }

    /// The arguments of the runtime's growth functions after the handle and the count: element size and alignment,
    /// header words, storage owner and the relocation check. Storage whose header has no ownership parent records no
    /// owner, and no relocation check inspects storage without header.
    fn growth_args(&mut self, f: &mut FnLl, &Growth { elem, holder, ref site }: &Growth) -> [Value; 5] {
        let layout = self.layouts.layout(self.cx, elem);
        let (size, align) = if self.cx.is_zst(elem) { (1, 1) } else { (layout.size, layout.align) };
        let header = self.cx.headers.buffer(elem);
        let owner = match header.has_parent() {
            true => {
                let holder = self.root_value(&mut f.b, holder);
                let expr = self.cx.storage_owner("h");
                self.c_expr(f, "oofrt_header *", &[("oofrt_header *".to_string(), "h")], &expr, &[holder])
            }
            false => Value::null(),
        };
        let site = if header.words() > 0 { site.clone() } else { Value::null() };
        [
            Value::int(Scalar::I64, size as i128),
            Value::int(Scalar::I64, align as i128),
            Value::int(Scalar::I32, header.words() as i128),
            owner,
            site,
        ]
    }

    /// `pop(&mut buf)`: the last element as `some`, removed (after the relocation check), or `none`.
    fn pop(&mut self, f: &mut FnLl, isite: Option<InstrId>, args: &[Operand], dest: &Place, origin: Origin) -> Gen<()> {
        let Some(p) = args.first().and_then(Operand::place) else { return Ok(()) };
        let p = self.place(f, p)?;
        let (buf, buffer, elem, _) = self.buffer_handle(f, p)?;
        let len = self.load_member(f, &buf, buffer, "len", Scalar::I64);
        // before the branch: both cases store the result
        let d = self.place(f, dest)?;
        let dty = d.sized().filter(|t| !self.cx.is_zst(*t));
        let empty = f.b.value(Scalar::I1, format!("icmp eq i64 {}, 0", len.text));
        let (none, some, done) = (f.b.fresh_label("pop.none"), f.b.fresh_label("pop.some"), f.b.fresh_label("pop.done"));
        f.b.cond_br(&empty, &none, &some);
        f.b.label(&none);
        if let Some(dty) = dty {
            self.store_none(f, dty, &d.addr);
        }
        f.b.br(&done);
        f.b.label(&some);
        // the relocation check: no link may point into the element storage
        if let Some(id) = isite {
            let site = self.cx.site(id, f.module, origin.span.lo);
            let site = Value::ptr(self.module.data(&site, false));
            let storage = self.storage_root(buffer, elem, buf.clone());
            let root = self.root_value(&mut f.b, &storage);
            let check = format!("oofrt_check_unlinked{}", self.cx.atomic_suffix(elem));
            self.rt(&mut f.b, &check, &[root, site]);
        }
        let last = f.b.value(Scalar::I64, format!("sub i64 {}, 1", len.text));
        self.store_member(f, &buf, buffer, "len", &last);
        if let Some(dty) = dty {
            let value = match self.cx.is_zst(elem) {
                true => Op::Zst,
                false => {
                    let data = self.load_member(f, &buf, buffer, "data", Scalar::Ptr);
                    let size = self.layouts.layout(self.cx, elem).size;
                    let slot = f.b.element(&data, &last, size);
                    self.read(f, elem, &slot)
                }
            };
            self.store_some(f, dty, &d.addr, &value)?;
        }
        f.b.br(&done);
        f.b.label(&done);
        Ok(())
    }

    /// `replace(&mut place, v)`: the old value of the link's target into `dest`, the new one into the target.
    fn replace(&mut self, f: &mut FnLl, args: &[Operand], dest: &Place) -> Gen<()> {
        let (Some(l), Some(v)) = (args.first(), args.get(1)) else { return Err("a malformed replace".into()) };
        let (lv, lty) = self.operand_typed(f, l, None)?;
        let Some(lty) = lty else { return Err("a replace through a value of unknown type".into()) };
        let TyKind::Link { target, .. } = self.cx.kind(lty).clone() else { return Err("a replace through a non-link".into()) };
        if self.cx.is_zst(target) {
            return Ok(());
        }
        let value = self.operand(f, v, Some(target))?;
        let new = self.spill_copy(f, target, value);
        let p = self.op_link_address(f, lty, &lv);
        let d = self.place(f, dest)?;
        if let Some(dty) = d.sized().filter(|t| !self.cx.is_zst(*t)) {
            let old = self.read(f, dty, &p);
            self.write_to_place(f, dest, &d.addr, dty, &old);
        }
        self.write_payload(f, &p, target, &new);
        Ok(())
    }

    /// `swap(&mut a, &mut b)`: exchanges the targets of the links.
    fn swap(&mut self, f: &mut FnLl, args: &[Operand]) -> Gen<()> {
        let (Some(a), Some(b)) = (args.first(), args.get(1)) else { return Err("a malformed swap".into()) };
        let (va, aty) = self.operand_typed(f, a, None)?;
        let Some(aty) = aty else { return Err("a swap through a value of unknown type".into()) };
        let TyKind::Link { target, .. } = self.cx.kind(aty).clone() else { return Err("a swap through a non-link".into()) };
        if self.cx.is_zst(target) {
            return Ok(());
        }
        let vb = self.operand(f, b, Some(aty))?;
        let (pa, pb) = (self.op_link_address(f, aty, &va), self.op_link_address(f, aty, &vb));
        let old = self.read(f, target, &pa);
        let saved = self.spill_copy(f, target, old);
        let other = self.read(f, target, &pb);
        let other = self.spill_copy(f, target, other);
        self.write_payload(f, &pa, target, &other);
        self.write_payload(f, &pb, target, &saved);
        Ok(())
    }

    /// The value `v` of type `ty` held on its own: an aggregate is copied into a temporary.
    fn spill_copy(&mut self, f: &mut FnLl, ty: TyId, v: Op) -> Op {
        match v {
            Op::Address(a) => {
                let tmp = self.temp(f, ty);
                let size = self.layouts.layout(self.cx, ty).size;
                f.b.memcpy(&tmp, &a, size);
                Op::Address(tmp)
            }
            other => other,
        }
    }

    /// The value of the C expression `expr` of the scalar C type `cty` over the parameters `params` (bound to
    /// `args`), computed in a helper.
    pub(crate) fn c_expr(&mut self, f: &mut FnLl, cty: &str, params: &[(String, &str)], expr: &str, args: &[Value]) -> Value {
        let scalar = crate::passes::llvm::bridge::c_scalar(cty).ty;
        let out = f.b.alloca(scalar.in_memory().bytes(), scalar.in_memory().bytes());
        let mut params = params.to_vec();
        params.push((format!("{cty} *"), "oofll_out"));
        let mut args = args.to_vec();
        args.push(out.clone());
        self.call_helper(&mut f.b, &params, &format!("*oofll_out = {expr};"), &args);
        f.b.load(scalar, &out)
    }
}
