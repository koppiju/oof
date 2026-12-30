//! Intrinsics: printing, length, growable-array operations, `replace`, `swap`, and the future operations (see
//! `concurrency.rs`).

use std::fmt::Write as _;

use super::{FnCx, PlaceC};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Const, InstrId, Operand, Origin};
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind};
use crate::passes::codegen::{Cx, c_str};
use crate::utils::format_spec::{Align, FormatSpec, Piece, Radix, pieces};

impl Cx<'_> {
    /// The C statement of an intrinsic call storing its result into `d` (`isite`: the site of the relocation check
    /// of `push` or `pop`, if it was not proven).
    /// The C expression of the site of the relocation check of a growth of a growable array (`push`,
    /// `buffer_reserve`): `NULL` if hybrid borrow checking proved it (no site), which skips the check.
    fn relocation_site(&mut self, f: &FnCx, isite: Option<InstrId>, origin: Origin) -> String {
        match (isite, f.last_r_site.clone()) {
            (Some(id), _) => format!("&{}", self.site(id, f.module, origin.span.lo)),
            (None, Some(s)) => format!("&{s}"),
            (None, None) => "NULL".to_string(),
        }
    }

    pub(super) fn intrinsic(&mut self, f: &mut FnCx, i: Intrinsic, isite: Option<InstrId>, args: &[Operand], d: &PlaceC, origin: Origin) -> String {
        let dty = self.place_ty(d);
        let dest_zst = dty.map(|t| self.is_zst(t)).unwrap_or(true);
        match i {
            Intrinsic::Print | Intrinsic::Println => self.print(f, args, i == Intrinsic::Println),
            Intrinsic::Cix(call) => self.cix(f, call, args, d),
            Intrinsic::Len => {
                let Some(p) = args.first().and_then(Operand::place) else { return String::new() };
                let pc = self.place(f, p);
                let l = self.len_expr(f, pc);
                if dest_zst { String::new() } else { format!("{} = {l};", d.expr) }
            }
            Intrinsic::Push => {
                let (Some(p), Some(v)) = (args.first().and_then(Operand::place), args.get(1)) else {
                    return "/* malformed push */".into();
                };
                let pc = self.place(f, p);
                let Some((buf, elem, holder)) = self.buffer_handle(f, pc) else {
                    return "/* push on a non-buffer */".into();
                };
                let site = self.relocation_site(f, isite, origin);
                if self.is_zst(elem) {
                    let reserve = self.reserve_one(elem, &buf, "1, 1", &holder, &site);
                    return format!("{{ {reserve} ({buf}).len++; }}");
                }
                let ecty = self.cty(elem);
                let val = self.operand(f, v, Some(elem));
                let layout = format!("sizeof({ecty}), _Alignof({ecty})");
                let reserve = self.reserve_one(elem, &buf, &layout, &holder, &site);
                format!("{{ {ecty} v = {val}; {reserve} (({ecty} *)({buf}).data)[({buf}).len++] = v; }}")
            }
            Intrinsic::Reserve => {
                let (Some(p), Some(n)) = (args.first().and_then(Operand::place), args.get(1)) else {
                    return "/* malformed buffer_reserve */".into();
                };
                let pc = self.place(f, p);
                let Some((buf, elem, holder)) = self.buffer_handle(f, pc) else {
                    return "/* buffer_reserve on a non-buffer */".into();
                };
                let site = self.relocation_site(f, isite, origin);
                let layout = match self.is_zst(elem) {
                    true => "1, 1".to_string(),
                    false => {
                        let ecty = self.cty(elem);
                        format!("sizeof({ecty}), _Alignof({ecty})")
                    }
                };
                let extra = self.operand(f, n, None);
                let grow = self.try_reserve(elem, &buf, &extra, &layout, &holder, &site);
                if dest_zst { format!("{grow};") } else { format!("{} = {grow};", d.expr) }
            }
            Intrinsic::Pop => {
                let Some(p) = args.first().and_then(Operand::place) else { return String::new() };
                let pc = self.place(f, p);
                let Some((buf, elem)) = self.buffer_lvalue(f, pc) else { return "/* pop on a non-buffer */".into() };
                // the relocation check: no link may point into the element storage (`isite` is `None` if proven)
                let check = match isite {
                    Some(id) => {
                        let site = self.site(id, f.module, origin.span.lo);
                        let storage = self.storage_root(elem, &format!("({buf}).data"));
                        format!("oofrt_check_unlinked{}({storage}, &{site}); ", self.atomic_suffix(elem))
                    }
                    None => String::new(),
                };
                let Some(dty) = dty.filter(|_| !dest_zst) else {
                    return format!("if (({buf}).len) {{ {check}({buf}).len--; }}");
                };
                let none = self.none_expr(dty);
                let val = if self.is_zst(elem) {
                    String::new()
                } else {
                    let ecty = self.cty(elem);
                    format!("(({ecty} *)({buf}).data)[--({buf}).len]")
                };
                let some = self.store_some(&d.expr, dty, &val);
                let dec = if self.is_zst(elem) { format!("({buf}).len--; ") } else { String::new() };
                format!("if (({buf}).len == 0) {} = {none}; else {{ {check}{dec}{some} }}", d.expr)
            }
            Intrinsic::Replace => {
                let (Some(l), Some(v)) = (args.first(), args.get(1)) else { return "/* malformed replace */".into() };
                let lty = self.operand_ty(f, l);
                let Some(TyKind::Link { target, .. }) = lty.map(|t| self.kind(t).clone()) else {
                    return "/* replace through a non-link */".into();
                };
                if self.is_zst(target) {
                    return String::new();
                }
                let tcty = self.cty(target);
                let lv = self.operand(f, l, lty);
                let vv = self.operand(f, v, Some(target));
                let store = if dest_zst { String::new() } else { format!("{} = *p; ", d.expr) };
                let p = self.link_address(lty.unwrap_or(target), &lv);
                format!("{{ {tcty} v = {vv}; {tcty} *p = ({tcty} *){p}; {store}*p = v;{} }}", self.payload_written("*p", target))
            }
            Intrinsic::Join | Intrinsic::Cancel => self.join(f, i, args, d),
            Intrinsic::Cancelled => format!("{} = oofrt_cancelled();", d.expr),
            // MIR construction lowers them to tests of checks (runtime operations)
            Intrinsic::Unlinked | Intrinsic::Owns | Intrinsic::Unviewed | Intrinsic::Unlocked => {
                "/* memory predicates are tests */".to_string()
            }
            // the type checker lowers `ignore(p)` to a leak
            Intrinsic::Ignore => String::new(),
            Intrinsic::Swap => {
                let (Some(a), Some(b)) = (args.first(), args.get(1)) else { return "/* malformed swap */".into() };
                let aty = self.operand_ty(f, a);
                let Some(TyKind::Link { target, .. }) = aty.map(|t| self.kind(t).clone()) else {
                    return "/* swap through a non-link */".into();
                };
                if self.is_zst(target) {
                    return String::new();
                }
                let tcty = self.cty(target);
                let va = self.operand(f, a, aty);
                let vb = self.operand(f, b, aty);
                let (pa, pb) = (self.link_address(aty.unwrap_or(target), &va), self.link_address(aty.unwrap_or(target), &vb));
                // One declarator per declaration: in `T* *pa, *pb` the second pointer would only be a `T*`.
                let kept = self.payload_written("*pa", target) + &self.payload_written("*pb", target);
                format!("{{ {tcty} *pa = ({tcty} *){pa}; {tcty} *pb = ({tcty} *){pb}; {tcty} t = *pa; *pa = *pb; *pb = t;{kept} }}")
            }
        }
    }

    /// `Print(f, template, values..)` / `Println(..)` (D115): writes the pieces of the template to the sink of the
    /// formatter `f` (a `std.fmt::Formatter`: the sink, whether values are written in the alternate form), each hole
    /// by the next value.
    fn print(&mut self, f: &FnCx, args: &[Operand], newline: bool) -> String {
        let (Some(formatter), Some(Operand::Const(Const::Str { bytes: template, .. }))) = (args.first(), args.get(1)) else {
            return "/* malformed print */".into();
        };
        let fty = self.operand_ty(f, formatter);
        let fv = self.operand(f, formatter, fty);
        let out = Sink { sink: format!("(void *)({fv}).f0"), alternate: "false".into() };
        let mut s = String::from("{ ");
        let mut values = args[2..].iter();
        for piece in pieces(template) {
            match piece {
                Piece::Text(t) => {
                    let _ = write!(s, "oofrt_out({}, {}, {}); ", out.sink, c_str(&t), t.len());
                }
                Piece::Hole(spec) => {
                    let Some(v) = values.next() else { continue };
                    let code = self.format_operand(f, &out, v, &spec);
                    s.push_str(&code);
                }
                Piece::Nested => {
                    let Some(v) = values.next() else { continue };
                    let nested = Sink { sink: out.sink.clone(), alternate: format!("({fv}).f1") };
                    s.push_str(&self.format_operand(f, &nested, v, &FormatSpec::default()));
                }
            }
        }
        if newline {
            let _ = write!(s, "oofrt_out({}, \"\\n\", 1); ", out.sink);
        }
        s.push('}');
        s
    }

    /// The statement writing the value `a` (a number, `u1`, `char`, `[]char` or a variant) to `out` as `spec`
    /// says.
    fn format_operand(&mut self, f: &FnCx, out: &Sink, a: &Operand, spec: &FormatSpec) -> String {
        // a constant variant of an enum with variant ids (the operand has no type of its own)
        if let Operand::Const(Const::Def(d)) = a
            && self.typed.variant_ids.ids.binary_search(d).is_ok()
        {
            let id = format!("((uint32_t){})", self.typed.variant_ids.code(*d));
            return self.format_variant_name(out, &id, spec);
        }
        let ty = self.operand_ty(f, a);
        let v = self.operand(f, a, ty);
        self.format_value(out, &v, ty, spec)
    }

    /// The statement writing the C value `v` of type `ty` to `out`; links and owners are written as their targets.
    fn format_value(&mut self, out: &Sink, v: &str, ty: Option<TyId>, spec: &FormatSpec) -> String {
        let spec_c = c_spec(spec);
        let sink = &out.sink;
        let kind = ty.map(|t| self.kind(t).clone());
        match kind {
            Some(TyKind::Link { target, .. }) => {
                let tcty = self.cty(target);
                let addr = self.link_address(ty.unwrap_or(target), v);
                self.format_value(out, &format!("(*({tcty} *){addr})"), Some(target), spec)
            }
            Some(TyKind::Owner { target, .. }) => self.format_value(out, &format!("(*({v}))"), Some(target), spec),
            // another radix writes the bits of a signed number (as Rust does)
            Some(TyKind::Int(i)) if i.is_signed() && spec.has_radix() => {
                let bits = i.bits();
                format!("oofrt_fmt_u64({sink}, (uint64_t)(uint{bits}_t)({v}), {spec_c}); ")
            }
            Some(TyKind::Int(i)) if i.is_signed() => format!("oofrt_fmt_i64({sink}, (int64_t)({v}), {spec_c}); "),
            Some(TyKind::Int(_)) => format!("oofrt_fmt_u64({sink}, (uint64_t)({v}), {spec_c}); "),
            Some(TyKind::Float(FloatTy::F32)) => format!("oofrt_fmt_f32({sink}, {v}, {spec_c}); "),
            Some(TyKind::Float(FloatTy::F64)) => format!("oofrt_fmt_f64({sink}, {v}, {spec_c}); "),
            // the address in hex with the prefix, `0x7ffc5a1e2b40` (`0x0` for null); the target is never read
            Some(TyKind::Raw { .. }) => {
                let hex = c_spec(&FormatSpec { radix: Radix::Hex, alternate: true, ..*spec });
                format!("oofrt_fmt_u64({sink}, (uint64_t)(uintptr_t)({v}), {hex}); ")
            }
            Some(TyKind::Bool) => format!("oofrt_fmt_bool({sink}, {v}, {spec_c}); "),
            Some(TyKind::Char) => format!("oofrt_fmt_char({sink}, {v}, {spec_c}); "),
            Some(TyKind::Slice { elem, .. }) if matches!(self.kind(elem), TyKind::Char) => {
                format!("oofrt_fmt_str({sink}, (const uint8_t *)({v}).ptr, ({v}).len, {spec_c}); ")
            }
            Some(TyKind::EnumSet(_)) => self.format_variant_name(out, v, spec),
            // a plain enum with the provided `Fmt` like a variant, by its variant id (D228)
            Some(TyKind::Enum { def, .. }) if self.typed.has_variant_ids(def) => {
                let id = self.variant_id_of(def, v);
                self.format_variant_name(out, &id, spec)
            }
            // the type checker admits no other values
            _ => format!("oofrt_fmt_i64({sink}, (int64_t)({v}), {spec_c}); "),
        }
    }

    /// The statement writing the plain enum variant with the variant id `id` (a C expression) by its
    /// name, `NotFound`, or in the alternate form (`#`, or a formatter in it: the payload of a derived `Fmt` under
    /// `#`) by its qualified name `FsErr::NotFound` (D154), padded like a string.
    fn format_variant_name(&mut self, out: &Sink, id: &str, spec: &FormatSpec) -> String {
        let qualified = self.error_names(true);
        let names = if spec.alternate {
            qualified.to_string()
        } else {
            format!("({} ? {qualified} : {})", out.alternate, self.error_names(false))
        };
        let padding = c_spec(&FormatSpec { alternate: false, ..*spec });
        format!("oofrt_fmt_cstr({}, {names}[{id}], {padding}); ", out.sink)
    }
}

/// Where a value is written, as C expressions: the sink of the formatter and whether the value takes the alternate form
/// whatever its specification says.
struct Sink {
    sink: String,
    alternate: String,
}

/// The C expression of the format specification `spec`: `NULL` for the default one.
pub(crate) fn c_spec(spec: &FormatSpec) -> String {
    if *spec == FormatSpec::default() {
        return "NULL".into();
    }
    let align = match spec.align {
        Align::Auto => "OOFRT_ALIGN_AUTO",
        Align::Left => "OOFRT_ALIGN_LEFT",
        Align::Right => "OOFRT_ALIGN_RIGHT",
        Align::Center => "OOFRT_ALIGN_CENTER",
    };
    let radix = match spec.radix {
        Radix::Decimal => "OOFRT_RADIX_DECIMAL",
        Radix::Hex => "OOFRT_RADIX_HEX",
        Radix::HexUpper => "OOFRT_RADIX_HEX_UPPER",
        Radix::Octal => "OOFRT_RADIX_OCTAL",
        Radix::Binary => "OOFRT_RADIX_BINARY",
    };
    let precision = spec.precision.map_or(-1, |p| p as i64);
    format!(
        "&(oofrt_spec){{{}, {align}, {}, {radix}, {}, {}, {precision}}}",
        spec.fill,
        u8::from(spec.zero),
        u8::from(spec.alternate && spec.has_radix()),
        spec.width
    )
}
