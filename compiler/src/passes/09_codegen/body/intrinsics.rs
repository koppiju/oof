//! Intrinsics: printing, length, growable-array operations, `replace`, `swap`, and the promise operations (see
//! `concurrency.rs`).

use std::fmt::Write as _;

use super::{FnCx, PlaceC};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Const, InstrId, Operand, Origin};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::codegen::{Cx, c_str};

impl Cx<'_> {
    /// The C statement of an intrinsic call storing its result into `d` (`isite`: the site of the relocation check
    /// of `push` or `pop`, if it was not proven).
    pub(super) fn intrinsic(&mut self, f: &mut FnCx, i: Intrinsic, isite: Option<InstrId>, args: &[Operand], d: &PlaceC, origin: Origin) -> String {
        let dty = self.place_ty(d);
        let dest_zst = dty.map(|t| self.is_zst(t)).unwrap_or(true);
        match i {
            Intrinsic::Print | Intrinsic::Println => self.print(f, args, i == Intrinsic::Println),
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
                // no site: the relocation check was proven by hybrid borrow checking (`NULL` skips it)
                let site = match (isite, f.last_r_site.clone()) {
                    (Some(id), _) => format!("&{}", self.site(id, f.module, origin.span.lo)),
                    (None, Some(s)) => format!("&{s}"),
                    (None, None) => "NULL".to_string(),
                };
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
                let some = self.some_expr(dty, &val);
                let dec = if self.is_zst(elem) { format!("({buf}).len--; ") } else { String::new() };
                format!("if (({buf}).len == 0) {} = {none}; else {{ {check}{dec}{} = {some}; }}", d.expr, d.expr)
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
                format!("{{ {tcty} v = {vv}; {tcty} *p = ({tcty} *)({lv}).ptr; {store}*p = v; }}")
            }
            Intrinsic::Join | Intrinsic::Cancel => self.join(f, i, args, d),
            Intrinsic::Cancelled => format!("{} = oofrt_cancelled();", d.expr),
            // MIR construction lowers them to tests of checks (runtime operations)
            Intrinsic::Unlinked | Intrinsic::Owns | Intrinsic::Unviewed | Intrinsic::Unlocked => {
                "/* memory predicates are tests */".to_string()
            }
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
                // One declarator per declaration: in `T* *pa, *pb` the second pointer would only be a `T*`.
                format!(
                    "{{ {tcty} *pa = ({tcty} *)({va}).ptr; {tcty} *pb = ({tcty} *)({vb}).ptr; \
                     {tcty} t = *pa; *pa = *pb; *pb = t; }}"
                )
            }
        }
    }

    /// `print(fmt, args..)` / `println(..)`: a string-literal format has its `%`s replaced by the arguments, other
    /// arguments are printed separated by spaces.
    fn print(&mut self, f: &FnCx, args: &[Operand], newline: bool) -> String {
        let mut s = String::from("{ ");
        let mut rest = args.iter();
        match rest.next() {
            Some(Operand::Const(Const::Str(bytes))) => {
                let pieces: Vec<&[u8]> = bytes.split(|b| *b == b'%').collect();
                for (k, piece) in pieces.iter().enumerate() {
                    if !piece.is_empty() {
                        let _ = write!(s, "oofrt_print_str({}, {}); ", c_str(piece), piece.len());
                    }
                    if k + 1 < pieces.len() {
                        match rest.next() {
                            Some(a) => {
                                let code = self.print_operand(f, a);
                                s.push_str(&code);
                            }
                            None => s.push_str("oofrt_print_str(\"%\", 1); "),
                        }
                    }
                }
            }
            Some(other) => {
                let code = self.print_operand(f, other);
                s.push_str(&code);
            }
            None => {}
        }
        for a in rest {
            s.push_str("oofrt_print_str(\" \", 1); ");
            let code = self.print_operand(f, a);
            s.push_str(&code);
        }
        if newline {
            s.push_str("oofrt_print_newline(); ");
        }
        s.push('}');
        s
    }

    /// Statements printing an operand.
    pub(super) fn print_operand(&mut self, f: &FnCx, a: &Operand) -> String {
        let ty = self.operand_ty(f, a);
        let v = self.operand(f, a, ty);
        match ty {
            Some(t) => self.print_value(&v, t, 0),
            None => format!("oofrt_print_i64((int64_t)({v})); "),
        }
    }

    /// Statements printing `[e0, e1, ..]` for the `len` elements `elems[i]` of type `elem`.
    fn print_elements(&mut self, elems: &str, len: &str, elem: TyId, depth: u32) -> String {
        let i = format!("i{depth}");
        let inner = self.print_value(&format!("{elems}[{i}]"), elem, depth + 1);
        format!(
            "oofrt_print_str(\"[\", 1); for (uint64_t {i} = 0; {i} < {len}; {i}++) {{ if ({i}) oofrt_print_str(\", \", 2); {inner}}} oofrt_print_str(\"]\", 1); "
        )
    }

    /// Statements printing the value `e` of type `ty` (nested values up to a fixed depth).
    pub(super) fn print_value(&mut self, e: &str, ty: TyId, depth: u32) -> String {
        if depth > 4 {
            return "oofrt_print_str(\"..\", 2); ".into();
        }
        match self.kind(ty).clone() {
            TyKind::Int(i) if i.is_signed() => format!("oofrt_print_i64((int64_t)({e})); "),
            TyKind::Int(_) | TyKind::IntVar(_) => format!("oofrt_print_u64((uint64_t)({e})); "),
            TyKind::Float(_) | TyKind::FloatVar(_) => format!("oofrt_print_f64((double)({e})); "),
            TyKind::Bool => format!("oofrt_print_bool({e}); "),
            TyKind::Char => format!("oofrt_print_char({e}); "),
            TyKind::Unit => "oofrt_print_str(\"()\", 2); ".into(),
            TyKind::Slice { elem, .. } if matches!(self.kind(elem), TyKind::Char) => {
                format!("oofrt_print_str((const char *)({e}).ptr, ({e}).len); ")
            }
            TyKind::Slice { elem, .. } => self.print_elements(&format!("({e}).ptr"), &format!("({e}).len"), elem, depth),
            TyKind::Array { elem, len } => {
                if matches!(self.kind(elem), TyKind::Char) {
                    return format!("oofrt_print_str((const char *)({e}).a, {len}); ");
                }
                if len == 0 || self.is_zst(elem) {
                    return "oofrt_print_str(\"[]\", 2); ".into();
                }
                self.print_elements(&format!("({e}).a"), &len.to_string(), elem, depth)
            }
            TyKind::Link { target, .. } => {
                if self.is_zst(target) {
                    return "oofrt_print_str(\"()\", 2); ".into();
                }
                let tcty = self.cty(target);
                self.print_value(&format!("(*({tcty} *)({e}).ptr)"), target, depth + 1)
            }
            TyKind::Owner { target, .. } => {
                if self.is_zst(target) {
                    return "oofrt_print_str(\"()\", 2); ".into();
                }
                self.print_value(&format!("(*({e}))"), target, depth + 1)
            }
            TyKind::Optional(inner) => {
                let s = self.is_some_expr(ty, e);
                let p = self.payload_expr(ty, e);
                let inner = if self.is_zst(inner) {
                    "oofrt_print_str(\"()\", 2); ".to_string()
                } else {
                    self.print_value(&p, inner, depth + 1)
                };
                format!("if ({s}) {{ {inner}}} else oofrt_print_str(\"none\", 4); ")
            }
            TyKind::Enum { .. } => format!("oofrt_print_i64((int64_t)({e}).tag); "),
            TyKind::Errset(_) => format!("oofrt_print_u64((uint64_t)({e})); "),
            TyKind::Buffer(_) => format!("oofrt_print_str(\"<buffer of \", 11); oofrt_print_u64(({e}).len); oofrt_print_str(\">\", 1); "),
            _ => "oofrt_print_str(\"<value>\", 7); ".into(),
        }
    }
}
