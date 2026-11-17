//! Intrinsics: printing and length.

use std::fmt::Write as _;

use super::{FnCx, PlaceC};
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Const, Operand};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::codegen::{Cx, c_str, not_supported_yet};

impl Cx<'_> {
    /// The C statement of an intrinsic call storing its result into `d`.
    pub(super) fn intrinsic(&mut self, f: &mut FnCx, i: Intrinsic, args: &[Operand], d: &PlaceC) -> String {
        let dest_zst = self.place_ty(d).map(|t| self.is_zst(t)).unwrap_or(true);
        match i {
            Intrinsic::Print | Intrinsic::Println => self.print(f, args, i == Intrinsic::Println),
            Intrinsic::Len => {
                let Some(p) = args.first().and_then(Operand::place) else { return String::new() };
                let pc = self.place(f, p);
                let l = self.len_expr(f, pc);
                if dest_zst { String::new() } else { format!("{} = {l};", d.expr) }
            }
            Intrinsic::Push | Intrinsic::Pop | Intrinsic::Replace | Intrinsic::Swap => {
                format!("{};", not_supported_yet("`push`, `pop`, `replace` and `swap`"))
            }
            Intrinsic::Join | Intrinsic::Cancel | Intrinsic::Cancelled => {
                format!("{};", not_supported_yet("promise operations"))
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
            TyKind::Owner(target) => {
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
