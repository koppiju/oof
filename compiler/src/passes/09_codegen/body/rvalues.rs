//! C statements for assignments of rvalues.

use std::fmt::Write as _;

use super::{Dest, FnCx, PlaceC, PlaceTy};
use crate::datastructures::ir::ast::UnOp;
use crate::datastructures::ir::mir::{AggregateKind, ErrorExit, Operand, Origin, Place, Rvalue};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::codegen::Cx;

/// The bounds of a slice rvalue: `hi` is the length if absent; `checked` unless the bounds analysis proved
/// `lo <= hi <= len`.
struct SliceBounds<'o> {
    lo: &'o Operand,
    hi: Option<&'o Operand>,
    checked: bool,
}

impl Cx<'_> {
    /// C statements for `place = rvalue`.
    pub(super) fn assign(&mut self, f: &mut FnCx, place: &Place, rv: &Rvalue, origin: Origin) -> String {
        let d = self.place(f, place);
        let Some(dty) = self.place_ty(&d) else {
            return "/* assignment to an unsized place */".to_string();
        };
        if self.is_zst(dty) {
            return String::new();
        }
        let dst = d.expr.clone();
        let code = match rv {
            Rvalue::Use(op) => {
                let v = self.operand(f, op, Some(dty));
                format!("{dst} = {v};")
            }
            Rvalue::Link { place, .. } => {
                let pc = self.place(f, place);
                let v = self.make_link(f, dty, pc);
                format!("{dst} = {v};")
            }
            Rvalue::RawAddr { place, .. } => self.raw_addr(f, Dest { expr: &dst, ty: dty }, place),
            Rvalue::Unary(op, a) => self.unary(f, Dest { expr: &dst, ty: dty }, *op, a, origin),
            Rvalue::Binary(op, a, b) => self.binary(f, Dest { expr: &dst, ty: dty }, *op, a, b, origin),
            Rvalue::UncheckedBinary(op, a, b) => self.unchecked_binary(f, Dest { expr: &dst, ty: dty }, *op, a, b),
            Rvalue::Overflows(op, a, b) => self.overflows(f, Dest { expr: &dst, ty: dty }, *op, a, b),
            Rvalue::Cast(op, to) => {
                let from = self.operand_ty(f, op);
                let v = self.operand(f, op, from);
                let e = self.cast(from, *to, &v);
                format!("{dst} = {e};")
            }
            Rvalue::Some(op) => {
                let inner = match self.kind(dty) {
                    TyKind::Optional(i) => Some(*i),
                    _ => None,
                };
                let v = if self.is_zst_operand(f, op) { String::new() } else { self.operand(f, op, inner) };
                self.store_some(&dst, dty, &v)
            }
            Rvalue::Aggregate(kind, ops) => self.aggregate(f, &dst, dty, kind, ops),
            Rvalue::Repeat(op, n) => self.repeat(f, Dest { expr: &dst, ty: dty }, op, *n),
            Rvalue::New(op) => self.new_owner(f, Dest { expr: &dst, ty: dty }, op),
            Rvalue::NewBuffer => format!("{dst} = (oofrt_buffer){{0}};"),
            // the size of the C type as emitted, so it follows the representation choices (e.g. thin links, D121)
            Rvalue::SizeOf(t) if self.is_zst(*t) => format!("{dst} = 0;"),
            Rvalue::SizeOf(t) => {
                let cty = self.cty(*t);
                format!("{dst} = sizeof({cty});")
            }
            Rvalue::Len(p) => {
                let pc = self.place(f, p);
                let l = self.len_expr(f, pc);
                format!("{dst} = {l};")
            }
            Rvalue::IsSome(p) => {
                let pc = self.place(f, p);
                let e = match self.place_ty(&pc) {
                    Some(t) => self.is_some_expr(t, &pc.expr),
                    None => "true".into(),
                };
                format!("{dst} = {e};")
            }
            Rvalue::SliceOf { place, lo, hi, checked, .. } => {
                let bounds = SliceBounds { lo, hi: hi.as_ref(), checked: *checked };
                self.slice_of(f, Dest { expr: &dst, ty: dty }, place, bounds, origin)
            }
            Rvalue::Failure(error, exit) => self.failure(f, Dest { expr: &dst, ty: dty }, error, *exit, origin),
            Rvalue::Discriminant(p) => self.discriminant(f, Dest { expr: &dst, ty: dty }, p),
        };
        code + &self.place_written(place, &dst, Some(dty))
    }

    /// `dst = &raw place`: the address of the place's storage.
    fn raw_addr(&mut self, f: &mut FnCx, dest: Dest, place: &Place) -> String {
        let Dest { expr: dst, ty: dty } = dest;
        let pc = self.place(f, place);
        let cty = self.cty(dty);
        let v = match &pc.ty {
            PlaceTy::Ty(_) | PlaceTy::Variant { .. } => format!("&{}", pc.expr),
            PlaceTy::SliceTarget { fat, .. } => format!("({fat}).ptr"),
            PlaceTy::BufferTarget { buf, .. } => format!("({buf}).data"),
        };
        format!("{dst} = ({cty})({v});")
    }

    /// `dst = op a`; a negation of a signed integer panics on overflow.
    fn unary(&mut self, f: &mut FnCx, dest: Dest, op: UnOp, a: &Operand, origin: Origin) -> String {
        let Dest { expr: dst, ty: dty } = dest;
        let ty = self.operand_ty(f, a).unwrap_or(dty);
        let v = self.operand(f, a, Some(ty));
        let cty = self.cty(dty);
        match (op, self.kind(ty).clone()) {
            (UnOp::Neg, TyKind::Int(i)) if i.is_signed() => {
                let p = self.panic_call(f, "integer overflow", origin);
                format!("{{ {cty} t; if (__builtin_sub_overflow(({cty})0, {v}, &t)) {p}; {dst} = t; }}")
            }
            (UnOp::Neg, _) => format!("{dst} = ({cty})(-{v});"),
            (UnOp::Not, TyKind::Bool) => format!("{dst} = !{v};"),
            (UnOp::Not | UnOp::BitNot, _) => format!("{dst} = ({cty})(~{v});"),
            (UnOp::Deref, _) => format!("{dst} = *({cty} *){};", self.link_address(ty, &v)),
        }
    }

    /// `dst = [op; n]`: the array of `n` copies of the value.
    fn repeat(&mut self, f: &mut FnCx, dest: Dest, op: &Operand, n: u64) -> String {
        let Dest { expr: dst, ty: dty } = dest;
        let TyKind::Array { elem, .. } = self.kind(dty).clone() else {
            return "/* repeat into a non-array */".to_string();
        };
        if self.is_zst(elem) || n == 0 {
            return String::new();
        }
        let ecty = self.cty(elem);
        let v = self.operand(f, op, Some(elem));
        format!("{{ {ecty} v = {v}; for (uint64_t i = 0; i < {n}; i++) {dst}.a[i] = v; }}")
    }

    /// `dst = new op`: allocates the value on the heap; `dst` is an owner (or an optional owner) of it.
    fn new_owner(&mut self, f: &mut FnCx, dest: Dest, op: &Operand) -> String {
        let Dest { expr: dst, ty: dty } = dest;
        let target = match self.kind(dty).clone() {
            TyKind::Owner { target: t, .. } => t,
            TyKind::Optional(i) => match self.kind(i) {
                TyKind::Owner { target: t, .. } => *t,
                _ => return "/* new into a non-owner */".to_string(),
            },
            _ => return "/* new into a non-owner */".to_string(),
        };
        // shared-mutable storage starts unlocked
        let init = if matches!(self.kind(target), TyKind::Sync { .. }) { " oofrt_init_smu(o);" } else { "" };
        if self.is_zst(target) {
            let alloc = self.alloc_call(target, "0", "1");
            return format!("{{ void *o = {alloc};{init} {dst} = o; }}");
        }
        let tcty = self.cty(target);
        let v = self.operand(f, op, Some(target));
        let alloc = self.alloc_call(target, &format!("sizeof({tcty})"), &format!("_Alignof({tcty})"));
        format!("{{ {tcty} v = {v}; {tcty} *o = {alloc}; *o = v;{init} {dst} = o; }}")
    }

    /// `dst = place[lo..hi]`: the slice of the elements, checking `lo <= hi <= len` unless the bounds analysis
    /// proved it.
    fn slice_of(&mut self, f: &mut FnCx, dest: Dest, place: &Place, bounds: SliceBounds, origin: Origin) -> String {
        let Dest { expr: dst, ty: dty } = dest;
        let pc = self.place(f, place);
        let whole = self.make_link(f, dty, pc);
        let scty = self.cty(dty);
        let usize_ = self.typed.common.usize;
        let lo = self.operand(f, bounds.lo, Some(usize_));
        let hi = match bounds.hi {
            Some(h) => self.operand(f, h, Some(usize_)),
            None => "s.len".to_string(),
        };
        let check = match bounds.checked {
            true => {
                let p = self.panic_call(f, "slice out of bounds", origin);
                format!("if (lo > hi || hi > s.len) {p}; ")
            }
            false => String::new(),
        };
        format!(
            "{{ {scty} s = {whole}; uint64_t lo = (uint64_t)({lo}), hi = (uint64_t)({hi}); {check}\
             s.ptr += lo; s.len = hi - lo; {dst} = s; }}"
        )
    }

    /// `dst = failure(error)`: the result `dst` of a fallible function fails with `error`, leaving it at `exit`.
    fn failure(&mut self, f: &mut FnCx, dest: Dest, error: &Operand, exit: ErrorExit, origin: Origin) -> String {
        let Dest { expr: dst, ty: dty } = dest;
        let e = self.operand(f, error, None);
        match self.carried_error_value(dty) {
            // the error word is the variant id
            None => {
                let trace = self.trace_exit(exit, &e, f.body.owner, f.module, origin);
                format!("{dst}.err = {e};{trace}")
            }
            // the word is 1, the error value is stored next to it (D228); the trace knows it by its key
            Some(error_ty) => {
                let trace = self.trace_exit(exit, "OOFRT_TRACE_VALUE", f.body.owner, f.module, origin);
                let value = if self.is_zst(error_ty) { String::new() } else { format!(" {dst}.e = {e};") };
                format!("{dst}.err = 1;{value}{trace}")
            }
        }
    }

    /// `dst = discriminant(p)`: the tag of an enum, the error word of a result, whether an optional is set.
    fn discriminant(&mut self, f: &mut FnCx, dest: Dest, p: &Place) -> String {
        let Dest { expr: dst, ty: dty } = dest;
        let pc = self.place(f, p);
        let cty = self.cty(dty);
        match self.place_ty(&pc).map(|t| self.kind(t).clone()) {
            Some(TyKind::Enum { .. }) => format!("{dst} = ({cty})({}).tag;", pc.expr),
            Some(TyKind::Result { .. }) => format!("{dst} = ({cty})({}).err;", pc.expr),
            Some(TyKind::Optional(_)) => {
                let t = self.place_ty(&pc).unwrap();
                let e = self.is_some_expr(t, &pc.expr);
                format!("{dst} = ({cty}){e};")
            }
            _ => format!("{dst} = ({cty})({});", pc.expr),
        }
    }

    /// The slice (of C type `scty`, with elements of C type `ecty`) of all elements of the growable array `buf` of
    /// `[elem]`: its root is the element storage.
    fn buffer_slice(&self, scty: &str, ecty: &str, elem: TyId, buf: &str) -> String {
        let data = format!("({buf}).data");
        let root = self.storage_root(elem, &data);
        self.new_slice(scty, &format!("({ecty} *){data}"), &root, &format!("({buf}).len"))
    }

    /// Value of type `dty` (a link, slice, or optional of those) linking to `pc`.
    pub(super) fn make_link(&mut self, f: &FnCx, dty: TyId, pc: PlaceC) -> String {
        let pc = self.with_exposed_root(pc);
        let target_kind = match self.kind(dty).clone() {
            TyKind::Optional(i) => self.kind(i).clone(),
            k => k,
        };
        let root = pc.root.clone();
        match target_kind {
            TyKind::Slice { elem, .. } => {
                let scty = self.cty(dty);
                let ecty = self.cty_ref(elem);
                let pc = self.autoderef_to_seq(f, pc);
                match &pc.ty {
                    PlaceTy::SliceTarget { fat, .. } => fat.clone(),
                    PlaceTy::BufferTarget { elem, buf } => self.buffer_slice(&scty, &ecty, *elem, buf),
                    PlaceTy::Ty(t) => match self.kind(*t).clone() {
                        TyKind::Array { len, .. } => {
                            self.new_slice(&scty, &format!("({ecty} *)&{}", pc.expr), &pc.root, &len.to_string())
                        }
                        TyKind::Slice { .. } => pc.expr.clone(),
                        TyKind::Buffer(elem) => self.buffer_slice(&scty, &ecty, elem, &pc.expr),
                        _ => self.new_slice(&scty, &format!("({ecty} *)&{}", pc.expr), &root, "1"),
                    },
                    PlaceTy::Variant { .. } => self.new_slice(&scty, &format!("({ecty} *)&{}", pc.expr), &root, "1"),
                }
            }
            _ => match &pc.ty {
                PlaceTy::Ty(_) | PlaceTy::Variant { .. } => self.new_link(dty, &format!("&{}", pc.expr), &root),
                PlaceTy::SliceTarget { elem, fat } => {
                    let root = self.slice_root(*elem, fat);
                    self.new_link(dty, &format!("({fat}).ptr"), &root)
                }
                PlaceTy::BufferTarget { buf, .. } => self.new_link(dty, &format!("&{buf}"), &root),
            },
        }
    }

    /// Designated initializers `.fN = value` of the fields of a struct or variant (zero-sized fields omitted).
    fn field_inits(&mut self, f: &FnCx, ops: &[Operand], fields: &[TyId]) -> Vec<String> {
        let mut inits = Vec::new();
        for (i, op) in ops.iter().enumerate() {
            let fty = fields.get(i).copied();
            if fty.is_some_and(|t| self.is_zst(t)) || self.is_zst_operand(f, op) {
                continue;
            }
            let v = self.operand(f, op, fty);
            inits.push(format!(".f{i} = {v}"));
        }
        inits
    }

    /// `dst = aggregate` for a struct, array or enum variant value.
    pub(super) fn aggregate(&mut self, f: &FnCx, dst: &str, dty: TyId, kind: &AggregateKind, ops: &[Operand]) -> String {
        match kind {
            AggregateKind::Struct(def) => {
                let cty = self.adt_cty(*def);
                let fields = self.tcx().struct_def_fields(*def);
                let inits = self.field_inits(f, ops, &fields);
                if inits.is_empty() {
                    format!("{dst} = ({cty}){{0}};")
                } else {
                    format!("{dst} = ({cty}){{{}}};", inits.join(", "))
                }
            }
            AggregateKind::Array(_) => {
                let cty = self.cty(dty);
                let elem = match self.kind(dty) {
                    TyKind::Array { elem, .. } => Some(*elem),
                    _ => None,
                };
                if ops.is_empty() || elem.map(|e| self.is_zst(e)).unwrap_or(false) {
                    return format!("{dst} = ({cty}){{0}};");
                }
                let vals: Vec<String> = ops.iter().map(|op| self.operand(f, op, elem)).collect();
                format!("{dst} = ({cty}){{{{{}}}}};", vals.join(", "))
            }
            AggregateKind::Variant(vdef) => {
                let Some(parent) = self.program.def(*vdef).parent else { return "/* bad variant */".into() };
                let cty = self.adt_cty(parent);
                let Some(sig) = self.typed.enums.get(&parent) else { return format!("{dst} = ({cty}){{0}};") };
                let Some((vi, v)) = sig.variants.iter().enumerate().find(|(_, v)| v.def == *vdef) else {
                    return format!("{dst} = ({cty}){{0}};");
                };
                let repr = self.cty(sig.repr);
                let mut s = format!("{dst} = ({cty}){{ .tag = ({repr})INT64_C({})", v.discriminant);
                let inits = self.field_inits(f, ops, &v.fields);
                if !inits.is_empty() {
                    let _ = write!(s, ", .u.v{vi} = {{{}}}", inits.join(", "));
                }
                s.push_str(" };");
                s
            }
        }
    }
}
