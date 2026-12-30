//! `Fmt::fmt` as the language provides it (D115): a number, `u1`, `char`, raw pointer (its address), string, error
//! id (D154) or value of a plain enum (D228: not generic, no payloads) is written by the formatting intrinsic
//! `Print`; a struct declared
//! `@impl(Fmt)` as `Name(field: value, ..)`, its fields by their `fmt`; a tuple as `(value, ..)` (D153); another
//! enum declared `@impl(Fmt)` as its variant, `Some(1)` or `None` (D143), in the alternate form of the formatter
//! qualified by the enum, `Option::Some(1)` (D154). The payload is written to the same formatter, so the
//! alternate form reaches nested values: `Option::Some(Color::Red)`. An optional is written as `none` or `some(..)`,
//! an owner as its target (owned data is part of the value, and ownership is a forest), a link inside a derived
//! `Fmt` shallowly as `&Name`, so that a back link cannot recurse (D156). An array, slice or growable array of other
//! elements than characters is written as `[a, b, c]`, each element by its `Fmt` with the same formatter (D203). A
//! `Range` value is written as it is written in code, `2..5` or `2..=5`.

use super::Mono;
use super::glue::Builder;
use crate::datastructures::ir::hir::{
    Arm, Cond, ElemAccess, ExprId, ExprKind, ForIter, Intrinsic, Joint, Lit, LocalKind, PatKind, Stmt,
};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::display::{ItemName, render_ty};
use crate::datastructures::types::consts::ArrayLen;
use crate::datastructures::types::generics::range_fields;
use crate::datastructures::types::ty::{EnumSetTy, TyId, TyKind};
use crate::utils::format_spec::{Piece, template};

impl Mono<'_> {
    /// The body of `Fmt::fmt` for `self_ty`: `this` is the first parameter, the formatter link `out` the second.
    pub(super) fn fmt_value(&mut self, b: &mut Builder, self_ty: TyId) -> ExprId {
        let unit = self.typed.common.unit;
        let recv = self.receiver_place(b, self_ty);
        let mut w = FieldWriter { stmts: Vec::new(), pieces: Vec::new(), values: Vec::new() };
        match self.typed.types.kind(self_ty).clone() {
            TyKind::Struct { def, .. } if let Some(tuple) = self.tuple_origin.get(&def).cloned() => {
                w.pieces.push(Piece::Text(b"(".to_vec()));
                for (i, (f, written)) in self.fields_as_written(def).into_iter().enumerate() {
                    let sep = if i == 0 { "" } else { ", " };
                    let label = tuple.names().get(i).map(|name| format!("{name}: ")).unwrap_or_default();
                    w.pieces.push(Piece::Text(format!("{sep}{label}").into_bytes()));
                    let place = b.expr(ExprKind::Field { base: recv, field: Some(f.def), index: i as u32 }, f.ty);
                    self.write_value(b, &mut w, place, written);
                }
                w.pieces.push(Piece::Text(b")".to_vec()));
            }
            TyKind::Struct { def, .. } if Some(self.generic_def(def)) == self.generic.lang.range => {
                self.write_range(b, &mut w, recv, def);
            }
            TyKind::Struct { def, .. } if self.generic.derived_fmt.contains(&self.generic_def(def)) => {
                let name = self.write_type_name(b, &mut w, self.generic_def(def));
                w.pieces.push(Piece::Text(format!("{name}(").into_bytes()));
                for (i, (f, written)) in self.fields_as_written(def).into_iter().enumerate() {
                    let sep = if i == 0 { "" } else { ", " };
                    w.pieces.push(Piece::Text(format!("{sep}{}: ", f.name).into_bytes()));
                    let place = b.expr(ExprKind::Field { base: recv, field: Some(f.def), index: i as u32 }, f.ty);
                    self.write_value(b, &mut w, place, written);
                }
                w.pieces.push(Piece::Text(b")".to_vec()));
            }
            // a set holding values (D228): the value of the atom it holds
            TyKind::Enum { def, .. } if self.wrapper_members.contains_key(&def) => {
                let arms = self.fmt_wrapped(b, recv, self_ty);
                w.stmts.push(Stmt::Expr(arms));
            }
            TyKind::EnumSet(set) if !self.writes_variant_names(&set) => {
                let arms = self.fmt_member_variants(b, recv, &set);
                w.stmts.push(Stmt::Expr(arms));
            }
            TyKind::Enum { def, .. }
                if self.generic.derived_fmt.contains(&self.generic_def(def)) && !self.typed.has_variant_ids(def) =>
            {
                let arms = self.fmt_variants(b, recv, self_ty);
                w.stmts.push(Stmt::Expr(arms));
            }
            _ => self.write_value(b, &mut w, recv, self_ty),
        }
        self.flush(b, &mut w);
        b.block(w.stmts, None, unit)
    }

    /// `match place { V(a, b) => write "V(" a ", " b ")", U => write "U" }` for the enum value at `place` (D143);
    /// the fields of a record variant are written with their names, `Rect(w: 1, h: 2)`, except those of the prelude's
    /// `Result` (`Ok(42)`, `Err(BadDigit)`, D241). Each variant is preceded by the qualifier of the enum in the
    /// alternate form.
    fn fmt_variants(&mut self, b: &mut Builder, place: ExprId, enum_ty: TyId) -> ExprId {
        let unit = self.typed.common.unit;
        let TyKind::Enum { def, .. } = *self.typed.types.kind(enum_ty) else { return place };
        let enum_name = self.program.def(self.generic_def(def)).name.clone();
        let field_names = Some(self.generic_def(def)) != self.generic.lang.result;
        self.match_variants(b, place, enum_ty, unit, &mut |this, b, v, links| {
            let mut w = FieldWriter { stmts: Vec::new(), pieces: Vec::new(), values: Vec::new() };
            this.write_qualifier(b, &mut w, &enum_name);
            let open = if links.is_empty() { String::new() } else { "(".to_string() };
            w.pieces.push(Piece::Text(format!("{}{open}", v.name).into_bytes()));
            for (i, (link, ty)) in links.iter().enumerate() {
                let sep = if i == 0 { "" } else { ", " };
                let name = v.field_names.get(i).filter(|_| field_names).map(|n| format!("{n}: ")).unwrap_or_default();
                w.pieces.push(Piece::Text(format!("{sep}{name}").into_bytes()));
                let ty = this.linked_by_binding(*ty);
                let value = this.linked_place(b, *link);
                this.write_value(b, &mut w, value, ty);
            }
            if !links.is_empty() {
                w.pieces.push(Piece::Text(b")".to_vec()));
            }
            this.flush(b, &mut w);
            b.block(w.stmts, None, unit)
        })
    }

    /// `match place { A(a) => a.fmt(out), .. }` for the value at `place` of the wrapper enum of a set that holds
    /// values (D228): the wrapped value, written by its own `Fmt`.
    fn fmt_wrapped(&mut self, b: &mut Builder, place: ExprId, wrapper_ty: TyId) -> ExprId {
        let unit = self.typed.common.unit;
        self.match_variants(b, place, wrapper_ty, unit, &mut |this, b, _, links| {
            let mut w = FieldWriter { stmts: Vec::new(), pieces: Vec::new(), values: Vec::new() };
            for (link, ty) in links {
                let ty = this.linked_by_binding(ty);
                let value = this.linked_place(b, link);
                this.write_value(b, &mut w, value, ty);
            }
            this.flush(b, &mut w);
            b.block(w.stmts, None, unit)
        })
    }

    /// Whether the values of the set `set` of variant ids are written by their names: no member has an `impl Fmt`.
    fn writes_variant_names(&self, set: &EnumSetTy) -> bool {
        set.atoms.iter().all(|a| self.generic.derived_fmt.contains(a))
    }

    /// `match place { A::X => A::X.fmt(out), .. }` for the value at `place` of the set `set` of variant ids: each variant
    /// is written as a value of its enum, which may have an `impl Fmt`.
    fn fmt_member_variants(&mut self, b: &mut Builder, place: ExprId, set: &EnumSetTy) -> ExprId {
        let (unit, place_ty) = (self.typed.common.unit, b.expr_ty(place));
        let mut arms = Vec::new();
        for atom in &set.atoms {
            let atom_ty = self.typed.types.intern(TyKind::Enum { def: *atom, args: vec![] });
            for variant in self.program.children(*atom).to_vec() {
                let mut w = FieldWriter { stmts: Vec::new(), pieces: Vec::new(), values: Vec::new() };
                let pat = b.pat(PatKind::Const(variant), place_ty);
                let value = b.expr(ExprKind::Const(variant), atom_ty);
                self.write_value(b, &mut w, value, atom_ty);
                self.flush(b, &mut w);
                arms.push(Arm { pat, guard: None, body: b.block(w.stmts, None, unit) });
            }
        }
        b.expr(ExprKind::Match { scrutinee: place, arms }, unit)
    }

    /// The generic struct an instance was made from (the struct itself if it is not an instance).
    pub(super) fn generic_def(&self, def: DefId) -> DefId {
        self.adt_origin.get(&def).map(|(d, _)| *d).unwrap_or(def)
    }

    /// Writes the value at `place` of type `ty`: by the intrinsic if it is primitive, a string or a variant; an
    /// optional as `none` or `some(..)`, an owner as its target, a link shallowly as `&Name` (D156), another sequence
    /// as `[a, b]` (D203); else by its `Fmt::fmt`.
    fn write_value(&mut self, b: &mut Builder, w: &mut FieldWriter, place: ExprId, ty: TyId) {
        let ch = self.typed.common.char;
        let value = match self.typed.types.kind(ty).clone() {
            TyKind::Optional(payload) => return self.write_optional(b, w, place, payload),
            TyKind::Owner { target, .. } => {
                let target_ty = self.value_ty(target);
                let target_place = b.expr(ExprKind::Deref(place), target_ty);
                return self.write_value(b, w, target_place, target);
            }
            TyKind::Link { target, .. } => {
                let name = render_ty(target, &mut |t| self.typed.types.kind(t).clone(), &|d| {
                    ItemName::of(self.program.def(self.generic_def(d)).name.as_str())
                });
                w.pieces.push(Piece::Text(format!("&{name}").into_bytes()));
                return;
            }
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) => Some(place),
            TyKind::EnumSet(set) => self.writes_variant_names(&set).then_some(place),
            // its address: the target is never read
            TyKind::Raw { .. } => Some(place),
            // a plain enum with the provided `Fmt` is written by its name, like a variant (D228)
            TyKind::Enum { def, .. }
                if self.generic.derived_fmt.contains(&def) && self.typed.has_variant_ids(def) =>
            {
                Some(place)
            }
            TyKind::Slice { elem, .. } if elem == ch => Some(place),
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) if elem == ch => {
                let slice = self.typed.types.intern(TyKind::Slice { mutable: false, elem: ch });
                let kind = crate::datastructures::ir::hir::Coercion::ToSlice;
                Some(b.expr(ExprKind::Coerce { kind, expr: place }, slice))
            }
            TyKind::Array { len: ArrayLen::Known(0), .. } => {
                w.pieces.push(Piece::Text(b"[]".to_vec()));
                return;
            }
            TyKind::Slice { elem, .. } | TyKind::Array { elem, .. } | TyKind::Buffer(elem) => {
                return self.write_sequence(b, w, place, elem);
            }
            _ => None,
        };
        if let Some(v) = value {
            w.pieces.push(Piece::Nested);
            w.values.push(v);
            return;
        }
        let (Some(fmt), Some(fmt_fn)) = (self.generic.lang.fmt, self.generic.lang.fmt_fn) else { return };
        self.flush(b, w);
        let callee = self.resolve_member(fmt, fmt_fn, ty);
        let this = self.link(b, place, false);
        let out = self.out_param(b);
        let unit = self.typed.common.unit;
        let call = b.expr(ExprKind::Call { callee, ty_args: vec![], args: vec![this, out] }, unit);
        w.stmts.push(Stmt::Expr(call));
    }

    /// `*link`, the place that `link` links to.
    fn linked_place(&mut self, b: &mut Builder, link: ExprId) -> ExprId {
        let TyKind::Link { target, .. } = *self.typed.types.kind(b.expr_ty(link)) else {
            unreachable!("a binding by link is a link")
        };
        b.expr(ExprKind::Deref(link), target)
    }

    /// `[a, b, c]` for the sequence (array, slice or growable array) at `place` with elements of type `elem`:
    /// `mut sep := false; for &e in place { if sep { write ", " }; sep = true; write *e }` between the brackets.
    fn write_sequence(&mut self, b: &mut Builder, w: &mut FieldWriter, place: ExprId, elem: TyId) {
        let (unit, bool_ty) = (self.typed.common.unit, self.typed.common.bool);
        w.pieces.push(Piece::Text(b"[".to_vec()));
        self.flush(b, w);
        let sep = b.local("sep", bool_ty, true, LocalKind::Var);
        let no = b.expr(ExprKind::Lit(Lit::Bool(false)), bool_ty);
        w.stmts.push(Stmt::Local { local: sep, init: Some(no) });
        // the separator before every element but the first
        let mut comma =
            FieldWriter { stmts: Vec::new(), pieces: vec![Piece::Text(b", ".to_vec())], values: Vec::new() };
        self.flush(b, &mut comma);
        let comma = b.block(comma.stmts, None, unit);
        let sep_now = b.expr(ExprKind::Local(sep), bool_ty);
        let write_sep = b.expr(ExprKind::If { cond: Cond::Expr(sep_now), then: comma, else_: None }, unit);
        let sep_place = b.expr(ExprKind::Local(sep), bool_ty);
        let yes = b.expr(ExprKind::Lit(Lit::Bool(true)), bool_ty);
        let set_sep = b.expr(ExprKind::Assign { op: None, place: sep_place, value: yes, joint: Joint::No }, unit);
        // the element, through a link to it
        let elem_ty = self.value_ty(elem);
        let elem_link = self.typed.types.link(false, elem_ty);
        let e = b.local("e", elem_link, false, LocalKind::Binding);
        let e_expr = b.expr(ExprKind::Local(e), elem_link);
        let value = b.expr(ExprKind::Deref(e_expr), elem_ty);
        let stmts = vec![Stmt::Expr(write_sep), Stmt::Expr(set_sep)];
        let mut item = FieldWriter { stmts, pieces: Vec::new(), values: Vec::new() };
        self.write_value(b, &mut item, value, elem);
        self.flush(b, &mut item);
        let body = b.block(item.stmts, None, unit);
        let iter = ForIter::Elements { seq: place, access: ElemAccess::Link { mutable: false } };
        let lp = b.expr(ExprKind::For { binding: e, iter, body, collect: None, invariant: None }, unit);
        w.stmts.push(Stmt::Expr(lp));
        w.pieces.push(Piece::Text(b"]".to_vec()));
    }

    /// `match place { some(v) => write "some(" *v ")", none => write "none" }` for the optional value at `place`;
    /// a link payload is not bound (it is written as its target's name).
    fn write_optional(&mut self, b: &mut Builder, w: &mut FieldWriter, place: ExprId, payload: TyId) {
        let unit = self.typed.common.unit;
        self.flush(b, w);
        let value_ty = b.expr_ty(place);
        let mut some = FieldWriter { stmts: Vec::new(), pieces: vec![Piece::Text(b"some(".to_vec())], values: Vec::new() };
        let binding = match self.typed.types.kind(payload) {
            TyKind::Link { .. } => {
                self.write_value(b, &mut some, place, payload);
                let payload_ty = self.value_ty(payload);
                b.pat(PatKind::Wild, payload_ty)
            }
            _ => {
                let (pat, link) = self.bind_link(b, "v", payload);
                let value = self.linked_place(b, link);
                let linked = self.linked_by_binding(payload);
                self.write_value(b, &mut some, value, linked);
                pat
            }
        };
        some.pieces.push(Piece::Text(b")".to_vec()));
        self.flush(b, &mut some);
        let some_body = b.block(some.stmts, None, unit);
        let some_pat = b.pat(PatKind::Some(binding), value_ty);
        let mut none = FieldWriter { stmts: Vec::new(), pieces: vec![Piece::Text(b"none".to_vec())], values: Vec::new() };
        self.flush(b, &mut none);
        let none_body = b.block(none.stmts, None, unit);
        let none_pat = b.pat(PatKind::None, value_ty);
        let arms = vec![
            Arm { pat: some_pat, guard: None, body: some_body },
            Arm { pat: none_pat, guard: None, body: none_body },
        ];
        let m = b.expr(ExprKind::Match { scrutinee: place, arms }, unit);
        w.stmts.push(Stmt::Expr(m));
    }

    /// `lo..hi` or `lo..=hi` for the value at `place` of the instance `def` of `std.range::Range`: the separator is
    /// chosen by its field `inclusive`, `if inclusive { "..=" } else { ".." }`.
    fn write_range(&mut self, b: &mut Builder, w: &mut FieldWriter, place: ExprId, def: DefId) {
        let fields = self.typed.structs.get(&def).map(|s| s.fields.clone()).unwrap_or_default();
        let [Some(lo), Some(hi), Some(flag)] = [range_fields::LO, range_fields::HI, range_fields::INCLUSIVE]
            .map(|i| fields.get(i as usize).map(|f| (b.expr(ExprKind::Field { base: place, field: Some(f.def), index: i }, f.ty), f.ty)))
        else {
            return;
        };
        let bound = self.adt_origin.get(&def).map_or(lo.1, |(_, args)| args[0]);
        self.write_value(b, w, lo.0, bound);
        let str_ty = self.typed.types.intern(TyKind::Slice { mutable: false, elem: self.typed.common.char });
        let then = b.expr(ExprKind::Str(b"..=".to_vec()), str_ty);
        let else_ = b.expr(ExprKind::Str(b"..".to_vec()), str_ty);
        let sep = b.expr(ExprKind::If { cond: Cond::Expr(flag.0), then, else_: Some(else_) }, str_ty);
        w.pieces.push(Piece::Nested);
        w.values.push(sep);
        self.write_value(b, w, hi.0, bound);
    }

    /// The name to write in front of the fields of the struct `def`. For a type declared inside a struct it is the last
    /// part of its name (`Pos`), and the alternate form writes the structs around it first (`Span::Pos`).
    fn write_type_name(&mut self, b: &mut Builder, w: &mut FieldWriter, def: DefId) -> String {
        let name = self.program.def(def).name.clone();
        let Some((outer, short)) = name.rsplit_once("::") else { return name };
        self.write_qualifier(b, w, outer);
        short.to_string()
    }

    /// Writes `name::` in the alternate form of the formatter: the enum of a variant, the structs around a type.
    fn write_qualifier(&mut self, b: &mut Builder, w: &mut FieldWriter, name: &str) {
        if let Some(qualifier) = self.qualifier(b, name) {
            w.pieces.push(Piece::Nested);
            w.values.push(qualifier);
        }
    }

    /// `if out.alt { "name::" } else { "" }`.
    fn qualifier(&mut self, b: &mut Builder, name: &str) -> Option<ExprId> {
        let formatter = self.generic.lang.formatter?;
        let alt = self.typed.structs.get(&formatter)?.fields.get(1).map(|f| (f.def, f.ty))?;
        let place = self.formatter_place(b);
        let cond = b.expr(ExprKind::Field { base: place, field: Some(alt.0), index: 1 }, alt.1);
        let str_ty = self.typed.types.intern(TyKind::Slice { mutable: false, elem: self.typed.common.char });
        let then = b.expr(ExprKind::Str(format!("{name}::").into_bytes()), str_ty);
        let else_ = b.expr(ExprKind::Str(Vec::new()), str_ty);
        Some(b.expr(ExprKind::If { cond: Cond::Expr(cond), then, else_: Some(else_) }, str_ty))
    }

    /// The formatter `*out` the body writes to.
    fn formatter_place(&mut self, b: &mut Builder) -> ExprId {
        let out = self.out_param(b);
        let formatter = match self.typed.types.kind(b.expr_ty(out)) {
            TyKind::Link { target, .. } => *target,
            _ => b.expr_ty(out),
        };
        b.expr(ExprKind::Deref(out), formatter)
    }

    /// The formatter link parameter `out`.
    fn out_param(&mut self, b: &mut Builder) -> ExprId {
        let out = b.body.params[1];
        let ty = b.body.locals[out.0 as usize].ty;
        b.expr(ExprKind::Local(out), ty)
    }

    /// Adds `Print(*out, template, values..)` for the pending pieces.
    fn flush(&mut self, b: &mut Builder, w: &mut FieldWriter) {
        if w.pieces.is_empty() {
            return;
        }
        let fv = self.formatter_place(b);
        let str_ty = self.typed.types.intern(TyKind::Slice { mutable: false, elem: self.typed.common.char });
        let tmpl = b.expr(ExprKind::Str(template(&std::mem::take(&mut w.pieces))), str_ty);
        let mut args = vec![fv, tmpl];
        args.append(&mut w.values);
        let unit = self.typed.common.unit;
        let call = b.expr(ExprKind::Intrinsic { kind: Intrinsic::Print, args }, unit);
        w.stmts.push(Stmt::Expr(call));
    }
}

/// The statements of a `fmt` body under construction and the pieces and values of the next `Print`.
struct FieldWriter {
    stmts: Vec<Stmt>,
    pieces: Vec<Piece>,
    values: Vec<ExprId>,
}
