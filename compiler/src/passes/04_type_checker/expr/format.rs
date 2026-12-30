//! f-strings and printing (D115, `docs/language-reference/src/expr/format.md`).
//!
//! An f-string `f"x = {x:>8}"` is not a value of its own: it is written to a `std.fmt::Formatter` where it is
//! used, as the argument of `io::print` / `io::println` (standard output), of `out.write(..)` in an implementation
//! of `Fmt` (the formatter `out` is linked to), or as the receiver of `.to_str()` (a text buffer, then a `[char]`),
//! which is implied where text is expected ([`TextConversion`]: also behind a slice or link, as a temporary) and for
//! the receiver of other methods and of fields (`f"x{i}".len`).
//! A single value is written like an f-string with one hole. The writes become a block:
//!
//! ```text
//! { mut f := <formatter>; Print(f, "x = {:>8}", x); Fmt::fmt(&p, &mut f); Println(f, "") }
//! ```
//!
//! Numbers, `u1`, `char`, strings (`[]char`, `[N]char`, `[char]`) and variants of plain enums (`NotFound`, with the
//! alternate form `{e:#}` `FsErr::NotFound`, D154) are written by the formatting intrinsics
//! (consecutive ones by one `Print` with a template, see `utils::format_spec`); other values by their `Fmt::fmt`,
//! a call the later passes see like any other. Holes are evaluated from left to right while the text is written.
//!
//! Writing never panics (D-2026-12-12d): a sink keeps its first failure and drops the writes after it. The `try_`
//! prints (`io::try_println`) write to sinks that keep write errors and end with a call of `std.io::finish_try_print`,
//! which fails with the kept error: the block is the outcome of that call, handled like any fallible call.
//!
//! A formatter owns its text buffer, and there is only one for each text: `out.write(..)` writes to `out` itself. It is a
//! move type that no program can construct, so a program only ever has links to one, and no copy can outlive the
//! buffer; two formatters exchanged with `swap` exchange their buffers, each of which is still freed once.
//!
//! The alternate form is a flag of the formatter (`Formatter.alt`, read by `out.alternate()`), set for the time of a call
//! of `Fmt::fmt`: on for a hole `{v:#}`, else off. A derived `Fmt` passes its formatter on to the payload as it is, so
//! the flag reaches nested values (`Option::Some(Color::Red)`).

use super::Expect;
use crate::datastructures::dependencies::package_of;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Block, ExprId, ExprKind, Intrinsic, Joint, Lit, LocalId, LocalKind, Stmt};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::PrintStream;
use crate::passes::type_checker::Checker;
use crate::utils::diag::{Diag, Edit, Fix};
use crate::utils::format_spec::{FormatSpec, Piece, template};

/// A part of what is written: text, or a value (with its format specification).
enum Part<'a> {
    Text(Vec<u8>),
    Hole(&'a ast::Expr, FormatSpec),
}

/// Where the text goes.
enum Target {
    /// standard output (`io::print`) or standard error (`io::eprint`); the `try_` forms report write errors
    Console(PrintStream),
    /// a text buffer that becomes a `[char]` (`.to_str()`)
    Text,
    /// the formatter place (of type `Formatter`) of `out.write(..)`
    Formatter(ExprId),
}

/// How an f-string converts to an expected text type ([`Checker::text_conversion`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TextConversion {
    /// into the new `[char]` itself (or an `@implicit` `ext` type of it)
    Owned,
    /// into a slice `[]char` of the new text, a temporary
    Slice,
    /// into a link `&[char]` / `&[]char` to the new text (or its slice), a temporary
    Link,
}

/// How a value of a hole is written.
enum HoleKind {
    /// by the formatting intrinsics: numbers, `u1`, `char` and variants
    Primitive,
    /// a string, written as a slice `[]char`
    Text,
    /// by its implementation of `Fmt`
    Fmt,
}

/// The parts of the f-string `parts`.
fn fstring_parts(parts: &[ast::FStrPart]) -> Vec<Part<'_>> {
    parts
        .iter()
        .map(|p| match p {
            ast::FStrPart::Text(t) => Part::Text(t.clone()),
            ast::FStrPart::Hole { expr, spec } => Part::Hole(expr, *spec),
        })
        .collect()
}

impl<'p> Checker<'p> {
    /// `io::print(x)` / `io::println(x)`: writes one value or f-string to standard output (and a line break), or to
    /// standard error for `io::eprint` / `io::eprintln` (`stream`). The `try_` forms (`io::try_println(x)`) are calls
    /// of a fallible function: they fail with the first write error. The `%` form of 0.0.6
    /// (`io::println("x = %", x)`) is an error with a fix that writes the f-string.
    pub(super) fn call_print(
        &mut self,
        name: &str,
        (kind, stream): (Intrinsic, PrintStream),
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let newline = kind == Intrinsic::Println;
        let target = Target::Console(stream);
        match args {
            [arg] if arg.name.is_none() => self.write_arg(target, &arg.value, newline, span, origin),
            [] => {
                let d = self
                    .err(span, format!("`{name}` needs the value to print"))
                    .note(format!("`{name}` writes one value or f-string"))
                    .fix(Fix::replace("print an empty line", Span::new(span.hi - 1, span.hi - 1), "\"\""));
                self.reject(d, origin)
            }
            _ => self.report_percent_form(name, args, span, origin),
        }
    }

    /// `out.write(x)` for the formatter place `out`: writes one value or f-string to it (in an implementation of
    /// `Fmt`).
    pub(super) fn formatter_write(
        &mut self,
        out: ExprId,
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        self.require_mutable_place(out, span, "cannot write to this formatter");
        match args {
            [arg] if arg.name.is_none() => self.write_arg(Target::Formatter(out), &arg.value, false, span, origin),
            _ => {
                let d = self
                    .err(span, "`write` takes one value or f-string")
                    .note("the formatter writes what an f-string formats: `out.write(f\"({this.x}, {this.y})\")`")
                    .hint("pass one f-string");
                self.check_args_unhinted(args);
                self.reject(d, origin)
            }
        }
    }

    /// `out.alternate()` for the formatter place `out`: whether the value is written in its alternate form (D154),
    /// its field `alt`.
    pub(super) fn formatter_alternate(
        &mut self,
        out: ExprId,
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if !args.is_empty() {
            let d = self
                .err(span, "`alternate` takes no arguments")
                .note("`out.alternate()` tells whether the value is written in its alternate form, `{v:#}`")
                .hint("remove the arguments");
            self.check_args_unhinted(args);
            return self.reject(d, origin);
        }
        self.alternate_flag(out, span, origin)
    }

    /// `f"..".to_str()`: the text of the f-string as a new `[char]`.
    pub(super) fn fstring_to_str(&mut self, parts: &[ast::FStrPart], span: Span, origin: ast::NodeId) -> ExprId {
        self.write_parts(Target::Text, fstring_parts(parts), false, span, origin)
    }

    /// An f-string used as a value: where text is expected (see [`TextConversion`]) its text becomes a new
    /// `[char]` as with `.to_str()`, a temporary if only a slice or a link of it is taken; so it does without an
    /// expected type in the elements of a `for` that give the type arguments of a collection
    /// ([`Checker::fstrings_as_text`]). Elsewhere it is an error: an f-string can only be written or converted.
    pub(super) fn check_fstring_value(
        &mut self,
        parts: &[ast::FStrPart],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        // the holes are checked in any case
        let text = self.fstring_to_str(parts, span, origin);
        let owned_text = self.fstrings_as_text.then(|| self.types.intern(TyKind::Buffer(self.common.char)));
        let Some(ty) = ex.ty().or(owned_text) else {
            self.report_fstring_without_text_type(span);
            return self.error_expr(span, origin);
        };
        match self.text_conversion(ty) {
            Some(conversion) => {
                if conversion != TextConversion::Owned && self.expects_return_value(span) {
                    self.report_returned_text_temporary(ty, span);
                }
                self.convert_text(text, ty)
            }
            None => {
                self.report_fstring_mismatch(ty, span);
                self.error_expr(span, origin)
            }
        }
    }

    /// The checked receiver or base `e` of a method call or field access: an f-string becomes its text, a temporary
    /// `[char]` (`f"x{i}".len`), any other expression is checked without expectation.
    pub(super) fn check_receiver(&mut self, e: &ast::Expr) -> ExprId {
        match &super::unparen(e).kind {
            ast::ExprKind::FStr(parts) => self.fstring_to_str(parts, e.span, e.id),
            _ => self.check_expr(e, Expect::None),
        }
    }

    /// How an f-string converts to `ty`, if `ty` is a text type: `[char]`, `[]char`, a read-only link `&[char]` or
    /// `&[]char`, or an `@implicit` `ext` type of `[char]` or `[]char` (`Path`). Inference variables and type
    /// arguments are resolved first, so `&K` of a `Map[[]char, V]` is `&[]char`.
    pub(super) fn text_conversion(&mut self, ty: TyId) -> Option<TextConversion> {
        let (ty, link) = match self.kind_of(ty) {
            TyKind::Link { mutable: false, target } => (target, true),
            _ => (ty, false),
        };
        let ty = if link { ty } else { self.implicit_ext_repr(ty).unwrap_or(ty) };
        let (elem, owned) = match self.kind_of(ty) {
            TyKind::Buffer(elem) => (elem, true),
            TyKind::Slice { mutable: false, elem } => (elem, false),
            _ => return None,
        };
        if self.kind_of(elem) != TyKind::Char {
            return None;
        }
        Some(match (link, owned) {
            (false, true) => TextConversion::Owned,
            (false, false) => TextConversion::Slice,
            (true, _) => TextConversion::Link,
        })
    }

    /// The text `text` (a `[char]`, the value of an f-string) converted to the text type `ty` (see
    /// [`Checker::text_conversion`]): a link links to the converted text, which is stored in a temporary like any
    /// value that is linked; the other conversions are the usual implicit ones.
    pub(super) fn convert_text(&mut self, text: ExprId, ty: TyId) -> ExprId {
        match self.kind_of(ty) {
            TyKind::Link { mutable: false, target } => {
                let value = self.text_as(text, target);
                self.add_derived_expr(ExprKind::Link { mutable: false, place: value }, ty, text)
            }
            _ => self.text_as(text, ty),
        }
    }

    /// Reports an f-string where no type is expected (`s := f".."`).
    fn report_fstring_without_text_type(&mut self, span: Span) {
        let d = self
            .err(span, "an f-string is not a value on its own: nothing here says which text type it becomes")
            .note(
                "an f-string is formatted where it is used: printed (`io::println(f\"..\")`), written to a formatter \
                 (`out.write(f\"..\")`), or turned into text where `[char]`, `[]char`, `&[char]` or `&[]char` is \
                 expected",
            )
            .fix(Fix::replace("convert it to a string with `.to_str()`", Span::new(span.hi, span.hi), ".to_str()"));
        self.emit(d);
    }

    /// Reports an f-string where a type `ty` that is not text is expected.
    fn report_fstring_mismatch(&mut self, ty: TyId, span: Span) {
        let ts = self.ty_str(ty);
        let label = self.expectation_source(span);
        let d = self
            .err(span, format!("an f-string does not convert to `{ts}`: it converts only to text"))
            .with_label_opt(label)
            .note(
                "an f-string becomes text where `[char]`, `[]char`, `&[char]` or `&[]char` is expected, also through a \
                 type argument (`m.get(f\"..\")` of a `Map[[]char, V]`)",
            );
        let d = match self.kind_of(ty) {
            TyKind::Param { name, .. } => d
                .note(format!("the type parameter `{name}` may be any type, so the f-string has no text type to become"))
                .fix(Fix::replace("convert it to a string with `.to_str()`", Span::new(span.hi, span.hi), ".to_str()")),
            _ => d.hint(format!("pass a value of type `{ts}`, or format the text with `.to_str()` where text is wanted")),
        };
        self.emit(d);
    }

    /// Reports an f-string returned as a slice or link from a function returning `ty`: its text would be a
    /// temporary destroyed when the function returns.
    fn report_returned_text_temporary(&mut self, ty: TyId, span: Span) {
        let ts = self.ty_str(ty);
        let label = self.expectation_source(span);
        let d = self
            .err(span, format!("the text of this f-string cannot be returned as `{ts}`"))
            .with_label_opt(label)
            .note(format!(
                "the text is a new `[char]` stored in a temporary of this function; a `{ts}` would only borrow it, \
                 and the temporary is destroyed when the function returns"
            ))
            .hint("return the text itself: declare the return type as `[char]`");
        self.emit(d);
    }

    /// Writes the argument `arg` (an f-string or a single value) to `target`.
    fn write_arg(&mut self, target: Target, arg: &ast::Expr, newline: bool, span: Span, origin: ast::NodeId) -> ExprId {
        let parts = match &super::unparen(arg).kind {
            ast::ExprKind::FStr(parts) => fstring_parts(parts),
            _ => vec![Part::Hole(arg, FormatSpec::default())],
        };
        self.write_parts(target, parts, newline, span, origin)
    }

    /// The block writing `parts` (and a line break with `newline`) to `target`; of type `[char]` for a text target,
    /// the outcome of `std.io::finish_try_print` (`u0 !IoErr`) for a `try_` print, else `u0`.
    fn write_parts(
        &mut self,
        target: Target,
        parts: Vec<Part>,
        newline: bool,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let (Some(formatter), unit) = (self.lang.formatter, self.common.unit) else {
            return self.error_expr(span, origin);
        };
        let formatter_ty = self.types.intern(TyKind::Struct { def: formatter, args: vec![] });
        let (ty, init) = match target {
            Target::Console(stream) => {
                let usize = self.common.usize;
                let address = self.add_expr(ExprKind::Lit(Lit::Int(console_sink(stream))), usize, span, origin);
                let u8 = self.common.u8;
                let sink_ty = self.types.intern(TyKind::Raw { mutable: true, own: false, target: u8 });
                let sink = self.add_expr(ExprKind::Cast(address), sink_ty, span, origin);
                let alt = self.bool_lit(false, span, origin);
                let init = ExprKind::StructInit { def: formatter, fields: vec![sink, alt], clone: false };
                (formatter_ty, self.add_expr(init, formatter_ty, span, origin))
            }
            Target::Text => match self.lang.text_formatter {
                Some(f) => {
                    let call = ExprKind::Call { callee: f, ty_args: vec![self.common.char], args: vec![] };
                    (formatter_ty, self.add_expr(call, formatter_ty, span, origin))
                }
                None => return self.error_expr(span, origin),
            },
            Target::Formatter(place) => {
                let link = self.link_to(place, formatter_ty, true);
                (self.ety(link), link)
            }
        };
        let f = self.b.add_local("<formatter>", ty, true, LocalKind::Var, span);
        let mut w = Writer {
            f,
            is_link: matches!(target, Target::Formatter(_)),
            stmts: vec![Stmt::Local { local: f, init: Some(init) }],
            pieces: vec![],
            values: vec![],
        };
        for part in parts {
            match part {
                Part::Text(t) => w.pieces.push(Piece::Text(t)),
                Part::Hole(e, spec) => self.write_hole(&mut w, e, spec, span, origin),
            }
        }
        if newline || !w.pieces.is_empty() {
            let kind = if newline { Intrinsic::Println } else { Intrinsic::Print };
            self.flush(&mut w, kind, span, origin);
        }
        let (tail, ty) = match target {
            // the collected text as a `[char]`
            Target::Text => {
                let Some(finish) = self.lang.text_finish else { return self.error_expr(span, origin) };
                let fv = self.local_expr(f, span, origin);
                let chars = self.types.intern(TyKind::Buffer(self.common.char));
                let call = ExprKind::Call { callee: finish, ty_args: vec![self.common.char], args: vec![fv] };
                (Some(self.add_expr(call, chars, span, origin)), chars)
            }
            // the first write error of the print, as the error of the call
            Target::Console(PrintStream { fallible: true, .. }) => {
                let Some((finish, result)) = self.lang.finish_try_print.and_then(|d| Some((d, self.fns.get(&d)?.result)))
                else {
                    return self.error_expr(span, origin);
                };
                let call = ExprKind::Call { callee: finish, ty_args: vec![], args: vec![] };
                (Some(self.add_expr(call, result, span, origin)), result)
            }
            _ => (None, unit),
        };
        self.add_expr(ExprKind::Block(Block { stmts: w.stmts, tail }), ty, span, origin)
    }

    /// Checks the value of a hole and adds its write to `w`.
    fn write_hole(&mut self, w: &mut Writer, e: &ast::Expr, spec: FormatSpec, span: Span, origin: ast::NodeId) {
        let v = self.check_expr(e, Expect::None);
        let mut v = self.autoderef(v, |k| !matches!(k, TyKind::Link { .. } | TyKind::Owner { .. }));
        // an `ext` type that cannot have a `Fmt` impl of its own is written as its representation (D150); literals have
        // their final types here, since an impl may be for some instances only
        self.ety_default(v);
        while let Some(repr) = self.ext_repr(self.ety(v))
            && !self.lang.fmt.is_some_and(|f| self.may_have_own_impl(self.ety(v), f))
        {
            v = self.reinterpret(v, repr);
        }
        let mut t = self.ety_default(v);
        let mut spec = spec;
        if spec.trace {
            // `{e:trace}` (D227): the hole holds the error trace of `e`
            if !self.traces(v, t) && !matches!(self.kind_of(t), TyKind::Error) {
                let ts = self.ty_str(t);
                let d = self
                    .err(e.span, format!("the format specification `trace` does not apply to a value of type `{ts}`"))
                    .note("`{e:trace}` writes the error trace of a caught error: where it was raised and forwarded")
                    .note(
                        "errors of every type have a trace where `catch e { .. }` binds them; variants of enums \
                         without payloads (and of enum sets) have one wherever they are values",
                    )
                    .hint("format the error bound by `catch e { .. }` itself, or remove `:trace`");
                self.emit(d);
                return;
            }
            v = self.error_trace_of(v, e.span, origin);
            t = self.ety(v);
            spec = FormatSpec::default();
        }
        let Some(kind) = self.hole_kind(t, e.span) else { return };
        self.check_spec(&kind, t, spec, e.span);
        match kind {
            HoleKind::Primitive => {
                w.pieces.push(Piece::Hole(spec));
                w.values.push(v);
            }
            HoleKind::Text => {
                let slice = self.types.intern(TyKind::Slice { mutable: false, elem: self.common.char });
                w.pieces.push(Piece::Hole(spec));
                w.values.push(self.coerce(v, slice));
            }
            HoleKind::Fmt => {
                let (Some(fmt_fn), unit) = (self.lang.fmt_fn, self.common.unit) else { return };
                self.flush(w, Intrinsic::Print, span, origin);
                let this = self.link_to(v, t, false);
                let place = self.written_formatter(w, span, origin);
                let fty = self.ety(place);
                let mut out = self.link_to(place, fty, true);
                // the formatter of an f-string has the flag off already
                let restored = (w.is_link || spec.alternate).then(|| self.saved_form(w, span, origin));
                if restored.is_some() {
                    // set after the value was evaluated, which may leave the f-string early (`{next() else return}`)
                    let on = self.bool_lit(spec.alternate, span, origin);
                    let set = self.set_alternate(w, on, span, origin);
                    let ty = self.ety(out);
                    let block = Block { stmts: vec![Stmt::Expr(set)], tail: Some(out) };
                    out = self.add_expr(ExprKind::Block(block), ty, span, origin);
                }
                let call = self.add_expr(
                    ExprKind::Call { callee: fmt_fn, ty_args: vec![t], args: vec![this, out] },
                    unit,
                    e.span,
                    origin,
                );
                w.stmts.push(Stmt::Expr(call));
                if let Some(saved) = restored {
                    let reset = self.set_alternate(w, saved, span, origin);
                    w.stmts.push(Stmt::Expr(reset));
                }
            }
        }
    }

    /// The formatter that `w` writes to, as a place.
    fn written_formatter(&mut self, w: &Writer, span: Span, origin: ast::NodeId) -> ExprId {
        let f = self.local_expr(w.f, span, origin);
        match self.kind_of(self.ety(f)) {
            TyKind::Link { target, .. } => self.add_expr(ExprKind::Deref(f), target, span, origin),
            _ => f,
        }
    }

    /// The flag `alt` of the formatter `place`, its second field.
    fn alternate_flag(&mut self, place: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
        let alt = self.lang.formatter.and_then(|f| self.structs.get(&f)?.fields.get(1)).map(|f| (f.def, f.ty));
        let Some((field, ty)) = alt else { return self.error_expr(span, origin) };
        self.add_expr(ExprKind::Field { base: place, field: Some(field), index: 1 }, ty, span, origin)
    }

    /// `<formatter>.alt = value`.
    fn set_alternate(&mut self, w: &Writer, value: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
        let place = self.written_formatter(w, span, origin);
        let place = self.alternate_flag(place, span, origin);
        self.add_expr(ExprKind::Assign { op: None, place, value, joint: Joint::No }, self.common.unit, span, origin)
    }

    /// The value that the flag `alt` of the formatter of `w` has between the holes: that of the caller of `Fmt::fmt`,
    /// saved in a local before the next hole is written, or off for the formatter of an f-string.
    fn saved_form(&mut self, w: &mut Writer, span: Span, origin: ast::NodeId) -> ExprId {
        if !w.is_link {
            return self.bool_lit(false, span, origin);
        }
        let place = self.written_formatter(w, span, origin);
        let flag = self.alternate_flag(place, span, origin);
        let saved = self.b.add_local("<alternate form>", self.common.bool, false, LocalKind::Var, span);
        w.stmts.push(Stmt::Local { local: saved, init: Some(flag) });
        self.local_expr(saved, span, origin)
    }

    fn bool_lit(&mut self, value: bool, span: Span, origin: ast::NodeId) -> ExprId {
        self.add_expr(ExprKind::Lit(Lit::Bool(value)), self.common.bool, span, origin)
    }

    /// How a value of type `t` is written; reports a type that cannot be formatted.
    fn hole_kind(&mut self, t: TyId, span: Span) -> Option<HoleKind> {
        let ch = self.common.char;
        if self.writes_variant_name(t) {
            return Some(HoleKind::Primitive);
        }
        match self.kind_of(t) {
            // a raw pointer is written as its address, `0x7ffc..` (never read through)
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Raw { .. } => {
                Some(HoleKind::Primitive)
            }
            TyKind::Slice { elem, .. } | TyKind::Array { elem, .. } | TyKind::Buffer(elem) if elem == ch => {
                Some(HoleKind::Text)
            }
            TyKind::Error | TyKind::Never => None,
            TyKind::Struct { .. }
            | TyKind::Enum { .. }
            | TyKind::EnumSet(_)
            | TyKind::Tuple(_)
            | TyKind::Param { .. }
            | TyKind::Ext { .. }
            | TyKind::Optional(_)
            | TyKind::Slice { .. }
            | TyKind::Array { .. }
            | TyKind::Buffer(_)
                if self.lang.fmt.is_some_and(|f| self.implements(t, f)) =>
            {
                Some(HoleKind::Fmt)
            }
            k => {
                let ts = self.ty_str(t);
                let d = self
                    .err(span, format!("a value of type `{ts}` cannot be formatted"))
                    .note(
                        "formattable are numbers, `u1`, `char`, strings, variants of enums without payloads, raw pointers (as their address), \
                         arrays, slices and growable arrays of formattable elements, and the types implementing `Fmt`",
                    );
                let explained = match self.lang.fmt {
                    Some(fmt) => self.explain_unmet(d, t, fmt),
                    None => Err(d),
                };
                let d = explained.unwrap_or_else(|d| self.unformattable_hint(d, k, &ts));
                self.emit(d);
                None
            }
        }
    }

    /// The hint (and notes) for a value of type `ts` (of kind `k`) that cannot be formatted.
    fn unformattable_hint(&mut self, d: Diag, k: TyKind, ts: &str) -> Diag {
        match k {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } if !self.derived_fmt.contains(&def) => {
                match self.foreign_package(def) {
                    Some(package) => {
                        let decl = self.program.def(def);
                        d.label(decl.module, decl.span, format!("`{ts}` is declared here, in the package `{package}`"))
                            .note(format!(
                                "`{package}` is a dependency: only that package can implement `Fmt` for `{ts}`"
                            ))
                            .hint(format!(
                                "format the fields of `{ts}` that you need, or ask the authors of `{package}` to \
                                 implement `Fmt` for it"
                            ))
                    }
                    None => d.hint(format!("add `@impl(Fmt)` to the declaration of `{ts}`, or implement `Fmt` for it")),
                }
            }
            TyKind::Param { name, .. } => d.hint(format!("add the bound `{name}: Fmt` to the type parameter")),
            TyKind::Slice { elem, .. } | TyKind::Array { elem, .. } | TyKind::Buffer(elem) => {
                let es = self.ty_str(elem);
                let why = "a sequence is formatted (`[a, b]`) when its element type implements `Fmt`";
                d.note(format!("{why}, and `{es}` does not"))
                    .hint(format!("implement `Fmt` for `{es}`, or format the elements one by one"))
            }
            TyKind::Optional(t) => {
                let ps = self.ty_str(t);
                d.note(format!(
                    "an optional is formatted (`none`, `some(..)`) when its payload type implements `Fmt`, and `{ps}` \
                     does not"
                ))
                .hint(format!("implement `Fmt` for `{ps}`, or match the optional and format its parts"))
            }
            _ => d.hint(format!("implement `Fmt` for `{ts}`, or format its parts")),
        }
    }

    /// The package that declares `def` if it is a dependency (`dep.<package>`) other than the one of the current
    /// module: neither `@impl(Fmt)` nor an `impl Fmt` can be added to `def` there.
    fn foreign_package(&self, def: DefId) -> Option<String> {
        let declared = package_of(&self.program.module(self.program.def(def).module).name)?;
        let here = package_of(&self.program.module(self.module).name);
        (here != Some(declared)).then(|| declared.to_string())
    }

    /// The format specification must fit the value: a radix only for integers, the alternate form `#` only for error
    /// ids, integers in another radix and values written by their `Fmt`, any other specification only for the values
    /// the intrinsics write.
    fn check_spec(&mut self, kind: &HoleKind, t: TyId, spec: FormatSpec, span: Span) {
        if spec == FormatSpec::default() {
            return;
        }
        let ts = self.ty_str(t);
        let problem = match kind {
            HoleKind::Fmt if spec == FormatSpec { alternate: true, ..FormatSpec::default() } => None,
            HoleKind::Fmt => Some(
                "a value written by its `Fmt` takes only `#`, its alternate form; the other specifications apply to \
                 numbers, `u1`, `char`, strings and variants of enums without payloads",
            ),
            _ if spec.has_radix() && !matches!(self.kind_of(t), TyKind::Int(_)) => {
                Some("`x`, `X`, `o` and `b` write integers in another radix")
            }
            _ if spec.alternate && !self.writes_variant_name(t) && !spec.has_radix() => Some(
                "`#` writes a variant of an enum without payloads with its enum (`FsErr::NotFound`), an integer in \
                 another radix with its prefix (`{b:#x}` is `0xff`), and a value implementing `Fmt` in its alternate form (an enum variant \
                 with its enum, `Color::Red`)",
            ),
            _ => None,
        };
        if let Some(note) = problem {
            let d = self
                .err(
                    span,
                    format!("the format specification `{}` does not apply to a value of type `{ts}`", spec.text()),
                )
                .note(note)
                .hint("remove the specification, or format a number");
            self.emit(d);
        }
    }

    /// Adds the write of the pending pieces and values of `w` (an intrinsic `kind`) to its statements.
    fn flush(&mut self, w: &mut Writer, kind: Intrinsic, span: Span, origin: ast::NodeId) {
        if w.pieces.is_empty() && kind == Intrinsic::Print {
            return;
        }
        let bytes = template(&std::mem::take(&mut w.pieces));
        let str_ty = self.types.intern(TyKind::Slice { mutable: false, elem: self.common.char });
        let fv = self.written_formatter(w, span, origin);
        let tmpl = self.add_expr(ExprKind::Str(bytes), str_ty, span, origin);
        let mut args = vec![fv, tmpl];
        args.append(&mut w.values);
        let unit = self.common.unit;
        let call = self.add_expr(ExprKind::Intrinsic { kind, args }, unit, span, origin);
        w.stmts.push(Stmt::Expr(call));
    }

    /// `io::println("x = %", x)`, the form before 0.0.7: an error with a fix that writes the f-string
    /// `io::println(f"x = {x}")` where that is mechanical.
    fn report_percent_form(&mut self, name: &str, args: &[ast::Arg], span: Span, origin: ast::NodeId) -> ExprId {
        let d = self
            .err(span, format!("`{name}` takes one value or f-string: the `%` form was removed"))
            .note("write the values into the text with an f-string: `io::println(f\"x = {x}\")`");
        let d = match self.percent_fix(args) {
            Some(fix) => d.fix(fix),
            None => d.hint("write an f-string with one hole `{..}` per `%`"),
        };
        self.check_args_unhinted(args);
        self.reject(d, origin)
    }

    /// The fix of a `%` call: the format string literal becomes an f-string with the source of the arguments in its
    /// holes. `None` if it is not mechanical (no literal, a count mismatch, a named argument, an argument with a
    /// string literal or a line break in it).
    fn percent_fix(&self, args: &[ast::Arg]) -> Option<Fix> {
        let source = &self.program.module(self.module).source;
        let (first, rest) = args.split_first()?;
        if args.iter().any(|a| a.name.is_some()) {
            return None;
        }
        // the text between the quotes of `".."`; raw texts and texts over several lines follow other rules
        let quoted = |e: &ast::Expr| {
            let is_text = matches!(e.kind, ast::ExprKind::Lit(ast::Lit::Str(_)));
            let written = source.get(e.span.lo..e.span.hi).filter(|t| is_text && !t.starts_with("\"\"\""))?;
            written.strip_prefix('"')?.strip_suffix('"')
        };
        let lit = quoted(&first.value)?;
        let pieces: Vec<&str> = lit.split('%').collect();
        if pieces.len() != rest.len() + 1 {
            return None;
        }
        let escape = |t: &str| t.replace('{', "{{").replace('}', "}}");
        let mut text = String::from("f\"");
        for (i, piece) in pieces.iter().enumerate() {
            text.push_str(&escape(piece));
            let Some(arg) = rest.get(i) else { continue };
            let src = source.get(arg.value.span.lo..arg.value.span.hi)?;
            match &arg.value.kind {
                // a string argument becomes part of the text
                ast::ExprKind::Lit(ast::Lit::Str(_)) => text.push_str(&escape(quoted(&arg.value)?)),
                _ if src.contains(['"', '\n']) => return None,
                _ => {
                    text.push('{');
                    text.push_str(src);
                    text.push('}');
                }
            }
        }
        text.push('"');
        let last = rest.last().map_or(first.value.span.hi, |a| a.value.span.hi);
        let edit = Edit { span: Span::new(first.value.span.lo, last), text };
        Some(Fix { title: "write an f-string".into(), edits: vec![edit] })
    }
}

/// The sink of the formatter writing to the console `stream` (`OOFRT_*_SINK` of the runtime): null for standard
/// output, 1 for standard error, and 2 and 3 for the two streams of the `try_` prints, whose write errors the runtime
/// keeps for `std.io::finish_try_print`.
fn console_sink(stream: PrintStream) -> u128 {
    u128::from(stream.stderr) + if stream.fallible { 2 } else { 0 }
}

/// The statements of a write in progress: the local with the formatter (or, with `is_link`, the link to the one of
/// `out.write(..)`), the statements so far, and the pieces and values of the next intrinsic call.
struct Writer {
    f: LocalId,
    is_link: bool,
    stmts: Vec<Stmt>,
    pieces: Vec<Piece>,
    values: Vec<ExprId>,
}
