//! f-strings and printing (D115, `docs/language-reference/src/expr/format.md`).
//!
//! An f-string `f"x = {x:>8}"` is not a value of its own: it is written to a `std.fmt::Formatter` where it is
//! used, as the argument of `io::print` / `io::println` (standard output), of `out.write(..)` in an implementation
//! of `Fmt` (the formatter `out` is linked to), or as the receiver of `.to_str()` (a text buffer, then a `[char]`),
//! which is implied where text `[char]` or `[]char` is expected.
//! A single value is written like an f-string with one hole. The writes become a block:
//!
//! ```text
//! { mut f := <formatter>; Print(f, "x = {:>8}", x); Fmt::fmt(&p, &mut f); Println(f, "") }
//! ```
//!
//! Numbers, `u1`, `char`, strings (`[]char`, `[N]char`, `[char]`) and error ids (`NOT_FOUND`, with the alternate
//! form `{e:#}` `IoErr::NOT_FOUND`, D154) are written by the formatting intrinsics
//! (consecutive ones by one `Print` with a template, see `utils::format_spec`); other values by their `Fmt::fmt`,
//! a call the later passes see like any other. Holes are evaluated from left to right while the text is written.
//!
//! The alternate form is a flag of the formatter (`Formatter.alt`, read by `out.alternate()`): the formatter of the
//! writes has it off, and a hole `{v:#}` written by `Fmt::fmt` gets a formatter with it on. A derived `Fmt` passes
//! its formatter on to the payload, so the flag reaches nested values (`Option::Some(Color::Red)`).

use super::Expect;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{Block, ExprId, ExprKind, Intrinsic, Lit, LocalId, LocalKind, Stmt};
use crate::datastructures::types::def::DefId;
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::utils::diag::{Edit, Fix};
use crate::utils::format_spec::{FormatSpec, Piece, template};

/// A part of what is written: text, or a value (with its format specification).
enum Part<'a> {
    Text(Vec<u8>),
    Hole(&'a ast::Expr, FormatSpec),
}

/// Where the text goes.
enum Target {
    /// standard output (`io::print`), or standard error (`io::eprint`) if `err`
    Console { err: bool },
    /// a text buffer that becomes a `[char]` (`.to_str()`)
    Text,
    /// the formatter place (of type `Formatter`) of `out.write(..)`
    Formatter(ExprId),
}

/// How a value of a hole is written.
enum HoleKind {
    /// by the formatting intrinsics: numbers, `u1`, `char` and error ids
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
    /// standard error for `io::eprint` / `io::eprintln` (`to_stderr`). The `%` form of 0.0.6
    /// (`io::println("x = %", x)`) is an error with a fix that writes the f-string.
    pub(super) fn call_print(
        &mut self,
        name: &str,
        (kind, to_stderr): (Intrinsic, bool),
        args: &[ast::Arg],
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let newline = kind == Intrinsic::Println;
        let target = Target::Console { err: to_stderr };
        match args {
            [arg] if arg.name.is_none() => self.write_arg(target, &arg.value, newline, span, origin),
            [] => {
                let d = self
                    .err(span, format!("`{name}` needs the value to print"))
                    .note("`io::print` and `io::println` write one value or f-string")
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
        formatter: DefId,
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
        let Some(alt) = self.structs.get(&formatter).and_then(|s| s.fields.get(1)).map(|f| (f.def, f.ty)) else {
            return self.error_expr(span, origin);
        };
        self.add_expr(ExprKind::Field { base: out, field: Some(alt.0), index: 1 }, alt.1, span, origin)
    }

    /// `f"..".to_str()`: the text of the f-string as a new `[char]`.
    pub(super) fn fstring_to_str(&mut self, parts: &[ast::FStrPart], span: Span, origin: ast::NodeId) -> ExprId {
        self.write_parts(Target::Text, fstring_parts(parts), false, span, origin)
    }

    /// An f-string used as a value: where text is expected (`[char]`, or a slice `[]char` of the temporary text), it
    /// becomes a new `[char]` as with `.to_str()`; elsewhere it can only be written or converted.
    pub(super) fn check_fstring_value(
        &mut self,
        parts: &[ast::FStrPart],
        ex: Expect,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        if !ex.ty().is_some_and(|t| self.expects_text(t)) {
            let d = self
                .err(span, "an f-string is not a value: it can only be printed, written to a formatter or converted")
                .note("an f-string is formatted where it is used: `io::println(f\"..\")`, `out.write(f\"..\")`, or where \
                       text `[char]` is expected")
                .fix(Fix::replace("convert it to a string with `.to_str()`", Span::new(span.hi, span.hi), ".to_str()"));
            self.emit(d);
        }
        // checked as if converted, so that the holes are checked
        self.fstring_to_str(parts, span, origin)
    }

    /// Whether `ty` is a text type an f-string converts to: `[char]`, `[]char`, or an `@implicit` `ext` type of
    /// them (`Path`), which the text then converts to.
    fn expects_text(&mut self, ty: TyId) -> bool {
        let ty = self.implicit_ext_repr(ty).unwrap_or(ty);
        let elem = match self.kind_of(ty) {
            TyKind::Buffer(elem) | TyKind::Slice { mutable: false, elem } => elem,
            _ => return false,
        };
        self.kind_of(elem) == TyKind::Char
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
    /// else `u0`.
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
        let init = match target {
            // the sinks of the console: null for standard output, 1 for standard error (`OOFRT_STDERR_SINK`)
            Target::Console { err } => {
                let usize = self.common.usize;
                let null = self.add_expr(ExprKind::Lit(Lit::Int(u128::from(err))), usize, span, origin);
                let u8 = self.common.u8;
                let sink_ty = self.types.intern(TyKind::Raw { mutable: true, own: false, target: u8 });
                let sink = self.add_expr(ExprKind::Cast(null), sink_ty, span, origin);
                self.formatter_value(formatter, sink, false, span, origin)
            }
            Target::Text => match self.lang.text_formatter {
                Some(f) => {
                    let ty_args = vec![self.common.char];
                    self.add_expr(ExprKind::Call { callee: f, ty_args, args: vec![] }, formatter_ty, span, origin)
                }
                None => return self.error_expr(span, origin),
            },
            // the holes decide on the alternate form: `out` passes its own on only by `x.fmt(out)`
            Target::Formatter(place) => {
                let sink = self.formatter_sink(formatter, place, span, origin);
                self.formatter_value(formatter, sink, false, span, origin)
            }
        };
        let f = self.b.add_local("<formatter>", formatter_ty, true, LocalKind::Var, span);
        let mut w =
            Writer { f, stmts: vec![Stmt::Local { local: f, init: Some(init) }], pieces: vec![], values: vec![] };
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
        let (tail, ty) = match (target, self.lang.text_finish) {
            // the collected text as a `[char]`
            (Target::Text, Some(finish)) => {
                let fv = self.local_expr(f, span, origin);
                let chars = self.types.intern(TyKind::Buffer(self.common.char));
                let call = ExprKind::Call { callee: finish, ty_args: vec![self.common.char], args: vec![fv] };
                (Some(self.add_expr(call, chars, span, origin)), chars)
            }
            _ => (None, unit),
        };
        self.add_expr(ExprKind::Block(Block { stmts: w.stmts, tail }), ty, span, origin)
    }

    /// Checks the value of a hole and adds its write to `w`.
    fn write_hole(&mut self, w: &mut Writer, e: &ast::Expr, spec: FormatSpec, span: Span, origin: ast::NodeId) {
        let v = self.check_expr(e, Expect::None);
        let mut v = self.autoderef(v, |k| !matches!(k, TyKind::Link { .. } | TyKind::Owner { .. }));
        // an `ext` type without a `Fmt` impl of its own is written as its representation (D150)
        while let Some(repr) = self.ext_repr(self.ety(v))
            && !self.lang.fmt.is_some_and(|f| self.find_impl(self.ety(v), f).is_some())
        {
            v = self.reinterpret(v, repr);
        }
        let t = self.ety_default(v);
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
                let f = if spec.alternate { self.alternate_formatter(w, span, origin) } else { w.f };
                let fv = self.local_expr(f, span, origin);
                let fty = self.ety(fv);
                let out = self.link_to(fv, fty, true);
                let call = self.add_expr(
                    ExprKind::Call { callee: fmt_fn, ty_args: vec![t], args: vec![this, out] },
                    unit,
                    e.span,
                    origin,
                );
                w.stmts.push(Stmt::Expr(call));
            }
        }
    }

    /// `Formatter(sink, alternate)`.
    fn formatter_value(
        &mut self,
        formatter: DefId,
        sink: ExprId,
        alternate: bool,
        span: Span,
        origin: ast::NodeId,
    ) -> ExprId {
        let ty = self.types.intern(TyKind::Struct { def: formatter, args: vec![] });
        let alt = self.add_expr(ExprKind::Lit(Lit::Bool(alternate)), self.common.bool, span, origin);
        self.add_expr(ExprKind::StructInit { def: formatter, fields: vec![sink, alt] }, ty, span, origin)
    }

    /// The sink of the formatter `place`, its first field.
    fn formatter_sink(&mut self, formatter: DefId, place: ExprId, span: Span, origin: ast::NodeId) -> ExprId {
        let Some(sink) = self.structs.get(&formatter).and_then(|s| s.fields.first()).map(|f| (f.def, f.ty)) else {
            return self.error_expr(span, origin);
        };
        self.add_expr(ExprKind::Field { base: place, field: Some(sink.0), index: 0 }, sink.1, span, origin)
    }

    /// A new formatter writing to the sink of `w` in the alternate form, for a hole `{v:#}` written by `Fmt::fmt`.
    fn alternate_formatter(&mut self, w: &mut Writer, span: Span, origin: ast::NodeId) -> LocalId {
        let Some(formatter) = self.lang.formatter else { return w.f };
        let place = self.local_expr(w.f, span, origin);
        let sink = self.formatter_sink(formatter, place, span, origin);
        let init = self.formatter_value(formatter, sink, true, span, origin);
        let ty = self.ety(init);
        let f = self.b.add_local("<alternate formatter>", ty, true, LocalKind::Var, span);
        w.stmts.push(Stmt::Local { local: f, init: Some(init) });
        f
    }

    /// How a value of type `t` is written; reports a type that cannot be formatted.
    fn hole_kind(&mut self, t: TyId, span: Span) -> Option<HoleKind> {
        let ch = self.common.char;
        match self.kind_of(t) {
            TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::Float(_) | TyKind::Errset(_) => {
                Some(HoleKind::Primitive)
            }
            TyKind::Slice { elem, .. } | TyKind::Array { elem, .. } | TyKind::Buffer(elem) if elem == ch => {
                Some(HoleKind::Text)
            }
            TyKind::Error | TyKind::Never => None,
            TyKind::Struct { .. }
            | TyKind::Enum { .. }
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
                        "formattable are numbers, `u1`, `char`, strings, error ids, arrays, slices and growable arrays \
                         of formattable elements, and the types implementing `Fmt`",
                    );
                let d = match k {
                    TyKind::Struct { .. } => {
                        d.hint(format!("add `@impl(Fmt)` to the declaration of `{ts}`, or implement `Fmt` for it"))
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
                        d.note(format!("an optional is formatted (`none`, `some(..)`) when its payload type implements `Fmt`, and `{ps}` does not"))
                            .hint(format!("implement `Fmt` for `{ps}`, or match the optional and format its parts"))
                    }
                    _ => d.hint(format!("implement `Fmt` for `{ts}`, or format its parts")),
                };
                self.emit(d);
                None
            }
        }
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
                 numbers, `u1`, `char`, strings and error ids",
            ),
            _ if spec.has_radix() && !matches!(self.kind_of(t), TyKind::Int(_)) => {
                Some("`x`, `X`, `o` and `b` write integers in another radix")
            }
            _ if spec.alternate && !matches!(self.kind_of(t), TyKind::Errset(_)) && !spec.has_radix() => Some(
                "`#` writes an error id with its error set (`IoErr::NOT_FOUND`), an integer in another radix with its \
                 prefix (`{b:#x}` is `0xff`), and a value implementing `Fmt` in its alternate form (an enum variant \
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
        let fv = self.local_expr(w.f, span, origin);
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
        if args.iter().any(|a| a.name.is_some()) || !matches!(first.value.kind, ast::ExprKind::Lit(ast::Lit::Str(_))) {
            return None;
        }
        let lit = source.get(first.value.span.lo + 1..first.value.span.hi.checked_sub(1)?)?;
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
                ast::ExprKind::Lit(ast::Lit::Str(_)) => text.push_str(&escape(&src[1..src.len() - 1])),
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

/// The statements of a write in progress: the formatter local, the statements so far, and the pieces and values
/// of the next intrinsic call.
struct Writer {
    f: LocalId,
    stmts: Vec<Stmt>,
    pieces: Vec<Piece>,
    values: Vec<ExprId>,
}
