//! The parameters that take constants (D239, `docs/language-reference/src/items/annotations.md#helper-attributes`):
//! those of helper attributes, `attr(field) for Parser arg([char] help, u1 hidden = false)`, and the settings of
//! generators, the parameters after the description of the type. Both have the same types and default values, and both
//! are given in order, by name (`help = "text"`) or, for `true`, by the name alone (`hidden`).

use super::Checker;
use super::plural;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::attr_args::WrittenArg;
use crate::datastructures::span::Span;
use crate::datastructures::types::annotations::{AttrValue, DataParam};
use crate::datastructures::types::def::ModuleId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::suggest::closest;

/// The types a parameter may have, for messages.
const DATA_TYPES: &str =
    "integers, `u1`, `char`, `f32`, `f64`, text `[char]`, optionals `?T` and growable arrays `[T]` of these";

/// The constants an argument may be, for messages.
const LITERALS: &str = "a number, `true`, `'c'`, \"text\", `none`, `some(..)` or `[..]`";

/// What kind of declaration takes the arguments, for messages.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum TakerKind {
    /// a helper attribute with parameters
    Helper,
    /// a generator with settings
    Generator,
}

impl TakerKind {
    /// "parameter" or "setting".
    fn param(self) -> &'static str {
        match self {
            TakerKind::Helper => "parameter",
            TakerKind::Generator => "setting",
        }
    }

    fn describe(self) -> &'static str {
        match self {
            TakerKind::Helper => "a helper attribute",
            TakerKind::Generator => "a generator",
        }
    }
}

/// The declaration that arguments are given to.
pub(super) struct DataTaker<'a> {
    pub kind: TakerKind,
    /// how a use names it: `@arg`, or the trait of the generator
    pub name: String,
    pub params: &'a [DataParam],
    pub module: ModuleId,
    pub span: Span,
}

impl DataTaker<'_> {
    /// "`@arg` is declared here" or "the generator of `Parser` is declared here".
    fn declared_here(&self) -> String {
        match self.kind {
            TakerKind::Helper => format!("`{}` is declared here", self.name),
            TakerKind::Generator => format!("the generator of `{}` is declared here", self.name),
        }
    }
}

impl Checker<'_> {
    /// The parameter `name` of type `ty` (written at the span) with the default value `default`, reporting a type that is
    /// no constant data and a default value that is no constant of the type.
    pub(super) fn data_param(
        &mut self,
        name: &str,
        (ty, ty_span): (TyId, Span),
        default: Option<&ast::Expr>,
        kind: TakerKind,
    ) -> DataParam {
        let param = |default| DataParam { name: name.to_string(), ty, default };
        if !self.is_attr_data(ty, true) {
            if ty != self.common.error {
                let found = self.ty_str(ty);
                let d = self
                    .err(ty_span, format!("{} cannot take a `{found}`", kind.describe()))
                    .note(format!("its arguments are constants written in the attribute: {DATA_TYPES}"))
                    .hint("take the value as text or a number");
                self.emit(d);
            }
            // (with a value, so that no use is reported too)
            return param(Some(AttrValue::None));
        }
        let Some(e) = default else {
            return param(matches!(self.types.kind(ty), TyKind::Optional(_)).then_some(AttrValue::None));
        };
        let value = self.attr_value(e, ty);
        if value.is_none() {
            let ts = self.ty_str(ty);
            let d = self
                .err(e.span, format!("the default value of `{name}` must be a `{ts}` constant"))
                .note(format!("it stands for an argument that is left out, and arguments are literals: {LITERALS}"))
                .hint(self.literal_hint(ty));
            self.emit(d);
        }
        param(value.or(Some(AttrValue::None)))
    }

    /// Whether `ty` is a type of constant data (`DATA_TYPES`); `nested`: an optional or array may wrap it.
    fn is_attr_data(&self, ty: TyId, nested: bool) -> bool {
        match self.types.kind(ty) {
            TyKind::Int(_) | TyKind::Float(_) | TyKind::Bool | TyKind::Char => true,
            TyKind::Buffer(e) if *e == self.common.char => true,
            TyKind::Optional(t) | TyKind::Buffer(t) => nested && self.is_attr_data(*t, false),
            _ => false,
        }
    }

    /// The values of the parameters of `taker` for the arguments `args` written at `span`, in the order of the parameters
    /// (`None` after a reported error).
    pub(super) fn data_args(&mut self, taker: &DataTaker, args: &[WrittenArg], span: Span) -> Option<Vec<AttrValue>> {
        let mut values: Vec<Option<AttrValue>> = vec![None; taker.params.len()];
        let mut ok = true;
        let mut named = false;
        for (at, arg) in args.iter().enumerate() {
            let positional = matches!(arg, WrittenArg::Positional(_));
            if positional && named {
                let d = self
                    .err(arg.span(), "a positional argument after a named one")
                    .note(format!("the positional arguments come first, in the order of the {}s", taker.kind.param()))
                    .hint("name this argument too, `name = value`");
                self.emit(d);
                ok = false;
                continue;
            }
            named |= !positional;
            let Some(index) = arg.param(at, taker.params.iter().map(|p| p.name.as_str())) else {
                self.report_no_param(taker, arg);
                ok = false;
                continue;
            };
            let param = &taker.params[index];
            if values[index].is_some() {
                let d = self
                    .err(arg.span(), format!("the {} `{}` is given twice", taker.kind.param(), param.name))
                    .hint("remove one of the arguments");
                self.emit(d);
                ok = false;
                continue;
            }
            values[index] = match arg {
                WrittenArg::Positional(value) | WrittenArg::Named { value, .. } => self.attr_value(value, param.ty),
                WrittenArg::Flag(_) => self.flag_value(param.ty),
                WrittenArg::BadName(_) => None,
            };
            if values[index].is_none() {
                self.report_no_constant(taker, param, arg);
                ok = false;
            }
        }
        let values = values.into_iter().zip(taker.params).map(|(v, p)| v.or_else(|| p.default.clone()));
        let values: Vec<Option<AttrValue>> = values.collect();
        if ok && values.contains(&None) {
            self.report_missing_args(taker, &values, span);
        }
        values.into_iter().collect::<Option<Vec<_>>>().filter(|_| ok)
    }

    /// The value of a flag, a name without a value, for a parameter of type `ty`: `true`.
    fn flag_value(&self, ty: TyId) -> Option<AttrValue> {
        match self.types.kind(ty) {
            TyKind::Bool => Some(AttrValue::Bool(true)),
            TyKind::Optional(t) => self.flag_value(*t).map(|v| AttrValue::Some(Box::new(v))),
            _ => None,
        }
    }

    /// `arg` names no parameter of `taker`, or there are fewer parameters than arguments.
    fn report_no_param(&mut self, taker: &DataTaker, arg: &WrittenArg) {
        let (DataTaker { name, params, .. }, what) = (taker, taker.kind.param());
        let written = match arg {
            WrittenArg::Named { name, .. } | WrittenArg::Flag(name) => &name.name,
            WrittenArg::Positional(e) => {
                let d = self
                    .err(e.span, format!("`{name}` takes {}", plural(params.len(), "argument")))
                    .label(taker.module, taker.span, taker.declared_here())
                    .fix(self.removal("remove the argument", e.span));
                return self.emit(d);
            }
            WrittenArg::BadName(place) => {
                return self.error_hint(place.span, format!("expected `name = value` with the name of a {what}"), "write `name = value`");
            }
        };
        let list: Vec<String> = params.iter().map(|p| format!("`{}`", p.name)).collect();
        let mut d = self
            .err(arg.span(), format!("`{name}` has no {what} `{written}`"))
            .label(taker.module, taker.span, taker.declared_here())
            .note(match list.is_empty() {
                true => format!("it has no {what}s"),
                false => format!("its {what}s are {}", list.join(", ")),
            });
        d = match closest(written, params.iter().map(|p| p.name.as_str())) {
            Some(near) => d.hint(format!("did you mean `{near}`?")),
            None => d.fix(self.removal(format!("remove `{written}`"), arg.span())),
        };
        self.emit(d);
    }

    /// The argument `arg` is no constant of the type of `param`.
    fn report_no_constant(&mut self, taker: &DataTaker, param: &DataParam, arg: &WrittenArg) {
        let (name, ty) = (&param.name, self.ty_str(param.ty));
        let (at, why, hint) = match arg {
            WrittenArg::Flag(n) => (
                n.span,
                format!("a name without a value is short for `{name} = true`, which only a `u1` takes"),
                format!("write `{name} = ..` with a `{ty}` literal"),
            ),
            WrittenArg::Named { value, .. } | WrittenArg::Positional(value) | WrittenArg::BadName(value) => {
                let what = match taker.kind {
                    TakerKind::Helper => "an argument of a helper attribute",
                    TakerKind::Generator => "a setting in `@impl(..)`",
                };
                (value.span, format!("{what} is a literal: {LITERALS}"), self.literal_hint(param.ty))
            }
        };
        let d = self
            .err(at, format!("`{name}` takes a `{ty}` constant"))
            .label(taker.module, taker.span, taker.declared_here())
            .note(why)
            .hint(hint);
        self.emit(d);
    }

    /// How a constant of type `ty` is written, with the range of its numbers.
    fn literal_hint(&mut self, ty: TyId) -> String {
        let written = format!("write a `{}` literal", self.ty_str(ty));
        let mut number = ty;
        while let TyKind::Optional(t) | TyKind::Buffer(t) = self.types.kind(number) {
            number = *t;
        }
        match self.types.kind(number) {
            TyKind::Int(int) => {
                let (lo, hi) = int.range();
                format!("{written}: a `{}` is a number from {lo} to {hi}", self.ty_str(number))
            }
            _ => written,
        }
    }

    /// Parameters of `taker` that have no default value got no value in `values`, from the arguments written at `span`.
    fn report_missing_args(&mut self, taker: &DataTaker, values: &[Option<AttrValue>], span: Span) {
        let missing = values.iter().zip(taker.params).filter(|(v, _)| v.is_none());
        let missing: Vec<&str> = missing.map(|(_, p)| p.name.as_str()).collect();
        let list: Vec<String> = missing.iter().map(|m| format!("`{m}`")).collect();
        let d = self
            .err(span, format!("`{}` needs {}", taker.name, list.join(", ")))
            .label(taker.module, taker.span, taker.declared_here())
            .note("only the parameters with a default value and the optional ones (`?T`) may be left out")
            .hint(format!("write e.g. `{}({} = ..)`", taker.name, missing[0]));
        self.emit(d);
    }

    /// The constant `e` as a value of type `ty`, if it is one.
    fn attr_value(&self, e: &ast::Expr, ty: TyId) -> Option<AttrValue> {
        use ast::{ExprKind as E, Lit};
        let kind = self.types.kind(ty).clone();
        match (&e.kind, kind) {
            (E::Paren(inner), _) => self.attr_value(inner, ty),
            (E::None, TyKind::Optional(_)) => Some(AttrValue::None),
            (E::Some(inner), TyKind::Optional(t)) => Some(AttrValue::Some(Box::new(self.attr_value(inner, t)?))),
            (_, TyKind::Optional(t)) => Some(AttrValue::Some(Box::new(self.attr_value(e, t)?))),
            (E::Lit(Lit::Int { value, .. }), TyKind::Int(it)) => int_in(*value as i128, it.range()),
            (E::Unary { op: ast::UnOp::Neg, operand }, TyKind::Int(it)) => match &without_parens(operand).kind {
                E::Lit(Lit::Int { value, .. }) => int_in(-(*value as i128), it.range()),
                _ => None,
            },
            (E::Unary { op: ast::UnOp::Neg, operand }, TyKind::Float(_)) => match &without_parens(operand).kind {
                E::Lit(Lit::Float { value, .. }) => Some(AttrValue::Float(-*value)),
                E::Lit(Lit::Int { value, .. }) => Some(AttrValue::Float(-(*value as f64))),
                _ => None,
            },
            (E::Lit(Lit::Float { value, .. }), TyKind::Float(_)) => Some(AttrValue::Float(*value)),
            (E::Lit(Lit::Int { value, .. }), TyKind::Float(_)) => Some(AttrValue::Float(*value as f64)),
            (E::Lit(Lit::Bool(b)), TyKind::Bool) => Some(AttrValue::Bool(*b)),
            (E::Lit(Lit::Char(c)), TyKind::Char) => Some(AttrValue::Char(*c)),
            (E::Lit(Lit::Str(bytes)), TyKind::Buffer(c)) if c == self.common.char => {
                Some(AttrValue::Text(String::from_utf8_lossy(bytes).into_owned()))
            }
            (E::List(elems), TyKind::Buffer(t)) => {
                elems.iter().map(|x| self.attr_value(x, t)).collect::<Option<Vec<_>>>().map(AttrValue::List)
            }
            _ => None,
        }
    }
}

/// `e` without parentheses around it.
fn without_parens(e: &ast::Expr) -> &ast::Expr {
    match &e.kind {
        ast::ExprKind::Paren(inner) => without_parens(inner),
        _ => e,
    }
}

/// `value` as an integer value, if it lies in `range`.
fn int_in(value: i128, (lo, hi): (i128, i128)) -> Option<AttrValue> {
    (lo..=hi).contains(&value).then_some(AttrValue::Int(value))
}
