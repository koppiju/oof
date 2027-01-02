//! The arguments of the attributes of generators as they are written (D239,
//! `docs/language-reference/src/items/annotations.md#helper-attributes`): in a helper attribute
//! `@arg('v', help = "text", hidden)`, or as the settings of a generator in `@impl(Trait(hidden))`. The type checker
//! checks them, the expansion pass describes them to the generator.

use super::ast::{Arg, Attribute, Expr, ExprKind, Ident, Path};
use crate::datastructures::span::Span;

/// One argument as it is written.
#[derive(Debug, Clone, Copy)]
pub enum WrittenArg<'a> {
    /// `value`
    Positional(&'a Expr),
    /// `name = value`
    Named { name: &'a Ident, value: &'a Expr },
    /// `name`, short for `name = true`. No constant is a name, so this is never a positional argument
    Flag(&'a Ident),
    /// `place = value` where `place` is no name, or `name: value` in `@impl(..)`
    BadName(&'a Expr),
}

impl WrittenArg<'_> {
    pub fn span(&self) -> Span {
        match self {
            WrittenArg::Positional(e) | WrittenArg::BadName(e) => e.span,
            WrittenArg::Named { name, value } => Span::new(name.span.lo, value.span.hi),
            WrittenArg::Flag(name) => name.span,
        }
    }

    /// The position among `params` of the parameter that the argument at the position `at` is for.
    pub fn param<'p>(&self, at: usize, mut params: impl ExactSizeIterator<Item = &'p str>) -> Option<usize> {
        match self {
            WrittenArg::Positional(_) => (at < params.len()).then_some(at),
            WrittenArg::Named { name, .. } | WrittenArg::Flag(name) => params.position(|p| p == name.name),
            WrittenArg::BadName(_) => None,
        }
    }
}

/// The arguments of the helper attribute `a`.
pub fn attribute_args(a: &Attribute) -> Vec<WrittenArg<'_>> {
    a.args.iter().map(attribute_arg).collect()
}

/// The argument `arg`, where `name = value` was parsed as an assignment.
fn attribute_arg(arg: &Expr) -> WrittenArg<'_> {
    let ExprKind::Assign { op: None, place, value } = &arg.kind else { return positional(arg) };
    match name_of(place) {
        Some(name) => WrittenArg::Named { name, value },
        None => WrittenArg::BadName(place),
    }
}

/// An argument of `@impl(..)`: the path of the trait and the settings for its generator (`None` without parentheses).
/// `None` if `arg` is anything else.
pub fn impl_arg(arg: &Expr) -> Option<(&Path, Option<&[Arg]>)> {
    let (trait_, settings) = match &arg.kind {
        ExprKind::Call { callee, args } => (callee.as_ref(), Some(args.as_slice())),
        _ => (arg, None),
    };
    match &trait_.kind {
        ExprKind::Path { path, type_args } if type_args.is_empty() => Some((path, settings)),
        _ => None,
    }
}

/// The settings `args` of a generator, the arguments after the name of the trait in `@impl(Trait(..))`.
pub fn setting_args(args: &[Arg]) -> Vec<WrittenArg<'_>> {
    args.iter().map(setting_arg).collect()
}

fn setting_arg(arg: &Arg) -> WrittenArg<'_> {
    match arg.name {
        // `name: value`, as in a call
        Some(_) => WrittenArg::BadName(&arg.value),
        None => attribute_arg(&arg.value),
    }
}

/// The argument `value` without `name =` in front.
fn positional(value: &Expr) -> WrittenArg<'_> {
    name_of(value).map_or(WrittenArg::Positional(value), WrittenArg::Flag)
}

/// The name that the expression `e` consists of.
fn name_of(e: &Expr) -> Option<&Ident> {
    match &e.kind {
        ExprKind::Path { path, type_args } if type_args.is_empty() => match path.segments.as_slice() {
            [name] => Some(name),
            _ => None,
        },
        _ => None,
    }
}
