//! Tuple types `(A, B)` and tuple values `(a, b)`, whose elements may have names: `(u32 x, u32 y)`, `(x: 1, y: 2)`.
//!
//! In a type, a name follows its element type as in a list of struct fields. No expression has a name after a complete
//! operand, so `(u32 x, u32 y) p = ..` at the start of a statement is no tuple value. In a value, a name stands before
//! its element with a `:`, as in the arguments of a call.

use super::{PResult, ParseError, Parser};
use crate::datastructures::ir::ast::{Expr, ExprKind, Ident, Type, TypeKind};
use crate::datastructures::span::Span;
use crate::passes::lexer::Punct;

/// The error for `(u32 x, u32)`, which the parser recovers from.
pub(super) const SOME_NAMED: &str = "only some elements of the tuple have names";
/// The error for `(u32 x, u32 x)`, which the parser recovers from.
pub(super) const SAME_NAME: &str = "two elements of the tuple have the same name";
/// The error for `(u32 x)`, which the parser recovers from.
pub(super) const ONE_ELEMENT: &str = "a tuple has at least two elements";

/// The elements of a tuple while they are parsed.
struct Elements<T> {
    elems: Vec<T>,
    /// the name of each element, if it has one
    names: Vec<Option<Ident>>,
}

impl Parser {
    /// `( T )`, which is `T` itself, or a tuple type `( T, T {, T} [,] )` or `( T name, T name {, T name} [,] )`.
    pub(super) fn parenthesized_type(&mut self) -> PResult<Type> {
        let open = self.expect(Punct::LParen)?;
        if self.at(Punct::RParen) {
            let span = Span::new(open.lo, self.bump().hi);
            self.error_hint(
                "`()` is not a type: the type without values is `u0`",
                span,
                "write `u0`; a tuple type has at least two elements, `(A, B)`",
            );
            return Ok(super::types::u0_at(span));
        }
        let mut tuple = Elements { elems: Vec::new(), names: Vec::new() };
        loop {
            tuple.elems.push(self.ty()?);
            tuple.names.push(if self.at_ident() { Some(self.expect_ident()?) } else { None });
            if !self.eat(Punct::Comma) || self.at(Punct::RParen) {
                break;
            }
        }
        let close = self.expect(Punct::RParen)?;
        let span = Span::new(open.lo, close.hi);
        if tuple.elems.len() == 1 {
            if let Some(Some(name)) = tuple.names.pop() {
                self.error_hint(ONE_ELEMENT, span, &format!("remove the name `{}`: `(T)` is the type `T` itself", name.name));
            }
            return Ok(tuple.elems.pop().expect("one element"));
        }
        let spans: Vec<Span> = tuple.elems.iter().map(|t| t.span).collect();
        let names = self.element_names(tuple.names, &spans, "write it after the type: `u32 x`");
        Ok(Type { kind: TypeKind::Tuple { elems: tuple.elems, names }, span })
    }

    /// `( e )` or a tuple `( e, e {, e} [,] )` or `( name: e, name: e {, name: e} [,] )`.
    pub(super) fn paren_or_tuple(&mut self) -> PResult<ExprKind> {
        let open = self.expect(Punct::LParen)?;
        let mut tuple = Elements { elems: Vec::new(), names: Vec::new() };
        let trailing_comma = loop {
            tuple.names.push(self.element_label()?);
            tuple.elems.push(self.expr()?);
            if !self.eat(Punct::Comma) {
                break false;
            }
            if self.at(Punct::RParen) {
                break true;
            }
        };
        let close = self.expect(Punct::RParen)?;
        if tuple.elems.len() == 1 {
            let written = match (tuple.names.pop().flatten(), trailing_comma) {
                (Some(name), _) => Some(format!("the name `{}`", name.name)),
                (None, true) => Some("the `,`".to_string()),
                (None, false) => None,
            };
            if let Some(written) = written {
                let hint = format!("remove {written}: `(e)` is the value `e` itself");
                self.error_hint(ONE_ELEMENT, Span::new(open.lo, close.hi), &hint);
            }
            return Ok(ExprKind::Paren(Box::new(tuple.elems.pop().expect("one element"))));
        }
        let spans: Vec<Span> = tuple.elems.iter().map(|e: &Expr| e.span).collect();
        let names = self.element_names(tuple.names, &spans, "write it before the value: `x: 1`");
        Ok(ExprKind::Tuple { elems: tuple.elems, names })
    }

    /// The name before an element of a tuple value or an argument of a call: `x:`.
    pub(super) fn element_label(&mut self) -> PResult<Option<Ident>> {
        if !self.at_ident() || !self.nth_is(1, Punct::Colon) {
            return Ok(None);
        }
        let name = self.expect_ident()?;
        self.bump();
        Ok(Some(name))
    }

    /// The names of the elements at the spans `elems`: one for each, or none. Reports a tuple with names for some
    /// elements only (`how` tells how to add one), whose elements then have no names, and a name that is used twice.
    fn element_names(&mut self, names: Vec<Option<Ident>>, elems: &[Span], how: &str) -> Vec<Ident> {
        let unnamed = names.iter().position(Option::is_none);
        let names: Vec<Ident> = names.into_iter().flatten().collect();
        if let (Some(unnamed), Some(first)) = (unnamed, names.first()) {
            self.push_error(ParseError {
                labels: vec![(first.span, format!("another element has the name `{}`", first.name))],
                notes: vec![
                    "either all elements of a tuple have names, or none: otherwise it would be unclear which ones can \
                     be reached by name"
                        .into(),
                    format!("hint: give this element a name, too ({how}), or remove the other names"),
                ],
                ..ParseError::new(SOME_NAMED, elems[unnamed])
            });
            return Vec::new();
        }
        for (i, name) in names.iter().enumerate() {
            if let Some(first) = names[..i].iter().find(|n| n.name == name.name) {
                self.push_error(ParseError {
                    labels: vec![(first.span, format!("`{}` is already the name of this element", name.name))],
                    notes: vec![
                        format!("`t.{}` would mean both elements", name.name),
                        "hint: give one of them another name".into(),
                    ],
                    ..ParseError::new(SAME_NAME, name.span)
                });
            }
        }
        names
    }

    /// Whether a type with named tuple elements starts here (`(u32 x, u32 y)`, `[(u32 x, u32 y)]`), which no expression
    /// can be. The position is not changed.
    pub(super) fn at_type_with_element_names(&mut self) -> bool {
        if ![Punct::LParen, Punct::LBracket, Punct::Star, Punct::And].into_iter().any(|p| self.at(p)) {
            return false;
        }
        let snap = self.snapshot();
        if let Some(found) = self.input.named_tuple_types.get(&snap.pos()) {
            return *found;
        }
        let found = self.ty().is_ok_and(|ty| has_element_names(&ty)) && self.type_parsed_since(snap);
        self.restore(snap);
        self.input.named_tuple_types.insert(snap.pos(), found);
        found
    }
}

/// Whether `ty` contains a tuple type with names, in a place where an expression could stand for the type around it (see
/// [`Expr::as_type`]).
fn has_element_names(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Tuple { elems, names } => !names.is_empty() || elems.iter().any(has_element_names),
        TypeKind::Path { args, .. } => args.iter().any(has_element_names),
        TypeKind::Owner { target: t, .. }
        | TypeKind::Link { target: t, .. }
        | TypeKind::Buffer(t)
        | TypeKind::Array { elem: t, .. } => has_element_names(t),
        _ => false,
    }
}
