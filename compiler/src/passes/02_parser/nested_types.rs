//! Types declared inside a struct (`items/structs.md`, "Types declared inside a struct"): `struct LexerErr(enum
//! Kind(A, B) kind)` declares the enum `LexerErr::Kind` and the field `kind` of that type.
//!
//! The declaration becomes an item of its own after the outer struct (see [`StructItem`]), named by its path and with
//! the type parameters of the outer struct, so that the later passes handle it like every other struct or enum.

use super::{DUMMY_ID, Fatal, PResult, ParseError, Parser};
use crate::datastructures::attributes::{ATTRIBUTES, AttrTarget};
use crate::datastructures::ir::ast::*;
use crate::datastructures::span::Span;
use crate::passes::lexer::{Keyword, Punct, TokenKind};

/// A struct whose field list is being parsed: its name (the path below the structs around it) and type parameters.
pub(super) struct Enclosing {
    pub(super) name: String,
    pub(super) generics: Vec<GenericParam>,
}

impl Parser {
    /// Whether the declaration of a struct or enum starts here.
    pub(super) fn at_type_declaration(&self) -> bool {
        matches!(self.peek(), TokenKind::Keyword(Keyword::Struct | Keyword::Class | Keyword::Enum))
    }

    /// The declaration of a struct or enum as the type of a field that starts at `lo` with `attrs` and `pub`
    /// (`is_pub`), parsed already. The attributes for types move to the declaration, the others (helper attributes of
    /// generators) stay with the field.
    pub(super) fn nested_type(&mut self, lo: usize, attrs: &mut Vec<Attribute>, is_pub: bool) -> PResult<Type> {
        if self.nth_is(2, Punct::Eq) {
            let span = Span::new(self.span().lo, self.token(1).loc.hi);
            let msg = "a union enum cannot be declared as the type of a field";
            self.error_hint(msg, span, "declare the union enum outside the struct and write its name here");
            return Err(Fatal);
        }
        let of_type = |a: &Attribute| {
            let spec = ATTRIBUTES.iter().find(|s| s.name == a.name.name);
            spec.is_some_and(|s| s.applies_to(AttrTarget::Struct) || s.applies_to(AttrTarget::Enum))
        };
        let (type_attrs, field_attrs): (Vec<_>, Vec<_>) = std::mem::take(attrs).into_iter().partition(of_type);
        let lo = type_attrs.iter().chain(&field_attrs).map(|a| a.span.lo).fold(lo, usize::min);
        *attrs = field_attrs;
        // the types declared inside this one follow it
        let at = self.nested_items.len();
        let kind = self.type_item(lo)?;
        let kind = self.type_kind_attrs(kind, &type_attrs);
        let (name, generics) = match &kind {
            ItemKind::Struct(s) => (&s.name, &s.generics),
            ItemKind::Enum(e) => (&e.name, &e.generics),
            _ => unreachable!("the declaration of a struct or enum"),
        };
        let ty = declared_type(name, generics);
        if let ItemKind::Struct(StructItem { opaque: true, .. }) = &kind {
            self.error_hint(
                format!("the struct `{}` has no fields", name.name),
                name.span,
                "list its fields in parentheses: `struct Node(u32 value) node`",
            );
            return Err(Fatal);
        }
        self.nested_items.insert(at, Item { id: DUMMY_ID, attrs: type_attrs, is_pub, kind, span: self.span_from(lo) });
        Ok(ty)
    }

    /// The name and type parameters of a type declared with `name` and the parameters `written` at `span`: inside a
    /// struct the name is the path below that struct, whose parameters the type has.
    pub(super) fn nested_head(
        &mut self,
        name: Ident,
        written: Vec<GenericParam>,
        span: Span,
    ) -> (Ident, Vec<GenericParam>) {
        let Some(outer) = self.enclosing_structs.last() else { return (name, written) };
        let path = format!("{}::{}", outer.name, name.name);
        let generics = outer.generics.clone();
        if !written.is_empty() {
            let outer = outer.name.clone();
            self.push_error(ParseError {
                notes: vec![
                    format!("a type declared inside `{outer}` has exactly the type parameters of `{outer}`"),
                    format!("hint: use the type parameters of `{outer}`, or declare `{}` outside the struct", name.name),
                ],
                ..ParseError::new(format!("`{path}` cannot declare type parameters of its own"), span)
            });
        }
        if let Some(param) = generics.iter().find(|g| g.name.name == name.name) {
            self.push_error(ParseError {
                labels: vec![(param.name.span, "the type parameter is declared here".into())],
                notes: vec![
                    format!("inside the struct, `{}` could mean both", name.name),
                    "hint: rename the type or the parameter".into(),
                ],
                ..ParseError::new(format!("the type `{}` has the name of a type parameter of its struct", name.name), name.span)
            });
        }
        (Ident { name: path, span: name.span }, generics)
    }

    /// Reports a declaration of a struct or enum where only the name of a type may stand (`[struct Item(..)]`). Inside a
    /// struct it is still taken as a type of the struct, so that checking continues.
    pub(super) fn misplaced_type_declaration(&mut self) -> PResult<Type> {
        let head = Span::new(self.span().lo, self.token(1).loc.hi);
        let name = match self.peek_at(1) {
            TokenKind::Ident(name) => format!("`{name}`"),
            _ => "the type".into(),
        };
        let msg = "a type can only be declared directly as the type of a struct field";
        self.push_error(ParseError {
            notes: vec![
                "a field can declare its type, as in `struct Order(struct Item(u32 id) item)`; inside another type, \
                 and anywhere else where a type is written, only the name of a type can stand"
                    .into(),
                format!("hint: declare {name} on its own, outside this declaration, and write its name here"),
            ],
            ..ParseError::new(msg, head)
        });
        if self.enclosing_structs.is_empty() {
            return Err(Fatal);
        }
        self.nested_type(head.lo, &mut Vec::new(), false)
    }

    /// Reports attributes written between `pub` and the type of a field, and adds them to `attrs`.
    pub(super) fn attrs_after_pub(&mut self, attrs: &mut Vec<Attribute>) -> PResult<()> {
        if !self.at(Punct::At) || self.at_fn_caps(0) {
            return Ok(());
        }
        let late = self.outer_attrs()?;
        if let (Some(first), Some(last)) = (late.first(), late.last()) {
            let span = Span::new(first.span.lo, last.span.hi);
            let hint = "a field starts with its attributes, then `pub`: `@copy pub enum Kind(..) kind`";
            self.error_hint("attributes stand before `pub`", span, hint);
        }
        attrs.extend(late);
        Ok(())
    }
}

/// The type `name` declares, applied to its own type parameters: the type of the field it is declared for.
fn declared_type(name: &Ident, generics: &[GenericParam]) -> Type {
    let of = |ident: String, args: Vec<Type>| {
        let path = Path { segments: vec![Ident { name: ident, span: name.span }], span: name.span };
        Type { kind: TypeKind::Path { path, args }, span: name.span }
    };
    of(name.name.clone(), generics.iter().map(|g| of(g.name.name.clone(), vec![])).collect())
}
