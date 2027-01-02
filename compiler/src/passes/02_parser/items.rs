//! Items (`items/*.md`): modules, attributes, `use`, `ext`, structs, enums, functions, statics,
//! traits, impls and extern blocks.

use super::nested_types::Enclosing;
use super::types::set_op;
use super::{Fatal, PResult, ParseError, Parser, DUMMY_ID};
use crate::datastructures::ir::ast::*;
use crate::datastructures::capabilities::Capability;
use crate::datastructures::span::Span;
use crate::passes::lexer::{Keyword, Punct, TokenKind};
use crate::utils::diag::{Edit, Fix};

/// A modifier of a struct or enum declaration.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum TypeModifier {
    Copy,
    Linear,
}

/// Where an item appears; impl, trait and extern blocks contain only functions.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ctx {
    Module,
    Member,
}

impl Parser {
    pub(super) fn module(&mut self) -> Module {
        let mut attrs = Vec::new();
        while self.at(Punct::At) && self.nth_is(1, Punct::Bang) {
            match self.attribute() {
                Ok(a) => attrs.push(a),
                Err(Fatal) => {
                    self.recover(&[Punct::Semi], true);
                }
            }
        }
        let (mut items, mut asserts) = (Vec::new(), Vec::new());
        while !self.at_eof() {
            let start = self.input.pos;
            if self.at_static_assert() {
                if let Ok(a) = self.static_assert() {
                    asserts.push(a);
                }
                continue;
            }
            match self.item(Ctx::Module) {
                Ok(item) => {
                    let record = attr_record(&item);
                    items.push(item);
                    items.extend(record);
                    items.append(&mut self.nested_items);
                }
                Err(Fatal) => {
                    self.nested_items.clear();
                    self.enclosing_structs.clear();
                    // a `}` left over by the failed item belongs to it
                    if self.recover(&[Punct::Semi], true) && self.input.pos != start {
                        self.bump();
                    }
                }
            }
            if self.input.pos == start {
                // e.g. a stray `}`: the error has been reported, skip the token
                self.bump();
            }
        }
        Module { attrs, items, asserts }
    }

    /// Whether a static assertion `assert(cond)` starts here (only at module level: `assert` is no keyword).
    fn at_static_assert(&self) -> bool {
        matches!(self.peek(), TokenKind::Ident(name) if name == "assert") && self.nth_is(1, Punct::LParen)
    }

    /// `assert(cond)` at module level (D238).
    fn static_assert(&mut self) -> PResult<StaticAssert> {
        let lo = self.bump().lo;
        self.expect(Punct::LParen)?;
        let cond = self.expr()?;
        let hi = self.expect(Punct::RParen)?.hi;
        Ok(StaticAssert { cond, span: Span::new(lo, hi) })
    }

    /// `@name [( args )]` or (inner) `@!name [( args )]`
    fn attribute(&mut self) -> PResult<Attribute> {
        let lo = self.expect(Punct::At)?.lo;
        self.eat(Punct::Bang);
        // attribute names may be keywords (`@static`)
        let name = match self.peek().clone() {
            TokenKind::Keyword(k) => {
                let span = self.bump();
                Ident { name: super::keyword_str(k), span }
            }
            _ => self.expect_ident()?,
        };
        let mut args = Vec::new();
        // capabilities take no arguments (but `@halts(input)`): a `(` after one (and a blank) starts a parenthesized
        // type (`@nowait (fn u0 ()) f()`)
        let capability = Capability::from_name(&name.name).is_some();
        let adjacent = self.span().lo == name.span.hi;
        if (!capability || adjacent) && self.eat(Punct::LParen) {
            self.delimited(false, |p| {
                while !p.at(Punct::RParen) {
                    args.push(p.expr()?);
                    if !p.eat(Punct::Comma) {
                        break;
                    }
                }
                p.expect(Punct::RParen)
            })?;
            // `@halts(input)` is checked by the type checker (the only capability with an argument)
            if capability && name.name != Capability::Halts.name() {
                let msg = format!("`@{}` takes no arguments", name.name);
                let hint = "remove the arguments; a parenthesized type after the attribute is separated by a blank";
                self.error_hint(msg, self.span_from(name.span.hi), hint);
            }
        }
        Ok(Attribute { name, args, span: self.span_from(lo) })
    }

    /// Outer attributes before an item, member or entry.
    pub(super) fn outer_attrs(&mut self) -> PResult<Vec<Attribute>> {
        let mut attrs = Vec::new();
        // capability attributes right before `fn` qualify the function type the item starts with
        while self.at(Punct::At) && !self.at_fn_caps(0) {
            let inner = self.nth_is(1, Punct::Bang);
            let attr = self.attribute()?;
            if inner {
                self.error_hint(
                    "inner attributes `@!` are only allowed at the start of a module",
                    attr.span,
                    "move the attribute to the top of the file, or write `@` to attribute the next item",
                );
            } else {
                attrs.push(attr);
            }
        }
        Ok(attrs)
    }

    /// An item; its column is recorded while it is parsed (see `at_item_after_unclosed_block`).
    fn item(&mut self, ctx: Ctx) -> PResult<Item> {
        let column = self.column(self.span().lo);
        self.item_columns.push(column);
        let item = self.item_inner(ctx);
        self.item_columns.pop();
        item
    }

    fn item_inner(&mut self, ctx: Ctx) -> PResult<Item> {
        let lo = self.span().lo;
        let attrs = self.outer_attrs()?;
        let pub_span = self.span();
        let is_pub = self.eat_kw(Keyword::Pub);
        let kind = match self.peek() {
            _ if ctx == Ctx::Member => self.fn_or_global_item()?,
            TokenKind::Keyword(Keyword::Use) => self.use_item()?,
            _ if self.at_attr_decl() => ItemKind::Attr(self.attr_decl()?),
            TokenKind::Keyword(Keyword::Ext) => {
                self.bump();
                ItemKind::Ext(self.ext_item()?)
            }
            _ if self.at_old_extend() => {
                self.old_extend();
                ItemKind::Ext(self.ext_item()?)
            }
            _ if self.at_type_modifier().is_some() || self.at_type_declaration() => self.type_item(lo)?,
            _ if self.at_removed_errset() => self.removed_errset_item(pub_span, is_pub)?,
            TokenKind::Keyword(Keyword::Static) => {
                let span = self.span();
                self.bump();
                let removal = Edit { span: Span::new(span.lo, self.span().lo), text: String::new() };
                let fix = Fix { title: "remove `static`".into(), edits: vec![removal] };
                self.error_fixes("global variables are declared without `static`: write `u32 MAX = 10`", span, vec![fix]);
                ItemKind::Static(self.global_item()?)
            }
            _ if self.at_kw(Keyword::Mut) || self.at_sync_qualifier() => ItemKind::Static(self.global_item()?),
            TokenKind::Keyword(Keyword::Trait) => ItemKind::Trait(self.trait_item()?),
            TokenKind::Keyword(kw @ (Keyword::Impl | Keyword::Extern)) => {
                let kw = *kw;
                if is_pub {
                    self.error_hint(
                        "`pub` is not permitted on `impl` and `extern` blocks",
                        pub_span,
                        "remove `pub` here and mark the members `pub` instead",
                    );
                }
                if kw == Keyword::Impl { ItemKind::Impl(self.impl_item()?) } else { ItemKind::Extern(self.extern_item()?) }
            }
            _ => self.fn_or_global_item()?,
        };
        let kind = self.type_kind_attrs(kind, &attrs);
        Ok(Item { id: DUMMY_ID, attrs, is_pub, kind, span: self.span_from(lo) })
    }

    /// Whether an attribute declaration starts here: `attr` (no keyword, D239) followed by `(`.
    fn at_attr_decl(&self) -> bool {
        matches!(self.peek(), TokenKind::Ident(name) if name == "attr") && self.nth_is(1, Punct::LParen)
    }

    /// `attr ( target {, target} ) for Trait {, Trait} name ( [T name [= value] {, T name [= value]} [,]] )`.
    fn attr_decl(&mut self) -> PResult<AttrDecl> {
        self.bump();
        let targets = self.delimited(false, |p| {
            p.expect(Punct::LParen)?;
            let mut targets = vec![];
            while !p.at(Punct::RParen) {
                // `struct`, `enum` and `fn` are keywords
                let target = match p.peek().clone() {
                    TokenKind::Keyword(k) => Ident { name: super::keyword_str(k), span: p.bump() },
                    _ => p.expect_ident()?,
                };
                targets.push(target);
                if !p.eat(Punct::Comma) {
                    break;
                }
            }
            p.expect(Punct::RParen)?;
            Ok(targets)
        })?;
        self.expect_kw(Keyword::For)?;
        let mut traits = vec![self.path()?];
        while self.eat(Punct::Comma) {
            traits.push(self.path()?);
        }
        let name = self.expect_ident()?;
        let params = self.delimited(false, |p| {
            p.expect(Punct::LParen)?;
            let mut params = vec![];
            while !p.at(Punct::RParen) {
                let lo = p.span().lo;
                let ty = p.ty()?;
                let name = p.expect_ident()?;
                let default = if p.eat(Punct::Eq) { Some(Box::new(p.expr()?)) } else { None };
                params.push(AttrParam { ty, name, default, span: p.span_from(lo) });
                if !p.eat(Punct::Comma) {
                    break;
                }
            }
            p.expect(Punct::RParen)?;
            Ok(params)
        })?;
        Ok(AttrDecl { targets, traits, name, params })
    }

    /// Items between `{` and `}` of a trait, impl or extern block.
    pub(super) fn members(&mut self) -> PResult<Vec<Item>> {
        self.delimited(true, |p| p.members_inner())
    }

    fn members_inner(&mut self) -> PResult<Vec<Item>> {
        let open = self.expect(Punct::LBrace)?;
        let mut items = Vec::new();
        while !self.at(Punct::RBrace) && !self.at_eof() {
            if self.ends_unclosed_block(open) {
                return Ok(items);
            }
            let start = self.input.pos;
            match self.item(Ctx::Member) {
                Ok(item) => items.push(item),
                Err(Fatal) => {
                    self.recover(&[Punct::Semi], true);
                }
            }
            if self.input.pos == start && !self.at(Punct::RBrace) {
                self.bump();
            }
        }
        self.expect(Punct::RBrace)?;
        Ok(items)
    }

    // --------------------------------------------------------------------------------------------
    // Functions
    // --------------------------------------------------------------------------------------------

    /// An optional clause `ensure cond`: a condition the compiler proves statically (D214, D215), or `assume cond`, its
    /// form checked at run time (D-2026-12-21j), as the condition wrapped in an [`ExprKind::Assume`]. After a function's
    /// signature it is the postcondition, after the head of a loop its invariant.
    pub(super) fn ensure_clause(&mut self) -> PResult<Option<Box<Expr>>> {
        let lo = self.span().lo;
        if self.eat_kw(Keyword::Assume) {
            let cond = Box::new(self.arrow_ending(true, |p| p.expr())?);
            return Ok(Some(Box::new(super::expr::mk(ExprKind::Assume(cond), self.span_from(lo)))));
        }
        if !self.eat_kw(Keyword::Ensure) {
            return Ok(None);
        }
        Ok(Some(Box::new(self.arrow_ending(true, |p| p.expr())?)))
    }

    /// An optional clause `decreases measure` (after `ensure`, if both are written): the measure of a loop or of a
    /// recursive function. `decreases` is no keyword: only here, followed by an expression, it starts the clause.
    pub(super) fn decreases_clause(&mut self) -> PResult<Option<Box<Expr>>> {
        if !matches!(self.peek(), TokenKind::Ident(name) if name == "decreases") {
            return Ok(None);
        }
        self.bump();
        Ok(Some(Box::new(self.arrow_ending(true, |p| p.expr())?)))
    }

    /// The part of a function `[override] [unsafe] R [mut] [.] name [generics] ( params ) [!E {| E}] [ensure cond]
    /// ( block | ; )`
    /// after its return type (see [`Self::fn_or_global_item`]).
    ///
    /// A leading `unsafe` is always the function modifier; `unsafe fn R (..) f()` declares an unsafe function
    /// returning a safe function pointer, and `unsafe unsafe fn R (..) f()` one returning an unsafe pointer.
    fn fn_item_after_ret(&mut self, lo: usize, is_override: bool, is_unsafe: bool, ret: Type) -> PResult<FnItem> {
        let receiver = if self.eat_kw(Keyword::Mut) {
            self.expect(Punct::Dot)?;
            Some(Receiver { mutable: true })
        } else if self.eat(Punct::Dot) {
            Some(Receiver { mutable: false })
        } else {
            None
        };
        let name = self.expect_name()?;
        let generics = if self.at(Punct::LBracket) { self.generic_params()? } else { vec![] };
        let params = self.params()?;
        let error_ty = if self.eat(Punct::Bang) { Some(self.error_type()?) } else { None };
        let span = self.span_from(lo);
        let ensure = self.ensure_clause()?;
        let decreases = self.decreases_clause()?;
        let sig = FnSig { is_override, is_unsafe, ret, receiver, name, generics, params, error_ty, ensure, decreases, span };
        // a function without body ends with `;` or at the end of the line, and so does a body `=> expr`
        let body = match self.peek() {
            TokenKind::Punct(Punct::LBrace) => Some(self.block()?),
            TokenKind::Punct(Punct::FatArrow) => {
                let body = self.body()?;
                self.end_stmt()?;
                Some(body)
            }
            _ => {
                self.end_stmt()?;
                None
            }
        };
        Ok(FnItem { sig, body, constant: false })
    }

    /// `( [ [mut] T name [: cond] [= value] {, ...} [,] ] )`
    pub(super) fn params(&mut self) -> PResult<Vec<Param>> {
        self.delimited(false, |p| p.params_inner())
    }

    fn params_inner(&mut self) -> PResult<Vec<Param>> {
        self.expect(Punct::LParen)?;
        let mut params = Vec::new();
        while !self.at(Punct::RParen) {
            let attrs = self.outer_attrs()?;
            let lo = self.span().lo;
            let is_mut = self.eat_kw(Keyword::Mut);
            let ty = self.ty()?;
            let name = self.expect_ident()?;
            let cond = self.condition()?;
            let default = self.default_value(cond.as_deref())?;
            params.push(Param { id: DUMMY_ID, attrs, is_mut, ty, name, cond, default, span: self.span_from(lo) });
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RParen)?;
        Ok(params)
    }

    /// `[= value]` at the end of a parameter or field: its default value.
    fn default_value(&mut self, cond: Option<&Expr>) -> PResult<Option<Box<Expr>>> {
        if !self.eat_typed_init(cond) {
            return Ok(None);
        }
        self.expr().map(|e| Some(Box::new(e)))
    }

    /// Reports the default value of a parameter that cannot have one, if there is one here, and skips it. `owner`
    /// names what the parameter belongs to, `why` tells why it takes no default value.
    pub(super) fn reject_default_value(&mut self, owner: &str, why: &str) -> PResult<()> {
        let lo = self.span().lo;
        if !self.eat_typed_init(None) {
            return Ok(());
        }
        self.expr()?;
        self.push_error(ParseError {
            notes: vec![
                why.to_string(),
                "hint: remove the default value and pass the argument in every call, or declare a function with this \
                 default value and call it by its name"
                    .to_string(),
            ],
            ..ParseError::new(format!("a parameter of {owner} cannot have a default value"), self.span_from(lo))
        });
        Ok(())
    }

    /// `[ param {, param} [,] ]`, a param being a type parameter `T [: Bound {+ Bound}]` or a const parameter
    /// `type N [: cond]` (D164; two names in a row: `usize N`)
    fn generic_params(&mut self) -> PResult<Vec<GenericParam>> {
        self.expect(Punct::LBracket)?;
        let mut generics = Vec::new();
        while !self.at(Punct::RBracket) {
            let param = match self.peek_at(1) {
                TokenKind::Ident(_) => self.const_param()?,
                _ => self.type_param()?,
            };
            generics.push(param);
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RBracket)?;
        Ok(generics)
    }

    /// `T [: Bound {+ Bound}]`
    fn type_param(&mut self) -> PResult<GenericParam> {
        let name = self.expect_ident()?;
        let bounds = if self.eat(Punct::Colon) { self.bound_list()? } else { vec![] };
        Ok(GenericParam::ty(name, bounds))
    }

    /// `Bound {+ Bound}`: the traits after the `:` of a type parameter or a trait (its supertraits).
    fn bound_list(&mut self) -> PResult<Vec<Path>> {
        let mut bounds = vec![self.path()?];
        while self.eat(Punct::Plus) {
            bounds.push(self.path()?);
        }
        Ok(bounds)
    }

    /// `type N [: cond]` (D164)
    fn const_param(&mut self) -> PResult<GenericParam> {
        let kind = self.ty()?;
        let name = self.expect_ident()?;
        let cond = self.condition()?;
        Ok(GenericParam { name, bounds: vec![], kind: Some(kind), cond })
    }

    // --------------------------------------------------------------------------------------------
    // Type declarations
    // --------------------------------------------------------------------------------------------

    /// The removed prefix `copy` or `linear` of `copy struct` / `linear enum` .. at the current token, if any (D146; they
    /// were contextual keywords, elsewhere `copy` and `linear` are ordinary identifiers).
    pub(super) fn at_type_modifier(&self) -> Option<TypeModifier> {
        let modifier = match self.peek() {
            TokenKind::Ident(name) if name == "copy" => TypeModifier::Copy,
            TokenKind::Ident(name) if name == "linear" => TypeModifier::Linear,
            _ => return None,
        };
        let follows = |k: &TokenKind| matches!(k, TokenKind::Keyword(Keyword::Struct | Keyword::Class | Keyword::Enum));
        let next = self.peek_at(1);
        let next_is_modifier = matches!(next, TokenKind::Ident(n) if n == "copy" || n == "linear");
        (follows(next) || next_is_modifier && follows(self.peek_at(2))).then_some(modifier)
    }

    /// The removed prefixes `copy` / `linear` before `struct` / `enum` of the item starting at `item_lo` (D146): each is
    /// an error with a fix that writes the attribute on the line above; they are still recorded, so that checking
    /// continues.
    fn type_modifiers(&mut self, item_lo: usize) -> TypeAttrs {
        let mut modifiers = TypeAttrs::default();
        while let Some(modifier) = self.at_type_modifier() {
            let span = self.bump();
            let word = match modifier {
                TypeModifier::Copy => "copy",
                TypeModifier::Linear => "linear",
            };
            let keyword = if self.at_kw(Keyword::Enum) { "enum" } else { "struct" };
            let indent = " ".repeat(self.column(item_lo));
            let attribute = format!("@{word}\n{indent}");
            let edits = match item_lo == span.lo {
                true => vec![Edit { span: Span::new(span.lo, self.span().lo), text: attribute }],
                false => vec![
                    Edit { span: Span::new(item_lo, item_lo), text: attribute },
                    Edit { span: Span::new(span.lo, self.span().lo), text: String::new() },
                ],
            };
            let fix = Fix { title: format!("write `@{word}` on the line above"), edits };
            let msg = format!("`{word} {keyword}` is written with the attribute `@{word}`: `@{word} {keyword} ..` (since 0.0.7)");
            self.push_error(ParseError {
                notes: vec![
                    "the kind of a type is an attribute: `@copy` (copied), `@affine` (moved) or `@linear` (consumed explicitly)"
                        .into(),
                ],
                fixes: vec![fix],
                ..ParseError::new(msg, span)
            });
            match modifier {
                TypeModifier::Copy => modifiers.copy = modifiers.copy.or(Some(span)),
                TypeModifier::Linear => modifiers.linear = modifiers.linear.or(Some(span)),
            }
        }
        modifiers
    }

    /// The struct or enum `kind` with the kind its attributes `@copy`, `@affine` and `@linear` give it (D146); two of them
    /// together are an error labelling both, and the first one counts.
    pub(super) fn type_kind_attrs(&mut self, mut kind: ItemKind, attrs: &[Attribute]) -> ItemKind {
        let declared = match &mut kind {
            ItemKind::Struct(s) => &mut s.kind,
            ItemKind::Enum(e) => &mut e.kind,
            _ => return kind,
        };
        let is_kind = |a: &&Attribute| ["copy", "affine", "linear"].contains(&a.name.name.as_str());
        let mut written = attrs.iter().filter(is_kind);
        let Some(first) = written.next() else { return kind };
        match first.name.name.as_str() {
            "copy" => declared.copy = Some(first.span),
            "affine" => declared.affine = Some(first.span),
            // `@linear(R)` makes a type linear only through its type parameter `R`
            _ if first.args.is_empty() => declared.linear = Some(first.span),
            _ => {}
        }
        if let Some(second) = written.find(|a| a.name.name != first.name.name) {
            let (one, other) = (&first.name.name, &second.name.name);
            self.push_error(ParseError {
                labels: vec![(first.span, format!("the type is declared `@{one}` here"))],
                notes: vec![
                    "values of a `@copy` type are duplicated freely, those of an `@affine` type are moved and may be \
                     forgotten, those of a `@linear` type are moved and must be consumed explicitly"
                        .into(),
                    "hint: keep one of the attributes".into(),
                ],
                ..ParseError::new(format!("a type is either `@{one}` or `@{other}`"), second.span)
            });
        }
        kind
    }

    /// A struct or enum declaration with its removed modifiers, if any. The removed `class` is reported and parsed as `struct`, so
    /// that checking continues.
    pub(super) fn type_item(&mut self, item_lo: usize) -> PResult<ItemKind> {
        let modifiers = self.type_modifiers(item_lo);
        if self.at_kw(Keyword::Enum) && self.nth_is(2, Punct::Eq) {
            return self.union_enum_item();
        }
        if self.at_kw(Keyword::Enum) {
            return Ok(ItemKind::Enum(self.enum_item(modifiers)?));
        }
        if self.at_kw(Keyword::Class) {
            let span = self.span();
            let to_struct = Edit { span, text: "struct".into() };
            let mut fixes = vec![Fix { title: "replace `class` by `struct`".into(), edits: vec![to_struct.clone()] }];
            if modifiers.copy.is_none() && modifiers.linear.is_none() {
                let indent = " ".repeat(self.column(item_lo));
                let linear = Edit { span: Span::new(item_lo, item_lo), text: format!("@linear\n{indent}") };
                let title = "replace `class` by `struct` and add `@linear` if values must be destroyed explicitly".into();
                fixes.push(Fix { title, edits: vec![linear, to_struct] });
            }
            let msg = "`class` is gone: write `struct` (a move type whose values are destroyed implicitly), or \
                       `@linear struct` if they must be destroyed explicitly";
            self.error_fixes(msg, span, fixes);
        }
        Ok(ItemKind::Struct(self.struct_item(modifiers)?))
    }

    /// `enum X = A | B ..` (D234): a union enum. Its kind follows from its members, so a removed modifier `copy` /
    /// `linear` before it (already reported) is dropped.
    fn union_enum_item(&mut self) -> PResult<ItemKind> {
        self.expect_kw(Keyword::Enum)?;
        let name = self.expect_ident()?;
        self.expect(Punct::Eq)?;
        let target = self.union_members()?;
        self.end_stmt()?;
        Ok(ItemKind::UnionEnum(NamedType { target, name, generics: vec![] }))
    }

    /// The members of a union enum after `=`: `A | B ..`.
    fn union_members(&mut self) -> PResult<Type> {
        let lo = self.span().lo;
        let mut target = self.union_member()?;
        while self.eat(Punct::Or) {
            let rhs = self.union_member()?;
            target = set_op(SetOp::Union, target, rhs, self.span_from(lo));
        }
        Ok(target)
    }

    /// A member of a union enum: the name of an enum, with type arguments only on the same line, so that a type
    /// starting the next line (`[]char f()`) is not read as its arguments.
    fn union_member(&mut self) -> PResult<Type> {
        let lo = self.span().lo;
        let path = self.path()?;
        let args = match self.at(Punct::LBracket) && !self.token(0).newline_before {
            true => self.type_list(Punct::LBracket, Punct::RBracket)?,
            false => vec![],
        };
        Ok(Type { kind: TypeKind::Path { path, args }, span: self.span_from(lo) })
    }

    /// `struct S [generics] ( [field {, field} [,]] )` (D68: the field list is written like the
    /// parameter list of the field-wise constructor `S(..)`), or `struct S` without a field list (opaque, for SAL
    /// reference modules); the modifier has been parsed already
    fn struct_item(&mut self, modifiers: TypeAttrs) -> PResult<StructItem> {
        self.bump();
        let (name, generics) = self.type_head()?;
        let opaque = !self.at(Punct::LParen);
        let fields = if opaque { Vec::new() } else { self.field_defs(&name, &generics)? };
        Ok(StructItem { kind: modifiers, name, generics, fields, opaque })
    }

    /// The name and the type parameters of a struct or enum. A type declared inside a struct is named by its path and
    /// has the parameters of that struct.
    fn type_head(&mut self) -> PResult<(Ident, Vec<GenericParam>)> {
        let name = self.expect_ident()?;
        let lo = self.span().lo;
        let generics = if self.at(Punct::LBracket) { self.generic_params()? } else { vec![] };
        Ok(self.nested_head(name, generics, self.span_from(lo)))
    }

    /// `( [ [pub] T name [: cond] [= value] {, ...} [,] ] )`: the fields of the struct `name` with the parameters `generics`
    pub(super) fn field_defs(&mut self, name: &Ident, generics: &[GenericParam]) -> PResult<Vec<FieldDef>> {
        if self.at(Punct::LBrace) {
            let span = self.span();
            self.error_hint(
                "the fields of a struct are written in parentheses: `struct Point(u32 x, u32 y)`",
                span,
                "replace `{ .. }` by `( .. )` and separate the fields with `,`",
            );
            return Err(Fatal);
        }
        self.enclosing_structs.push(Enclosing { name: name.name.clone(), generics: generics.to_vec() });
        let fields = self.delimited(false, |p| p.field_defs_inner());
        self.enclosing_structs.pop();
        fields
    }

    fn field_defs_inner(&mut self) -> PResult<Vec<FieldDef>> {
        self.expect(Punct::LParen)?;
        let mut fields = Vec::new();
        while !self.at(Punct::RParen) {
            let mut attrs = self.outer_attrs()?;
            let lo = self.span().lo;
            let is_pub = self.eat_kw(Keyword::Pub);
            self.attrs_after_pub(&mut attrs)?;
            let declares_type = self.at_type_declaration();
            let ty = match declares_type {
                true => self.nested_type(lo, &mut attrs, is_pub)?,
                false => self.ty()?,
            };
            let name = self.expect_ident()?;
            let cond = self.condition()?;
            let default = self.default_value(cond.as_deref())?;
            let span = if declares_type { Span::new(lo, ty.span.hi) } else { self.span_from(lo) };
            fields.push(FieldDef { id: DUMMY_ID, attrs, is_pub, ty, name, cond, default, span });
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RParen)?;
        Ok(fields)
    }

    /// `enum E [generics] ( variant {, variant} [,] )` (D96: listed like the fields of a struct); the
    /// modifier has been parsed already. The old form with braces is reported and parsed, so that checking continues.
    fn enum_item(&mut self, modifiers: TypeAttrs) -> PResult<EnumItem> {
        self.delimited(false, |p| p.enum_item_inner(modifiers))
    }

    fn enum_item_inner(&mut self, modifiers: TypeAttrs) -> PResult<EnumItem> {
        self.expect_kw(Keyword::Enum)?;
        self.enum_rest(modifiers)
    }

    /// An enum declaration after the keyword: its name, generics and variants.
    fn enum_rest(&mut self, modifiers: TypeAttrs) -> PResult<EnumItem> {
        let (name, generics) = self.type_head()?;
        let braces = self.at(Punct::LBrace);
        let open = self.span();
        let close = if braces { Punct::RBrace } else { Punct::RParen };
        self.expect(if braces { Punct::LBrace } else { Punct::LParen })?;
        let mut variants = Vec::new();
        while !self.at(close) {
            variants.push(self.variant()?);
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        let close_span = self.span();
        self.expect(close)?;
        if braces {
            self.braced_list_error("enum variants", "enum Foo(A, B)", open, close_span);
        }
        Ok(EnumItem { kind: modifiers, name, generics, variants })
    }

    /// One variant of an enum: `Name [= discriminant]`, `Name(T, ..)` or `Name(T name, ..)`.
    fn variant(&mut self) -> PResult<Variant> {
        let attrs = self.outer_attrs()?;
        let lo = self.span().lo;
        let name = self.expect_ident()?;
        let kind = if self.eat(Punct::Eq) {
            VariantKind::Unit { discriminant: Some(Box::new(self.expr()?)) }
        } else if self.at(Punct::LParen) {
            self.variant_payload()?
        } else if self.at(Punct::LBrace) {
            let span = self.span();
            self.error_hint(
                "the fields of a record variant are written in parentheses: `Rect(f32 w, f32 h)`",
                span,
                "replace `{ .. }` by `( .. )` and separate the fields with `,`",
            );
            return Err(Fatal);
        } else {
            VariantKind::Unit { discriminant: None }
        };
        Ok(Variant { id: DUMMY_ID, attrs, name, kind, span: self.span_from(lo) })
    }

    /// Reports the list of `what` (enum variants, error ids) written in braces, the form before D96 and D118, at
    /// both braces; `example` shows the declaration with parentheses.
    fn braced_list_error(&mut self, what: &str, example: &str, open: Span, close: Span) {
        let edits = vec![Edit { span: open, text: "(".into() }, Edit { span: close, text: ")".into() }];
        self.push_error(ParseError {
            notes: vec![format!(
                "the {what} are written like the fields of a struct (`struct Point(u32 x, u32 y)`); braces enclose \
                 blocks and bodies only"
            )],
            labels: vec![(close, "... and this `}` by `)`".into())],
            fixes: vec![Fix { title: "replace `{` by `(` and `}` by `)`".into(), edits }],
            ..ParseError::new(format!("{what} are listed in parentheses: `{example}`"), open)
        });
    }

    /// `( T {, T} [,] )` (a tuple variant) or `( T name [= value] {, ...} [,] )` (a record variant, D68): either
    /// every payload type is followed by a field name or none is. Each may have helper attributes in front (D239).
    fn variant_payload(&mut self) -> PResult<VariantKind> {
        self.delimited(false, |p| p.variant_payload_inner())
    }

    fn variant_payload_inner(&mut self) -> PResult<VariantKind> {
        let lo = self.span().lo;
        self.expect(Punct::LParen)?;
        let mut values = Vec::new();
        let mut fields = Vec::new();
        while !self.at(Punct::RParen) {
            let attrs = self.outer_attrs()?;
            let field_lo = self.span().lo;
            // `pub` is parsed so that the type checker can explain that variant fields have the enum's visibility
            let is_pub = self.eat_kw(Keyword::Pub);
            let ty = self.ty()?;
            if is_pub || self.at_ident() {
                let name = self.expect_ident()?;
                let default = self.default_value(None)?;
                let span = self.span_from(field_lo);
                fields.push(FieldDef { id: DUMMY_ID, attrs, is_pub, ty, name, cond: None, default, span });
            } else {
                values.push(PayloadDef { attrs, ty });
            }
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RParen)?;
        match (values.is_empty(), fields.is_empty()) {
            (_, true) => Ok(VariantKind::Tuple(values)),
            (true, false) => Ok(VariantKind::Record(fields)),
            (false, false) => {
                let span = self.span_from(lo);
                self.error_hint(
                    "either all payload fields of a variant have names or none has",
                    span,
                    "name every field (`Rect(f32 w, f32 h)`) or none (`Rect(f32, f32)`)",
                );
                Err(Fatal)
            }
        }
    }

    /// Whether the parser is at a declaration of an error set, which D228 removed: the word `errset` followed by a
    /// name (`errset` is an ordinary identifier otherwise).
    fn at_removed_errset(&self) -> bool {
        let at_word = matches!(self.peek(), TokenKind::Ident(word) if word == "errset");
        at_word && matches!(self.peek_at(1), TokenKind::Ident(_))
    }

    /// A declaration of an error set (removed by D228), reported with a fix and parsed as what replaces it: an
    /// enumeration `errset E(A, B)` as the enum `@copy enum E(A, B)`, a union `errset U = A | B` as the union enum
    /// `enum U = A | B` (D234), so that checking continues.
    fn removed_errset_item(&mut self, pub_span: Span, is_pub: bool) -> PResult<ItemKind> {
        let keyword = self.bump();
        if !self.nth_is(1, Punct::Eq) {
            let start = if is_pub { pub_span.lo } else { keyword.lo };
            let text = if is_pub { "@copy pub enum" } else { "@copy enum" };
            let edit = Edit { span: Span::new(start, keyword.hi), text: text.into() };
            let name = match self.peek() {
                TokenKind::Ident(name) => name.clone(),
                _ => String::new(),
            };
            let title = format!("declare `{name}` as `{text} {name}(..)`");
            self.removed_errset_error(keyword, Fix { title, edits: vec![edit] });
            let modifiers = TypeAttrs { copy: Some(keyword), ..TypeAttrs::default() };
            return Ok(ItemKind::Enum(self.enum_rest(modifiers)?));
        }
        let name = self.expect_ident()?;
        self.expect(Punct::Eq)?;
        let target = self.union_members()?;
        let edit = Edit { span: keyword, text: "enum".into() };
        let title = format!("declare `{}` as the union enum `enum {} = ..`", name.name, name.name);
        self.removed_errset_error(keyword, Fix { title, edits: vec![edit] });
        self.end_stmt()?;
        Ok(ItemKind::UnionEnum(NamedType { target, name, generics: vec![] }))
    }

    /// Reports the removed declaration of an error set at its keyword, with the fix that rewrites it.
    fn removed_errset_error(&mut self, keyword: Span, fix: Fix) {
        let mut error = ParseError::new("`errset` declarations were removed: declare an enum or a union enum", keyword);
        error.notes.push("errors are ordinary enum values; a union of error sets is a union enum".into());
        error.fixes.push(fix);
        self.push_error(error);
    }

    /// `[mut | sync] T name = value`: a global variable (D75, D244).
    fn global_item(&mut self) -> PResult<StaticItem> {
        // `sync T x`: `sync` before a type is the modifier of the global, not a type qualifier
        let after_mut = usize::from(self.at_kw(Keyword::Mut));
        let modifier = if self.is_sync_word_at(after_mut) && self.type_starts_at(after_mut + 1) {
            DeclModifier::Sync
        } else if after_mut == 1 {
            DeclModifier::Mut
        } else {
            DeclModifier::None
        };
        self.eat_modifier(modifier);
        let ty = self.ty()?;
        self.global_item_rest(modifier, ty)
    }

    /// The part of a global variable after its type: `name [: cond] = value` or `name := value`.
    fn global_item_rest(&mut self, modifier: DeclModifier, ty: Type) -> PResult<StaticItem> {
        let name = self.expect_ident()?;
        let cond = self.condition()?;
        if !self.eat_typed_init(cond.as_deref()) {
            self.expect(Punct::Eq)?;
        }
        let value = self.expr()?;
        self.end_stmt()?;
        Ok(StaticItem { modifier, ty, name, cond, value })
    }

    /// An item starting with a type: a function `T name(..)` or a global variable `T name = value` (or
    /// `T name := value`). The two differ
    /// in the token after the name.
    fn fn_or_global_item(&mut self) -> PResult<ItemKind> {
        let lo = self.span().lo;
        let is_override = self.eat_kw(Keyword::Override);
        let word = self.span();
        let is_unsafe = self.eat_kw(Keyword::Unsafe);
        if is_unsafe {
            self.unsafe_code.push(word);
        }
        let ret = self.ty()?;
        let global_follows = self.nth_is(1, Punct::Eq) || self.nth_is(1, Punct::ColonEq) || self.nth_is(1, Punct::Colon);
        if !is_override && !is_unsafe && matches!(self.peek(), TokenKind::Ident(_)) && global_follows {
            return Ok(ItemKind::Static(self.global_item_rest(DeclModifier::None, ret)?));
        }
        Ok(ItemKind::Fn(self.fn_item_after_ret(lo, is_override, is_unsafe, ret)?))
    }

    /// `trait Tr [generics] [: Super {+ Super}] { members }`
    fn trait_item(&mut self) -> PResult<TraitItem> {
        self.expect_kw(Keyword::Trait)?;
        let name = self.expect_ident()?;
        let generics = if self.at(Punct::LBracket) { self.generic_params()? } else { vec![] };
        let supertraits = if self.eat(Punct::Colon) { self.supertrait_list()? } else { vec![] };
        let items = self.members()?;
        self.reject_constants(&items, "a trait");
        Ok(TraitItem { name, generics, supertraits, items })
    }

    /// `Super {+ Super}` after the `:` of a trait, each a trait with its arguments if it is generic
    /// (`Index[K, V]`).
    fn supertrait_list(&mut self) -> PResult<Vec<SuperTrait>> {
        let mut supers = vec![self.supertrait()?];
        while self.eat(Punct::Plus) {
            supers.push(self.supertrait()?);
        }
        Ok(supers)
    }

    /// One supertrait: `Eq`, `Index[K, V]`.
    fn supertrait(&mut self) -> PResult<SuperTrait> {
        let ty = self.ty()?;
        match ty.kind {
            TypeKind::Path { path, args } => Ok(SuperTrait { path, args, span: ty.span }),
            _ => {
                self.error_hint(
                    "expected a trait name after `:`",
                    ty.span,
                    "name the traits every implementing type must implement: `trait Ranked: Named { .. }`",
                );
                Err(Fatal)
            }
        }
    }

    /// `impl [generics] T { members }` or `impl [generics] Tr for T { members }`.
    ///
    /// `impl [` starts generic parameters if it is followed by an identifier and `,`, `]` or `:`; otherwise it is
    /// an array type (`impl [u8; 4] { }`).
    fn impl_item(&mut self) -> PResult<ImplItem> {
        self.expect_kw(Keyword::Impl)?;
        let legacy = if self.at(Punct::LBracket)
            && matches!(self.peek_at(1), TokenKind::Ident(_))
            && (self.nth_is(2, Punct::Comma) || self.nth_is(2, Punct::RBracket) || self.nth_is(2, Punct::Colon))
            && !self.brackets_end_header()
        {
            let lo = self.span().lo;
            let params = self.generic_params()?;
            Some((self.span_from(lo), params))
        } else {
            None
        };
        let outer = self.header_bounds.replace(Vec::new());
        let header = self.impl_header();
        let header_bounds = std::mem::replace(&mut self.header_bounds, outer).unwrap_or_default();
        let (trait_, trait_args, self_ty) = header?;
        let generics = match legacy {
            Some((span, params)) => {
                self.report_impl_param_list(span, &params, &self_ty);
                params
            }
            None => vec![],
        };
        let items = self.members()?.into_iter().map(|item| self.associated_constant(item)).collect();
        Ok(ImplItem { provided: false, generics, header_bounds, trait_, trait_args, self_ty, items })
    }

    /// An impl member `T NAME = value` as an associated constant (D201): a function without parameters returning
    /// the value, marked `constant`. Other members are returned unchanged; a mutable one (`mut`, `sync`) or one with
    /// a condition is an error.
    fn associated_constant(&mut self, item: Item) -> Item {
        let Item { id, attrs, is_pub, kind: ItemKind::Static(s), span } = item else { return item };
        if s.modifier != DeclModifier::None || s.cond.is_some() {
            self.error_hint(
                "an associated constant cannot be `mut` or `sync` or have a condition",
                span,
                "declare a constant `T NAME = value`, or a global variable outside the impl",
            );
        }
        let sig = FnSig {
            is_override: false,
            is_unsafe: false,
            ret: s.ty,
            receiver: None,
            name: s.name,
            generics: vec![],
            params: vec![],
            error_ty: None,
            ensure: None,
            decreases: None,
            span,
        };
        let body = Block { id: DUMMY_ID, stmts: vec![], span: s.value.span, tail: Some(Box::new(s.value)), arrow: false };
        Item { id, attrs, is_pub, kind: ItemKind::Fn(FnItem { sig, body: Some(body), constant: true }), span }
    }

    /// Reports the members of `what` (a trait or an extern block) that are constants: only impls declare them.
    fn reject_constants(&mut self, items: &[Item], what: &str) {
        for item in items.iter().filter(|i| matches!(i.kind, ItemKind::Static(_))) {
            self.error_hint(
                format!("{what} cannot declare constants or variables"),
                item.span,
                "declare an associated constant in an `impl` block, or a global variable outside",
            );
        }
    }

    /// Whether the brackets at the current token are followed by the `{` of the impl's members, so that they are
    /// the self type (a growable array `impl [T] {`), not a removed parameter list (`impl[T] Stack[T] {`).
    fn brackets_end_header(&self) -> bool {
        let mut depth = 0usize;
        for offset in 0.. {
            match self.peek_at(offset) {
                TokenKind::Punct(Punct::LBracket) => depth += 1,
                TokenKind::Punct(Punct::RBracket) => {
                    depth -= 1;
                    if depth == 0 {
                        return self.nth_is(offset + 1, Punct::LBrace);
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        false
    }

    /// `[Trait[args] for] Type` of an impl header.
    fn impl_header(&mut self) -> PResult<(Option<Path>, Vec<Type>, Type)> {
        let first = self.ty()?;
        if !self.eat_kw(Keyword::For) {
            // a type parameter as the whole self type, with its bounds: `impl T: int` (D202)
            self.element_bound(&first)?;
            return Ok((None, vec![], first));
        }
        let self_ty = self.ty()?;
        match first.kind {
            TypeKind::Path { path, args } => Ok((Some(path), args, self_ty)),
            _ => {
                self.error_hint(
                    "expected a trait name before `for`",
                    first.span,
                    "write `impl Trait for T { .. }`, or `impl T { .. }` for an inherent impl",
                );
                Err(Fatal)
            }
        }
    }

    /// Reports the removed parameter list `impl[T, U: B] ..` (at `span`, the brackets), with a fix that
    /// removes it and writes the bounds at the first occurrence of each parameter in the self type (D122). Without
    /// an occurrence of every parameter there is no mechanical fix.
    fn report_impl_param_list(&mut self, span: Span, params: &[GenericParam], self_ty: &Type) {
        let mut edits = vec![Edit { span, text: String::new() }];
        let mut fixable = true;
        for p in params {
            match first_occurrence(self_ty, &p.name.name) {
                Some(at) if !p.bounds.is_empty() => {
                    let bounds: Vec<String> = p.bounds.iter().map(path_text).collect();
                    edits.push(Edit { span: Span::new(at.hi, at.hi), text: format!(": {}", bounds.join(" + ")) });
                }
                Some(_) => {}
                None => fixable = false,
            }
        }
        let fixes = match fixable {
            true => vec![Fix { title: "remove the list and write the bounds at the parameters".into(), edits }],
            false => vec![],
        };
        self.push_error(ParseError {
            notes: vec![
                "the names in the impl's header that are not types are its type parameters: `impl Stack[T]`".into(),
                "bounds are written where the parameter first occurs: `impl Stack[T: Copy]`".into(),
            ],
            fixes,
            ..ParseError::new("`impl[..]` was removed: an impl introduces its type parameters in its header", span)
        });
    }

    /// `extern "C" { members }`
    fn extern_item(&mut self) -> PResult<ExternItem> {
        self.expect_kw(Keyword::Extern)?;
        let abi = match self.peek() {
            TokenKind::Str(bytes) => String::from_utf8_lossy(bytes).into_owned(),
            _ => return Err(self.unexpected("ABI string")),
        };
        self.bump();
        let items = self.members()?;
        self.reject_constants(&items, "an `extern` block");
        Ok(ExternItem { abi, items })
    }

    // --------------------------------------------------------------------------------------------
    // use and ext
    // --------------------------------------------------------------------------------------------

    /// `[.] a {. b}`; returns (relative, components).
    fn module_path(&mut self) -> PResult<(bool, Vec<Ident>)> {
        let relative = self.eat(Punct::Dot);
        let mut module = vec![self.expect_ident()?];
        while self.eat(Punct::Dot) {
            module.push(self.expect_ident()?);
        }
        Ok((relative, module))
    }

    /// `{attr} {outer ::} name [as alias]`
    fn use_entry(&mut self) -> PResult<UseEntry> {
        let attrs = self.outer_attrs()?;
        let mut name = self.expect_ident()?;
        let mut outer = Vec::new();
        while self.eat(Punct::ColonColon) {
            outer.push(std::mem::replace(&mut name, self.expect_ident()?));
        }
        let alias = if self.eat_kw(Keyword::As) { Some(self.expect_ident()?) } else { None };
        Ok(UseEntry { attrs, outer, name, alias })
    }

    /// `entry` or `{ entry {, entry} [,] }`
    fn use_entries(&mut self) -> PResult<Vec<UseEntry>> {
        if !self.eat(Punct::LBrace) {
            return Ok(vec![self.use_entry()?]);
        }
        let mut entries = Vec::new();
        while !self.at(Punct::RBrace) {
            entries.push(self.use_entry()?);
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RBrace)?;
        Ok(entries)
    }

    /// Whether a module path starts at the current token: `.name` or `root.name` (a type is never followed by `.`).
    fn at_module_path(&self) -> bool {
        self.at(Punct::Dot) || (self.at_ident() && self.nth_is(1, Punct::Dot))
    }

    /// `use P [as n];`, `use P::*;`, `use P::x [as y];`, `use P::{ ... };`, or a type alias `use <type> as N[..];`
    fn use_item(&mut self) -> PResult<ItemKind> {
        self.expect_kw(Keyword::Use)?;
        if !self.at_module_path() {
            let named = self.named_type("use")?;
            self.end_stmt()?;
            return Ok(ItemKind::Alias(named));
        }
        let (relative, module) = self.module_path()?;
        let tree = if self.eat_kw(Keyword::As) {
            UseTree::Module { alias: Some(self.expect_ident()?) }
        } else if self.eat(Punct::ColonColon) {
            if self.eat(Punct::Star) { UseTree::Glob } else { UseTree::Items(self.use_entries()?) }
        } else {
            UseTree::Module { alias: None }
        };
        self.end_stmt()?;
        Ok(ItemKind::Use(UseItem { relative, module, tree }))
    }

    /// `<type> as Name [ [params] ]` of a `use` or `ext` item (after `keyword`).
    fn named_type(&mut self, keyword: &str) -> PResult<NamedType> {
        let target = self.ty()?;
        if !self.eat_kw(Keyword::As) {
            let mut error = ParseError::new(format!("expected `as` and a name after the type of `{keyword}`"), self.span());
            error.labels.push((target.span, "this is read as a type, since it is not a module path".into()));
            error.notes.push("module paths start with `.`, `src.` or `std.`; anything else is a type".into());
            error.notes.push(format!("hint: name the type with `{keyword} <type> as Name`, or write a module path"));
            self.push_error(error);
            return Err(Fatal);
        }
        let name = self.expect_ident()?;
        let generics = if self.at(Punct::LBracket) { self.generic_params()? } else { vec![] };
        Ok(NamedType { target, name, generics })
    }

    /// Whether the parser is at the keyword `extend`, renamed to `ext` (D150): the word `extend` followed by the
    /// start of a module path, of an `as` entry or of a type that is not a name (types are named in `CamelCase`, so
    /// no item starts like that otherwise).
    fn at_old_extend(&self) -> bool {
        if !matches!(self.peek(), TokenKind::Ident(word) if word == "extend") {
            return false;
        }
        match self.peek_at(1) {
            TokenKind::Punct(Punct::Dot | Punct::LBracket | Punct::Star | Punct::And | Punct::Hash | Punct::Question) => {
                true
            }
            TokenKind::Ident(_) => self.nth_is_kw(2, Keyword::As) || self.nth_is(2, Punct::Dot),
            _ => false,
        }
    }

    /// Reports and skips the old keyword `extend` (see [`Self::at_old_extend`]) with a fix that renames it.
    fn old_extend(&mut self) {
        let span = self.bump();
        let fix = Fix { title: "write `ext`".into(), edits: vec![Edit { span, text: "ext".into() }] };
        let mut error = ParseError::new("the keyword `extend` is spelled `ext`", span);
        error.notes.push("`extend` was renamed to `ext`; the meaning of the item is unchanged".into());
        error.notes.push("hint: write `ext` instead of `extend`".into());
        error.fixes.push(fix);
        self.push_error(error);
    }

    /// `ext P::entry;`, `ext P::{ entries };`, `ext <type> as Name[..];` (after the keyword)
    fn ext_item(&mut self) -> PResult<ExtItem> {
        let item = if self.at_module_path() {
            let (relative, module) = self.module_path()?;
            self.expect(Punct::ColonColon)?;
            let entries = self.use_entries()?;
            ExtItem::Entries { relative, module, entries }
        } else {
            ExtItem::Type(self.named_type("ext")?)
        };
        self.end_stmt()?;
        Ok(item)
    }
}

/// The span of the first plain name `name` inside the type arguments of `ty` (where an impl header declares its type
/// parameters, D122).
fn first_occurrence(ty: &Type, name: &str) -> Option<Span> {
    match &ty.kind {
        // the elements of a tuple type are like type arguments: `impl Show for (A, B)`
        TypeKind::Path { args: types, .. } | TypeKind::Tuple { elems: types, .. } => {
            types.iter().find_map(|t| first_occurrence_in(t, name))
        }
        _ => None,
    }
}

/// [`first_occurrence`] for a type nested in type arguments: every plain name counts.
fn first_occurrence_in(ty: &Type, name: &str) -> Option<Span> {
    match &ty.kind {
        TypeKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 && path.segments[0].name == name => {
            Some(ty.span)
        }
        TypeKind::Path { args: types, .. } | TypeKind::Tuple { elems: types, .. } => {
            types.iter().find_map(|t| first_occurrence_in(t, name))
        }
        TypeKind::Array { elem: t, .. }
        | TypeKind::Optional(t)
        | TypeKind::Owner { target: t, .. }
        | TypeKind::Buffer(t)
        | TypeKind::Link { target: t, .. }
        | TypeKind::Slice { elem: t, .. }
        | TypeKind::Sync(t)
        | TypeKind::Raw { target: t, .. } => first_occurrence_in(t, name),
        TypeKind::Fn { ret, params, .. } => {
            std::iter::once(&**ret).chain(params.iter().map(|p| &p.ty)).find_map(|t| first_occurrence_in(t, name))
        }
        TypeKind::SetOp { lhs, rhs, .. } => first_occurrence_in(lhs, name).or_else(|| first_occurrence_in(rhs, name)),
        TypeKind::SelfType | TypeKind::Const(_) | TypeKind::InferredErrors => None,
    }
}

/// The source form of a path (`a::B`).
fn path_text(p: &Path) -> String {
    p.segments.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join("::")
}

/// The record of a helper attribute declaration `item` (D239): `attr(field) for Parser arg(?char short)` declares the
/// struct `arg(pub ?char short)` too, the type of `f.attr[arg]` in the generator. It is located at the declaration.
fn attr_record(item: &Item) -> Option<Item> {
    let ItemKind::Attr(decl) = &item.kind else { return None };
    let field = |p: &AttrParam| FieldDef {
        id: DUMMY_ID,
        attrs: Vec::new(),
        is_pub: true,
        ty: p.ty.clone(),
        name: p.name.clone(),
        cond: None,
        default: None,
        span: p.span,
    };
    let record = StructItem {
        kind: TypeAttrs::default(),
        name: decl.name.clone(),
        generics: Vec::new(),
        fields: decl.params.iter().map(field).collect(),
        opaque: false,
    };
    Some(Item { id: DUMMY_ID, attrs: Vec::new(), is_pub: item.is_pub, kind: ItemKind::Struct(record), span: item.span })
}
