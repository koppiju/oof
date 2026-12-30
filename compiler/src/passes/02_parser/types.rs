//! Types (`types/index.md`).

use super::{PResult, ParseError, Parser, Snapshot};

/// The error for `char[]`.
const TRAILING_BRACKETS: &str = "`[]` after a type: array types are written with the brackets first";
use crate::datastructures::ir::ast::{FnTypeParam, GenericParam, Ident, Path, SetOp, Type, TypeKind};
use crate::passes::lexer::{Keyword, Punct, TokenKind};
use crate::datastructures::capabilities::Capability;
use crate::datastructures::span::Span;

use crate::datastructures::types::ty::PRIMITIVE_TYPE_NAMES;


impl Parser {
    /// True if the current token can start a type.
    pub(super) fn at_type_start(&self) -> bool {
        match self.peek() {
            TokenKind::Ident(_) => true,
            TokenKind::Keyword(Keyword::SelfType | Keyword::Fn) => true,
            TokenKind::Keyword(Keyword::Unsafe) => self.nth_is_kw(1, Keyword::Fn),
            TokenKind::Punct(Punct::At) => self.at_fn_caps(0),
            TokenKind::Punct(
                Punct::Question
                | Punct::Star
                | Punct::And
                | Punct::AndAnd
                | Punct::Hash
                | Punct::LBracket
                | Punct::LParen,
            ) => true,
            _ => false,
        }
    }

    /// A type, including the enum set operators `A | B` and `A & B` (D228; `&` binds tighter). The operands are
    /// unary types: `?A | B` is `(?A) | B`.
    pub(super) fn ty(&mut self) -> PResult<Type> {
        let lo = self.span().lo;
        let mut ty = self.intersection_ty()?;
        while self.at_set_operator(Punct::Or) {
            self.bump();
            let rhs = self.intersection_ty()?;
            ty = set_op(SetOp::Union, ty, rhs, self.span_from(lo));
        }
        Ok(ty)
    }

    /// `A { & A }`
    fn intersection_ty(&mut self) -> PResult<Type> {
        let lo = self.span().lo;
        let mut ty = self.unary_ty()?;
        while self.at_set_operator(Punct::And) {
            self.bump();
            let rhs = self.unary_ty()?;
            ty = set_op(SetOp::Intersection, ty, rhs, self.span_from(lo));
        }
        Ok(ty)
    }

    /// Whether the set operator `op` follows a type: the operator and then the start of a type (a name, a type in
    /// parentheses, or a growable array or array type `[T]` as a member of an error union, D249).
    fn at_set_operator(&self, op: Punct) -> bool {
        self.at(op)
            && matches!(self.peek_at(1), TokenKind::Ident(_) | TokenKind::Punct(Punct::LParen | Punct::LBracket))
    }

    /// A type without set operators at its top level: the operand of a set operator, the target of a prefix
    /// (`?T`, `*T`, `&T`, `#T`) and the type after `as` (`x as u8 | y` is an arithmetic expression; a set type is
    /// written in parentheses there, `x as (A | B)`).
    pub(super) fn unary_ty(&mut self) -> PResult<Type> {
        self.type_nesting += 1;
        let ty = self.nested(|p| p.ty_inner());
        self.type_nesting -= 1;
        let ty = ty?;
        // `[` on the next line starts a statement (`x as f64` NL `[]u8 b = ..`)
        let brackets_follow = self.at(Punct::LBracket) && self.nth_is(1, Punct::RBracket) && !self.at_line_break();
        if self.type_nesting == 0 && brackets_follow {
            self.trailing_brackets(&ty);
        }
        Ok(ty)
    }

    fn ty_inner(&mut self) -> PResult<Type> {
        let lo = self.span().lo;
        let kind = match self.peek().clone() {
            TokenKind::Punct(Punct::Question) => {
                self.bump();
                let payload = self.unary_ty()?;
                self.element_bound(&payload)?;
                TypeKind::Optional(Box::new(payload))
            }
            TokenKind::Punct(Punct::Star) => {
                self.bump();
                let (mutable, target) = self.pointee()?;
                if let TypeKind::Buffer(_) = target.kind {
                    let span = self.span_from(lo);
                    self.error_hint(
                        "a growable array is written `[T]` (it owns its elements without `*`)",
                        span,
                        "remove the `*`",
                    );
                }
                TypeKind::Owner { mutable, target: Box::new(target) }
            }
            TokenKind::Punct(Punct::And) => {
                self.bump();
                self.link_type()?
            }
            TokenKind::Punct(Punct::AndAnd) => {
                // `&&T` is `&(&T)`
                self.bump();
                let inner_lo = lo + 1;
                let inner = self.link_type()?;
                let inner = Type { kind: inner, span: self.span_from(inner_lo) };
                TypeKind::Link { mutable: false, target: Box::new(inner) }
            }
            TokenKind::Ident(_) if self.at_sync_qualifier() => {
                self.eat_sync_word("sync");
                TypeKind::Sync(Box::new(self.unary_ty()?))
            }
            TokenKind::Punct(Punct::Hash) => {
                self.bump();
                let own = self.at_own_modifier();
                if own {
                    self.bump();
                }
                let mutable = self.eat_kw(Keyword::Mut);
                if own && mutable {
                    let span = self.span_from(lo);
                    self.error_hint(
                        "an owning raw pointer is always mutable: write `#own T`",
                        span,
                        "remove `mut`; the addresses derived from `#own T` are `#mut T`",
                    );
                }
                TypeKind::Raw { mutable, own, target: Box::new(self.unary_ty()?) }
            }
            TokenKind::Punct(Punct::LBracket) => self.bracketed()?,
            TokenKind::Punct(Punct::LParen) => match self.delimited(false, |p| p.parenthesized())? {
                // `(T)` is `T` itself
                Parenthesized::One(ty) => return Ok(ty),
                Parenthesized::Tuple(elems) => TypeKind::Tuple(elems),
            },
            TokenKind::Keyword(Keyword::Struct | Keyword::Class | Keyword::Enum) => return self.misplaced_type_declaration(),
            TokenKind::Punct(Punct::At) | TokenKind::Keyword(Keyword::Unsafe | Keyword::Fn) => self.fn_type()?,
            TokenKind::Keyword(Keyword::SelfType) if !self.nth_is(1, Punct::ColonColon) => {
                self.bump();
                TypeKind::SelfType
            }
            TokenKind::Ident(_) | TokenKind::Keyword(Keyword::SelfType) => {
                let mut path = self.path()?;
                // `T[]` is no list of type arguments: `ty` reports the brackets after the whole type; `[` on the next
                // line starts a statement
                let args = match self.at(Punct::LBracket) && !self.nth_is(1, Punct::RBracket) && !self.at_line_break() {
                    true => self.type_list(Punct::LBracket, Punct::RBracket)?,
                    false => vec![],
                };
                // `Tree[u32]::Node`: a type declared inside a generic struct has the arguments of that struct
                while !args.is_empty() && self.at(Punct::ColonColon) && matches!(self.peek_at(1), TokenKind::Ident(_)) {
                    self.bump();
                    path.segments.push(self.expect_ident()?);
                    path.span = self.span_from(path.span.lo);
                }
                TypeKind::Path { path, args }
            }
            _ => return Err(self.unexpected("type")),
        };
        Ok(Type { kind, span: self.span_from(lo) })
    }

    /// Whether the type parsed since `s` is complete: its only errors are `[]` after a type, which the parser skips
    /// (so that `char[] x = ..` is still recognized as a declaration).
    pub(super) fn type_parsed_since(&self, s: Snapshot) -> bool {
        self.errors_since(s).iter().all(|e| e.msg == TRAILING_BRACKETS)
    }

    /// Reports and skips `[]` after the type `elem` (`char[] x`, as in C or Java): the brackets of array types come
    /// first in oof.
    fn trailing_brackets(&mut self, elem: &Type) {
        let elem_text = type_text(elem);
        let brackets_lo = self.span().lo;
        self.bump();
        self.bump();
        let mut error = ParseError::new(TRAILING_BRACKETS, self.span_from(brackets_lo));
        error.labels.push((elem.span, format!("the element type `{elem_text}`")));
        error.notes.push(format!(
            "an array of `{elem_text}` is written `[{elem_text}; N]` (N elements), a growable array `[{elem_text}]` \
             and a slice `[]{elem_text}`"
        ));
        error.notes.push(format!("hint: write `[{elem_text}; N]` with the number of elements, or `[{elem_text}]`"));
        self.push_error(error);
    }

    /// After `#`: `own` is the modifier of an owning raw pointer (`#own T`, D128) if a type follows; otherwise it is
    /// an ordinary type name.
    fn at_own_modifier(&self) -> bool {
        matches!(self.peek(), TokenKind::Ident(name) if name == "own")
            && (self.type_starts_at(1) || self.nth_is_kw(1, Keyword::Mut))
    }

    /// Whether the token `offset` tokens ahead can start a type (after a contextual modifier).
    pub(super) fn type_starts_at(&self, offset: usize) -> bool {
        use crate::passes::lexer::Punct as P;
        matches!(
            self.peek_at(offset),
            TokenKind::Ident(_)
                | TokenKind::Keyword(Keyword::SelfType | Keyword::Fn | Keyword::Unsafe)
                | TokenKind::Punct(P::Question | P::Star | P::And | P::AndAnd | P::Hash | P::LBracket | P::LParen)
        ) || self.at_fn_caps(offset)
    }

    /// After `&`: `[mut] [sync] T`.
    fn link_type(&mut self) -> PResult<TypeKind> {
        let (mutable, target) = self.pointee()?;
        Ok(TypeKind::Link { mutable, target: Box::new(target) })
    }

    /// The types written with brackets: a slice `[]T` / `[]mut T`, a growable array `[T]`, an array `[T; N]`.
    fn bracketed(&mut self) -> PResult<TypeKind> {
        if self.nth_is(1, Punct::RBracket) {
            self.bump();
            self.bump();
            let mutable = self.eat_kw(Keyword::Mut);
            let elem = self.ty()?;
            self.element_bound(&elem)?;
            return Ok(TypeKind::Slice { mutable, elem: Box::new(elem) });
        }
        self.delimited(false, |p| p.bracketed_inner())
    }

    /// In an impl header, `: Bound {+ Bound}` after the element type of a sequence type or the payload of an optional:
    /// the bounds of the type parameter it names (`impl []T: Eq`, `impl [T: Copy]`, D202; `impl Eq for ?T: Eq`).
    pub(super) fn element_bound(&mut self, elem: &Type) -> PResult<()> {
        if self.header_bounds.is_some() && self.at(Punct::Colon) {
            self.header_bound(elem)?;
        }
        Ok(())
    }

    fn bracketed_inner(&mut self) -> PResult<TypeKind> {
        self.expect(Punct::LBracket)?;
        let elem = self.ty()?;
        self.element_bound(&elem)?;
        let elem = Box::new(elem);
        if self.eat(Punct::Semi) {
            let len = Box::new(self.expr()?);
            self.expect(Punct::RBracket)?;
            Ok(TypeKind::Array { elem, len })
        } else {
            self.expect(Punct::RBracket)?;
            Ok(TypeKind::Buffer(elem))
        }
    }

    /// `( T )` or a tuple type `( T, T {, T} [,] )` (D153).
    fn parenthesized(&mut self) -> PResult<Parenthesized> {
        let open = self.expect(Punct::LParen)?;
        if self.at(Punct::RParen) {
            let span = Span::new(open.lo, self.bump().hi);
            self.error_hint(
                "`()` is not a type: the type without values is `u0`",
                span,
                "write `u0`; a tuple type has at least two elements, `(A, B)`",
            );
            return Ok(Parenthesized::One(u0_at(span)));
        }
        let mut elems = vec![self.ty()?];
        while self.eat(Punct::Comma) && !self.at(Punct::RParen) {
            elems.push(self.ty()?);
        }
        self.expect(Punct::RParen)?;
        Ok(match elems.len() {
            1 => Parenthesized::One(elems.pop().expect("one element")),
            _ => Parenthesized::Tuple(elems),
        })
    }

    /// Whether capability qualifiers of a function type start `offset` tokens ahead (D170): one or more `@name`
    /// with the name of a capability, followed by `fn` or `unsafe fn`. Before an item, such attributes qualify the
    /// function type the item starts with, not the item: `@nowait fn u0 (u8) handler = f` declares a global of
    /// type `@nowait fn u0 (u8)`.
    pub(super) fn at_fn_caps(&self, mut offset: usize) -> bool {
        let mut any = false;
        while self.nth_is(offset, Punct::At) {
            if !matches!(self.peek_at(offset + 1), TokenKind::Ident(name) if Capability::from_name(name).is_some()) {
                return false;
            }
            offset += 2;
            any = true;
        }
        let unsafe_fn = self.nth_is_kw(offset, Keyword::Unsafe) && self.nth_is_kw(offset + 1, Keyword::Fn);
        any && (self.nth_is_kw(offset, Keyword::Fn) || unsafe_fn)
    }

    /// `{@cap} [unsafe] fn [R] ( [T {, T}] ) [!E {| E}]`; an omitted return type is `u0` (with an empty span after
    /// `fn`). A tuple return type is written before the parameters: `fn (u32, u1) (u32)`.
    fn fn_type(&mut self) -> PResult<TypeKind> {
        let mut caps = Vec::new();
        while self.eat(Punct::At) {
            let name = self.expect_ident()?;
            if Capability::from_name(&name.name).is_some() {
                caps.push(name);
            } else {
                let msg = format!("`@{}` is not a capability of function types", name.name);
                self.error_hint(&msg, name.span, "a function type takes `@nowait`, `@nopanic`, `@noalloc` and `@pure`");
            }
        }
        let is_unsafe = self.eat_kw(Keyword::Unsafe);
        let fn_span = self.expect_kw(Keyword::Fn)?;
        let omitted = self.at(Punct::LParen) && !self.nth_is(self.closing_paren_offset() + 1, Punct::LParen);
        let ret = if omitted { implicit_u0(fn_span.hi) } else { self.ty()? };
        let params = self.delimited(false, |p| p.fn_type_params())?;
        let error_ty = if self.eat(Punct::Bang) { Some(Box::new(self.error_type()?)) } else { None };
        Ok(TypeKind::Fn { caps, is_unsafe, ret: Box::new(ret), params, error_ty })
    }

    /// `( [T [name [: cond]] {, T [name [: cond]]} [,]] )`: the parameters of a function type.
    fn fn_type_params(&mut self) -> PResult<Vec<FnTypeParam>> {
        self.expect(Punct::LParen)?;
        let mut params = Vec::new();
        while !self.at(Punct::RParen) {
            let ty = self.ty()?;
            let name = if self.at_ident() { Some(self.expect_ident()?) } else { None };
            let cond = if name.is_some() { self.condition()? } else { None };
            self.reject_default_value(
                "a function type",
                "a call through a function pointer passes every argument: the pointer can lead to any function of its \
                 type, and each of them may have other default values or none",
            )?;
            params.push(FnTypeParam { ty, name, cond });
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RParen)?;
        Ok(params)
    }

    /// The offset of the `)` that closes the `(` at the current position (the offset of `Eof` if there is none).
    pub(super) fn closing_paren_offset(&self) -> usize {
        let mut depth = 0usize;
        for offset in 0.. {
            match self.peek_at(offset) {
                TokenKind::Punct(Punct::LParen) => depth += 1,
                TokenKind::Punct(Punct::RParen) => {
                    depth -= 1;
                    if depth == 0 {
                        return offset;
                    }
                }
                TokenKind::Eof => return offset,
                _ => {}
            }
        }
        unreachable!("the token stream ends with `Eof`")
    }

    /// `open [T {, T} [,]] close`
    pub(super) fn type_list(&mut self, open: Punct, close: Punct) -> PResult<Vec<Type>> {
        self.delimited(false, |p| p.type_list_inner(open, close))
    }

    fn type_list_inner(&mut self, open: Punct, close: Punct) -> PResult<Vec<Type>> {
        self.expect(open)?;
        let mut types = Vec::new();
        while !self.at(close) {
            let ty = if self.at_const_arg() { self.const_arg()? } else { self.ty()? };
            if self.header_bounds.is_some() && self.at(Punct::Colon) {
                self.header_bound(&ty)?;
            }
            types.push(ty);
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(close)?;
        Ok(types)
    }

    /// Whether a value given for a const parameter (D164) starts here: a literal, a negation, or a name followed by an
    /// arithmetic operator (`N + 1`) or by `(` (a call evaluated at compile time, D238). A plain name is parsed as a type; the type checker decides what it denotes.
    fn at_const_arg(&self) -> bool {
        match self.peek() {
            TokenKind::Int { .. } | TokenKind::Char(_) | TokenKind::Punct(Punct::Minus) => true,
            TokenKind::Keyword(Keyword::True | Keyword::False) => true,
            // `N + 1`, or a call evaluated at compile time (`size(2)`, D238)
            TokenKind::Ident(_) => matches!(
                self.peek_at(1),
                TokenKind::Punct(
                    Punct::Plus | Punct::Minus | Punct::Star | Punct::Slash | Punct::Percent | Punct::LParen
                )
            ),
            _ => false,
        }
    }

    /// A value given for a const parameter: an expression, which must have the form of one.
    fn const_arg(&mut self) -> PResult<Type> {
        let e = self.expr()?;
        if !e.is_const_arg() {
            self.error_hint(
                "a value given for a const parameter must be a literal, arithmetic of constants and const parameters, or a \
                 call with constant arguments",
                e.span,
                "write a literal (`3`), or an expression like `N + 1`",
            );
        }
        Ok(Type { span: e.span, kind: TypeKind::Const(Box::new(e)) })
    }

    /// `: Bound {+ Bound}` after the type argument `ty` in an impl header (D122): the bounds of the type parameter
    /// `ty` names. Recorded in `header_bounds`; `ty` must be a plain name.
    pub(super) fn header_bound(&mut self, ty: &Type) -> PResult<()> {
        let colon = self.bump();
        let mut bounds = vec![self.path()?];
        while self.eat(Punct::Plus) {
            bounds.push(self.path()?);
        }
        match &ty.kind {
            TypeKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
                let name = path.segments[0].clone();
                self.header_bounds.get_or_insert_default().push(GenericParam::ty(name, bounds));
            }
            _ => self.error_hint(
                "bounds can only be written after the name of a type parameter",
                Span::new(ty.span.lo, colon.hi),
                "write the bounds at a plain parameter name: `impl Box[T: Eq]`",
            ),
        }
        Ok(())
    }

    /// `ident {:: ident}`; the first segment may be `Self` or `context` (`thread::cancelled()`), a later one the
    /// keyword `unreachable` (`hint::unreachable()`, see [`Parser::expect_name`]). Stops before `::` that is not
    /// followed by an identifier.
    pub(super) fn path(&mut self) -> PResult<Path> {
        let lo = self.span().lo;
        let first = if self.at_kw(Keyword::SelfType) {
            let span = self.bump();
            Ident { name: "Self".to_string(), span }
        } else if self.at_kw(Keyword::Context) && self.nth_is(1, Punct::ColonColon) {
            let span = self.bump();
            Ident { name: "context".to_string(), span }
        } else {
            self.expect_ident()?
        };
        let mut segments = vec![first];
        while self.at(Punct::ColonColon) && matches!(self.peek_at(1), TokenKind::Ident(_) | TokenKind::Keyword(Keyword::Unreachable)) {
            self.bump();
            segments.push(self.expect_name()?);
        }
        Ok(Path { segments, span: self.span_from(lo) })
    }

    /// The error type after `!` of a function or function type: a type, usually an enum or an enum set type
    /// (`!E`, `!A | B`); a bare `!` (no type follows) is an inferred error set (D249), spanning the `!`.
    pub(super) fn error_type(&mut self) -> PResult<Type> {
        if self.at_type_start() {
            return self.ty();
        }
        let hi = self.prev_hi();
        Ok(Type { kind: TypeKind::InferredErrors, span: Span::new(hi.saturating_sub(1), hi) })
    }
}

/// The type `u0`, used where the return type is omitted.
pub(super) fn implicit_u0(at: usize) -> Type {
    u0_at(Span::new(at, at))
}

/// The type `u0` at `span`.
fn u0_at(span: Span) -> Type {
    let path = Path { segments: vec![Ident { name: "u0".to_string(), span }], span };
    Type { kind: TypeKind::Path { path, args: vec![] }, span }
}

/// The rule that decides `new [T]` (empty growable array) against `new [e]` (list literal), see `expr.rs`.
/// A type "looks like a type" if it could not reasonably be an expression: its innermost named type is a primitive
/// type, `Self`, a path whose last segment starts with an upper-case letter, or a path with type arguments;
/// function types always qualify. Sigils (`*`, `&`, `?`, `#`) and array brackets are looked through.
pub fn looks_like_type(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Path { path, args } => {
            if !args.is_empty() {
                return true;
            }
            let last = &path.segments[path.segments.len() - 1].name;
            (path.segments.len() == 1 && PRIMITIVE_TYPE_NAMES.contains(&last.as_str()))
                || last.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        }
        TypeKind::SelfType | TypeKind::Fn { .. } => true,
        TypeKind::Array { elem, .. } => looks_like_type(elem),
        TypeKind::Optional(t)
        | TypeKind::Owner { target: t, .. }
        | TypeKind::Buffer(t)
        | TypeKind::Sync(t) => looks_like_type(t),
        TypeKind::Link { target, .. } | TypeKind::Raw { target, .. } => looks_like_type(target),
        TypeKind::Slice { elem, .. } => looks_like_type(elem),
        TypeKind::Tuple(elems) => elems.iter().all(looks_like_type),
        TypeKind::SetOp { lhs, rhs, .. } => looks_like_type(lhs) && looks_like_type(rhs),
        TypeKind::Const(_) => false,
        TypeKind::InferredErrors => false,
    }
}

/// The set type `lhs op rhs` spanning `span`.
pub(super) fn set_op(op: SetOp, lhs: Type, rhs: Type, span: Span) -> Type {
    Type { kind: TypeKind::SetOp { op, lhs: Box::new(lhs), rhs: Box::new(rhs) }, span }
}

/// A type in parentheses: one type, or the elements of a tuple type.
enum Parenthesized {
    One(Type),
    Tuple(Vec<Type>),
}


/// `ty` in source syntax, for messages (array lengths and function types are abbreviated).
pub(super) fn type_text(ty: &Type) -> String {
    let m = |mutable: bool| if mutable { "mut " } else { "" };
    match &ty.kind {
        TypeKind::Path { path, args } => {
            let names: Vec<&str> = path.segments.iter().map(|s| s.name.as_str()).collect();
            let args: Vec<String> = args.iter().map(type_text).collect();
            match args.is_empty() {
                true => names.join("::"),
                false => format!("{}[{}]", names.join("::"), args.join(", ")),
            }
        }
        TypeKind::SelfType => "Self".into(),
        TypeKind::Optional(t) => format!("?{}", type_text(t)),
        TypeKind::Owner { mutable, target } => format!("*{}{}", m(*mutable), type_text(target)),
        TypeKind::Link { mutable, target } => format!("&{}{}", m(*mutable), type_text(target)),
        TypeKind::Raw { mutable, own, target } => {
            format!("#{}{}{}", if *own { "own " } else { "" }, m(*mutable), type_text(target))
        }
        TypeKind::Slice { mutable, elem } => format!("[]{}{}", m(*mutable), type_text(elem)),
        TypeKind::Array { elem, .. } => format!("[{}; ..]", type_text(elem)),
        TypeKind::Buffer(t) => format!("[{}]", type_text(t)),
        TypeKind::Sync(t) => format!("sync {}", type_text(t)),
        TypeKind::Tuple(elems) => format!("({})", elems.iter().map(type_text).collect::<Vec<_>>().join(", ")),
        TypeKind::Fn { .. } => "fn ..".into(),
        TypeKind::SetOp { op, lhs, rhs } => format!("{} {} {}", type_text(lhs), op.symbol(), type_text(rhs)),
        TypeKind::Const(_) => "..".into(),
        TypeKind::InferredErrors => String::new(),
    }
}
