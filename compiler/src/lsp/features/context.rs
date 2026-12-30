//! What surrounds a position in a file, for completion and signature help, which are asked for in half-written code:
//! the text just before the position ([`Trigger`]), the checked body the position lies in ([`BodyAt`]) with the
//! locals visible there, and the types of expressions in it.
//!
//! The parser recovers at statement and item boundaries, so the body being written is usually type-checked up to
//! the statement at the position. Where the text at the position did not make it into the typed HIR (a statement
//! the parser dropped), receivers are resolved from their text instead: a chain of names `a.b.c` starting with a
//! visible local, or a literal (`"text".`, `'c'.`, `5u8.`).

use std::collections::HashMap;

use crate::datastructures::ir::ast::{self, ItemKind};
use crate::datastructures::ir::hir::{self, ExprId, LocalId, PatId};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::lexer::{FPart, Keyword, Token, TokenKind, lex};
use crate::passes::mir_build::TyCx;
use crate::passes::type_checker::QueryReceiver;

use super::FileView;

/// What the text before a position asks to be completed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Trigger<'s> {
    /// a member after `receiver.`; the receiver ends at `dot`
    Member { dot: usize },
    /// a function after `receiver->` (D101); the receiver ends at `arrow`
    Move { arrow: usize },
    /// an item of the path `a::b::` (its segments)
    Path(Vec<&'s str>),
    /// a name in scope; `statement`: at the start of a statement or item
    Name { statement: bool },
}

/// Whether `c` can be part of a name (names are ASCII).
pub(super) fn is_name_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

/// The start of the name that ends at `offset` (`offset` itself if there is none).
pub(super) fn name_start(source: &str, offset: usize) -> usize {
    source[..offset].trim_end_matches(is_name_char).len()
}

/// `source[..offset]` without the blanks at its end (line breaks included).
fn trimmed(source: &str, offset: usize) -> &str {
    source[..offset].trim_end()
}

/// What the text before `offset` asks to be completed: the name being written starts at the returned offset.
/// `None` inside a line comment.
pub(super) fn trigger(source: &str, offset: usize) -> Option<(usize, Trigger<'_>)> {
    let line_start = source[..offset].rfind('\n').map_or(0, |i| i + 1);
    if source[line_start..offset].contains("//") {
        return None;
    }
    let start = name_start(source, offset);
    let before = trimmed(source, start);
    let trigger = if let Some(receiver) = before.strip_suffix('.').filter(|r| !r.ends_with('.')) {
        Trigger::Member { dot: receiver.trim_end().len() }
    } else if let Some(receiver) = before.strip_suffix("->") {
        Trigger::Move { arrow: receiver.trim_end().len() }
    } else if before.ends_with("::") {
        Trigger::Path(path_before(source, before.len()))
    } else {
        let new_line = source[before.len()..start].contains('\n');
        let statement = before.is_empty() || before.ends_with(['{', '}', ';']) || new_line;
        Trigger::Name { statement }
    };
    Some((start, trigger))
}

/// `text` without the type arguments `[..]` at its end.
fn without_type_args(text: &str) -> &str {
    if !text.ends_with(']') {
        return text;
    }
    let mut depth = 0;
    let open = text.rfind(|c: char| {
        depth += i32::from(c == ']') - i32::from(c == '[');
        depth == 0
    });
    open.map_or(text, |i| text[..i].trim_end())
}

/// The segments of the path `a::b::` that ends at `end` (just after its last `::`), without type arguments
/// (`Tree[u32]::`).
fn path_before(source: &str, mut end: usize) -> Vec<&str> {
    let mut segments = Vec::new();
    while source[..end].ends_with("::") {
        let name_end = without_type_args(trimmed(source, end - 2)).len();
        let start = name_start(source, name_end);
        if start == name_end {
            break;
        }
        segments.push(&source[start..name_end]);
        end = trimmed(source, start).len();
    }
    segments.reverse();
    segments
}

/// The chain of names `a.b.c` that ends at `end`, if the text there is one.
pub(super) fn name_chain(source: &str, end: usize) -> Vec<&str> {
    name_spans(source, end).into_iter().map(|s| &source[s.lo..s.hi]).collect()
}

/// The spans of the names of the chain `a.b.c` that ends at `end`, if the text there is one.
fn name_spans(source: &str, end: usize) -> Vec<Span> {
    let mut names = Vec::new();
    let mut end = end;
    loop {
        let start = name_start(source, end);
        if start == end {
            return Vec::new();
        }
        names.push(Span::new(start, end));
        match trimmed(source, start).strip_suffix('.') {
            Some(rest) if !rest.ends_with('.') => end = rest.trim_end().len(),
            _ => break,
        }
    }
    names.reverse();
    names
}

/// Whether `offset` lies in the content of a string or f-string of `source`, where text is written and not code. The
/// holes of f-strings hold code.
pub(super) fn is_in_text(source: &str, offset: usize) -> bool {
    in_text(&lex(source).0, source, offset)
}

fn in_text(tokens: &[Token], source: &str, offset: usize) -> bool {
    let Some(token) = tokens.iter().find(|t| t.loc.lo < offset && offset <= t.loc.hi) else { return false };
    let written = &source[token.loc.lo..token.loc.hi];
    match &token.kind {
        TokenKind::Str(_) => offset < token.loc.hi,
        TokenKind::FStr(parts) => {
            let hole = parts.iter().find_map(|part| match part {
                FPart::Hole(hole) if hole.span.lo < offset && offset < hole.span.hi => Some(hole),
                _ => None,
            });
            offset < token.loc.hi && hole.is_none_or(|hole| in_text(&hole.tokens, source, offset))
        }
        // a text that is not closed yet, or with an error; where the holes of an f-string end is not known then
        TokenKind::Error => {
            let opening = written.trim_start_matches('r').trim_start_matches('#');
            let is_closed = written.len() > 1 && written.trim_end_matches('#').ends_with('"');
            opening.starts_with('"') && (offset < token.loc.hi || !is_closed)
        }
        _ => false,
    }
}

/// The literal that ends at `end`, read from the tokens of its line (`"text"`, `'c'`, `5u8`, `1.5`, `true`) or, for a
/// text over several lines, from those of the source up to there.
pub(super) fn literal_before(source: &str, end: usize) -> Option<ast::Lit> {
    let line_start = match source[..end].trim_end_matches('#').ends_with("\"\"\"") {
        true => 0,
        false => source[..end].rfind('\n').map_or(0, |i| i + 1),
    };
    let (tokens, _) = lex(&source[line_start..end]);
    let last = tokens.iter().rev().find(|t| t.kind != TokenKind::Eof)?;
    if line_start + last.loc.hi != end {
        return None;
    }
    Some(match &last.kind {
        TokenKind::Int { value, suffix } => ast::Lit::Int { value: *value, suffix: *suffix },
        TokenKind::Float { value, suffix } => ast::Lit::Float { value: *value, suffix: *suffix },
        TokenKind::Char(c) => ast::Lit::Char(*c),
        TokenKind::Str(bytes) => ast::Lit::Str(bytes.clone()),
        TokenKind::Keyword(Keyword::True) => ast::Lit::Bool(true),
        TokenKind::Keyword(Keyword::False) => ast::Lit::Bool(false),
        _ => return None,
    })
}

/// The receiver before a `.`, whose members completion and signature help offer.
pub(super) enum ReceiverAt {
    /// an expression of the checked body, or a chain of names from a visible local, of this type
    Typed(TyId),
    /// a literal that did not make it into the checked body
    Literal(ast::Lit),
}

impl ReceiverAt {
    /// The receiver as the type checker's queries take it.
    pub fn query(&self) -> QueryReceiver<'_> {
        match self {
            ReceiverAt::Typed(ty) => QueryReceiver::Typed(*ty),
            ReceiverAt::Literal(lit) => QueryReceiver::Literal(lit),
        }
    }
}

/// A receiver that `x->f(..)` may pass by value (D101), see [`FileView::passed_receiver`].
pub(super) struct PassedReceiver {
    /// the chain of names `a.b.c` it is written as; `None` for a temporary
    pub text: Option<String>,
    pub ty: TyId,
    /// whether it is passed as a copy (a value of a copy type) rather than moved
    pub copied: bool,
}

/// Whether an expression of kind `kind` denotes a place (storage that outlives the expression); `->` moves a place
/// only when it is a chain of names from a local, every other expression is a temporary.
fn is_place(kind: &hir::ExprKind) -> bool {
    use hir::ExprKind as E;
    matches!(
        kind,
        E::Local(_) | E::Static(_) | E::Field { .. } | E::Index { .. } | E::Slice { .. } | E::Deref(_)
            | E::Unwrap(_)
            | E::Error
    )
}

/// The checked body that a position lies in, with where its locals are visible.
pub(super) struct BodyAt<'a> {
    pub owner: DefId,
    pub body: &'a hir::Body,
    /// the end of the region in which each local declared by a construct of the body is visible (parameters and
    /// the variables of the outermost block are visible up to the end of the function)
    scope_ends: HashMap<LocalId, usize>,
}

impl<'a> BodyAt<'a> {
    fn new(owner: DefId, body: &'a hir::Body) -> Self {
        let mut scope_ends = HashMap::new();
        let outermost = body.expr(body.value).span.hi;
        for e in &body.exprs {
            for local in e.kind.declared_locals() {
                scope_ends.insert(local, e.span.hi);
            }
            let mut bound_in = |pat: PatId, end: usize| {
                for local in bindings(body, pat) {
                    scope_ends.insert(local, end);
                }
            };
            match &e.kind {
                hir::ExprKind::Match { arms, .. } => {
                    arms.iter().for_each(|arm| bound_in(arm.pat, body.expr(arm.body).span.hi));
                }
                hir::ExprKind::If { cond: hir::Cond::Pattern { pat, .. }, .. }
                | hir::ExprKind::While { cond: hir::Cond::Pattern { pat, .. }, .. } => bound_in(*pat, e.span.hi),
                _ => {}
            }
        }
        // the outermost block may be cut off by a syntax error: its locals stay visible after it
        scope_ends.retain(|_, end| *end < outermost);
        BodyAt { owner, body, scope_ends }
    }

    /// Whether `local` is visible at `offset`: declared before it, in a region that has not ended.
    fn visible(&self, local: LocalId, offset: usize) -> bool {
        let decl = self.body.local(local);
        decl.span.hi <= offset && self.scope_ends.get(&local).is_none_or(|end| offset <= *end)
    }

    /// The locals visible at `offset`, the innermost one of every name (compiler temporaries excluded).
    pub fn visible_locals(&self, offset: usize) -> Vec<LocalId> {
        let mut by_name: HashMap<&str, LocalId> = HashMap::new();
        for (i, l) in self.body.locals.iter().enumerate() {
            let id = LocalId(i as u32);
            let named = l.has_source_name() && l.name != "_";
            if named && self.visible(id, offset) {
                let entry = by_name.entry(l.name.as_str()).or_insert(id);
                if self.body.local(*entry).span.lo < l.span.lo {
                    *entry = id;
                }
            }
        }
        let mut locals: Vec<LocalId> = by_name.into_values().collect();
        locals.sort();
        locals
    }

    /// The visible local named `name` at `offset`.
    pub fn local_named(&self, name: &str, offset: usize) -> Option<LocalId> {
        self.visible_locals(offset).into_iter().find(|l| self.body.local(*l).name == name)
    }

    /// The scrutinee of the innermost `match` whose patterns `offset` lies among: inside the `match`, but not in its
    /// scrutinee, a guard or the body of an arm.
    pub fn scrutinee_at(&self, offset: usize) -> Option<ExprId> {
        let contains = |e: ExprId| {
            let span = self.body.expr(e).span;
            span.lo <= offset && offset <= span.hi
        };
        let mut found: Option<(ExprId, Span)> = None;
        for (_, e) in self.body.written_exprs() {
            let hir::ExprKind::Match { scrutinee, arms } = &e.kind else { continue };
            let in_arm = arms.iter().any(|a| contains(a.body) || a.guard.is_some_and(contains));
            let inside = e.span.lo < offset && offset < e.span.hi && !contains(*scrutinee) && !in_arm;
            if inside && found.is_none_or(|(_, span)| span.lo <= e.span.lo) {
                found = Some((*scrutinee, e.span));
            }
        }
        found.map(|(s, _)| s)
    }

    /// The outermost expression that ends at `end` (the receiver before a `.`).
    pub fn expr_ending_at(&self, end: usize) -> Option<ExprId> {
        let mut found: Option<(ExprId, Span)> = None;
        for (id, e) in self.body.written_exprs() {
            if e.span.hi == end && e.span.lo < end && found.is_none_or(|(_, span)| e.span.lo < span.lo) {
                found = Some((id, e.span));
            }
        }
        found.map(|(e, _)| e)
    }
}

/// The locals bound by the pattern `pat` and its sub-patterns.
fn bindings(body: &hir::Body, pat: PatId) -> Vec<LocalId> {
    let p = body.pat(pat);
    match &p.kind {
        hir::PatKind::Binding { local, .. } => vec![*local],
        hir::PatKind::Some(inner) => bindings(body, *inner),
        hir::PatKind::Variant { fields, .. } | hir::PatKind::Tuple(fields) => {
            fields.iter().flat_map(|f| bindings(body, *f)).collect()
        }
        hir::PatKind::Or(alternatives) => alternatives.iter().flat_map(|a| bindings(body, *a)).collect(),
        _ => Vec::new(),
    }
}

/// The type after automatic dereferencing through owners, links and shared-mutable storage, as member access does.
pub(super) fn dereferenced(typed: &Typed, mut ty: TyId) -> TyId {
    while let TyKind::Owner { target, .. } | TyKind::Link { target, .. } | TyKind::Sync { inner: target, .. } = typed.types.kind(ty) {
        ty = *target;
    }
    ty
}

impl<'a> FileView<'a> {
    /// The checked body of the function, global or default value that `offset` lies in. Half-written code may cut an
    /// item short, so an item whose braces are not balanced extends up to the next item.
    pub(super) fn body_at(&self, offset: usize) -> Option<BodyAt<'a>> {
        if let Some(body) = self.default_value_at(offset) {
            return Some(body);
        }
        let module = self.analysis.program.module(self.module);
        let mut items: Vec<&ast::Item> = Vec::new();
        flatten_items(&module.ast.items, &mut items);
        items.sort_by_key(|i| i.span.lo);
        let index = items.partition_point(|i| i.span.lo <= offset).checked_sub(1)?;
        let item = items[index];
        let text = &module.source[item.span.lo..item.span.hi];
        let closed = text.matches('{').count() == text.matches('}').count();
        if !matches!(item.kind, ItemKind::Fn(_) | ItemKind::Static(_)) || (closed && item.span.hi < offset) {
            return None;
        }
        let owner = *self.analysis.program.node_defs.get(&(self.module, item.id))?;
        Some(BodyAt::new(owner, self.typed_body(owner)?))
    }

    /// The default value of a parameter or field that `offset` lies in.
    fn default_value_at(&self, offset: usize) -> Option<BodyAt<'a>> {
        let mut defaults = self.analysis.typed.as_ref()?.defaults.bodies.iter();
        let (owner, body) = defaults.find(|(d, _)| {
            let def = self.analysis.program.def(**d);
            def.module == self.module && def.span.lo <= offset && offset <= def.span.hi
        })?;
        Some(BodyAt::new(*owner, body))
    }

    /// The type of the receiver that ends at `end` (before a `.`), in `body`: the type of the expression there, or
    /// the type reached by the chain of names there from a visible local.
    pub(super) fn receiver_type(&self, body: &BodyAt, end: usize) -> Option<TyId> {
        if let Some(e) = body.expr_ending_at(end) {
            return Some(body.body.expr(e).ty);
        }
        let source = &self.analysis.program.module(self.module).source;
        let chain = name_chain(source, end);
        let (first, fields) = chain.split_first()?;
        let mut ty = body.body.local(body.local_named(first, end)?).ty;
        for field in fields {
            ty = self.field_type(ty, field)?;
        }
        Some(ty)
    }

    /// Where the receiver that ends at `end` (before a `.` or `->`) starts, in `body`: at the expression there, or at
    /// the chain of names there.
    pub(super) fn receiver_start(&self, body: &BodyAt, end: usize) -> Option<usize> {
        if let Some(e) = body.expr_ending_at(end) {
            return Some(body.body.expr(e).span.lo);
        }
        let source = &self.analysis.program.module(self.module).source;
        name_spans(source, end).first().map(|s| s.lo)
    }

    /// The receiver that ends at `end` (before a `.`), in `body`: typed (see [`Self::receiver_type`]) or a literal.
    pub(super) fn receiver_at(&self, body: &BodyAt, end: usize) -> Option<ReceiverAt> {
        if let Some(ty) = self.receiver_type(body, end) {
            return Some(ReceiverAt::Typed(ty));
        }
        let source = &self.analysis.program.module(self.module).source;
        literal_before(source, end).map(ReceiverAt::Literal)
    }

    /// The receiver that ends at `end` if `->` may pass it by value (D101), with how it is passed: a chain of names
    /// `a.b.c` from a visible local that reaches no value through a link, a raw address or shared-mutable storage
    /// (owners are followed: their targets are owned), or a temporary, the value of an expression that is no place
    /// (`Point::origin()`). A value of a copy type is passed as a copy and stays usable. A link itself is a copy
    /// value, but has no functions taking it by value, so nothing is offered for one.
    pub(super) fn passed_receiver(&self, body: &BodyAt, end: usize) -> Option<PassedReceiver> {
        let typed = self.analysis.typed.as_ref()?;
        let source = &self.analysis.program.module(self.module).source;
        let chain = name_chain(source, end);
        let (text, ty) = match chain.split_first() {
            Some((first, fields)) => {
                let mut ty = body.body.local(body.local_named(first, end)?).ty;
                for field in fields {
                    while let TyKind::Owner { target, .. } = typed.types.kind(ty) {
                        ty = *target;
                    }
                    let TyKind::Struct { def, .. } = typed.types.kind(ty) else { return None };
                    ty = typed.structs.get(def)?.fields.iter().find(|f| f.name == *field)?.ty;
                }
                (Some(chain.join(".")), ty)
            }
            None => {
                let e = body.body.expr(body.expr_ending_at(end)?);
                if is_place(&e.kind) {
                    return None;
                }
                (None, e.ty)
            }
        };
        let tcx = TyCx::new(&self.analysis.program, typed);
        // an `ext` type is copied exactly if its representation is (the type checker's types still have them)
        let mut repr = ty;
        while let TyKind::Ext { def, .. } = typed.types.kind(repr) {
            repr = typed.exts.get(def)?.repr;
        }
        Some(PassedReceiver { text, ty, copied: tcx.is_copy(repr) })
    }

    /// The type of the field `name` of a value of type `ty` (after dereferencing).
    fn field_type(&self, ty: TyId, name: &str) -> Option<TyId> {
        let typed = self.analysis.typed.as_ref()?;
        match typed.types.kind(dereferenced(typed, ty)) {
            TyKind::Struct { def, .. } => {
                let fields = &typed.structs.get(def)?.fields;
                fields.iter().find(|f| f.name == name).map(|f| f.ty)
            }
            TyKind::Tuple(elems) => elems.get(name.parse::<usize>().ok()?).copied(),
            _ => None,
        }
    }
}

/// The items with their members (the functions of impls, traits and extern blocks), in no particular order.
fn flatten_items<'i>(items: &'i [ast::Item], out: &mut Vec<&'i ast::Item>) {
    for item in items {
        out.push(item);
        match &item.kind {
            ItemKind::Impl(i) => flatten_items(&i.items, out),
            ItemKind::Trait(t) => flatten_items(&t.items, out),
            ItemKind::Extern(e) => flatten_items(&e.items, out),
            _ => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The trigger at the end of `text`.
    fn at_end(text: &str) -> Option<(usize, Trigger<'_>)> {
        trigger(text, text.len())
    }

    #[test]
    fn triggers_are_read_from_the_text_before_the_position() {
        assert_eq!(at_end("    p.x"), Some((6, Trigger::Member { dot: 5 })));
        assert_eq!(at_end("f(a).\n"), Some((6, Trigger::Member { dot: 4 })));
        assert_eq!(at_end("p->jo"), Some((3, Trigger::Move { arrow: 1 })));
        assert_eq!(at_end("a.b ->"), Some((6, Trigger::Move { arrow: 3 })));
        assert_eq!(at_end("x := Color::Re"), Some((12, Trigger::Path(vec!["Color"]))));
        assert_eq!(at_end("util :: Shape ::"), Some((16, Trigger::Path(vec!["util", "Shape"]))));
        assert_eq!(at_end("x := Tree[[u32]]::No"), Some((18, Trigger::Path(vec!["Tree"]))));
        assert_eq!(at_end("{ re"), Some((2, Trigger::Name { statement: true })));
        assert_eq!(at_end("x := a\n    re"), Some((11, Trigger::Name { statement: true })));
        assert_eq!(at_end("x := re"), Some((5, Trigger::Name { statement: false })));
        // a range is not a member access
        assert_eq!(at_end("0.."), Some((3, Trigger::Name { statement: false })));
        assert_eq!(at_end("x := 1 // p."), None);
    }

    /// Whether the position marked by `|` in `marked` lies in a text.
    fn in_text_at(marked: &str) -> bool {
        is_in_text(&marked.replacen('|', "", 1), marked.find('|').unwrap())
    }

    #[test]
    fn positions_in_texts() {
        let texts = [
            r#"f("a.|b")"#, r#"f("|")"#, r#"f("a.|"#, r##"r#"a" .|"#"##, "\"\"\"\n  a.|\n  \"\"\"", "\"\"\"\n  a.|\n",
            r#"f"a.|{x}""#, r#"f"{x}|""#, r#"f"{g("a.|")}""#, r#""\d.|""#,
        ];
        let code = [
            r#"|"a""#, r#""a"|"#, r#""a".|"#, r#"f"{x.|}""#, r#"f"{x.|"#, "\"\"\"\n  a\n  \"\"\".|", "r.|", "a.|b", r#"r"a"|"#,
        ];
        for text in texts {
            assert!(in_text_at(text), "{text}");
        }
        for text in code {
            assert!(!in_text_at(text), "{text}");
        }
    }

    #[test]
    fn name_chains_end_at_a_position() {
        assert_eq!(name_chain("q := this.a.b", 13), vec!["this", "a", "b"]);
        // the receiver of `b` is not a name
        assert_eq!(name_chain("f(x).b", 6), Vec::<&str>::new());
        assert_eq!(name_chain("x + ", 4), Vec::<&str>::new());
    }

    #[test]
    fn literals_end_at_a_position() {
        let lit = |text: &str| literal_before(text, text.len());
        assert_eq!(lit("f(\"yo\""), Some(ast::Lit::Str(b"yo".to_vec())));
        assert_eq!(lit("a\n    'c'"), Some(ast::Lit::Char(b'c')));
        assert!(matches!(lit("x := 5u8"), Some(ast::Lit::Int { value: 5, suffix: Some(_) })));
        assert!(matches!(lit("1.5"), Some(ast::Lit::Float { suffix: None, .. })));
        assert_eq!(lit("g(true"), Some(ast::Lit::Bool(true)));
        assert_eq!(lit(r#"f(r"\d""#), Some(ast::Lit::Str(br"\d".to_vec())));
        assert_eq!(lit("f(\"\"\"\n  a\n  b\n  \"\"\""), Some(ast::Lit::Str(b"a\nb".to_vec())));
        // names and calls are no literals
        assert_eq!(lit("x"), None);
        assert_eq!(lit("f(1)"), None);
    }
}
