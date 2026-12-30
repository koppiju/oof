//! The dependencies between the items of the program, as the staging order needs them before anything is
//! type-checked: each item of the program's own modules is a *unit* that depends on the units its text refers to.
//!
//! The references are found on the tokens of a unit's text, resolved by the resolver's rules: a path (`f`,
//! `util::f`, `Point`) that names an item of the program refers to the item's unit; a name after `.` or `->` (a
//! method or field) and a path that does not resolve as a whole (`Point::new`, a local variable) refer to the
//! *members* of that name, the methods of every `impl` declaring it. This over-approximates what the type checker
//! resolves only where types are needed (method calls), so that a constant is never evaluated before something its
//! computation uses, and two items of the same name in different modules are never confused.
//!
//! **Units:** every item of a module, except that an `impl` block is a unit per member and a *header* unit for the
//! implemented type. A reference to a type refers to its headers too, and a header refers to the members that run
//! without being named: the members of a trait impl (operators, formatting, comparisons) and the destructors
//! (`@implicit`). So a unit that uses a type depends on them, but not on the type's other methods.

use crate::datastructures::ir::ast::{self, ImplItem, Item, ItemKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::passes::lexer::{FPart, Punct, Token, TokenKind, lex};
use crate::passes::resolver::{Binding, Program};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The index of a unit in [`Units::units`].
pub(super) type UnitId = usize;

/// What a text refers to: units, and members by name.
#[derive(Debug, Clone, Default)]
pub(super) struct Refs {
    units: Vec<UnitId>,
    members: Vec<String>,
}

/// An item (or a member of an `impl` block) as a node of the dependency relation.
#[derive(Debug)]
pub(super) struct Unit {
    pub(super) module: ModuleId,
    pub(super) span: Span,
    /// how messages name it (`f`, `Point`, `impl Point`)
    pub(super) name: String,
    /// the names of its generic parameters
    pub(super) generics: Vec<String>,
    /// what its text refers to
    refs: Refs,
}

/// The units of the program's own modules.
#[derive(Debug, Default)]
pub(super) struct Units {
    pub(super) units: Vec<Unit>,
    /// the unit of each item
    of_def: FxHashMap<DefId, UnitId>,
    /// the header units of the `impl` blocks of each type
    impls_of: FxHashMap<DefId, Vec<UnitId>>,
    /// the units of the `impl` members, by name
    members: FxHashMap<String, Vec<UnitId>>,
}

/// A unit before its references are resolved: what of the text they are found in, and the units it refers to in
/// any case.
struct Pending {
    unit: UnitId,
    texts: Vec<Span>,
    extra: Vec<UnitId>,
}

impl Units {
    /// The units of the modules of `program` that are not part of liboof.
    pub(super) fn new(program: &Program) -> Units {
        let mut units = Units::default();
        let mut pending = Vec::new();
        for m in program.modules.iter().filter(|m| !m.is_library()) {
            for item in &m.ast.items {
                units.add_item(program, m.id, item, &mut pending);
            }
        }
        for p in pending {
            let module = units.units[p.unit].module;
            let mut refs = Refs::default();
            for span in p.texts {
                let more = units.refs(program, module, span);
                refs.units.extend(more.units);
                refs.members.extend(more.members);
            }
            refs.units.extend(p.extra);
            units.units[p.unit].refs = refs;
        }
        units
    }

    /// The innermost unit of `module` whose text contains `span`.
    pub(super) fn owner(&self, module: ModuleId, span: Span) -> Option<UnitId> {
        let containing = self.units.iter().enumerate().filter(|(_, u)| u.module == module && u.span.contains(span));
        containing.min_by_key(|(_, u)| u.span.hi - u.span.lo).map(|(id, _)| id)
    }

    /// What the text at `span` of `module` refers to (see the module documentation).
    pub(super) fn refs(&self, program: &Program, module: ModuleId, span: Span) -> Refs {
        let src = &program.module(module).source;
        let tokens = tokens(src, span);
        let mut refs = Refs::default();
        let mut i = 0;
        while i < tokens.len() {
            let Some(len) = path_len(&tokens[i..]) else {
                i += 1;
                continue;
            };
            let segments: Vec<ast::Ident> = tokens[i..i + len].iter().step_by(2).map(ident).collect();
            let member = i > 0
                && matches!(
                    tokens[i - 1].kind,
                    TokenKind::Punct(Punct::Dot | Punct::Arrow | Punct::QuestionDot | Punct::QuestionArrow)
                );
            let resolved = if member { None } else { self.resolve(program, module, &segments) };
            match resolved {
                Some(units) => refs.units.extend(units),
                None => refs.members.push(segments.last().expect("a segment").name.clone()),
            }
            i += len;
        }
        refs
    }

    /// The units the path `segments` of `module` names, if it resolves to items as a whole.
    fn resolve(&self, program: &Program, module: ModuleId, segments: &[ast::Ident]) -> Option<Vec<UnitId>> {
        let path = ast::Path { segments: segments.to_vec(), span: Span::default() };
        let defs = match program.resolve_path(module, &path)? {
            Binding::Def(d) => vec![d],
            Binding::Fns(ds) => ds,
            Binding::Module(_) => Vec::new(),
        };
        let units = defs.into_iter().flat_map(|d| self.units_of(program, d));
        Some(units.collect())
    }

    /// The units an item refers to: its own (the unit of its parent for a field or variant) and the headers of its
    /// `impl` blocks. None for an item of liboof.
    fn units_of(&self, program: &Program, def: DefId) -> Vec<UnitId> {
        let mut d = Some(def);
        while let Some(cur) = d {
            if let Some(&u) = self.of_def.get(&cur) {
                let mut units = vec![u];
                units.extend(self.impls_of.get(&cur).into_iter().flatten());
                return units;
            }
            d = program.def(cur).parent;
        }
        Vec::new()
    }

    /// The units that something referring to `refs` depends on, transitively.
    pub(super) fn closure(&self, refs: &Refs) -> FxHashSet<UnitId> {
        let mut seen = FxHashSet::default();
        let mut work = self.direct(refs);
        while let Some(u) = work.pop() {
            if seen.insert(u) {
                work.extend(self.direct(&self.units[u].refs));
            }
        }
        seen
    }

    /// The first units on the paths from `refs` that satisfy `stop`: the units reached through units that do not.
    pub(super) fn frontier(&self, refs: &Refs, stop: impl Fn(UnitId) -> bool) -> Vec<UnitId> {
        let (mut seen, mut found) = (FxHashSet::default(), Vec::new());
        let mut work = self.direct(refs);
        while let Some(u) = work.pop() {
            if !seen.insert(u) {
                continue;
            }
            if stop(u) {
                found.push(u);
            } else {
                work.extend(self.direct(&self.units[u].refs));
            }
        }
        found.sort_unstable();
        found
    }

    /// What the unit `u` refers to.
    pub(super) fn refs_of(&self, u: UnitId) -> &Refs {
        &self.units[u].refs
    }

    /// The units `refs` refers to directly: its units and the members of its names.
    fn direct(&self, refs: &Refs) -> Vec<UnitId> {
        let members = refs.members.iter().flat_map(|n| self.members.get(n).into_iter().flatten());
        refs.units.iter().copied().chain(members.copied()).collect()
    }

    /// Adds the units of `item` of `module`.
    fn add_item(&mut self, program: &Program, module: ModuleId, item: &Item, pending: &mut Vec<Pending>) {
        match &item.kind {
            ItemKind::Impl(i) if !i.provided => self.add_impl(program, module, item, i, pending),
            ItemKind::Impl(_) | ItemKind::Use(_) => {}
            ItemKind::Extern(e) => e.items.iter().for_each(|i| self.add_item(program, module, i, pending)),
            _ => {
                let name = item_name(item);
                let unit = self.add(program, module, item, name);
                pending.push(Pending { unit, texts: vec![item.span], extra: Vec::new() });
            }
        }
    }

    /// Adds the members of the `impl` block `i` and its header unit.
    fn add_impl(&mut self, program: &Program, module: ModuleId, item: &Item, i: &ImplItem, pending: &mut Vec<Pending>) {
        let self_name = type_name(&i.self_ty).unwrap_or_default();
        let mut implicit = Vec::new();
        for member in &i.items {
            let name = item_name(member);
            let unit = self.add(program, module, member, format!("{self_name}::{name}"));
            self.members.entry(name).or_default().push(unit);
            if i.trait_.is_some() || member.attrs.iter().any(|a| a.name.name == "implicit") {
                implicit.push(unit);
            }
            pending.push(Pending { unit, texts: vec![member.span], extra: Vec::new() });
        }
        let header = self.units.len();
        let refs = Refs::default();
        let name = format!("impl {self_name}");
        self.units.push(Unit { module, span: item.span, name, generics: Vec::new(), refs });
        if let ast::TypeKind::Path { path, .. } = &i.self_ty.kind
            && let Some(Binding::Def(d)) = program.resolve_path(module, path)
        {
            self.impls_of.entry(d).or_default().push(header);
        }
        pending.push(Pending { unit: header, texts: vec![i.self_ty.span], extra: implicit });
    }

    /// Adds the unit of `item` of `module`, named `name` in messages.
    fn add(&mut self, program: &Program, module: ModuleId, item: &Item, name: String) -> UnitId {
        let id = self.units.len();
        let unit = Unit { module, span: item.span, name, generics: generics(item), refs: Refs::default() };
        self.units.push(unit);
        if let Some(&d) = program.node_defs.get(&(module, item.id)) {
            self.of_def.insert(d, id);
        }
        id
    }
}

/// The tokens of the text at `span` of `src`, those in the holes of f-strings included.
fn tokens(src: &str, span: Span) -> Vec<Token> {
    let mut found = Vec::new();
    let mut work = lex(&src[span.lo..span.hi.min(src.len())]).0;
    work.reverse();
    while let Some(mut token) = work.pop() {
        if let TokenKind::FStr(parts) = &mut token.kind {
            let holes = std::mem::take(parts).into_iter().rev().filter_map(|p| match p {
                FPart::Hole(hole) => Some(hole.tokens),
                FPart::Text(_) => None,
            });
            holes.for_each(|hole| work.extend(hole.into_iter().rev()));
        }
        found.push(token);
    }
    found
}

/// The length in tokens of the path (`a`, `a::b::c`) at the start of `tokens`, if one starts there.
fn path_len(tokens: &[Token]) -> Option<usize> {
    let is_ident = |i: usize| tokens.get(i).is_some_and(|t| matches!(t.kind, TokenKind::Ident(_)));
    let is_sep = |i: usize| tokens.get(i).is_some_and(|t| matches!(t.kind, TokenKind::Punct(Punct::ColonColon)));
    if !is_ident(0) {
        return None;
    }
    let mut len = 1;
    while is_sep(len) && is_ident(len + 1) {
        len += 2;
    }
    Some(len)
}

/// The identifier of an identifier token.
fn ident(t: &Token) -> ast::Ident {
    match &t.kind {
        TokenKind::Ident(name) => ast::Ident { name: name.clone(), span: t.loc },
        _ => unreachable!("an identifier token"),
    }
}

/// The name an item declares (its first one: an enum's, a trait's).
fn item_name(item: &Item) -> String {
    let name = match &item.kind {
        ItemKind::Struct(s) => &s.name,
        ItemKind::Enum(e) => &e.name,
        ItemKind::Alias(n) | ItemKind::UnionEnum(n) | ItemKind::Ext(ast::ExtItem::Type(n)) => &n.name,
        ItemKind::Fn(f) => &f.sig.name,
        ItemKind::Static(s) => &s.name,
        ItemKind::Trait(t) => &t.name,
        ItemKind::Ext(ast::ExtItem::Entries { .. })
        | ItemKind::Use(_)
        | ItemKind::Impl(_)
        | ItemKind::Extern(_)
        | ItemKind::Attr(_) => {
            return String::new();
        }
    };
    name.name.clone()
}

/// The names of the generic parameters an item declares.
fn generics(item: &Item) -> Vec<String> {
    let params = match &item.kind {
        ItemKind::Struct(s) => &s.generics,
        ItemKind::Enum(e) => &e.generics,
        ItemKind::Fn(f) => &f.sig.generics,
        _ => return Vec::new(),
    };
    params.iter().map(|p| p.name.name.clone()).collect()
}

/// The name of the type `ty` names (`Point` for `Point[T]`).
fn type_name(ty: &ast::Type) -> Option<String> {
    match &ty.kind {
        ast::TypeKind::Path { path, .. } => path.segments.last().map(|s| s.name.clone()),
        _ => None,
    }
}

/// The identifiers in the text at `span` of `src`, each once.
pub(super) fn idents(src: &str, span: Span) -> Vec<String> {
    let tokens = tokens(src, span);
    let mut seen = FxHashSet::default();
    let names = tokens.into_iter().filter_map(|t| match t.kind {
        TokenKind::Ident(name) => Some(name),
        _ => None,
    });
    names.filter(|n| seen.insert(n.clone())).collect()
}

/// Whether the text at `span` of `src` contains a call: an identifier directly followed by `(`.
pub(super) fn has_call(src: &str, span: Span) -> bool {
    let tokens = tokens(src, span);
    let lparen = |t: &Token| matches!(t.kind, TokenKind::Punct(Punct::LParen));
    tokens.windows(2).any(|w| matches!(w[0].kind, TokenKind::Ident(_)) && lparen(&w[1]))
}
