//! Completion: the names in scope at the position (visible locals, the items of the module, its imports and the
//! prelude, primitive types and the keywords that may start a statement or item there), the fields and methods of the
//! receiver after `.`, the functions taking the receiver by value after `->` (also offered after the `.` of a receiver
//! that `->` may pass by value, as `->name`, D101), the items of the module, enum, struct or error set before `::`,
//! and the attributes after `@` / `@!` ([`attributes`]).
//!
//! Every item carries the declaration of what it names as detail (its signature, as hover shows it) and its doc
//! comment. The client filters the items by the name being written.

use std::collections::BTreeSet;

use lsp_types::{
    CompletionItem, CompletionItemKind, CompletionItemLabelDetails, Documentation, MarkupContent, MarkupKind, Position,
    TextEdit,
};

use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Entity, SymbolId, SymbolKind};
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::sigs::{FnSig, Typed};
use crate::datastructures::types::ty::{ErrsetTy, PRIMITIVE_TYPE_NAMES, TyId, TyKind};
use crate::passes::resolver::{Binding, ImplInfo};

use super::FileView;
use super::context::{BodyAt, PassedReceiver, Trigger, dereferenced, trigger};

mod attributes;
mod use_paths;

/// The keywords that start a statement (besides expressions).
const STATEMENT_KEYWORDS: [&str; 16] = [
    "if", "while", "for", "loop", "match", "return", "break", "continue", "mut", "smu", "lock", "context", "unsafe",
    "discard", "oof", "assume",
];

/// The keywords that start an expression.
const EXPRESSION_KEYWORDS: [&str; 8] = ["true", "false", "none", "some", "this", "new", "typeof", "sizeof"];

/// The keywords and contextual keywords that start an item.
const ITEM_KEYWORDS: [&str; 11] = ["struct", "enum", "errset", "trait", "impl", "extern", "use", "ext", "pub", "mut", "smu"];


/// The functions consuming a promise, `p->join()` and `p->cancel()`, with their details.
const PROMISE_FNS: [(&str, &str); 2] =
    [("join", "T Promise::join(Promise[T] p)"), ("cancel", "u0 Promise::cancel(Promise[T] p)")];

/// How the items are ordered when the client does not reorder them: locals first, keywords last.
#[derive(Debug, Clone, Copy)]
enum Rank {
    Local,
    Member,
    Item,
    Primitive,
    Keyword,
}

impl FileView<'_> {
    /// The completions at `position`.
    /// The completions at `position`; `typed` is the character that triggered the request, if one did. `(` and `,`
    /// trigger completion only inside the arguments of an attribute (`@impl(`).
    pub fn completion(&self, position: Position, typed: Option<&str>) -> Vec<CompletionItem> {
        let Some(offset) = self.offset(position) else { return Vec::new() };
        let source = &self.analysis.program.module(self.module).source;
        let Some((start, trigger)) = trigger(source, offset) else { return Vec::new() };
        let site = attributes::attribute_site(source, start);
        if let Some(site) = site {
            return self.attribute_items(&site, start);
        }
        if matches!(typed, Some("(" | ",")) {
            return Vec::new();
        }
        if let Some(path) = use_paths::use_path(source, start) {
            return self.use_path_items(&path);
        }
        let body = self.body_at(start);
        match trigger {
            Trigger::Member { dot } => {
                let Some(body) = body else { return Vec::new() };
                let mut items = self.receiver_type(&body, dot).map(|ty| self.member_items(ty)).unwrap_or_default();
                if let Some(receiver) = self.passed_receiver(&body, dot) {
                    let dot = dot + source[dot..start].find('.').expect("the `.` of the trigger");
                    items.extend(self.move_items(&receiver, Span::new(dot, dot + 1)));
                }
                items
            }
            Trigger::Move { arrow } => {
                let ty = body.as_ref().and_then(|b| self.receiver_type(b, arrow));
                ty.map(|ty| self.consuming_items(ty)).unwrap_or_default()
            }
            // `oof::E` raises an error of the enclosing function
            Trigger::Path(segments) if segments == ["oof"] => self.raised_error_items(body.as_ref()),
            Trigger::Path(segments) => self.path_items(&segments),
            Trigger::Name { statement } => self.scope_items(body.as_ref(), start, statement),
        }
    }

    /// The names in scope at `offset` (in `body`, if it lies in one) and the keywords that may follow.
    fn scope_items(&self, body: Option<&BodyAt>, offset: usize, statement: bool) -> Vec<CompletionItem> {
        let mut items = Vec::new();
        if let Some(body) = body {
            // in a pattern: the variants (or error ids) of the matched value, which bare names match (D116)
            if let Some(scrutinee) = body.scrutinee_at(offset) {
                items.extend(self.pattern_items(body.body.expr(scrutinee).ty));
            }
            // where a value of an enum is expected: its variants, which may be written without the enum (D120)
            let unresolved = body.body.unresolved_names.iter().find(|(span, _)| span.lo <= offset && offset <= span.hi);
            if let Some((_, expected)) = unresolved {
                items.extend(self.expected_variant_items(*expected));
            }
            for local in body.visible_locals(offset) {
                let entity = Entity::Local { owner: body.owner, local };
                items.extend(self.table().of(entity).map(|id| self.symbol_item(id, Rank::Local)));
            }
        }
        let program = &self.analysis.program;
        for name in program.visible_names(self.module) {
            if let Some(binding) = program.lookup(self.module, name) {
                items.extend(self.binding_items(&binding));
            }
        }
        let primitive = |t: &&str| plain_item(t, CompletionItemKind::STRUCT, "primitive type", Rank::Primitive);
        items.extend(PRIMITIVE_TYPE_NAMES.iter().map(primitive));
        let keywords: Vec<&str> = match (body.is_some(), statement) {
            (true, true) => STATEMENT_KEYWORDS.iter().chain(&EXPRESSION_KEYWORDS).copied().collect(),
            (true, false) => EXPRESSION_KEYWORDS.to_vec(),
            (false, true) => ITEM_KEYWORDS.to_vec(),
            (false, false) => Vec::new(),
        };
        let keyword = |k: &str| plain_item(k, CompletionItemKind::KEYWORD, "keyword", Rank::Keyword);
        items.extend(keywords.into_iter().map(keyword));
        items
    }

    /// The variants of the enum, or the error ids of the error set, that a matched value of type `ty` holds (after
    /// automatic dereferencing).
    fn pattern_items(&self, ty: TyId) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let ty = dereferenced(typed, ty);
        match typed.types.kind(ty) {
            TyKind::Enum { def, .. } => {
                let variants = self.analysis.program.children(*def).iter().copied();
                self.def_items(variants.filter(|v| self.accessible(*v)), Rank::Local)
            }
            TyKind::Errset(_) => self.error_id_items(ty),
            _ => Vec::new(),
        }
    }

    /// The variants of the enum that the expected type `ty` is (or holds as an optional).
    fn expected_variant_items(&self, ty: TyId) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let ty = match typed.types.kind(ty) {
            TyKind::Optional(inner) => *inner,
            _ => ty,
        };
        match typed.types.kind(ty) {
            TyKind::Enum { .. } => self.pattern_items(ty),
            _ => Vec::new(),
        }
    }

    /// The error ids after `oof::`: those of the enclosing function's error set, or, in a function without an error
    /// set, the ids of every error set visible here (for a panic `oof::ID!!`, D144).
    fn raised_error_items(&self, body: Option<&BodyAt>) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        match body.and_then(|b| fn_sig(typed, b.owner)).and_then(|s| s.errset) {
            Some(errset) => self.error_id_items(errset),
            None => self.ids_items(self.visible_error_ids(typed)),
        }
    }

    /// The error ids of the error sets whose names are visible in the module (declared or imported).
    fn visible_error_ids(&self, typed: &Typed) -> Vec<DefId> {
        let program = &self.analysis.program;
        let visible = |set: DefId| program.lookup(self.module, &program.def(set).name) == Some(Binding::Def(set));
        let in_visible_set = |id: &DefId| program.def(*id).parent.is_some_and(visible);
        typed.errors.ids.iter().copied().filter(in_visible_set).collect()
    }

    /// The error ids of the error set type `ty` (see [`Self::ids_items`]).
    fn error_id_items(&self, ty: TyId) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let ids: Vec<DefId> = match typed.types.kind(ty) {
            TyKind::Errset(ErrsetTy::All) => typed.errors.ids.clone(),
            TyKind::Errset(ErrsetTy::Union(sets)) => {
                let ids = sets.iter().filter_map(|s| typed.errors.sets.get(s)).flatten().copied();
                ids.collect::<BTreeSet<DefId>>().into_iter().collect()
            }
            _ => Vec::new(),
        };
        self.ids_items(ids)
    }

    /// The error ids `ids`, each with the declaration of its set as documentation; an id whose name occurs in several
    /// of the sets is offered qualified (`Set::ID`), as it must be written.
    fn ids_items(&self, ids: Vec<DefId>) -> Vec<CompletionItem> {
        let program = &self.analysis.program;
        let name = |d: &DefId| program.def(*d).name.as_str();
        let ambiguous = |d: &DefId| ids.iter().filter(|e| name(e) == name(d)).count() > 1;
        let mut items = Vec::new();
        for id in ids.iter().filter(|d| self.accessible(**d)) {
            let Some(mut item) = self.def_items(std::iter::once(*id), Rank::Member).pop() else { continue };
            let set = program.def(*id).parent.and_then(|s| self.table().of(Entity::Def(s)));
            if let Some(set) = set.map(|s| self.table().symbol(s)) {
                if ambiguous(id) {
                    item.label = format!("{}::{}", set.name, item.label);
                }
                let docs = set.docs.as_deref().map(|d| format!("\n\n{d}")).unwrap_or_default();
                let value = format!("```oof\n{}\n```{docs}", set.signature);
                item.documentation =
                    item.documentation.or(Some(Documentation::MarkupContent(MarkupContent { kind: MarkupKind::Markdown, value })));
            }
            items.push(item);
        }
        items
    }

    /// The fields and methods of a receiver of type `ty` (the elements of a tuple), after automatic dereferencing;
    /// private members only in the module that declares them.
    fn member_items(&self, ty: TyId) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let (field, method) = (CompletionItemKind::FIELD, CompletionItemKind::METHOD);
        let builtin = |members: &[(&str, CompletionItemKind, &str)]| -> Vec<CompletionItem> {
            members.iter().map(|(name, kind, detail)| plain_item(name, *kind, detail, Rank::Member)).collect()
        };
        let declared = self.def_items(self.builtin_methods_of(typed, dereferenced(typed, ty)).into_iter(), Rank::Member);
        match typed.types.kind(dereferenced(typed, ty)) {
            TyKind::Buffer(_) => {
                let mut items = builtin(&[
                    ("len", field, "usize len"),
                    ("push", method, "u0 .push(T value)"),
                    ("pop", method, "?T .pop()"),
                    ("swap_remove", method, "?T .swap_remove(usize index)"),
                ]);
                items.extend(declared);
                items
            }
            TyKind::Array { .. } | TyKind::Slice { .. } => {
                let mut items = builtin(&[("len", field, "usize len")]);
                items.extend(declared);
                items
            }
            TyKind::Int(_) | TyKind::Float(_) | TyKind::Char | TyKind::Bool => declared,
            // the elements of a tuple (D153): `0`, `1`, ..
            TyKind::Tuple(elems) => elems
                .iter()
                .enumerate()
                .map(|(i, e)| plain_item(&i.to_string(), field, &format!("{} {i}", self.ty_text(*e)), Rank::Member))
                .collect(),
            _ => (self.members_of(ty).into_iter())
                .flat_map(|def| {
                    let items = self.def_items(std::iter::once(def), Rank::Member);
                    items.into_iter().map(move |item| self.with_trait_import(item, def))
                })
                .collect(),
        }
    }

    /// The member item `item` for `def`; for a method of a trait that is not in scope here, accepting it also
    /// imports the trait (its `use` item is shown as label description), since the call needs it.
    fn with_trait_import(&self, item: CompletionItem, def: DefId) -> CompletionItem {
        let program = &self.analysis.program;
        let Some(tr) = program.def(def).parent.filter(|p| program.def(*p).kind == DefKind::Trait) else { return item };
        if program.trait_in_scope(self.module, tr) {
            return item;
        }
        let edit = program.import_edit(self.module, tr);
        let Some(range) = self.range(edit.span) else { return item };
        let description = Some(program.use_line(tr));
        CompletionItem {
            label_details: Some(CompletionItemLabelDetails { detail: None, description }),
            additional_text_edits: Some(vec![TextEdit { range, new_text: edit.text }]),
            ..item
        }
    }

    /// The functions that `x->f(..)` may call for a receiver of type `ty` (no dereferencing, D101): the associated
    /// functions taking `Self` by value, `join` and `cancel` of a promise.
    fn consuming_items(&self, ty: TyId) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        match typed.types.kind(ty) {
            TyKind::Promise(_) => PROMISE_FNS
                .iter()
                .map(|(name, detail)| plain_item(name, CompletionItemKind::METHOD, detail, Rank::Member))
                .collect(),
            _ => {
                let items = self.def_items(self.consuming_fns(ty).into_iter(), Rank::Member);
                items.into_iter().map(|i| CompletionItem { kind: Some(CompletionItemKind::METHOD), ..i }).collect()
            }
        }
    }

    /// The associated functions taking a value of type `ty` (a struct or enum) by value that may be named in this
    /// file.
    pub(super) fn consuming_fns(&self, ty: TyId) -> Vec<DefId> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        match typed.types.kind(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
                let fns = self.fns_of(typed, *def, FnSig::takes_self);
                fns.into_iter().filter(|d| self.accessible(*d) && applies_to(typed, *d, ty)).collect()
            }
            _ => Vec::new(),
        }
    }

    /// The consuming functions of `receiver` offered after its `.` (at `dot`): labelled `->name`, with the signature
    /// as detail and how the receiver is passed (moved or copied) as label description, filtered by the name;
    /// accepting one replaces the `.` by `->` (D101).
    fn move_items(&self, receiver: &PassedReceiver, dot: Span) -> Vec<CompletionItem> {
        let Some(range) = self.range(dot) else { return Vec::new() };
        let arrow = TextEdit { range, new_text: "->".to_string() };
        let verb = if receiver.copied { "copies" } else { "moves" };
        let passed = match &receiver.text {
            Some(text) => format!("{verb} `{text}`"),
            None => format!("{verb} the value"),
        };
        let moving = |item: CompletionItem| CompletionItem {
            label: format!("->{}", item.label),
            label_details: Some(CompletionItemLabelDetails { detail: None, description: Some(passed.clone()) }),
            filter_text: Some(item.label.clone()),
            insert_text: Some(item.label.clone()),
            additional_text_edits: Some(vec![arrow.clone()]),
            ..item
        };
        self.consuming_items(receiver.ty).into_iter().map(moving).collect()
    }

    /// The fields and methods declared for a receiver of type `ty`, after automatic dereferencing, that may be named
    /// in this file.
    pub(super) fn members_of(&self, ty: TyId) -> Vec<DefId> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let ty = dereferenced(typed, ty);
        let members = match typed.types.kind(ty) {
            TyKind::Struct { def, .. } => {
                let fields = typed.structs.get(def).into_iter().flat_map(|s| s.fields.iter().map(|f| f.def));
                let own: Vec<DefId> = fields.chain(self.methods(typed, *def)).collect();
                self.with_blanket_methods(typed, own, ty)
            }
            TyKind::Enum { def, .. } => {
                let own = self.methods(typed, *def);
                self.with_blanket_methods(typed, own, ty)
            }
            // an `ext` type has its own methods and those of its representation (D150)
            TyKind::Ext { def, .. } => {
                let own: Vec<DefId> = self.methods(typed, *def);
                let repr = typed.exts.get(def).map(|e| e.repr);
                let inherited = repr.map(|r| self.members_of(r)).unwrap_or_default();
                let inherited = inherited.into_iter().chain(repr.map(|r| self.builtin_methods_of(typed, r)).unwrap_or_default());
                let program = &self.analysis.program;
                let mut all = own;
                for f in inherited {
                    if !all.iter().any(|g| program.def(*g).name == program.def(f).name) {
                        all.push(f);
                    }
                }
                return all.into_iter().filter(|d| self.accessible(*d)).collect();
            }
            _ => Vec::new(),
        };
        members.into_iter().filter(|d| self.accessible(*d) && applies_to(typed, *d, ty)).collect()
    }

    /// The methods that the standard library declares for the built-in type `ty` (D198, D202): those whose impl
    /// covers `ty`, and for an array, a growable array or a mutable slice also those of the slices of its elements.
    fn builtin_methods_of(&self, typed: &Typed, ty: TyId) -> Vec<DefId> {
        let program = &self.analysis.program;
        let mut out: Vec<DefId> = Vec::new();
        for &f in &typed.builtin_methods {
            let is_method = fn_sig(typed, f).is_some_and(|s| s.receiver.is_some());
            if is_method && covers(typed, f, ty) && !out.iter().any(|g| program.def(*g).name == program.def(f).name) {
                out.push(f);
            }
        }
        out
    }

    /// The members `own` of the struct or enum type `ty`, followed by the methods of the standard library's blanket
    /// impls that cover it (`v.max(w)` for a copy type implementing `Ord`, D208) and that `own` does not shadow.
    fn with_blanket_methods(&self, typed: &Typed, own: Vec<DefId>, ty: TyId) -> Vec<DefId> {
        let program = &self.analysis.program;
        let mut all = own;
        for f in self.builtin_methods_of(typed, ty) {
            if !all.iter().any(|g| program.def(*g).name == program.def(f).name) {
                all.push(f);
            }
        }
        all
    }

    /// The methods of the struct or enum `def`.
    fn methods(&self, typed: &Typed, def: DefId) -> Vec<DefId> {
        self.fns_of(typed, def, |s| s.receiver.is_some())
    }

    /// The functions of the struct or enum `def` whose signature `pick` selects: those of its inherent impls, then
    /// those of the traits it implements (once per name).
    fn fns_of(&self, typed: &Typed, def: DefId, pick: impl Fn(&FnSig) -> bool) -> Vec<DefId> {
        let program = &self.analysis.program;
        let inherent = self.inherent_fns(def);
        let implemented = typed.generic.impls.iter().filter(|imp| match typed.types.kind(imp.self_ty) {
            TyKind::Struct { def: d, .. } | TyKind::Enum { def: d, .. } => *d == def,
            _ => false,
        });
        let traits = implemented.filter_map(|imp| typed.generic.traits.get(&imp.trait_));
        let traits = traits.flat_map(|t| t.members.iter().copied());
        let mut out: Vec<DefId> = Vec::new();
        for f in inherent.chain(traits) {
            if fn_sig(typed, f).is_some_and(&pick) && !out.iter().any(|g| program.def(*g).name == program.def(f).name) {
                out.push(f);
            }
        }
        out
    }

    /// The functions of the inherent impls of the struct or enum `def`.
    fn inherent_fns(&self, def: DefId) -> impl Iterator<Item = DefId> + '_ {
        let program = &self.analysis.program;
        let names_def = move |imp: &&ImplInfo| match &imp.self_ty.kind {
            ast::TypeKind::Path { path, .. } => program.resolve_path(imp.module, path) == Some(Binding::Def(def)),
            _ => false,
        };
        let inherent = program.impls.iter().filter(|imp| imp.trait_.is_none()).filter(names_def);
        inherent.flat_map(|imp| imp.fns.iter().copied())
    }

    /// Whether the definition `def` may be named in this file: public, or declared in its module.
    fn accessible(&self, def: DefId) -> bool {
        let d = self.analysis.program.def(def);
        d.is_pub || d.module == self.module
    }

    /// The items of the path `segments` (`a::b::`): the items of a module, the variants and associated functions of
    /// an enum, the associated functions of a struct, the error ids of an error set.
    fn path_items(&self, segments: &[&str]) -> Vec<CompletionItem> {
        let program = &self.analysis.program;
        let idents = segments.iter().map(|s| ast::Ident { name: s.to_string(), span: Span::new(0, 0) }).collect();
        let path = ast::Path { segments: idents, span: Span::new(0, 0) };
        match program.resolve_path(self.module, &path) {
            Some(Binding::Module(m)) => self.module_items(m),
            Some(Binding::Def(d)) => {
                // the fields of a struct are not named by paths
                let children = program.children(d).iter().copied().filter(|c| program.def(*c).kind != DefKind::Field);
                let typed = self.analysis.typed.as_ref();
                let is_assoc = |f: &DefId| typed.and_then(|t| fn_sig(t, *f)).is_some_and(|s| s.receiver.is_none());
                let fns = self.inherent_fns(d).filter(is_assoc);
                let members: Vec<DefId> = children.chain(fns).filter(|d| self.accessible(*d)).collect();
                self.def_items(members.into_iter(), Rank::Member)
            }
            _ => Vec::new(),
        }
    }

    /// The items of the module `m` that may be named here: all of this module's, the public ones of others. Each
    /// is labelled with the name it is bound to in `m`, which differs from its declaration for an import renamed
    /// with `as` (`pub use sal.fs::{ FileKind as Kind }` offers `Kind`).
    fn module_items(&self, m: ModuleId) -> Vec<CompletionItem> {
        let names = &self.analysis.program.module(m).names;
        let program = &self.analysis.program;
        let visible = names.iter().filter(|(name, b)| m == self.module || program.is_exported(m, name, b));
        visible.flat_map(|(name, b)| self.binding_items(b).into_iter().map(|item| bound_as(item, name))).collect()
    }

    /// The items for what a name of a namespace is bound to (one per overload of a function).
    fn binding_items(&self, binding: &Binding) -> Vec<CompletionItem> {
        match binding {
            Binding::Def(d) => self.def_items(std::iter::once(*d), Rank::Item),
            Binding::Fns(fs) => self.def_items(fs.iter().copied(), Rank::Item),
            Binding::Module(m) => {
                let symbol = self.table().of(Entity::Module(*m));
                symbol.map(|id| self.symbol_item(id, Rank::Item)).into_iter().collect()
            }
        }
    }

    /// The items for the definitions `defs`: from their symbols, or from the definitions for those without one
    /// (the functions the compiler implements, primitive types).
    fn def_items(&self, defs: impl Iterator<Item = DefId>, rank: Rank) -> Vec<CompletionItem> {
        let program = &self.analysis.program;
        let item = |d: DefId| match self.table().of(Entity::Def(d)) {
            Some(id) => Some(self.symbol_item(id, rank)),
            None => {
                let def = program.def(d);
                let (kind, detail) = def_kind(def.kind)?;
                Some(plain_item(&def.name, kind, detail, rank))
            }
        };
        defs.filter_map(item).collect()
    }

    /// The item for the symbol `id`: its name, its declaration as detail, its doc comment.
    fn symbol_item(&self, id: SymbolId, rank: Rank) -> CompletionItem {
        let s = self.table().symbol(id);
        let documentation = s.docs.as_ref().map(|docs| {
            Documentation::MarkupContent(MarkupContent { kind: MarkupKind::Markdown, value: docs.clone() })
        });
        CompletionItem { documentation, ..plain_item(&s.name, completion_kind(s.kind), &s.signature, rank) }
    }
}

/// The signature of the function `f`, generic or not.
fn fn_sig(typed: &Typed, f: DefId) -> Option<&FnSig> {
    typed.fns.get(&f).or_else(|| typed.generic.fns.get(&f))
}

/// Whether the function `f` of a struct or enum applies to a value of the instance `ty`: the functions of an impl of
/// other instances (`impl Node[u32]` for a `Node[i64]`, D131) do not.
fn applies_to(typed: &Typed, f: DefId, ty: TyId) -> bool {
    match fn_sig(typed, f).and_then(|s| s.self_ty) {
        Some(pattern) => typed.types.instance_args(pattern, ty).is_some(),
        None => true,
    }
}

/// Whether the impl of the function `f` of a built-in type covers a receiver of type `ty`: its self type matches
/// `ty` (or, for a slice pattern, the elements of an array, growable array or mutable slice), and the type arguments
/// this gives satisfy the bounds of the impl's parameters.
fn covers(typed: &Typed, f: DefId, ty: TyId) -> bool {
    let Some(pattern) = fn_sig(typed, f).and_then(|s| s.self_ty) else { return false };
    let args = typed.types.instance_args(pattern, ty).or_else(|| {
        let TyKind::Slice { elem: pe, .. } = typed.types.kind(pattern) else { return None };
        match typed.types.kind(ty) {
            TyKind::Array { elem, .. } | TyKind::Buffer(elem) | TyKind::Slice { mutable: true, elem } => {
                typed.types.instance_args(*pe, *elem)
            }
            _ => None,
        }
    });
    let Some(args) = args else { return false };
    let Some(generics) = typed.generic.generics.get(&f) else { return true };
    let params = generics.params.iter().take(generics.inherited);
    params.zip(args).all(|(p, a)| a.is_none_or(|a| p.bounds.iter().all(|b| bound_holds(typed, *b, a))))
}

/// Whether the type `ty` satisfies the bound `tr`, as far as completion needs it: the numeric marker traits by the
/// kind of the type, the traits every primitive type implements, and the trait impls of the program.
fn bound_holds(typed: &Typed, tr: DefId, ty: TyId) -> bool {
    let kind = typed.types.kind(ty);
    if let Some(class) = typed.generic.lang.num.class_of(tr) {
        return class.admits(kind);
    }
    let lang = &typed.generic.lang;
    let primitive = matches!(kind, TyKind::Int(_) | TyKind::Float(_) | TyKind::Char | TyKind::Bool);
    if primitive && [lang.copy, lang.clone, lang.eq, lang.ord, lang.fmt].contains(&Some(tr)) {
        return true;
    }
    if lang.copy == Some(tr) {
        match kind {
            TyKind::Struct { def, .. } => return typed.structs.get(def).is_some_and(|s| s.is_copy),
            TyKind::Enum { def, .. } => return typed.enums.get(def).is_some_and(|e| e.is_copy),
            _ => {}
        }
    }
    typed.generic.impls.iter().any(|i| i.trait_ == tr && typed.types.instance_args(i.self_ty, ty).is_some())
}

/// `item` labelled `name`, the name it is bound to (see [`FileView::module_items`]).
pub(super) fn bound_as(item: CompletionItem, name: &str) -> CompletionItem {
    if item.label == name {
        return item;
    }
    let sort_text = item.sort_text.as_ref().map(|t| t.replacen(&item.label, name, 1));
    CompletionItem { label: name.to_string(), sort_text, ..item }
}

/// An item with a label, a kind and a detail.
fn plain_item(label: &str, kind: CompletionItemKind, detail: &str, rank: Rank) -> CompletionItem {
    CompletionItem {
        label: label.to_string(),
        kind: Some(kind),
        detail: Some(detail.to_string()),
        sort_text: Some(format!("{}{label}", rank as u8)),
        ..CompletionItem::default()
    }
}

fn completion_kind(kind: SymbolKind) -> CompletionItemKind {
    match kind {
        SymbolKind::Module => CompletionItemKind::MODULE,
        SymbolKind::Struct | SymbolKind::Extension => CompletionItemKind::STRUCT,
        SymbolKind::TypeAlias => CompletionItemKind::TYPE_PARAMETER,
        SymbolKind::Enum | SymbolKind::Errset => CompletionItemKind::ENUM,
        SymbolKind::Variant | SymbolKind::ErrorId => CompletionItemKind::ENUM_MEMBER,
        SymbolKind::Field => CompletionItemKind::FIELD,
        SymbolKind::Function | SymbolKind::AssocFn => CompletionItemKind::FUNCTION,
        SymbolKind::Method => CompletionItemKind::METHOD,
        SymbolKind::Trait => CompletionItemKind::INTERFACE,
        SymbolKind::Impl => CompletionItemKind::MODULE,
        SymbolKind::Global | SymbolKind::Param | SymbolKind::Local => CompletionItemKind::VARIABLE,
    }
}

/// The kind and the detail of the item for a definition without a symbol; `None` for those that are not named in
/// source (impls).
fn def_kind(kind: DefKind) -> Option<(CompletionItemKind, &'static str)> {
    Some(match kind {
        DefKind::Module => (CompletionItemKind::MODULE, "module"),
        DefKind::Struct | DefKind::Extension => (CompletionItemKind::STRUCT, "struct"),
        DefKind::Primitive => (CompletionItemKind::STRUCT, "primitive type"),
        DefKind::TypeAlias => (CompletionItemKind::TYPE_PARAMETER, "type alias"),
        DefKind::Enum | DefKind::Errset => (CompletionItemKind::ENUM, "enum"),
        DefKind::Variant | DefKind::ErrorId => (CompletionItemKind::ENUM_MEMBER, "variant"),
        DefKind::Field => (CompletionItemKind::FIELD, "field"),
        DefKind::Fn | DefKind::AssocFn => (CompletionItemKind::FUNCTION, "function (implemented by the compiler)"),
        DefKind::Static => (CompletionItemKind::VARIABLE, "global variable"),
        DefKind::Trait => (CompletionItemKind::INTERFACE, "trait"),
        DefKind::Impl => return None,
    })
}
