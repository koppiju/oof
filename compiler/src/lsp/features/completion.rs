//! Completion: the names in scope at the position (visible locals, the items of the module, its imports and the
//! prelude, primitive types and the keywords that may start a statement or item there), the fields and methods of the
//! receiver after `.`, the functions taking the receiver by value after `->` (also offered after the `.` of a receiver
//! that `->` may pass by value, as `->name`, D101), the free functions taking the receiver as postfix calls after `->`
//! and `.` ([`postfix`]), the items of the module, enum, struct or named enum set before `::` (also after the `.` of a
//! module, as `::name`), and the attributes after `@` / `@!` ([`attributes`]).
//!
//! Every item carries the declaration of what it names as detail (its signature, as hover shows it) and its doc
//! comment. The client filters the items by the name being written.

use std::collections::BTreeSet;

use lsp_types::{
    CompletionItem, CompletionItemKind, CompletionItemLabelDetails, Documentation, InsertTextFormat, MarkupContent,
    MarkupKind, Position, TextEdit,
};

use crate::datastructures::builtins::{self, Builtin, Owner};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Entity, SymbolId, SymbolKind};
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::datastructures::types::sigs::{FnSig, Typed};
use crate::datastructures::types::ty::{EnumSetTy, PRIMITIVE_TYPE_NAMES, TyId, TyKind};
use crate::passes::resolver::{Binding, ImplInfo};
use crate::passes::type_checker::{QueryReceiver, QueryScope, primitive_assoc_fns, receiver_methods};
use crate::utils::items::{STD_THREAD, thread_executor};

use super::FileView;
use super::context::{
    BodyAt, PassedReceiver, ReceiverAt, Trigger, dereferenced, is_in_text, is_name_char, name_chain, trigger,
};
use super::hover::builtin_text;
use postfix::{Passing, Postfix};

mod attributes;
mod named_arguments;
mod postfix;
mod use_paths;

/// The contextual keyword `spawn` after `thread::` (D232).
const SPAWN: (&str, CompletionItemKind, &str) =
    ("spawn", CompletionItemKind::KEYWORD, "thread::spawn { .. } | thread::spawn f(x): run concurrently on a new thread");

/// The contextual keyword `spawn` after an executor (D232).
const SPAWN_ON: (&str, CompletionItemKind, &str) =
    ("spawn", CompletionItemKind::KEYWORD, "e.spawn { .. } | e.spawn f(x): run concurrently on the executor");

/// The keywords that start a statement (besides expressions).
const STATEMENT_KEYWORDS: [&str; 16] = [
    "if", "while", "for", "loop", "match", "return", "break", "continue", "mut", "sync", "lock", "unsafe",
    "discard", "oof", "assume", "unreachable",
];

/// The keywords that start an expression.
const EXPRESSION_KEYWORDS: [&str; 8] = ["true", "false", "none", "some", "this", "new", "typeof", "sizeof"];

/// The keywords and contextual keywords that start an item.
const ITEM_KEYWORDS: [&str; 10] = ["struct", "enum", "trait", "impl", "extern", "use", "ext", "pub", "mut", "sync"];


/// How the items are ordered when the client does not reorder them: locals first, keywords last.
#[derive(Debug, Clone, Copy)]
enum Rank {
    Local,
    Member,
    /// a free function called with the receiver ([`postfix`])
    Postfix,
    Item,
    Primitive,
    Keyword,
}

impl FileView<'_> {
    /// The completions at `position`; `typed` is the character that triggered the request, if one did. `(` and `,`
    /// trigger completion only inside the arguments of an attribute (`@impl(`). There are none in a text.
    pub fn completion(&self, position: Position, typed: Option<&str>) -> Vec<CompletionItem> {
        let Some(offset) = self.offset(position) else { return Vec::new() };
        let source = &self.analysis.program.module(self.module).source;
        if is_in_text(source, offset) {
            return Vec::new();
        }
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
            Trigger::Member { dot: end } => {
                let dot = end + source[end..start].find('.').expect("the `.` of the trigger");
                let dot = Span::new(dot, dot + 1);
                if let Some(items) = self.module_member_items(body.as_ref(), end, dot) {
                    return items;
                }
                let Some(body) = body else { return Vec::new() };
                let receiver = self.receiver_at(&body, end);
                let mut items = receiver.as_ref().map(|r| self.member_items(&body, r)).unwrap_or_default();
                if let Some(receiver) = self.passed_receiver(&body, end) {
                    items.extend(self.move_items(&receiver, dot));
                }
                if let Some(ReceiverAt::Typed(ty)) = receiver {
                    items.extend(self.postfix_at(&body, end, ty, Passing::Link, Span::new(start, offset)));
                }
                items
            }
            Trigger::Move { arrow } => {
                let Some(body) = body else { return Vec::new() };
                let Some(ty) = self.receiver_type(&body, arrow) else { return Vec::new() };
                let mut items = self.consuming_items(ty);
                items.extend(self.postfix_at(&body, arrow, ty, Passing::Value, Span::new(start, offset)));
                items
            }
            // `oof::E` raises an error of the enclosing function
            Trigger::Path(segments) if segments == ["oof"] => self.raised_error_items(body.as_ref()),
            Trigger::Path(segments) => {
                let first = start - source[..start].chars().rev().take_while(|c| is_name_char(*c) || *c == ':').count();
                let value = body.is_some() && at_value(&source[..first]);
                let items = self.path_items(&segments, start);
                if value { self.with_conversions(items, &segments, start) } else { items }
            }
            Trigger::Name { statement } => {
                let value = body.is_some() && at_value(&source[..start]);
                let mut items = self.named_argument_items(start);
                items.extend(self.scope_items(body.as_ref(), start, statement));
                if value { self.with_conversions(items, &[], start) } else { items }
            }
        }
    }

    /// `items` for the names after the path `prefix` where a value is written at `offset`: an extension type whose call
    /// converts a value (`Meters(100)`) is inserted with its parentheses.
    fn with_conversions(&self, items: Vec<CompletionItem>, prefix: &[&str], offset: usize) -> Vec<CompletionItem> {
        let program = &self.analysis.program;
        let converts = |name: &str| {
            let path = path_of(prefix.iter().copied().chain([name]), offset);
            let named = program.resolve_path(self.module, &path);
            matches!(named, Some(Binding::Def(d)) if program.def(d).kind == DefKind::Extension && program.named_target(d).is_none())
        };
        let with_call = |item: CompletionItem| match item.kind == Some(CompletionItemKind::STRUCT) && converts(&item.label) {
            true => CompletionItem {
                insert_text: Some(format!("{}($1)", item.label)),
                insert_text_format: Some(InsertTextFormat::SNIPPET),
                ..item
            },
            false => item,
        };
        items.into_iter().map(with_call).collect()
    }

    /// The postfix items (see [`postfix`]) for the receiver of type `ty` that ends at `end` in `body`, passed as
    /// `passing`, with the name being written at `name`.
    fn postfix_at(&self, body: &BodyAt, end: usize, ty: TyId, passing: Passing, name: Span) -> Vec<CompletionItem> {
        let Some(start) = self.receiver_start(body, end) else { return Vec::new() };
        let text = &self.analysis.program.module(self.module).source[start..end];
        self.postfix_items(&Postfix { start, text, ty, passing }, name)
    }

    /// After `m.` for a module `m` bound here (`heap.`, a chain of names that no local starts): the items offered
    /// after `m::`, labelled `::name`; accepting one replaces the `.` (at `dot`) by `::`. `None` for any other
    /// receiver.
    fn module_member_items(&self, body: Option<&BodyAt>, end: usize, dot: Span) -> Option<Vec<CompletionItem>> {
        let source = &self.analysis.program.module(self.module).source;
        let chain = name_chain(source, end);
        let first = chain.first()?;
        if body.is_some_and(|b| b.local_named(first, end).is_some()) {
            return None;
        }
        let path = path_of(chain.iter().copied(), end);
        let Some(Binding::Module(m)) = self.analysis.program.resolve_path(self.module, &path) else { return None };
        Some(self.with_separator(self.module_items(m), dot, "::"))
    }

    /// The names in scope at `offset` (in `body`, if it lies in one) and the keywords that may follow.
    fn scope_items(&self, body: Option<&BodyAt>, offset: usize, statement: bool) -> Vec<CompletionItem> {
        let mut items = Vec::new();
        // in a pattern: the type of the matched value
        let matched = body.and_then(|b| Some(b.body.expr(b.scrutinee_at(offset)?).ty));
        // its variants, which bare names match (D116)
        items.extend(matched.into_iter().flat_map(|ty| self.pattern_items(ty)));
        if let Some(body) = body {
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
        // each item is labelled with the name that refers to it here: an imported module by the name its `use`
        // binds (`parser` for `use src.parser`), never by its module path, which is valid only in `use` items
        let program = &self.analysis.program;
        for name in program.visible_names(self.module) {
            let found = match program.lookup(self.module, name) {
                // the constants that fit the matched value first
                Some(Binding::Def(d)) if matched.is_some_and(|ty| self.is_constant_of(d, ty)) => {
                    self.def_items(std::iter::once(d), Rank::Local)
                }
                Some(binding) => self.binding_items(&binding),
                None => Vec::new(),
            };
            items.extend(found.into_iter().map(|item| bound_as(item, name)));
        }
        // the types declared inside the struct that `offset` belongs to need no prefix there
        let nested = program.nested_types_at(self.module, Span::new(offset, offset));
        items.extend(self.def_items(nested.into_iter(), Rank::Item));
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

    /// Whether `def` is an immutable global of the type `ty`, which can be a pattern for a matched value of this type.
    fn is_constant_of(&self, def: DefId, ty: TyId) -> bool {
        self.analysis.typed.as_ref().is_some_and(|typed| {
            let mutable = [&typed.mut_statics, &typed.sync_statics, &typed.tls_statics].iter().any(|s| s.contains(&def));
            !mutable && typed.statics.get(&def).is_some_and(|(of, _)| *of == dereferenced(typed, ty))
        })
    }

    /// The variants of the enum, or of the enums of the set, that a matched value of type `ty` holds (after
    /// automatic dereferencing).
    fn pattern_items(&self, ty: TyId) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let ty = dereferenced(typed, ty);
        match typed.types.kind(ty) {
            TyKind::Enum { def, .. } => {
                let variants = self.analysis.program.children(*def).iter().copied();
                self.def_items(variants.filter(|v| self.accessible(*v)), Rank::Local)
            }
            TyKind::EnumSet(_) => self.variant_items(ty),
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

    /// The variants after `oof::`: those of the enclosing function's error type, or, in a function without an error
    /// clause, those of every enum without payloads visible here (for a panic `oof::V!!`, D144).
    fn raised_error_items(&self, body: Option<&BodyAt>) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        match body.and_then(|b| fn_sig(typed, b.owner)).and_then(|s| s.error_ty) {
            Some(error_ty) => self.variant_items(error_ty),
            None => self.variant_name_items(self.visible_variants(typed)),
        }
    }

    /// The variants of the plain enums whose names are visible in the module (declared or imported).
    fn visible_variants(&self, typed: &Typed) -> Vec<DefId> {
        let program = &self.analysis.program;
        let visible = |set: DefId| program.lookup(self.module, &program.def(set).name) == Some(Binding::Def(set));
        let in_visible_enum = |id: &DefId| program.def(*id).parent.is_some_and(visible);
        typed.variant_ids.ids.iter().copied().filter(in_visible_enum).collect()
    }

    /// The variants of the error type `ty`, an enum set type or an enum (see [`Self::variant_name_items`]).
    fn variant_items(&self, ty: TyId) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let program = &self.analysis.program;
        let members = |atom: &DefId| program.children(*atom).to_vec();
        let ids: Vec<DefId> = match typed.types.kind(ty) {
            TyKind::EnumSet(EnumSetTy { atoms, .. }) => {
                atoms.iter().flat_map(members).collect::<BTreeSet<DefId>>().into_iter().collect()
            }
            TyKind::Enum { def, .. } => members(def),
            _ => Vec::new(),
        };
        self.variant_name_items(ids)
    }

    /// The variants `ids`, each with the declaration of its set as documentation; an id whose name occurs in several
    /// of the sets is offered qualified (`Set::ID`), as it must be written.
    fn variant_name_items(&self, ids: Vec<DefId>) -> Vec<CompletionItem> {
        let program = &self.analysis.program;
        let name = |d: &DefId| program.def(*d).name.as_str();
        let ambiguous = |d: &DefId| ids.iter().filter(|e| name(e) == name(d)).count() > 1;
        let mut items = Vec::new();
        for id in ids.iter().filter(|d| self.accessible(**d)) {
            let Some(mut item) = self.def_items(std::iter::once(*id), Rank::Member).pop() else { continue };
            let set = program.def(*id).parent.and_then(|s| self.table().of(Entity::Def(s)));
            if let Some(set) = set {
                if ambiguous(id) {
                    item.label = format!("{}::{}", self.qualified_name(set), item.label);
                }
                let docs = self.docs(set).map(|d| format!("\n\n{d}")).unwrap_or_default();
                let value = format!("```oof\n{}\n```{docs}", self.signature(set));
                item.documentation =
                    item.documentation.or(Some(Documentation::MarkupContent(MarkupContent { kind: MarkupKind::Markdown, value })));
            }
            items.push(item);
        }
        items
    }

    /// The fields and methods of `receiver` (in `body`), the elements of a tuple: what may follow its `.`, as the type
    /// checker resolves member access and method calls (one item per name). Private members only in the module
    /// that declares them.
    fn member_items(&self, body: &BodyAt, receiver: &ReceiverAt) -> Vec<CompletionItem> {
        let mut items = match receiver {
            ReceiverAt::Typed(ty) => self.field_items(*ty),
            // the literal is an array of characters
            ReceiverAt::Literal(ast::Lit::Str(_)) => builtin_items(&[Owner::Sequence]),
            ReceiverAt::Literal(_) => Vec::new(),
        };
        for def in self.methods_of(body.owner, receiver.query()) {
            let name = &self.analysis.program.def(def).name;
            if !items.iter().any(|i| &i.label == name) {
                let item = self.def_items(std::iter::once(def), Rank::Member).pop();
                items.extend(item.map(|i| self.with_trait_import(i, def)));
            }
        }
        items
    }

    /// The fields of a value of type `ty`, after automatic dereferencing (those of an `ext` type's representation),
    /// with the built-in members that are no methods of a declaration (`len` of a sequence, `push` of a growable
    /// array, `write` of a formatter).
    fn field_items(&self, ty: TyId) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let builtin = builtin_items(self.builtin_owners(ty));
        match typed.types.kind(dereferenced(typed, ty)) {
            TyKind::Struct { def, .. } => {
                let fields = typed.structs.get(def).into_iter().flat_map(|s| s.fields.iter().map(|f| f.def));
                let mut items = self.def_items(fields.filter(|f| self.accessible(*f)), Rank::Member);
                items.extend(builtin);
                if thread_executor(&self.analysis.program, *def).is_some() {
                    items.push(plain_item(SPAWN_ON.0, SPAWN_ON.1, SPAWN_ON.2, Rank::Member));
                }
                items
            }
            // the elements of a tuple: by their names, or `0`, `1`, ..
            TyKind::Tuple(tuple) => {
                let element = |(i, e): (usize, &TyId)| {
                    let name = tuple.shown_name(i);
                    let detail = format!("{} {name}", self.ty_text(*e));
                    plain_item(&name, CompletionItemKind::FIELD, &detail, Rank::Member)
                };
                tuple.iter().enumerate().map(element).collect()
            }
            TyKind::Ext { def, .. } => typed.exts.get(def).map(|e| self.field_items(e.repr)).unwrap_or_default(),
            // `join` and `cancel` are not called with `.`
            TyKind::Future(_) => Vec::new(),
            _ => builtin,
        }
    }

    /// What the members belong to that the compiler provides for a value of type `ty` (after automatic
    /// dereferencing).
    pub(super) fn builtin_owners(&self, ty: TyId) -> &'static [Owner] {
        let Some(typed) = self.analysis.typed.as_ref() else { return &[] };
        match typed.types.kind(dereferenced(typed, ty)) {
            TyKind::Buffer(_) => &[Owner::Sequence, Owner::Buffer],
            TyKind::Array { .. } | TyKind::Slice { .. } => &[Owner::Sequence],
            TyKind::Struct { def, .. } if typed.generic.lang.formatter == Some(*def) => &[Owner::Formatter],
            TyKind::Future(_) => &[Owner::Future],
            _ => &[],
        }
    }

    /// The methods that a call on `receiver` (in the body of `owner`) may call and that may be named here (see
    /// [`receiver_methods`]).
    pub(super) fn methods_of(&self, owner: DefId, receiver: QueryReceiver) -> Vec<DefId> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let scope = QueryScope { module: self.module, owner: Some(owner) };
        let methods = receiver_methods(&self.analysis.program, typed, scope, receiver);
        methods.into_iter().filter(|d| self.accessible(*d)).collect()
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
    /// functions taking `Self` by value, `join` and `cancel` of a future.
    fn consuming_items(&self, ty: TyId) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        match typed.types.kind(ty) {
            TyKind::Future(_) => builtin_items(&[Owner::Future]),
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

    /// The items of the path `segments` (`a::b::`) that ends at `offset`: the items of a module, the variants and
    /// associated functions of an enum, the associated functions of a struct and the types declared inside it, the
    /// variants of an enum set, the associated functions and constants of a primitive type. A name that nothing in
    /// scope has may be the last part of the name of a nested type (`Kind::` where a `LexerErr::Kind` is expected).
    fn path_items(&self, segments: &[&str], offset: usize) -> Vec<CompletionItem> {
        if let [name] = segments
            && let Some(typed) = self.analysis.typed.as_ref()
        {
            let scope = QueryScope { module: self.module, owner: None };
            let fns = primitive_assoc_fns(&self.analysis.program, typed, scope, name);
            if !fns.is_empty() {
                let accessible = fns.into_iter().filter(|f| self.accessible(*f));
                return accessible.filter_map(|f| self.primitive_member_item(f, name)).collect();
            }
        }
        let program = &self.analysis.program;
        let typed = self.analysis.typed.as_ref();
        match program.resolve_path(self.module, &path_of(segments.iter().copied(), offset)) {
            Some(Binding::Module(m)) if program.module(m).name == STD_THREAD => {
                let mut items = self.module_items(m);
                items.push(plain_item(SPAWN.0, SPAWN.1, SPAWN.2, Rank::Item));
                items
            }
            Some(Binding::Module(m)) => self.module_items(m),
            // a union enum or an alias of an enum set (D228, D234)
            Some(Binding::Def(d))
                if let Some(set) = typed.and_then(|t| t.aliases.expansion(d))
                    && matches!(typed.map(|t| t.types.kind(set)), Some(TyKind::EnumSet(_))) =>
            {
                self.variant_items(set)
            }
            Some(Binding::Def(d)) => self.type_member_items(d),
            None if let [name] = segments => {
                let nested = program.nested_types.named(name).into_iter().filter(|d| self.accessible(*d));
                nested.flat_map(|d| self.type_member_items(d)).collect()
            }
            _ => Vec::new(),
        }
    }

    /// What a path names in the struct or enum `def`: the types declared inside it, its variants, and its associated
    /// functions.
    fn type_member_items(&self, def: DefId) -> Vec<CompletionItem> {
        let program = &self.analysis.program;
        let typed = self.analysis.typed.as_ref();
        let types = program.nested_types.all_inside(def).iter().copied();
        // the fields of a struct are not named by paths
        let children = program.children(def).iter().copied().filter(|c| program.def(*c).kind != DefKind::Field);
        let is_assoc = |f: &DefId| typed.and_then(|t| fn_sig(t, *f)).is_some_and(|s| s.receiver.is_none());
        let members = types.chain(children).chain(self.inherent_fns(def).filter(is_assoc));
        self.def_items(members.filter(|d| self.accessible(*d)), Rank::Member)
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

    /// The item for the associated function or constant `def` of the primitive type `through` (`u8` in `u8::`).
    fn primitive_member_item(&self, def: DefId, through: &str) -> Option<CompletionItem> {
        match self.table().of(Entity::Def(def)) {
            Some(id) if self.table().symbol(id).kind == SymbolKind::AssocConst => {
                Some(self.constant_item(id, def, Some(through), Rank::Member))
            }
            _ => self.def_items(std::iter::once(def), Rank::Member).pop(),
        }
    }

    /// The item for the associated constant `def` (symbol `id`, see [`FileView::constant_view`]): a constant, with
    /// its declaration for the type it is named through as detail (`u8 MAX = 255`); accepting it inserts the name
    /// only.
    fn constant_item(&self, id: SymbolId, def: DefId, through: Option<&str>, rank: Rank) -> CompletionItem {
        let view = self.constant_view(id, def, through);
        let mut value = view.kind_text();
        if let Some(docs) = self.docs(id) {
            value = format!("{value}\n\n{docs}");
        }
        let documentation = Documentation::MarkupContent(MarkupContent { kind: MarkupKind::Markdown, value });
        let name = &self.table().symbol(id).name;
        CompletionItem {
            documentation: Some(documentation),
            ..plain_item(name, CompletionItemKind::CONSTANT, &view.declaration, rank)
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
                if let Some(builtin) = builtins::function(&program.module(def.module).name, &def.name) {
                    return Some(builtin_item(builtin, CompletionItemKind::FUNCTION, rank));
                }
                let (kind, detail) = def_kind(def.kind)?;
                Some(plain_item(&def.name, kind, detail, rank))
            }
        };
        defs.filter_map(item).collect()
    }

    /// The item for the symbol `id`: its name, its declaration as detail, its doc comment.
    fn symbol_item(&self, id: SymbolId, rank: Rank) -> CompletionItem {
        let s = self.table().symbol(id);
        if let (SymbolKind::AssocConst, Entity::Def(def)) = (s.kind, self.table().entity(id)) {
            return self.constant_item(id, def, None, rank);
        }
        let documentation =
            self.docs(id).map(|value| Documentation::MarkupContent(MarkupContent { kind: MarkupKind::Markdown, value }));
        CompletionItem { documentation, ..plain_item(&s.name, completion_kind(s.kind), &self.signature(id), rank) }
    }
}

/// Whether the code `before` a name leaves room only for a value: after `=`, `(`, `,`, an operator or `return`. After
/// a line break, `as` or `[`, the name may be that of a type.
fn at_value(before: &str) -> bool {
    let before = before.trim_end_matches([' ', '\t']);
    before.ends_with(['=', '(', ',', '+', '-', '*', '/', '%', '<', '>', '|', '!'])
        || before.strip_suffix("return").is_some_and(|b| !b.ends_with(is_name_char))
}

/// The path `a::b::c` of the names `segments`, to resolve as written at `offset`.
fn path_of<'s>(segments: impl Iterator<Item = &'s str>, offset: usize) -> ast::Path {
    let span = Span::new(offset, offset);
    let idents = segments.map(|s| ast::Ident { name: s.to_string(), span }).collect();
    ast::Path { segments: idents, span }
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

/// `item` labelled `name`, the name it is bound to (see [`FileView::module_items`]).
pub(super) fn bound_as(item: CompletionItem, name: &str) -> CompletionItem {
    if item.label == name {
        return item;
    }
    let sort_text = item.sort_text.as_ref().map(|t| t.replacen(&item.label, name, 1));
    CompletionItem { label: name.to_string(), sort_text, ..item }
}

/// The items for the members that the compiler provides for values of `owners`.
fn builtin_items(owners: &[Owner]) -> Vec<CompletionItem> {
    let item = |b| {
        let kind = if b == builtins::LEN { CompletionItemKind::FIELD } else { CompletionItemKind::METHOD };
        builtin_item(b, kind, Rank::Member)
    };
    owners.iter().flat_map(|owner| builtins::members(*owner)).map(item).collect()
}

/// The item for something that the compiler provides, with the text that hover shows.
fn builtin_item(builtin: &Builtin, kind: CompletionItemKind, rank: Rank) -> CompletionItem {
    let value = builtin_text(builtin, false);
    let documentation = Some(Documentation::MarkupContent(MarkupContent { kind: MarkupKind::Markdown, value }));
    CompletionItem { documentation, ..plain_item(builtin.name, kind, builtin.declaration, rank) }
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
        SymbolKind::Enum => CompletionItemKind::ENUM,
        SymbolKind::Variant => CompletionItemKind::ENUM_MEMBER,
        SymbolKind::Field => CompletionItemKind::FIELD,
        SymbolKind::Function | SymbolKind::AssocFn => CompletionItemKind::FUNCTION,
        SymbolKind::Method => CompletionItemKind::METHOD,
        SymbolKind::AssocConst => CompletionItemKind::CONSTANT,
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
        DefKind::Enum | DefKind::UnionEnum => (CompletionItemKind::ENUM, "enum"),
        DefKind::Variant => (CompletionItemKind::ENUM_MEMBER, "variant"),
        DefKind::Field => (CompletionItemKind::FIELD, "field"),
        DefKind::Fn | DefKind::AssocFn => (CompletionItemKind::FUNCTION, "function (implemented by the compiler)"),
        DefKind::Static => (CompletionItemKind::VARIABLE, "global variable"),
        DefKind::Trait => (CompletionItemKind::INTERFACE, "trait"),
        DefKind::Impl | DefKind::Default => return None,
    })
}
