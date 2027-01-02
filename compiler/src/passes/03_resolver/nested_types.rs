//! Types declared inside a struct (`docs/language-reference/src/items/structs.md`, "Types declared inside a struct").
//!
//! The parser makes each of them an item named by its path (`LexerErr::Kind`), and the module declares it under this
//! name like any other type. This module adds what is special about them: the struct they belong to, and the *scopes*
//! in which the last part of the name (`Kind`) is enough — the declaration of the struct and its `impl` blocks.

use super::{Binding, Loader, Program};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind, ModuleId};
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;

/// A span of a module in which the types declared inside `of`, and inside the structs around it, need no prefix.
#[derive(Debug, Clone, Copy)]
struct Scope {
    span: Span,
    of: DefId,
    /// the index of the innermost scope around it
    around: Option<usize>,
}

/// The scopes of one module by their start, each after those around it.
#[derive(Debug, Clone, Default)]
struct Scopes(Vec<Scope>);

impl Scopes {
    fn new(mut found: Vec<(Span, DefId)>) -> Scopes {
        found.sort_by_key(|(span, _)| (span.lo, std::cmp::Reverse(span.hi)));
        let mut scopes = Scopes::default();
        for (span, of) in found {
            let around = scopes.last_containing(scopes.0.len().checked_sub(1), span);
            scopes.0.push(Scope { span, of, around });
        }
        scopes
    }

    /// The innermost scope containing `at`.
    fn innermost(&self, at: Span) -> Option<&Scope> {
        let started = self.0.partition_point(|s| s.span.lo <= at.lo);
        self.last_containing(started.checked_sub(1), at).map(|i| &self.0[i])
    }

    /// The first scope containing `at` among the scope `from` and those around it.
    fn last_containing(&self, from: Option<usize>, at: Span) -> Option<usize> {
        std::iter::successors(from, |i| self.0[*i].around).find(|i| self.0[*i].span.contains(at))
    }
}

/// The types declared inside structs, by the struct.
#[derive(Debug, Clone, Default)]
pub struct NestedTypes {
    /// struct → the types declared directly inside it
    inside: FxHashMap<DefId, Vec<DefId>>,
    /// struct → the same types by their name without the struct
    named: FxHashMap<DefId, FxHashMap<String, DefId>>,
    /// nested type → the struct it is declared in
    outer: FxHashMap<DefId, DefId>,
    /// the type's name without the structs around it (`Kind`)
    short: FxHashMap<DefId, String>,
    scopes: FxHashMap<ModuleId, Scopes>,
}

impl NestedTypes {
    /// The type `name` declared directly inside the struct `of`.
    pub fn inside(&self, of: DefId, name: &str) -> Option<DefId> {
        self.named.get(&of)?.get(name).copied()
    }

    /// All types declared directly inside the struct `of`, in the order of the declaration.
    pub fn all_inside(&self, of: DefId) -> &[DefId] {
        self.inside.get(&of).map_or(&[], Vec::as_slice)
    }

    /// All nested types, each after the structs around it.
    pub fn all(&self) -> Vec<DefId> {
        let mut types: Vec<DefId> = self.outer.keys().copied().collect();
        types.sort();
        types
    }

    /// The struct that the type `def` is declared in.
    pub fn outer(&self, def: DefId) -> Option<DefId> {
        self.outer.get(&def).copied()
    }

    /// The name of the nested type `def` without the structs around it; `None` for every other type.
    pub fn short_name(&self, def: DefId) -> Option<&str> {
        self.short.get(&def).map(String::as_str)
    }

    /// The nested types whose name without the structs around them is `name`, in the order of their declaration.
    pub fn named(&self, name: &str) -> Vec<DefId> {
        let mut types: Vec<DefId> = self.short.iter().filter(|(_, short)| *short == name).map(|(d, _)| *d).collect();
        types.sort();
        types
    }

    /// `def` and the structs around it, from the inside out.
    pub fn chain(&self, def: DefId) -> impl Iterator<Item = DefId> {
        std::iter::successors(Some(def), |d| self.outer(*d))
    }
}

impl Program {
    /// The nested type that the first segment of `path`, written in `module`, names without its struct: inside the
    /// declaration and the `impl` blocks of the struct (and of the types inside it), where it hides an item of the
    /// module with the same name.
    pub fn nested_type_in_scope(&self, module: ModuleId, path: &ast::Path) -> Option<DefId> {
        let scopes = self.nested_types.scopes.get(&module)?;
        let first = path.segments[0].span;
        // code from a generator's template names the items of the generator's module only
        if self.expansions.scope_at(module, first) != module {
            return None;
        }
        let scope = scopes.innermost(self.expansions.nested_types_seen_from(module, first))?;
        let name = path.segments[0].name.as_str();
        let mut named = self.nested_types.chain(scope.of).filter_map(|d| self.nested_types.inside(d, name));
        named.find(|d| self.is_nested_type_visible(*d, module))
    }

    /// The nested types that need no prefix at `at` in `module`, those of the innermost struct first.
    pub fn nested_types_at(&self, module: ModuleId, at: Span) -> Vec<DefId> {
        let nested = &self.nested_types;
        let Some(scope) = nested.scopes.get(&module).and_then(|scopes| scopes.innermost(at)) else { return vec![] };
        let types = nested.chain(scope.of).flat_map(|d| nested.all_inside(d).iter().copied());
        types.filter(|d| self.is_nested_type_visible(*d, module)).collect()
    }

    fn is_nested_type_visible(&self, nested: DefId, module: ModuleId) -> bool {
        self.def(nested).is_pub || self.def(nested).module == module
    }
}

impl Loader<'_> {
    /// Declares the struct or enum `item` with the name `name`. A type declared inside a struct (its name is a path,
    /// and the struct has been declared before) is public only if the struct is public, too.
    pub(super) fn declare_type(
        &mut self,
        kind: DefKind,
        module: ModuleId,
        item: &ast::Item,
        name: &ast::Ident,
    ) -> DefId {
        let nested = name.name.rsplit_once("::").and_then(|(outer, short)| {
            match self.program.module(module).names.get(outer) {
                Some(Binding::Def(d)) => Some((*d, short)),
                _ => None,
            }
        });
        let is_pub = item.is_pub && nested.is_none_or(|(outer, _)| self.program.def(outer).is_pub);
        let def = self.new_def(kind, &name.name, module, None, is_pub, name.span);
        self.declare(module, name, def);
        if let Some((outer, short)) = nested {
            let nested = &mut self.program.nested_types;
            nested.inside.entry(outer).or_default().push(def);
            nested.named.entry(outer).or_default().entry(short.to_string()).or_insert(def);
            nested.outer.insert(def, outer);
            nested.short.insert(def, short.to_string());
        }
        def
    }

    /// Opens the scopes of the types declared inside structs, once all names are bound: the declaration of the
    /// outermost struct, that of every type inside it, and the bodies of their impls.
    pub(super) fn open_nested_scopes(&mut self) {
        let program = &self.program;
        if program.nested_types.outer.is_empty() {
            return;
        }
        let mut scopes = FxHashMap::default();
        for m in &program.modules {
            let mut found = Vec::new();
            for item in &m.ast.items {
                let of = match &item.kind {
                    ast::ItemKind::Struct(_) | ast::ItemKind::Enum(_) => {
                        program.node_defs.get(&(m.id, item.id)).copied().map(|d| (d, item.span))
                    }
                    // the body only: the names in the header are resolved outside the type
                    ast::ItemKind::Impl(imp) => match &imp.self_ty.kind {
                        ast::TypeKind::Path { path, .. } => program
                            .impl_target(m.id, path)
                            .map(|d| (d, Span::new(imp.self_ty.span.hi.min(item.span.hi), item.span.hi))),
                        _ => None,
                    },
                    _ => None,
                };
                let Some((of, span)) = of else { continue };
                let types = &program.nested_types;
                if types.inside.contains_key(&of) || types.outer.contains_key(&of) {
                    found.push((span, of));
                }
            }
            if !found.is_empty() {
                scopes.insert(m.id, Scopes::new(found));
            }
        }
        self.program.nested_types.scopes = scopes;
    }

    /// Reports the nested types whose name means something else in the struct already: a function of the struct, one of
    /// its type parameters, or the name of a struct around it.
    pub(super) fn report_nested_name_conflicts(&mut self) {
        let program = &self.program;
        let mut nested: Vec<DefId> = program.nested_types.outer.keys().copied().collect();
        nested.sort();
        for def in nested {
            let (outer, short) = (program.nested_types.outer[&def], &program.nested_types.short[&def]);
            let (d, outer_name) = (program.def(def), &program.def(outer).name);
            let error = |msg: String| {
                Diag::error(d.module, d.span, msg).hint(format!("give the type or the other item another name than `{short}`"))
            };
            if let Some(f) = program.assoc_fns(outer, short).first() {
                let msg = format!("`{outer_name}` has a type and a function named `{short}`");
                let f = program.def(*f);
                self.diags.push(
                    error(msg)
                        .label(f.module, f.span, "the function is declared here")
                        .note(format!("both would be called `{}`", d.name)),
                );
            }
            let around = program.nested_types.chain(outer).find(|o| {
                let own = program.nested_types.short_name(*o).unwrap_or(&program.def(*o).name);
                own == short
            });
            if let Some(o) = around {
                let o = program.def(o);
                self.diags.push(
                    error(format!("the type `{short}` is declared inside a struct of the same name"))
                        .label(o.module, o.span, "the struct is declared here")
                        .note(format!("inside the struct, `{short}` could mean both")),
                );
            }
        }
    }
}
