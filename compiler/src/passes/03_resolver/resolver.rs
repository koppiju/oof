//! Module loading and item-level name resolution.
//!
//! This pass
//!
//! 1. loads the root module and, transitively, every module named by a `use` or `ext` item,
//! 2. creates a definition (`DefId`) for every item, field, variant, error id and method,
//! 3. builds the namespace of every module: the items declared in it and the names imported by `use`.
//!
//! Names inside function bodies (locals, paths in expressions) are resolved later by the type checker,
//! using the module namespaces built here (`Program::lookup`).

use std::collections::{BTreeSet, HashMap, HashSet};
use std::path::{Path as FsPath, PathBuf};
use std::sync::Arc;

use crate::datastructures::types::def::{Def, DefId, DefKind, Defs, ModuleId};
use crate::utils::diag::{Diag, Diags};
use crate::utils::suggest::closest;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::library::PreludeModules;
use crate::datastructures::ir::ast::{self, ItemKind, NodeId, UseTree};
use crate::passes::parser::with_parser_stack;
use crate::datastructures::span::Span;

mod conformance;
mod destructors;
mod layers;
mod library;
mod parsed;
mod prelude_index;
mod scope;
mod sources;
mod unloaded_traits;

pub use destructors::DROP;
pub use layers::{DEFAULT_PORT, Layer, is_runtime_function, module_file};
use layers::ExternRule;
pub use library::{Library, embedded_files, is_stderr_print};
use library::DEPENDENCY_ROOT;
use prelude_index::PreludeIndex;

pub use sources::{DiskSources, Overlay, SourceProvider};
pub use unloaded_traits::{ImplTarget, UnloadedTrait};

/// What a name in a module namespace refers to.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Binding {
    Def(DefId),
    /// one or more overloads of a function
    Fns(Vec<DefId>),
    Module(ModuleId),
}

#[derive(Debug, Clone)]
pub struct ModuleData {
    pub id: ModuleId,
    /// dotted name, e.g. `src.util.list` or `std.io`; the root module `main.oof` is `src.main`
    pub name: String,
    pub file: PathBuf,
    pub source: String,
    /// the syntax tree, shared with the cache of parsed library modules
    pub ast: Arc<ast::Module>,
    pub names: HashMap<String, Binding>,
    /// modules whose public items are imported with `use M::*`
    pub globs: Vec<ModuleId>,
    /// the modules named by the `use` items of the module (each once), in source order
    pub uses: Vec<ModuleId>,
    /// the names bound by its `pub use` items: re-exported, part of the module's interface (a private `use`
    /// binds a name only inside the module)
    pub exports: HashSet<String>,
}

impl ModuleData {
    /// The name of the module in messages: its path relative to the source root (`main`, `net.http`), or its full
    /// dotted name for the standard library (`std.io`).
    pub fn display_name(&self) -> &str {
        self.name.strip_prefix(SOURCE_ROOT).and_then(|n| n.strip_prefix('.')).unwrap_or(&self.name)
    }

    /// Whether the module belongs to liboof, the library shipped with the compiler (`estd`, `std`, `sal` or `cix`).
    pub fn is_library(&self) -> bool {
        Layer::of_module(&self.name).is_some()
    }
}

#[derive(Debug, Clone)]
pub struct ImplInfo {
    pub def: DefId,
    pub module: ModuleId,
    /// AST node id of the impl item
    pub node: NodeId,
    pub trait_: Option<ast::Path>,
    pub self_ty: ast::Type,
    /// methods and associated functions, by name (overloads possible)
    pub fns: Vec<DefId>,
}

/// The type a type alias or an `ext` type is made from, as written.
#[derive(Debug, Clone)]
pub enum TypeTarget {
    /// `use <type> as Name`, `ext <type> as Name`
    Written(ast::Type),
    /// an entry `name` of `ext path::{..}`, with the dotted name of the module at the path
    Entry { module: String, name: String },
}

#[derive(Debug, Clone, Default)]
pub struct Program {
    pub modules: Vec<ModuleData>,
    pub defs: Defs,
    /// the definition created for an AST node (items, fields, variants, methods)
    pub node_defs: HashMap<(ModuleId, NodeId), DefId>,
    /// struct → fields, enum → variants (also the error ids of an `errset` enumeration)
    pub children: HashMap<DefId, Vec<DefId>>,
    /// the enums declared by an `errset` enumeration (D228: `errset E(A, B)` declares the enum `E` without payloads,
    /// whose name denotes the set of its variants, the *error ids*)
    pub errset_enums: HashSet<DefId>,
    /// the type aliases declared by an `errset` union (`errset U = A | B`, D228) → the operands as written (resolved
    /// by the type checker)
    pub errset_unions: HashMap<DefId, Vec<ast::Path>>,
    pub impls: Vec<ImplInfo>,
    /// type alias or `ext` type → the type it is made from (D150; lowered by the type checker)
    pub type_targets: HashMap<DefId, TypeTarget>,
    /// functions of the embedded standard library that the compiler implements directly
    pub intrinsics: HashMap<DefId, Intrinsic>,
    /// the module containing `main`
    pub root: ModuleId,
    /// the prelude module ([`PRELUDE`]), loaded with every program
    pub prelude: Option<ModuleId>,
    /// the modules imported by the prelude that the program does not need and that were therefore not loaded
    /// ([`PreludeModules::Used`]), sorted
    pub deferred_prelude: Vec<String>,
}

/// The first component of the dotted names of the program's own modules: the source root, the directory of the root
/// module.
pub const SOURCE_ROOT: &str = "src";

/// The dotted name of the root module `file` (`src.main` for `main.oof`): a module is named after its file.
fn root_module_name(file: &FsPath) -> String {
    let stem = file.file_stem().and_then(|s| s.to_str()).unwrap_or("main");
    format!("{SOURCE_ROOT}.{stem}")
}

/// The module whose public names are available in every module (`docs/language-reference/src/items/modules.md#name-resolution`).
pub const PRELUDE: &str = "std.prelude";

/// The module declaring the numeric marker traits (`docs/language-reference/src/cix/num.md`).
pub const NUM_MODULE: &str = "cix.num";

/// The source of the library module `name` and the names of the intrinsic functions it declares (for tools that
/// list a module's items without loading it).
pub fn library_module(name: &str) -> Option<(&'static str, Vec<&'static str>)> {
    let source = Library::embedded().source(name)?;
    Some((source, library::intrinsics(name).iter().map(|(n, _)| *n).collect()))
}

/// The span of the name that a `use` item of `module` binds to `name` (the entry, its alias or the module path), if
/// a `use` binds it.
fn import_span(module: &ModuleData, name: &str) -> Option<Span> {
    module.ast.items.iter().find_map(|item| {
        let ItemKind::Use(u) = &item.kind else { return None };
        match &u.tree {
            UseTree::Items(entries) => entries.iter().find_map(|e| {
                let bound = e.alias.as_ref().unwrap_or(&e.name);
                (bound.name == name).then_some(bound.span)
            }),
            UseTree::Module { alias } => {
                let bound = alias.as_ref().or(u.module.last())?;
                (bound.name == name).then_some(bound.span)
            }
            UseTree::Glob => None,
        }
    })
}

/// The dotted name and file of the module that the `use`/`ext` path `names` (`.a.b` if `relative`) names in the
/// module `from`, with the source root `src_dir` (`docs/language-reference/src/items/modules.md#module-paths`); `None`
/// for a path that starts with neither `.`, `src` nor the root of a library layer (`estd`, `std`, `sal`, `cix`).
/// Library modules have no file: theirs is their name.
pub fn module_target(from: &ModuleData, src_dir: &FsPath, relative: bool, names: &[&str]) -> Option<(String, PathBuf)> {
    let in_dir = |mut file: PathBuf, names: &[&str]| {
        file.extend(names);
        file.set_extension("oof");
        file
    };
    if relative {
        let dir_name = from.name.rsplit_once('.').map_or(SOURCE_ROOT, |(dir, _)| dir);
        let dir = from.file.parent().map(FsPath::to_path_buf).unwrap_or_default();
        return Some((format!("{dir_name}.{}", names.join(".")), in_dir(dir, names)));
    }
    match names.first() {
        Some(&SOURCE_ROOT) => Some((names.join("."), in_dir(src_dir.to_path_buf(), &names[1..]))),
        Some(root) if Layer::ALL.iter().any(|l| l.root() == *root) => {
            Some((names.join("."), PathBuf::from(names.join("."))))
        }
        _ => None,
    }
}

impl Program {
    /// The source root: the directory of the root module.
    pub fn source_root(&self) -> PathBuf {
        let root = self.modules.get(self.root.0 as usize);
        root.and_then(|m| m.file.parent()).map(FsPath::to_path_buf).unwrap_or_default()
    }

    pub fn module(&self, id: ModuleId) -> &ModuleData {
        &self.modules[id.0 as usize]
    }

    /// Whether `def` is an error id: a variant of an enum declared by an `errset` enumeration (D228).
    pub fn is_error_id(&self, def: DefId) -> bool {
        let d = self.def(def);
        d.kind == DefKind::Variant && d.parent.is_some_and(|set| self.errset_enums.contains(&set))
    }

    /// Whether `def` is declared by `errset`: an enumeration (an enum) or a union (a type alias), D228.
    pub fn is_errset(&self, def: DefId) -> bool {
        self.errset_enums.contains(&def) || self.errset_unions.contains_key(&def)
    }

    /// Whether the root module could be loaded (a program whose root file is unreadable has only the prelude).
    pub fn has_root(&self) -> bool {
        self.modules.get(self.root.0 as usize).is_some_and(|m| Some(m.id) != self.prelude)
    }

    pub fn def(&self, id: DefId) -> &Def {
        self.defs.get(id)
    }

    pub fn children(&self, id: DefId) -> &[DefId] {
        self.children.get(&id).map(|v| v.as_slice()).unwrap_or(&[])
    }

    /// The module with the dotted name `name` (`std.cmp`), if the program loaded it.
    pub fn module_named(&self, name: &str) -> Option<ModuleId> {
        self.modules.iter().find(|m| m.name == name).map(|m| m.id)
    }

    /// Looks up an unqualified name in the namespace of a module (declared items and explicit imports first,
    /// then glob imports, then the prelude).
    pub fn lookup(&self, module: ModuleId, name: &str) -> Option<Binding> {
        let m = self.module(module);
        if let Some(b) = m.names.get(name) {
            return Some(b.clone());
        }
        for glob in &m.globs {
            if let Some(b) = self.module(*glob).names.get(name)
                && self.is_exported(*glob, name, b)
            {
                return Some(b.clone());
            }
        }
        let prelude = self.prelude?;
        self.module(prelude).names.get(name).filter(|b| self.is_exported(prelude, name, b)).cloned()
    }

    /// The names visible in `module`: its own, the public ones of its glob imports and of the prelude.
    pub fn visible_names(&self, module: ModuleId) -> Vec<&str> {
        let m = self.module(module);
        let public = |mid: ModuleId| {
            let names = &self.module(mid).names;
            names.iter().filter(|(n, b)| self.is_exported(mid, n, b)).map(|(n, _)| n.as_str()).collect::<Vec<_>>()
        };
        let mut out: Vec<&str> = m.names.keys().map(String::as_str).collect();
        for glob in &m.globs {
            out.extend(public(*glob));
        }
        out.extend(self.prelude.map(public).unwrap_or_default());
        out.sort();
        out
    }

    /// Resolves a path `a::b::c` relative to a module. Every segment but the last must name a module
    /// or an item with children (enum → variant, errset → error id, struct/impl → associated function).
    pub fn resolve_path(&self, module: ModuleId, path: &ast::Path) -> Option<Binding> {
        let mut bindings = self.resolve_path_prefixes(module, path);
        if bindings.len() == path.segments.len() { bindings.pop() } else { None }
    }

    /// What each segment of the path `a::b::c` resolves to (see [`Program::resolve_path`]), up to the first segment
    /// that does not resolve.
    pub fn resolve_path_prefixes(&self, module: ModuleId, path: &ast::Path) -> Vec<Binding> {
        match self.lookup(module, &path.segments[0].name) {
            Some(first) => self.resolve_members(module, first, &path.segments[1..]),
            None => Vec::new(),
        }
    }

    /// `first` followed by what each of the `members` (`::a::b`) resolves to in turn, seen from `module`, up to the
    /// first member that does not resolve.
    pub fn resolve_members(&self, module: ModuleId, first: Binding, members: &[ast::Ident]) -> Vec<Binding> {
        let mut bindings = Vec::new();
        let mut current = first;
        for seg in members {
            let Some(next) = self.member(module, &current, &seg.name) else { break };
            bindings.push(std::mem::replace(&mut current, next));
        }
        bindings.push(current);
        bindings
    }

    /// The member `name` of what `of` resolves to, seen from `module`: an item of a module (public unless `module`
    /// itself), a child of an item, or the associated functions of a struct or enum.
    fn member(&self, module: ModuleId, of: &Binding, name: &str) -> Option<Binding> {
        match of {
            Binding::Module(m) => {
                let b = self.module(*m).names.get(name)?.clone();
                (*m == module || self.is_exported(*m, name, &b)).then_some(b)
            }
            Binding::Def(d) if self.def(*d).kind == DefKind::TypeAlias => {
                let target = self.named_target(*d)?;
                self.member(module, &target, name)
            }
            // the associated functions of an `ext` type, then the members of the type it extends
            Binding::Def(d) if self.def(*d).kind == DefKind::Extension => {
                let fns = self.assoc_fns(*d, name);
                if !fns.is_empty() {
                    return Some(Binding::Fns(fns));
                }
                let target = self.named_target(*d)?;
                self.member(module, &target, name)
            }
            Binding::Def(d) => {
                if let Some(child) = self.children(*d).iter().copied().find(|c| self.def(*c).name == name) {
                    return Some(Binding::Def(child));
                }
                // associated functions of inherent impls of a struct or enum
                let fns = self.assoc_fns(*d, name);
                (!fns.is_empty()).then_some(Binding::Fns(fns))
            }
            Binding::Fns(_) => None,
        }
    }

    /// What the type alias or `ext` type `def` is made from if that is a named type (`Vec` for `use Vec[u32] as V`),
    /// through further aliases, so that `V::new()` names the members of `Vec`. `None` for other types and cyclic
    /// aliases.
    pub fn named_target(&self, def: DefId) -> Option<Binding> {
        let mut current = def;
        for _ in 0..16 {
            let target = match self.type_targets.get(&current)? {
                TypeTarget::Written(ty) => {
                    let ast::TypeKind::Path { path, .. } = &ty.kind else { return None };
                    self.resolve_path(self.def(current).module, path)?
                }
                TypeTarget::Entry { module, name } => self.module(self.module_named(module)?).names.get(name)?.clone(),
            };
            match target {
                // an alias of a type alias names what that alias names; an error set union is a set type
                Binding::Def(d) if self.def(d).kind == DefKind::TypeAlias && !self.errset_unions.contains_key(&d) => {
                    current = d
                }
                target => return Some(target),
            }
        }
        None
    }

    /// Associated functions and methods named `name` in inherent impls whose self type names `ty`.
    pub fn assoc_fns(&self, ty: DefId, name: &str) -> Vec<DefId> {
        self.inherent_fns(ty).into_iter().filter(|f| self.def(*f).name == name).collect()
    }

    /// All associated functions and methods in inherent impls whose self type names `ty`, by declaration order.
    pub fn inherent_fns(&self, ty: DefId) -> Vec<DefId> {
        let mut out = Vec::new();
        for imp in &self.impls {
            if imp.trait_.is_some() {
                continue;
            }
            if let ast::TypeKind::Path { path, .. } = &imp.self_ty.kind
                && self.resolve_path(imp.module, path) == Some(Binding::Def(ty))
            {
                out.extend(imp.fns.iter().copied());
            }
        }
        out
    }

    /// Whether the name `name` of `module`, bound to `b`, belongs to the module's interface, so that other modules
    /// can name it: a public item declared in the module, or a name re-exported with `pub use`. A name imported
    /// with a private `use` is never re-exported (`docs/language-reference/src/items/modules.md#re-exports`).
    pub fn is_exported(&self, module: ModuleId, name: &str, b: &Binding) -> bool {
        let declared_pub = |d: &DefId| self.def(*d).is_pub && self.def(*d).module == module;
        match b {
            _ if self.module(module).exports.contains(name) => true,
            Binding::Def(d) => declared_pub(d),
            Binding::Fns(fs) => fs.iter().any(declared_pub),
            Binding::Module(_) => false,
        }
    }

    /// The error for naming `name` of the module `target` (bound to `b` there, not exported) at `span` in
    /// `module`: the item is private to `target`, or `target` imports it without re-exporting it.
    pub fn not_exported_error(&self, module: ModuleId, span: Span, target: ModuleId, name: &str, b: &Binding) -> Diag {
        let target_data = self.module(target);
        let target_name = &target_data.name;
        let origin = match b {
            Binding::Def(d) => Some(*d),
            Binding::Fns(fs) => fs.first().copied(),
            Binding::Module(_) => None,
        };
        match origin.map(|d| (d, self.def(d))) {
            Some((_, def)) if def.module == target => {
                Diag::error(module, span, format!("'{name}' is private to module '{target_name}'"))
                    .label(def.module, def.span, "declared here without `pub`")
                    .note("only `pub` items can be imported by other modules")
                    .hint(format!("declare '{name}' `pub` in module '{target_name}'"))
            }
            _ => {
                let msg = format!("'{name}' is imported by module '{target_name}' but not re-exported");
                let mut d = Diag::error(module, span, msg)
                    .note("a `use` without `pub` binds the name only inside its module");
                if !target_data.is_library()
                    && let Some(import) = import_span(target_data, name)
                {
                    d = d.label(target, import, "imported here without `pub`");
                }
                let from = match origin.map(|d| self.def(d)) {
                    Some(def) => {
                        let entry = if def.name == name { def.name.clone() } else { format!("{} as {name}", def.name) };
                        format!("use {}::{{ {entry} }}", self.module(def.module).name)
                    }
                    None => match b {
                        Binding::Module(m) => format!("use {}", self.module(*m).name),
                        _ => unreachable!("only modules have no definition"),
                    },
                };
                d = d.hint(format!("import it from where it is declared: `{from}`"));
                if !target_data.is_library() {
                    d = d.hint(format!("or re-export it: make the import `pub use` in module '{target_name}'"));
                }
                d
            }
        }
    }
}

/// Loads `root_file` and all modules it (transitively) uses from disk, and resolves their item-level names.
pub fn load_program(root_file: &FsPath, diags: &mut Diags) -> Program {
    load_program_from(root_file, &DiskSources, diags)
}

/// Like [`load_program`], reading the module files through `sources`.
pub fn load_program_from(root_file: &FsPath, sources: &dyn SourceProvider, diags: &mut Diags) -> Program {
    load_program_with(root_file, sources, PreludeModules::Used, diags)
}

/// Like [`load_program_from`], loading the modules of the prelude selected by `prelude`.
pub fn load_program_with(
    root_file: &FsPath,
    sources: &dyn SourceProvider,
    prelude: PreludeModules,
    diags: &mut Diags,
) -> Program {
    with_parser_stack(|| load_program_here(root_file, sources, prelude, diags))
}

/// [`load_program_with`] on the current thread.
fn load_program_here(
    root_file: &FsPath,
    sources: &dyn SourceProvider,
    prelude: PreludeModules,
    diags: &mut Diags,
) -> Program {
    let src_dir = root_file.parent().map(|p| p.to_path_buf()).unwrap_or_default();
    let mut loader = Loader::new(src_dir, sources, Library::embedded(), prelude, diags);
    let root = loader.load_file(root_module_name(root_file), root_file.to_path_buf(), None);
    loader.program.root = root.unwrap_or(ModuleId(0));
    loader.finish()
}

/// Loads a program consisting of a single module given as source text (used by tests).
pub fn load_source(source: &str, diags: &mut Diags) -> Program {
    load_source_with(source, Library::embedded(), diags)
}

/// Like [`load_source`], with the library modules taken from `library`.
pub(crate) fn load_source_with(source: &str, library: &Library, diags: &mut Diags) -> Program {
    with_parser_stack(|| load_source_here(source, library, diags))
}

/// [`load_source_with`] on the current thread.
fn load_source_here(source: &str, library: &Library, diags: &mut Diags) -> Program {
    let mut loader = Loader::new(PathBuf::new(), &DiskSources, library, PreludeModules::Used, diags);
    let id = loader.add_module(root_module_name(FsPath::new("main.oof")), PathBuf::from("<input>"), source.to_string());
    loader.program.root = id;
    loader.finish()
}

struct Loader<'a> {
    program: Program,
    by_name: HashMap<String, ModuleId>,
    src_dir: PathBuf,
    sources: &'a dyn SourceProvider,
    library: &'a Library,
    /// which modules imported by the prelude are loaded
    prelude_modules: PreludeModules,
    /// the modules imported by the prelude that are not loaded (yet), because no loaded module needs them
    deferred: BTreeSet<String>,
    diags: &'a mut Diags,
}

impl<'a> Loader<'a> {
    fn new(
        src_dir: PathBuf,
        sources: &'a dyn SourceProvider,
        library: &'a Library,
        prelude_modules: PreludeModules,
        diags: &'a mut Diags,
    ) -> Self {
        let (program, by_name, deferred) = (Program::default(), HashMap::new(), BTreeSet::new());
        Loader { program, by_name, src_dir, sources, library, prelude_modules, deferred, diags }
    }

    /// Collects the root module and, transitively, every module it uses, then the prelude (after the program's own
    /// modules, so that their definitions keep their ids) and the modules it imports that the program needs;
    /// resolves the imports once all modules are known.
    fn finish(mut self) -> Program {
        let mut next = self.collect_from(0);
        let index = (self.prelude_modules == PreludeModules::Used).then(|| self.library.prelude_index());
        if let Some(index) = &index {
            self.deferred = index.deferrable().filter(|m| !self.by_name.contains_key(*m)).map(String::from).collect();
        }
        let prelude = self.load_file(PRELUDE.to_string(), PathBuf::from(PRELUDE), None);
        self.program.prelude = prelude;
        next = self.collect_from(next);
        if let Some(index) = index {
            next = self.load_needed_prelude_modules(&index, next);
        }
        self.program.deferred_prelude = std::mem::take(&mut self.deferred).into_iter().collect();
        debug_assert_eq!(next, self.program.modules.len());
        for m in self.import_order() {
            self.resolve_imports(m);
        }
        // the SAL modules of the port against the SAL interface
        for m in self.program.modules.iter().filter(|m| Layer::of_module(&m.name) == Some(Layer::Sal)) {
            for d in conformance::check(m, self.library) {
                self.diags.push(d);
            }
        }
        self.program
    }

    /// The modules in an order in which every module comes after the modules it imports from (where the imports
    /// form no cycle), so that the names a module re-exports (`pub use`) are bound before others import them.
    fn import_order(&self) -> Vec<ModuleId> {
        let n = self.program.modules.len();
        let imported = |m: usize| -> Vec<usize> {
            let items = &self.program.modules[m].ast.items;
            let targets = items.iter().filter_map(|item| match &item.kind {
                ItemKind::Use(u) => self.module_target(ModuleId(m as u32), u.relative, &u.module),
                _ => None,
            });
            targets.filter_map(|(name, _)| self.by_name.get(&name)).map(|id| id.0 as usize).collect()
        };
        // depth-first post-order without recursion: (module, whether its imports were pushed)
        let (mut order, mut seen) = (Vec::with_capacity(n), vec![false; n]);
        for root in 0..n {
            let mut stack = vec![(root, false)];
            while let Some((m, expanded)) = stack.pop() {
                if expanded {
                    order.push(ModuleId(m as u32));
                    continue;
                }
                if std::mem::replace(&mut seen[m], true) {
                    continue;
                }
                stack.push((m, true));
                stack.extend(imported(m).into_iter().filter(|t| !seen[*t]).map(|t| (t, false)));
            }
        }
        order
    }

    /// Loads the deferred modules of the prelude that the loaded modules need, and collects them with the modules they
    /// use, until no loaded module needs another one ([`prelude_index`]); `next` is the number of modules collected so
    /// far, and the number of modules is returned.
    fn load_needed_prelude_modules(&mut self, index: &PreludeIndex, mut next: usize) -> usize {
        let mut scanned = 0;
        loop {
            // a `use` may have loaded a deferred module meanwhile
            self.deferred.retain(|m| !self.by_name.contains_key(m));
            let modules = &self.program.modules[scanned..];
            let needed: BTreeSet<String> = modules
                .iter()
                .flat_map(|m| index.needed_by(&m.name, &m.source))
                .filter(|m| self.deferred.contains(m))
                .collect();
            scanned = self.program.modules.len();
            if needed.is_empty() {
                return next;
            }
            let sources: Vec<&str> = needed.iter().filter_map(|m| self.library.source(m)).collect();
            parsed::prefetch_library_modules(&sources);
            for name in needed {
                self.deferred.remove(&name);
                self.load_file(name.clone(), PathBuf::from(name), None);
            }
            next = self.collect_from(next);
        }
    }

    /// Whether the `use` item of `module` that names the module `target` is not to load it: `target` is a module of
    /// the prelude that no loaded module needs (yet).
    fn defers(&self, module: ModuleId, target: &str) -> bool {
        Some(module) == self.program.prelude && self.deferred.contains(target)
    }

    /// Collects the modules from index `next` on, including the ones loaded meanwhile; returns the number of
    /// modules.
    fn collect_from(&mut self, mut next: usize) -> usize {
        while next < self.program.modules.len() {
            self.collect(ModuleId(next as u32));
            next += 1;
        }
        next
    }

    fn add_module(&mut self, name: String, file: PathBuf, source: String) -> ModuleId {
        let id = ModuleId(self.program.modules.len() as u32);
        let (ast, errors) = match Layer::of_module(&name) {
            Some(_) => parsed::parse_library_module(&source),
            None => parsed::parse(&source),
        };
        for e in errors {
            let d = e.labels.into_iter().fold(Diag::error(id, e.span, e.msg), |d, (span, msg)| d.label(id, span, msg));
            let d = e.notes.into_iter().fold(d, Diag::note);
            self.diags.push(e.fixes.into_iter().fold(d, Diag::fix));
        }
        self.by_name.insert(name.clone(), id);
        self.program.modules.push(ModuleData {
            id,
            name,
            file,
            source,
            ast,
            names: HashMap::new(),
            globs: Vec::new(),
            uses: Vec::new(),
            exports: HashSet::new(),
        });
        id
    }

    fn load_file(&mut self, name: String, file: PathBuf, requested_at: Option<(ModuleId, Span)>) -> Option<ModuleId> {
        if let Some(id) = self.by_name.get(&name) {
            return Some(*id);
        }
        if Layer::of_module(&name).is_some() {
            return self.load_library_module(name, requested_at);
        }
        match self.sources.read(&file) {
            Ok(source) => Some(self.add_module(name, file, source)),
            Err(e) => {
                let (module, span) = requested_at.unwrap_or((ModuleId(0), Span::default()));
                let d = Diag::error(module, span, format!("cannot read module file '{}': {}", file.display(), e))
                    .note("a module `a.b` of the program is the file `a/b.oof` next to the root module")
                    .hint(format!("create the file '{}', or correct the module path", file.display()));
                self.diags.push(d);
                None
            }
        }
    }

    /// Loads the library module `name` (`std.io`); an error at `requested_at` if the library has no such module.
    fn load_library_module(&mut self, name: String, requested_at: Option<(ModuleId, Span)>) -> Option<ModuleId> {
        if let Some(source) = self.library.source(&name) {
            let file = PathBuf::from(format!("<{name}>"));
            let source = source.to_string();
            return Some(self.add_module(name, file, source));
        }
        let (module, span) = requested_at.unwrap_or((ModuleId(0), Span::default()));
        let layer = Layer::of_module(&name).expect("a library module name");
        let d = Diag::error(module, span, format!("there is no module '{name}'"))
            .note(format!("'{}' names a module of {} shipped with the compiler", layer.root(), layer.description()));
        let siblings = self.library.module_names().filter(|m| Layer::of_module(m) == Some(layer));
        let d = match closest(&name, siblings) {
            Some(c) => d.hint(format!("a similar module exists: '{c}'")),
            None => d.hint(format!("check the module name; the modules of '{}' are listed in the book", layer.root())),
        };
        self.diags.push(d);
        None
    }

    /// Checks that the library module `module` may use the module `target` (`None`: a module of the program); user
    /// modules may use everything.
    fn check_layer_use(&mut self, module: ModuleId, target: &str, span: Span) {
        let Some(from) = Layer::of_module(&self.program.module(module).name) else { return };
        let to = Layer::of_module(target);
        if from.may_use(to) {
            return;
        }
        let what = to.map_or("the program's own modules".to_string(), |t| format!("'{}' ({})", t.root(), t.description()));
        let msg = format!("a module of '{}' cannot use '{target}'", from.root());
        let allowed: Vec<&str> = Layer::ALL.iter().filter(|l| from.may_use(Some(**l))).map(|l| l.root()).collect();
        let note = match (from, to) {
            (Layer::Estd, Some(Layer::Sal)) => {
                "the extended standard library builds on 'std', its portable base, not on the port below it".to_string()
            }
            _ => format!("{} builds only on the layers below it; {what} is not one of them", from.description()),
        };
        let d = Diag::error(module, span, msg).note(note).hint(format!("use only modules under {}", allowed.join(", ")));
        self.diags.push(d);
    }

    /// Checks that the `extern` block `ext` (at `span`) is allowed in `module`: library layers restrict foreign
    /// functions ([`Layer::extern_rule`]).
    fn check_layer_extern(&mut self, module: ModuleId, ext: &ast::ExternItem, span: Span) {
        let Some(layer) = Layer::of_module(&self.program.module(module).name) else { return };
        let foreign = |item: &&ast::Item| match &item.kind {
            ItemKind::Fn(f) => !is_runtime_function(&f.sig.name.name),
            _ => true,
        };
        let (offending, note) = match layer.extern_rule() {
            ExternRule::Any => return,
            ExternRule::RuntimeOnly => match ext.items.iter().find(foreign) {
                Some(item) => (item.span, "std reaches the operating system only through 'sal', so that it is written once for every target"),
                None => return,
            },
            ExternRule::None if layer == Layer::Estd => {
                (span, "estd is portable: it reaches the operating system only through 'std'")
            }
            ExternRule::None => (span, "cix consists of declarations that the compiler implements itself"),
        };
        let msg = format!("a module of '{}' cannot declare foreign functions", layer.root());
        let d = Diag::error(module, offending, msg).note(note);
        let d = match layer {
            Layer::Std => d.hint("move the foreign function into a 'sal' module and call that from std"),
            Layer::Estd => d.hint("add what you need to a 'std' module (built on 'sal') and call that from estd"),
            _ => d.hint("declare the function with `@intrinsic` or move it into a 'sal' module"),
        };
        self.diags.push(d);
    }

    /// Reports the `use` or `ext` path `segments` at `span` in `module` if it starts with the reserved root `dep`;
    /// whether it did.
    fn reject_dependency_path(&mut self, module: ModuleId, relative: bool, segments: &[ast::Ident], span: Span) -> bool {
        if relative || segments.first().is_none_or(|s| s.name != DEPENDENCY_ROOT) {
            return false;
        }
        let d = Diag::error(module, span, "dependencies are not supported yet")
            .note("'dep.<package>' will name a dependency declared in poof.toml once poof manages packages")
            .hint("copy the dependency's modules next to your sources and use them with `use .name`");
        self.diags.push(d);
        true
    }

    /// Determines the dotted name and file of the module named by a `use`/`ext` path.
    fn module_target(&self, from: ModuleId, relative: bool, segments: &[ast::Ident]) -> Option<(String, PathBuf)> {
        let names: Vec<&str> = segments.iter().map(|s| s.name.as_str()).collect();
        module_target(self.program.module(from), &self.src_dir, relative, &names)
    }

    fn new_def(&mut self, kind: DefKind, name: &str, module: ModuleId, parent: Option<DefId>, is_pub: bool, span: Span) -> DefId {
        self.program.defs.add(Def { kind, name: name.to_string(), module, parent, is_pub, span })
    }

    fn declare(&mut self, module: ModuleId, name: &ast::Ident, def: DefId) {
        let is_fn = matches!(self.program.def(def).kind, DefKind::Fn);
        let names = &mut self.program.modules[module.0 as usize].names;
        match names.get_mut(&name.name) {
            None => {
                names.insert(name.name.clone(), if is_fn { Binding::Fns(vec![def]) } else { Binding::Def(def) });
            }
            Some(Binding::Fns(fns)) if is_fn => fns.push(def),
            Some(existing) => {
                let existing = existing.clone();
                let msg = format!("'{}' is declared more than once in this module", name.name);
                let d = self.with_previous(Diag::error(module, name.span, msg), &existing, "first declared here");
                let d = d
                    .note("only functions can be overloaded; other items need a name of their own")
                    .hint("rename one of the items");
                self.diags.push(d);
            }
        }
    }

    /// Creates definitions for the items of a module and loads the modules it uses.
    fn collect(&mut self, module: ModuleId) {
        // intrinsic functions of embedded std modules
        let module_name = self.program.module(module).name.clone();
        for (name, intrinsic) in library::intrinsics(&module_name) {
            let d = self.new_def(DefKind::Fn, name, module, None, true, Span::default());
            self.program.intrinsics.insert(d, *intrinsic);
            let ident = ast::Ident { name: name.to_string(), span: Span::default() };
            self.declare(module, &ident, d);
        }

        let ast = Arc::clone(&self.program.modules[module.0 as usize].ast);
        self.prefetch_imports(module, &ast);
        for item in &ast.items {
            self.collect_item(module, item, None);
        }
    }

    /// Parses the library modules that the `use` items of `module` (with the syntax tree `ast`) load and that are
    /// not loaded yet, in parallel ([`parsed::prefetch_library_modules`]); loading them then finds them parsed.
    fn prefetch_imports(&self, module: ModuleId, ast: &ast::Module) {
        let targets = ast.items.iter().filter_map(|item| match &item.kind {
            ItemKind::Use(u) => self.module_target(module, u.relative, &u.module),
            _ => None,
        });
        let names: BTreeSet<String> = targets
            .map(|(name, _)| name)
            .filter(|n| !self.by_name.contains_key(n) && !self.defers(module, n))
            .collect();
        let sources: Vec<&str> = names.iter().filter_map(|name| self.library.source(name)).collect();
        parsed::prefetch_library_modules(&sources);
    }

    fn collect_item(&mut self, module: ModuleId, item: &ast::Item, parent: Option<DefId>) {
        let span = item.span;
        let def = match &item.kind {
            ItemKind::Use(u) => {
                if self.reject_dependency_path(module, u.relative, &u.module, span) {
                    return;
                }
                if let Some((name, file)) = self.module_target(module, u.relative, &u.module) {
                    self.check_layer_use(module, &name, span);
                    if !self.defers(module, &name) {
                        self.load_file(name, file, Some((module, span)));
                    }
                } else {
                    self.diags.push(
                        Diag::error(module, span, "module paths must start with '.', 'src', 'std', 'sal' or 'cix'")
                            .note(
                                "'.' names a module relative to the current file, 'src' the directory of the root \
                                 module, 'std', 'sal' and 'cix' the layers of the library shipped with the compiler",
                            )
                            .hint("write `use .name`, `use src.a.b` or `use std.io`"),
                    );
                }
                return;
            }
            ItemKind::Alias(a) => self.declare_named_type(DefKind::TypeAlias, module, item, a),
            ItemKind::Ext(ast::ExtItem::Type(e)) => self.declare_named_type(DefKind::Extension, module, item, e),
            ItemKind::Ext(ast::ExtItem::Entries { relative, module: path, entries }) => {
                let target = match self.reject_dependency_path(module, *relative, path, span) {
                    true => None,
                    false => self.module_target(module, *relative, path),
                };
                if let Some((name, file)) = target.clone() {
                    self.check_layer_use(module, &name, span);
                    self.load_file(name, file, Some((module, span)));
                }
                for entry in entries {
                    let name = entry.alias.as_ref().unwrap_or(&entry.name);
                    let d = self.new_def(DefKind::Extension, &name.name, module, None, item.is_pub, name.span);
                    if let Some((target_module, _)) = &target {
                        let target = TypeTarget::Entry { module: target_module.clone(), name: entry.name.name.clone() };
                        self.program.type_targets.insert(d, target);
                    }
                    self.program.node_defs.insert((module, item.id), d);
                    self.declare(module, name, d);
                }
                return;
            }
            ItemKind::Struct(s) => {
                let d = self.new_def(DefKind::Struct, &s.name.name, module, parent, item.is_pub, s.name.span);
                let mut fields = Vec::new();
                for f in &s.fields {
                    if let Some(first) = fields.iter().find(|x: &&DefId| self.program.def(**x).name == f.name.name) {
                        let first = self.program.def(*first).span;
                        let d = Diag::error(module, f.name.span, format!("duplicate field '{}'", f.name.name))
                            .label(module, first, "first declared here")
                            .hint("rename one of the fields");
                        self.diags.push(d);
                    }
                    let fd = self.new_def(DefKind::Field, &f.name.name, module, Some(d), f.is_pub, f.name.span);
                    self.program.node_defs.insert((module, f.id), fd);
                    fields.push(fd);
                }
                self.program.children.insert(d, fields);
                self.declare(module, &s.name, d);
                d
            }
            ItemKind::Enum(e) => {
                let d = self.new_def(DefKind::Enum, &e.name.name, module, parent, item.is_pub, e.name.span);
                let mut variants = Vec::new();
                for v in &e.variants {
                    let vd = self.new_def(DefKind::Variant, &v.name.name, module, Some(d), item.is_pub, v.name.span);
                    self.program.node_defs.insert((module, v.id), vd);
                    variants.push(vd);
                }
                self.program.children.insert(d, variants);
                self.declare(module, &e.name, d);
                d
            }
            // sugar (D228): an enumeration declares an enum whose variants are the error ids, a union a type alias
            ItemKind::Errset(e) => {
                let name = &e.name;
                let d = match &e.body {
                    ast::ErrsetBody::Enumeration(ids) => {
                        let d = self.new_def(DefKind::Enum, &name.name, module, parent, item.is_pub, name.span);
                        let ids = ids
                            .iter()
                            .map(|id| self.new_def(DefKind::Variant, &id.name, module, Some(d), item.is_pub, id.span))
                            .collect();
                        self.program.children.insert(d, ids);
                        self.program.errset_enums.insert(d);
                        d
                    }
                    ast::ErrsetBody::Union(paths) => {
                        let d = self.new_def(DefKind::TypeAlias, &name.name, module, parent, item.is_pub, name.span);
                        self.program.errset_unions.insert(d, paths.clone());
                        d
                    }
                };
                self.declare(module, name, d);
                d
            }
            ItemKind::Fn(f) => {
                let kind = if parent.is_some() { DefKind::AssocFn } else { DefKind::Fn };
                let d = self.new_def(kind, &f.sig.name.name, module, parent, item.is_pub, f.sig.name.span);
                if parent.is_none() {
                    self.declare(module, &f.sig.name, d);
                }
                d
            }
            ItemKind::Static(s) => {
                let d = self.new_def(DefKind::Static, &s.name.name, module, parent, item.is_pub, s.name.span);
                self.declare(module, &s.name, d);
                d
            }
            ItemKind::Trait(t) => {
                let d = self.new_def(DefKind::Trait, &t.name.name, module, parent, item.is_pub, t.name.span);
                let mut fns = Vec::new();
                for member in &t.items {
                    if let ItemKind::Fn(f) = &member.kind {
                        let fd = self.new_def(DefKind::AssocFn, &f.sig.name.name, module, Some(d), true, f.sig.name.span);
                        self.program.node_defs.insert((module, member.id), fd);
                        fns.push(fd);
                    }
                }
                self.program.children.insert(d, fns);
                self.declare(module, &t.name, d);
                d
            }
            ItemKind::Impl(imp) => {
                let d = self.new_def(DefKind::Impl, "<impl>", module, None, false, span);
                let mut fns = Vec::new();
                for member in &imp.items {
                    if let ItemKind::Fn(f) = &member.kind {
                        let fd = self.new_def(DefKind::AssocFn, &f.sig.name.name, module, Some(d), member.is_pub, f.sig.name.span);
                        self.program.node_defs.insert((module, member.id), fd);
                        fns.push(fd);
                    } else {
                        let d = Diag::error(module, member.span, "only functions can be declared in an impl")
                            .note("an impl adds functions to a type; fields belong to the struct declaration")
                            .hint("move the item out of the impl");
                        self.diags.push(d);
                    }
                }
                self.program.impls.push(ImplInfo {
                    def: d,
                    module,
                    node: item.id,
                    trait_: imp.trait_.clone(),
                    self_ty: imp.self_ty.clone(),
                    fns,
                });
                d
            }
            ItemKind::Extern(ext) => {
                if ext.abi != "C" {
                    let msg = format!("unsupported ABI \"{}\"; only \"C\" is supported", ext.abi);
                    let d = Diag::error(module, span, msg)
                        .hint("write `extern \"C\" { .. }`");
                    self.diags.push(d);
                }
                self.check_layer_extern(module, ext, span);
                for member in &ext.items {
                    self.collect_item(module, member, None);
                }
                return;
            }
        };
        self.program.node_defs.insert((module, item.id), def);
    }

    /// The definition of the name of `<type> as Name` in a `use` or `ext` item.
    fn declare_named_type(&mut self, kind: DefKind, module: ModuleId, item: &ast::Item, n: &ast::NamedType) -> DefId {
        let d = self.new_def(kind, &n.name.name, module, None, item.is_pub, n.name.span);
        self.declare(module, &n.name, d);
        self.program.type_targets.insert(d, TypeTarget::Written(n.target.clone()));
        d
    }

    fn resolve_imports(&mut self, module: ModuleId) {
        let all = &self.program.modules[module.0 as usize].ast.items;
        let items: Vec<ast::Item> = all.iter().filter(|i| matches!(i.kind, ItemKind::Use(_))).cloned().collect();

        for item in &items {
            let ItemKind::Use(u) = &item.kind else { continue };
            let Some((target_name, _)) = self.module_target(module, u.relative, &u.module) else { continue };
            let Some(target) = self.by_name.get(&target_name).copied() else { continue };
            let uses = &mut self.program.modules[module.0 as usize].uses;
            if !uses.contains(&target) {
                uses.push(target);
            }
            let module_ident = u.module.last().cloned();

            match &u.tree {
                UseTree::Module { alias } => {
                    if let Some(name) = alias.clone().or(module_ident) {
                        if item.is_pub {
                            self.export(module, &name.name);
                        }
                        self.bind(module, &name, Binding::Module(target));
                    }
                }
                UseTree::Glob => {
                    self.program.modules[module.0 as usize].globs.push(target);
                    if let Some(name) = module_ident {
                        self.bind_weak(module, &name, Binding::Module(target));
                    }
                }
                UseTree::Items(entries) => {
                    for entry in entries {
                        let found = self.program.module(target).names.get(&entry.name.name).cloned();
                        match found {
                            Some(b) if self.program.is_exported(target, &entry.name.name, &b) => {
                                let name = entry.alias.as_ref().unwrap_or(&entry.name);
                                if item.is_pub {
                                    self.export(module, &name.name);
                                }
                                self.bind(module, name, b);
                            }
                            Some(b) => {
                                let span = entry.name.span;
                                let d = self.program.not_exported_error(module, span, target, &entry.name.name, &b);
                                self.diags.push(d);
                            }
                            None => {
                                let msg = format!("module '{}' has no item named '{}'", target_name, entry.name.name);
                                let names = self.program.module(target).names.keys().map(String::as_str);
                                let d = Diag::error(module, entry.name.span, msg);
                                let d = match closest(&entry.name.name, names) {
                                    Some(c) => d.hint(format!("a similar name exists: '{c}'")),
                                    None => {
                                        d.hint(format!("check the spelling, or declare the item in '{target_name}'"))
                                    }
                                };
                                self.diags.push(d);
                            }
                        }
                    }
                    // `use P::x` also binds the module P (weakly: explicit names take precedence)
                    if let Some(name) = module_ident {
                        self.bind_weak(module, &name, Binding::Module(target));
                    }
                }
            }
        }
    }

    /// `d` with a label `msg` at the declaration the binding `b` stands for (the first overload of a function).
    fn with_previous(&self, d: Diag, b: &Binding, msg: &str) -> Diag {
        let def = match b {
            Binding::Def(d) => *d,
            Binding::Fns(fs) => fs[0],
            Binding::Module(_) => return d,
        };
        let decl = self.program.def(def);
        d.label(decl.module, decl.span, msg)
    }

    fn bind(&mut self, module: ModuleId, name: &ast::Ident, b: Binding) {
        let names = &mut self.program.modules[module.0 as usize].names;
        match names.get(&name.name) {
            Some(existing) if *existing != b => {
                let existing = existing.clone();
                let msg = format!("'{}' is already defined in this module", name.name);
                let d = self.with_previous(Diag::error(module, name.span, msg), &existing, "the other definition");
                let d = d.hint(format!("import it under another name: `{} as other`", name.name));
                self.diags.push(d);
            }
            _ => {
                names.insert(name.name.clone(), b);
            }
        }
    }

    /// Makes the name `name` bound by a `pub use` of `module` part of the module's interface.
    fn export(&mut self, module: ModuleId, name: &str) {
        self.program.modules[module.0 as usize].exports.insert(name.to_string());
    }

    fn bind_weak(&mut self, module: ModuleId, name: &ast::Ident, b: Binding) {
        let names = &mut self.program.modules[module.0 as usize].names;
        names.entry(name.name.clone()).or_insert(b);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn load(src: &str) -> (Program, Diags) {
        let mut diags = Diags::default();
        let p = load_source(src, &mut diags);
        (p, diags)
    }

    #[test]
    fn collects_items_and_children() {
        let (p, d) = load(
            "@copy struct Point(i32 x, i32 y)\n\
             @copy enum Color(Red, Green)\n\
             errset IoErr ( NOT_FOUND, DENIED )\n\
             i32 add(i32 a, i32 b) { return a + b; }\n\
             i32 add(i32 a) { return a; }\n",
        );
        assert!(!d.has_errors(), "{:?}", d.list);
        let root = p.root;
        let Some(Binding::Def(point)) = p.lookup(root, "Point") else { panic!() };
        assert_eq!(p.children(point).len(), 2);
        assert!(matches!(p.lookup(root, "add"), Some(Binding::Fns(fs)) if fs.len() == 2));
        let path = ast::Path {
            segments: vec![
                ast::Ident { name: "IoErr".into(), span: Span::default() },
                ast::Ident { name: "DENIED".into(), span: Span::default() },
            ],
            span: Span::default(),
        };
        let Some(Binding::Def(denied)) = p.resolve_path(root, &path) else { panic!() };
        assert_eq!(p.def(denied).kind, DefKind::Variant);
        assert!(p.def(denied).parent.is_some_and(|set| p.errset_enums.contains(&set)));
    }

    #[test]
    fn duplicate_items_are_reported() {
        let src = "@copy struct A(i32 x)\n@copy struct A(i32 y)\n";
        let (_, d) = load(src);
        assert_eq!(d.errors().count(), 1);
        let e = d.errors().next().unwrap();
        assert_eq!(e.labels_by_line(src), vec!["1: first declared here"]);
        assert_eq!(e.hints(), vec!["rename one of the items"]);
        let src = "@copy struct B(i32 x, u1 x)\n";
        let (_, d) = load(src);
        assert_eq!(d.errors().next().unwrap().labels_by_line(src), vec!["1: first declared here"]);
    }

    #[test]
    fn unknown_imports_suggest_similar_names() {
        let (_, d) = load("use std.io::{ prinltn };\n");
        let e = d.errors().next().expect("an error");
        assert_eq!(e.hints(), vec!["a similar name exists: 'println'"]);
    }

    #[test]
    fn std_io_provides_println() {
        let (p, d) = load("use std.io;\nu8 main() { io::println(\"hi\"); return 0; }\n");
        assert!(!d.has_errors(), "{:?}", d.list);
        let path = ast::Path {
            segments: vec![
                ast::Ident { name: "io".into(), span: Span::default() },
                ast::Ident { name: "println".into(), span: Span::default() },
            ],
            span: Span::default(),
        };
        let Some(Binding::Fns(fs)) = p.resolve_path(p.root, &path) else { panic!() };
        assert_eq!(p.intrinsics.get(&fs[0]), Some(&Intrinsic::Println));
    }

    #[test]
    fn imported_items_and_privacy() {
        let (p, d) = load("use std.io::{ println as say };\n");
        assert!(!d.has_errors(), "{:?}", d.list);
        assert!(matches!(p.lookup(p.root, "say"), Some(Binding::Fns(_))));
        assert!(matches!(p.lookup(p.root, "io"), Some(Binding::Module(_))));
    }

    #[test]
    fn impl_functions_are_associated() {
        let (p, d) = load("@copy struct C(i32 n)\nimpl C { C make() { return C(0); } u0 mut.inc() { this.n += 1; } }\n");
        assert!(!d.has_errors(), "{:?}", d.list);
        let Some(Binding::Def(c)) = p.lookup(p.root, "C") else { panic!() };
        assert_eq!(p.assoc_fns(c, "make").len(), 1);
        assert_eq!(p.assoc_fns(c, "inc").len(), 1);
    }

    /// Loads `src` with the library extended by the module `name` (with source `module`), which `src` uses.
    fn load_with_library_module(src: &str, name: &str, module: &str) -> Diags {
        let mut diags = Diags::default();
        load_source_with(src, &Library::embedded().with_module(name, module), &mut diags);
        diags
    }

    #[test]
    fn library_roots_name_library_modules() {
        let d = load_with_library_module("use sal.probe\nuse cix.probe2\n", "sal.probe", "pub u32 one() { 1 }\n");
        let errors: Vec<&str> = d.errors().map(|e| e.msg.as_str()).collect();
        assert_eq!(errors, ["there is no module 'cix.probe2'"]);
        let (_, d) = load("use std.cpm\n");
        let e = d.errors().next().expect("an error");
        assert_eq!(e.hints(), vec!["a similar module exists: 'std.cmp'"]);
    }

    /// The errors of a program using the SAL module `sal.probe` whose port source is `port` and whose interface is
    /// `interface`.
    fn conformance_errors(port: &str, interface: &str) -> Vec<String> {
        let library = Library::embedded().with_module("sal.probe", port).with_reference("sal.probe", interface);
        let mut diags = Diags::default();
        load_source_with("use sal.probe\nu8 main() { 0 }\n", &library, &mut diags);
        diags.errors().map(|e| e.msg.clone()).collect()
    }

    #[test]
    fn sal_modules_must_conform_to_the_interface() {
        let interface = "@linear\npub struct Handle\npub errset E ( A, B )\npub Handle open([]char path) !E\n\
                         impl Handle {\n    pub u0 close(Self h)\n}\n";
        let port = "@linear\npub struct Handle(i32 fd)\npub errset E (\n    A, // first\n    B,\n)\n\
                    pub Handle open([]char  path) !E { Handle(1) }\nimpl Handle {\n    pub u0 close(Self h) { Handle::drop(h) }\n}\n\
                    u0 helper() {}\n";
        assert_eq!(conformance_errors(port, interface), Vec::<String>::new());
        let errors = conformance_errors(&port.replace("[]char  path", "[]u8 path").replace("@linear", "@copy"), interface);
        assert!(errors.contains(&"`open` differs from the SAL interface of `sal.probe`".to_string()), "{errors:?}");
        assert!(errors.contains(&"`Handle` differs from the SAL interface of `sal.probe`".to_string()), "{errors:?}");
        let errors = conformance_errors(&port.replace("u0 helper", "pub u0 helper"), interface);
        assert_eq!(errors, ["`helper` is public but not part of the SAL interface of `sal.probe`"]);
        let errors = conformance_errors(&port.replace("pub u0 close", "u0 close"), interface);
        assert_eq!(errors, ["the port's `sal.probe` lacks `Handle::close` of the SAL interface"]);
    }

    #[test]
    fn re_exports_can_be_imported_by_modules_loaded_before() {
        let d = load_with_library_module(
            "use std.probe::{ Ordering }\nu8 main() { 0 }\n",
            "std.probe",
            "pub use std.cmp::{ Ordering }\n",
        );
        assert!(!d.has_errors(), "{:?}", d.list);
    }

    #[test]
    fn private_imports_are_not_re_exported() {
        let probe = "use std.cmp::{ Eq }\npub use std.cmp::{ Ordering as Order }\npub use std.math\n";
        let d = load_with_library_module("use std.probe::{ Order, math }\nu8 main() { 0 }\n", "std.probe", probe);
        assert!(!d.has_errors(), "the `pub use` names are re-exported: {:?}", d.list);
        let d = load_with_library_module("use std.probe::{ Eq }\nu8 main() { 0 }\n", "std.probe", probe);
        let e = d.errors().next().expect("an error");
        assert_eq!(e.msg, "'Eq' is imported by module 'std.probe' but not re-exported");
        assert!(e.labels.is_empty(), "the library's import is not shown: {:?}", e.labels);
        assert_eq!(e.hints(), vec!["import it from where it is declared: `use std.cmp::{ Eq }`"]);
        let d = load_with_library_module("use std.probe::{ Ordering }\nu8 main() { 0 }\n", "std.probe", probe);
        // renamed: only the new name is bound
        assert_eq!(d.errors().next().expect("an error").msg, "module 'std.probe' has no item named 'Ordering'");
        // `std.fs` uses `OpenFlags` of `sal.fs` without offering it
        let (_, d) = load("use std.fs::{ OpenFlags }\nu8 main() { 0 }\n");
        let e = d.errors().next().expect("an error");
        assert_eq!(e.hints(), vec!["import it from where it is declared: `use sal.fs::{ OpenFlags }`"]);
    }

    #[test]
    fn private_imports_of_program_modules_are_shown_with_both_fixes() {
        let dir = std::env::temp_dir().join("oof-private-imports");
        let mut sources = Overlay::default();
        sources.set(dir.join("main.oof"), "use .geo::{ Point }\nu8 main() { 0 }\n".into());
        sources.set(dir.join("geo.oof"), "use .shapes::{ Point }\n".into());
        sources.set(dir.join("shapes.oof"), "@copy pub struct Point(i32 x)\n".into());
        let mut diags = Diags::default();
        let p = load_program_from(&dir.join("main.oof"), &sources, &mut diags);
        let e = diags.errors().next().expect("an error");
        assert_eq!(e.msg, "'Point' is imported by module 'src.geo' but not re-exported");
        let geo = p.module_named("src.geo").unwrap();
        assert_eq!(e.labels.len(), 1, "{:?}", e.labels);
        assert_eq!((e.labels[0].module, e.labels[0].msg.as_str()), (geo, "imported here without `pub`"));
        assert_eq!(&p.module(geo).source[e.labels[0].span.lo..e.labels[0].span.hi], "Point");
        assert_eq!(
            e.hints(),
            vec![
                "import it from where it is declared: `use src.shapes::{ Point }`",
                "or re-export it: make the import `pub use` in module 'src.geo'",
            ]
        );
        // with `pub use` it is accepted
        sources.set(dir.join("geo.oof"), "pub use .shapes::{ Point }\n".into());
        let mut diags = Diags::default();
        load_program_from(&dir.join("main.oof"), &sources, &mut diags);
        assert!(!diags.has_errors(), "{:?}", diags.list);
    }

    /// A module re-exported with `pub use` can be imported from the re-exporting module like an item.
    #[test]
    fn re_exported_modules_can_be_imported() {
        let dir = std::env::temp_dir().join("oof-re-exported-modules");
        let mut sources = Overlay::default();
        sources.set(dir.join("main.oof"), "use .geo::{ math }\nu8 main() { 0 }\n".into());
        sources.set(dir.join("geo.oof"), "pub use std.math\n".into());
        let mut diags = Diags::default();
        load_program_from(&dir.join("main.oof"), &sources, &mut diags);
        assert!(!diags.has_errors(), "{:?}", diags.list);
        // a private `use` of a module is not re-exported
        sources.set(dir.join("geo.oof"), "use std.math\n".into());
        let mut diags = Diags::default();
        load_program_from(&dir.join("main.oof"), &sources, &mut diags);
        let e = diags.errors().next().expect("an error");
        assert_eq!(e.msg, "'math' is imported by module 'src.geo' but not re-exported");
        assert_eq!(e.hints()[0], "import it from where it is declared: `use std.math`");
    }

    #[test]
    fn dependency_paths_are_reserved() {
        let src = "use dep.json\n";
        let (_, d) = load(src);
        let e = d.errors().next().expect("an error");
        assert_eq!(e.msg, "dependencies are not supported yet");
        assert_eq!(d.errors().count(), 1);
    }

    #[test]
    fn layers_use_only_lower_layers() {
        let d = load_with_library_module("use sal.probe\n", "sal.probe", "use std.io\n");
        let e = d.errors().next().expect("an error");
        assert_eq!(e.msg, "a module of 'sal' cannot use 'std.io'");
        assert_eq!(e.hints(), vec!["use only modules under cix, sal"]);
        let d = load_with_library_module("use cix.probe\n", "cix.probe", "use sal.x\n");
        assert_eq!(d.errors().next().expect("an error").msg, "a module of 'cix' cannot use 'sal.x'");
        let d = load_with_library_module("use std.probe\n", "std.probe", "use src.main\n");
        assert_eq!(d.errors().next().expect("an error").msg, "a module of 'std' cannot use 'src.main'");
        let d = load_with_library_module("use std.probe\n", "std.probe", "use std.cmp\n");
        assert!(!d.has_errors(), "{:?}", d.list);
    }

    #[test]
    fn estd_builds_on_std_only() {
        let d = load_with_library_module("use estd.probe\n", "estd.probe", "use std.cmp\nuse cix.bits\n");
        assert!(!d.has_errors(), "{:?}", d.list);
        let d = load_with_library_module("use estd.probe\n", "estd.probe", "use sal.console\n");
        let e = d.errors().next().expect("an error");
        assert_eq!(e.msg, "a module of 'estd' cannot use 'sal.console'");
        assert_eq!(e.hints(), vec!["use only modules under cix, std, estd"]);
        let d = load_with_library_module("use std.probe\n", "std.probe", "use estd.tui\n");
        assert_eq!(d.errors().next().expect("an error").msg, "a module of 'std' cannot use 'estd.tui'");
        let runtime = "extern \"C\" {\n    usize oofrt_text_len(#mut u8 t)\n}\n";
        let d = load_with_library_module("use estd.probe\n", "estd.probe", runtime);
        let e = d.errors().next().expect("an error");
        assert_eq!(e.msg, "a module of 'estd' cannot declare foreign functions");
    }

    #[test]
    fn std_declares_only_runtime_functions() {
        let ok = "extern \"C\" {\n    usize oofrt_text_len(#mut u8 t)\n}\n";
        assert!(!load_with_library_module("use std.probe\n", "std.probe", ok).has_errors());
        let bad = "extern \"C\" {\n    usize oofrt_text_len(#mut u8 t)\n    i32 getpid()\n}\n";
        let d = load_with_library_module("use std.probe\n", "std.probe", bad);
        let e = d.errors().next().expect("an error");
        assert_eq!(e.msg, "a module of 'std' cannot declare foreign functions");
        assert_eq!(&bad[e.span.lo..e.span.hi], "i32 getpid()");
        let d = load_with_library_module("use sal.probe\n", "sal.probe", bad);
        assert!(!d.has_errors(), "{:?}", d.list);
        let d = load_with_library_module("use cix.probe\n", "cix.probe", ok);
        assert_eq!(d.errors().next().expect("an error").msg, "a module of 'cix' cannot declare foreign functions");
    }

    #[test]
    fn modules_are_named_after_their_files() {
        let mut files = Overlay::default();
        files.set(PathBuf::from("/p/examples/app.oof"), "use .geo.shapes\nuse src.app\nu8 main() { 0 }\n".into());
        files.set(PathBuf::from("/p/examples/geo/shapes.oof"), "@copy pub struct S(i32 x)\n".into());
        let mut diags = Diags::default();
        let p = load_program_from(FsPath::new("/p/examples/app.oof"), &files, &mut diags);
        assert!(!diags.has_errors(), "{:?}", diags.list);
        let names: Vec<(&str, &str)> = p.modules.iter().map(|m| (m.name.as_str(), m.display_name())).collect();
        // `use src.app` names the root module itself: it is loaded once
        assert_eq!(names[..3], [("src.app", "app"), ("src.geo.shapes", "geo.shapes"), ("std.prelude", "std.prelude")]);
        assert!(p.has_root());
        let missing = load_program_from(FsPath::new("/p/missing.oof"), &files, &mut diags);
        assert!(!missing.has_root());
    }

    /// The modules of the prelude a program loads: only those it uses a name or member of (with the modules they
    /// build on), all of them on request.
    #[test]
    fn prelude_modules_are_loaded_when_used() {
        let loaded = |src: &str| {
            let (p, d) = load(src);
            assert!(!d.has_errors(), "{:?}", d.list);
            p.modules.iter().map(|m| m.name.clone()).collect::<Vec<_>>()
        };
        let io = ["std.io", "sal.console", "sal.fs", "sal.net"];
        let plain = loaded("u8 main() {\n x := 1\n 0\n}\n");
        assert!(!plain.iter().any(|m| io.contains(&m.as_str()) || m == "std.str"), "{plain:?}");
        // a call of a method of `Read` (resolved by the type checker later) loads it, a function of that name does not
        let call = |callee: &str| format!("u0 f(u32 x) {{\n mut [u8] out = []\n {callee}(&mut out)\n}}\nu8 main() {{ 0 }}\n");
        assert!(loaded(&call("x.read_to_end")).iter().any(|m| m == "std.io"));
        assert!(!loaded(&call("read_to_end")).iter().any(|m| m == "std.io"));
        let sink = "struct Sink(u32 n)\nimpl Write for Sink {\n usize mut.write([]u8 b) { b.len }\n}\n";
        assert!(loaded(&format!("{sink}u8 main() {{ 0 }}\n")).iter().any(|m| m == "std.io"), "the trait's name");
        assert!(loaded("u8 main() {\n t := \"a \".trim()\n 0\n}\n").iter().any(|m| m == "std.str"));
        let (p, _) = load("u8 main() { 0 }\n");
        assert!(p.deferred_prelude.iter().any(|m| m == "std.io"), "{:?}", p.deferred_prelude);
        let mut diags = Diags::default();
        let mut files = Overlay::default();
        files.set(PathBuf::from("/p/main.oof"), "u8 main() { 0 }\n".into());
        let all = load_program_with(FsPath::new("/p/main.oof"), &files, PreludeModules::All, &mut diags);
        assert!(all.deferred_prelude.is_empty() && io.iter().all(|m| all.module_named(m).is_some()));
    }
}
