//! Which of the modules imported by the prelude a program needs.
//!
//! The prelude imports modules whose names and methods every module may use without `use`: the traits `Read` and
//! `Write` of `std.io` (`pub use std.io::{ Read, Write }`), the methods of the built-in types (`use std.str`). Most
//! programs use few of them, and loading one costs check time (parsing it and the modules it builds on, collecting
//! and checking their declarations). So the loader defers them
//! ([`PreludeModules::Used`](crate::datastructures::library::PreludeModules::Used)): it loads such a module
//! only once a loaded module (of the program or of the library) uses a name it *provides*, and repeats this until no
//! loaded module needs another one, since a module loaded this way may need further ones.
//!
//! A deferrable module `M` provides
//!
//! - the names the prelude re-exports from it (`Read`, `Write`), and
//! - the *members* a program can reach without naming `M` or one of its types: the methods and constants declared
//!   in its traits (`f.read_to_end(..)` on a `File` of `sal.fs`) and in its impls for types it does not declare
//!   (`s.trim()` on `[]char`, `u32::MAX`), in `M` and in the modules it builds on (its imports, transitively, up to
//!   the modules loaded anyway).
//!
//! Everything else of `M` and of the modules below it can only be reached through `M` (or by a `use`, which loads
//! the module itself): their items by path, the methods of their own types through values that only their functions
//! make. A loaded module uses a re-exported name if its code contains the identifier anywhere (in a type, a path,
//! an f-string hole), and a member if the identifier follows `.`, `->` or `::`. The test is conservative: a
//! coincidental identifier (a field named like a method) only loads a module that turns out unused, which costs time
//! but changes nothing.
//!
//! An import is never deferred if it is not a plain list of items or a module (a glob), if its module declares items
//! the compiler uses without their names appearing in the code ([`IMPLICIT_MODULES`]: the comparison and formatting
//! traits), or if one of the modules it brings in implements a trait it does not declare for a type it does not
//! declare (such an impl could be used through an operator or a generic bound in code that names neither).
//!
//! The index is built from the tokens of the modules, not their syntax trees: lexing is several times cheaper than
//! parsing, and the point is not to parse the modules a program does not need. For the embedded library, the index
//! is built once per process.

use std::collections::btree_map::Entry;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Arc, Mutex, OnceLock};

use super::library::Library;
use super::parsed::parse_library_module;
use super::{Layer, ModuleData, PRELUDE};
use crate::datastructures::ir::ast::{self, ItemKind, UseTree};
use crate::passes::lexer::{FPart, Keyword, Punct, Token, TokenKind, lex};

/// The modules declaring the items the compiler uses implicitly (operators, f-strings, built-in methods; see
/// `find_lang_items` of the type checker): the prelude always loads them.
const IMPLICIT_MODULES: [&str; 4] = [PRELUDE, "std.cmp", "std.fmt", "std.hash"];

/// The deferrable modules of the prelude and the names that make a program need them.
#[derive(Debug, Default)]
pub(super) struct PreludeIndex {
    /// the deferrable modules, by dotted name
    deferrable: BTreeSet<String>,
    /// the names re-exported from deferrable modules, each with the modules providing it
    names: HashMap<String, Vec<String>>,
    /// the members provided by deferrable modules, each with the modules providing it
    members: HashMap<String, Vec<String>>,
    /// the deferrable modules each library module needs, by its name (filled on demand; the library is fixed)
    library_needs: Mutex<HashMap<String, Arc<[String]>>>,
}

impl PreludeIndex {
    /// The index of the prelude of `library`; built once per process for the embedded library.
    pub(super) fn of(library: &Library) -> Arc<PreludeIndex> {
        if std::ptr::eq(library, Library::embedded()) {
            static EMBEDDED: OnceLock<Arc<PreludeIndex>> = OnceLock::new();
            return Arc::clone(EMBEDDED.get_or_init(|| Arc::new(PreludeIndex::build(library))));
        }
        Arc::new(PreludeIndex::build(library))
    }

    /// The modules the prelude imports that are loaded only when needed.
    pub(super) fn deferrable(&self) -> impl Iterator<Item = &str> {
        self.deferrable.iter().map(String::as_str)
    }

    /// The deferrable modules providing a name or member that the code of `module` uses.
    pub(super) fn needed_by(&self, module: &ModuleData) -> Arc<[String]> {
        if !module.is_library() {
            return self.needs(&scan(&module.name, &module.source).uses);
        }
        let cached = self.cached_needs().get(&module.name).cloned();
        cached.unwrap_or_else(|| {
            let needs = self.needs(&scan(&module.name, &module.source).uses);
            self.cached_needs().insert(module.name.clone(), Arc::clone(&needs));
            needs
        })
    }

    fn cached_needs(&self) -> std::sync::MutexGuard<'_, HashMap<String, Arc<[String]>>> {
        self.library_needs.lock().unwrap_or_else(|e| e.into_inner())
    }

    /// The deferrable modules providing one of the names or members `uses`.
    fn needs(&self, uses: &Uses) -> Arc<[String]> {
        let names = uses.names.iter().chain(&uses.members).filter_map(|n| self.names.get(n));
        let members = uses.members.iter().filter_map(|m| self.members.get(m));
        let needed: BTreeSet<&String> = names.chain(members).flatten().collect();
        needed.into_iter().cloned().collect()
    }

    fn build(library: &Library) -> PreludeIndex {
        let Some(source) = library.source(PRELUDE) else { return PreludeIndex::default() };
        let (prelude, _) = parse_library_module(source);
        let imports = prelude_imports(&prelude);
        let mut scans = Scans::new(library);
        scans.add_closure(imports.keys().map(String::as_str).chain([PRELUDE]));
        let mut index = PreludeIndex::default();
        for (module, below) in deferrable_modules(&imports, &scans) {
            for name in imports[module].iter().flatten() {
                index.names.entry(name.clone()).or_default().push(module.to_string());
            }
            for member in below.iter().flat_map(|b| scans.get(b).members.iter()) {
                let providers = index.members.entry(member.clone()).or_default();
                if !providers.iter().any(|p| p == module) {
                    providers.push(module.to_string());
                }
            }
            index.deferrable.insert(module.to_string());
        }
        let needs = scans.scanned.iter().map(|(name, scan)| (name.clone(), index.needs(&scan.uses))).collect();
        index.library_needs = Mutex::new(needs);
        index
    }
}

/// The deferrable modules among the prelude's `imports`, each with the modules it brings in that are not loaded
/// anyway: itself and the modules below it, up to the modules loaded with the prelude and the other deferrable
/// ones.
fn deferrable_modules<'i>(
    imports: &'i BTreeMap<String, Option<Vec<String>>>,
    scans: &Scans,
) -> BTreeMap<&'i str, BTreeSet<String>> {
    // the imports loaded with the prelude; a module that turns out not deferrable joins them
    let mut eager: BTreeSet<&str> = imports.iter().filter(|(_, i)| i.is_none()).map(|(m, _)| m.as_str()).collect();
    loop {
        let mut loaded = scans.closure(eager.iter().copied(), &BTreeSet::new());
        loaded.insert(PRELUDE.to_string());
        let deferred = |m: &&str| !eager.contains(m) && !loaded.contains(*m);
        let candidates: BTreeSet<&str> = imports.keys().map(String::as_str).filter(deferred).collect();
        let mut stop: BTreeSet<&str> = loaded.iter().map(String::as_str).collect();
        stop.extend(&candidates);
        let own: BTreeMap<&str, BTreeSet<String>> = candidates
            .iter()
            .map(|&m| (m, scans.closure([m], &stop.iter().copied().filter(|s| *s != m).collect())))
            .collect();
        let leaking = own.iter().filter(|(_, below)| below.iter().any(|b| scans.get(b).foreign_impl));
        let leaking: Vec<&str> = leaking.map(|(m, _)| *m).collect();
        if leaking.is_empty() {
            return own;
        }
        eager.extend(leaking);
    }
}

/// The library modules the prelude imports, each with the names it re-exports from the module (empty for a
/// private `use`), or `None` if the import cannot be deferred (see the module documentation).
fn prelude_imports(prelude: &ast::Module) -> BTreeMap<String, Option<Vec<String>>> {
    let mut out: BTreeMap<String, Option<Vec<String>>> = BTreeMap::new();
    for item in &prelude.items {
        let ItemKind::Use(u) = &item.kind else { continue };
        let module = u.module.iter().map(|s| s.name.as_str()).collect::<Vec<_>>().join(".");
        let names = match &u.tree {
            _ if u.relative || IMPLICIT_MODULES.contains(&module.as_str()) => None,
            UseTree::Glob => None,
            UseTree::Items(entries) => Some(entries.iter().map(|e| e.alias.as_ref().unwrap_or(&e.name).name.clone()).collect()),
            UseTree::Module { alias } => Some(alias.iter().chain(u.module.last()).take(1).map(|n| n.name.clone()).collect()),
        };
        let names = names.map(|n| if item.is_pub { n } else { Vec::new() });
        match out.entry(module) {
            Entry::Vacant(e) => drop(e.insert(names)),
            Entry::Occupied(mut e) => match (e.get_mut(), names) {
                (Some(known), Some(names)) => known.extend(names),
                (known, None) => *known = None,
                (None, Some(_)) => {}
            },
        }
    }
    out
}

/// The scans of library modules, by dotted name.
struct Scans<'l> {
    library: &'l Library,
    scanned: HashMap<String, ModuleScan>,
}

impl<'l> Scans<'l> {
    fn new(library: &'l Library) -> Self {
        Scans { library, scanned: HashMap::new() }
    }

    /// Scans the modules `roots` and the library modules they import, transitively.
    fn add_closure<'a>(&mut self, roots: impl IntoIterator<Item = &'a str>) {
        let mut todo: Vec<String> = roots.into_iter().map(String::from).collect();
        while let Some(name) = todo.pop() {
            if self.scanned.contains_key(&name) {
                continue;
            }
            let Some(source) = self.library.source(&name) else { continue };
            let scan = scan(&name, source);
            todo.extend(scan.imports.iter().filter(|m| !self.scanned.contains_key(*m)).cloned());
            self.scanned.insert(name, scan);
        }
    }

    /// The scan of the module `name`; empty for a module the library does not have.
    fn get(&self, name: &str) -> &ModuleScan {
        static EMPTY: OnceLock<ModuleScan> = OnceLock::new();
        self.scanned.get(name).unwrap_or_else(|| EMPTY.get_or_init(ModuleScan::default))
    }

    /// The scanned modules reached from `roots` through imports, without entering the modules in `stop`.
    fn closure<'a>(&self, roots: impl IntoIterator<Item = &'a str>, stop: &BTreeSet<&str>) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let mut todo: Vec<&str> = roots.into_iter().collect();
        while let Some(name) = todo.pop() {
            if stop.contains(name) || !self.scanned.contains_key(name) || !out.insert(name.to_string()) {
                continue;
            }
            todo.extend(self.get(name).imports.iter().map(String::as_str));
        }
        out
    }
}

/// What the index needs to know about a module, read from its tokens.
#[derive(Debug, Default)]
struct ModuleScan {
    /// the dotted names of the library modules named by its `use` and `ext` items
    imports: Vec<String>,
    /// the members it provides: those declared in its traits and in its impls for types it does not declare
    /// (a superset: see [`Scanner::member_name`])
    members: Vec<String>,
    /// it implements a trait it does not declare for a type it does not declare
    foreign_impl: bool,
    /// the identifiers of its code, except the names it declares as members and those of `use` items naming a module
    uses: Uses,
}

/// The identifiers of a module's code: those following `.`, `->` or `::` (members), and the others.
#[derive(Debug, Default)]
struct Uses {
    names: HashSet<String>,
    members: HashSet<String>,
}

impl Uses {
    /// Adds the identifier `name`, which follows the token `prev`.
    fn add(&mut self, prev: Option<&Token>, name: &str) {
        let member = prev.is_some_and(|t| matches!(t.kind, TokenKind::Punct(Punct::Dot | Punct::Arrow | Punct::ColonColon)));
        let set = if member { &mut self.members } else { &mut self.names };
        if !set.contains(name) {
            set.insert(name.to_string());
        }
    }

    /// Adds the identifiers in the holes of an f-string.
    fn add_holes(&mut self, parts: &[FPart]) {
        for part in parts {
            let FPart::Hole(hole) = part else { continue };
            for (i, t) in hole.tokens.iter().enumerate() {
                match &t.kind {
                    TokenKind::Ident(name) => self.add(i.checked_sub(1).map(|p| &hole.tokens[p]), name),
                    TokenKind::FStr(inner) => self.add_holes(inner),
                    _ => {}
                }
            }
        }
    }
}

/// The members of a block: whether it belongs to a trait, an impl (with the name of the type's head, `None` for
/// `[T]`, `?T` and the like) or neither.
#[derive(Debug, Clone, Default, PartialEq)]
enum Block {
    Trait,
    Impl { self_ty: Option<String>, of_trait: bool },
    #[default]
    Other,
}

/// Scans the module `name` with the source text `source`.
fn scan(name: &str, source: &str) -> ModuleScan {
    let (tokens, _) = lex(source);
    let mut scanner = Scanner { module: name, tokens: &tokens, ..Scanner::default() };
    scanner.run();
    let Scanner { mut out, declared, impls, members, .. } = scanner;
    let local = |name: &Option<String>| name.as_ref().is_some_and(|n| declared.contains(n));
    out.foreign_impl = impls.iter().any(|(tr, ty)| !local(tr) && !local(ty));
    // the methods of a trait impl are those of its trait; the inherent methods of the module's own types are reached
    // through values of those types
    let provided = |block: &Block| match block {
        Block::Trait => true,
        Block::Impl { self_ty, of_trait } => !of_trait && !local(self_ty),
        Block::Other => false,
    };
    out.members = members.into_iter().filter(|(block, _)| provided(block)).map(|(_, name)| name).collect();
    out
}

/// A walk over the tokens of a module that tracks the item structure only as far as [`ModuleScan`] needs it: the
/// braces of items at the top level, and whether they enclose the members of an `impl`, `trait` or `extern` item.
#[derive(Default)]
struct Scanner<'t> {
    module: &'t str,
    tokens: &'t [Token],
    out: ModuleScan,
    /// the names of the types and traits declared at the top level (`struct P`, `trait T`)
    declared: HashSet<String>,
    /// the trait impls: the trait's name and the name of the type's head (`None` for `[T]`, `?T`, ..)
    impls: Vec<(Option<String>, Option<String>)>,
    /// the names declared in member blocks, with their block
    members: Vec<(Block, String)>,
    /// the brace depth
    depth: usize,
    /// the parenthesis and bracket depth inside the braces of a top-level item
    nesting: usize,
    /// the members of the top-level item being read (not yet at its braces)
    opens: Block,
    /// the braces at depth 1 enclose the members of this block
    block: Block,
}

impl Scanner<'_> {
    fn run(&mut self) {
        let mut i = 0;
        while i < self.tokens.len() {
            i = self.token(i);
        }
    }

    /// Reads the token at `i`; returns the index of the next token to read.
    fn token(&mut self, i: usize) -> usize {
        let after_at = i > 0 && self.tokens[i - 1].kind == TokenKind::Punct(Punct::At);
        match &self.tokens[i].kind {
            TokenKind::Punct(Punct::LBrace) => {
                if self.depth == 0 {
                    self.block = std::mem::take(&mut self.opens);
                    self.nesting = 0;
                }
                self.depth += 1;
            }
            TokenKind::Punct(Punct::RBrace) => self.depth = self.depth.saturating_sub(1),
            TokenKind::Punct(Punct::LParen | Punct::LBracket) if self.depth == 1 => self.nesting += 1,
            TokenKind::Punct(Punct::RParen | Punct::RBracket) if self.depth == 1 => {
                self.nesting = self.nesting.saturating_sub(1)
            }
            TokenKind::Keyword(Keyword::Use) if self.depth == 0 && !after_at && self.module_path_at(i + 1) => {
                return self.use_item(i);
            }
            TokenKind::Keyword(kw) if self.depth == 0 && !after_at => self.top_level_keyword(*kw, i),
            TokenKind::Ident(name) if self.member_name(i) => self.members.push((self.block.clone(), name.clone())),
            TokenKind::Ident(name) => self.out.uses.add(i.checked_sub(1).map(|p| &self.tokens[p]), name),
            TokenKind::FStr(parts) => self.out.uses.add_holes(parts),
            _ => {}
        }
        i + 1
    }

    /// Reads the keyword `kw` at `i` at the top level.
    fn top_level_keyword(&mut self, kw: Keyword, i: usize) {
        match kw {
            Keyword::Impl => self.opens = self.impl_header(i + 1),
            Keyword::Trait | Keyword::Struct | Keyword::Enum | Keyword::Errset | Keyword::Class => {
                if kw == Keyword::Trait {
                    self.opens = Block::Trait;
                }
                if let Some(TokenKind::Ident(name)) = self.tokens.get(i + 1).map(|t| &t.kind) {
                    self.declared.insert(name.clone());
                }
            }
            Keyword::Ext => {
                if let Some((module, _)) = self.module_path(i + 1) {
                    self.out.imports.push(module);
                }
            }
            _ => {}
        }
    }

    /// Whether the identifier at `i` may be the name of a member: it lies in the member braces of an `impl` or
    /// `trait` item, outside parentheses and brackets, and ends the declaration's head (`(`, `[` or `=` follows, or
    /// the declaration ends). Names of types (`u32 MAX`) are followed by the name they declare; the identifiers in
    /// member bodies lie deeper.
    fn member_name(&self, i: usize) -> bool {
        if !(self.block != Block::Other && self.depth == 1 && self.nesting == 0) {
            return false;
        }
        match self.tokens.get(i + 1) {
            None => true,
            Some(next) => {
                next.newline_before
                    || matches!(next.kind, TokenKind::Punct(Punct::LParen | Punct::LBracket | Punct::Eq | Punct::RBrace))
            }
        }
    }

    /// Reads the header of the impl that starts at `i` (after `impl`) and returns its block; records the impl if it
    /// implements a trait (`Trait for Type`).
    fn impl_header(&mut self, i: usize) -> Block {
        let header = &self.tokens[i..];
        let end = header.iter().position(|t| matches!(t.kind, TokenKind::Punct(Punct::LBrace) | TokenKind::Eof));
        let header = &header[..end.unwrap_or(header.len())];
        let mut nesting = 0usize;
        let for_at = header.iter().position(|t| {
            nesting = nested(nesting, t);
            nesting == 0 && t.kind == TokenKind::Keyword(Keyword::For)
        });
        let Some(for_at) = for_at else { return Block::Impl { self_ty: head_name(header), of_trait: false } };
        let self_ty = head_name(&header[for_at + 1..]);
        self.impls.push((head_name(&header[..for_at]), self_ty.clone()));
        Block::Impl { self_ty, of_trait: true }
    }

    /// Records the module a `use` item at `i` names and skips its tokens; returns the index of the first token after
    /// it (the first token at depth 0 on a later line).
    fn use_item(&mut self, i: usize) -> usize {
        if let Some((module, _)) = self.module_path(i + 1) {
            self.out.imports.push(module);
        }
        let mut depth = 0usize;
        let mut j = i + 1;
        while let Some(t) = self.tokens.get(j) {
            if (depth == 0 && t.newline_before) || t.kind == TokenKind::Eof {
                break;
            }
            match t.kind {
                TokenKind::Punct(Punct::LBrace) => depth += 1,
                TokenKind::Punct(Punct::RBrace) => depth = depth.saturating_sub(1),
                _ => {}
            }
            j += 1;
        }
        j
    }

    /// Whether a module path starts at `i`: `.name` or `root.name`.
    fn module_path_at(&self, i: usize) -> bool {
        let kind = |j: usize| self.tokens.get(j).map(|t| &t.kind);
        match kind(i) {
            Some(TokenKind::Punct(Punct::Dot)) => true,
            Some(TokenKind::Ident(_)) => kind(i + 1) == Some(&TokenKind::Punct(Punct::Dot)),
            _ => false,
        }
    }

    /// The dotted name of the library module named by the path starting at `i` (`.codes` in `sal.fs` is `sal.codes`)
    /// and the index after the path; `None` if no module path of a library layer starts there.
    fn module_path(&self, mut i: usize) -> Option<(String, usize)> {
        if !self.module_path_at(i) {
            return None;
        }
        let mut segments: Vec<&str> = Vec::new();
        if self.tokens[i].kind == TokenKind::Punct(Punct::Dot) {
            segments.extend(self.module.rsplit_once('.').map(|(dir, _)| dir));
            i += 1;
        }
        while let Some(TokenKind::Ident(name)) = self.tokens.get(i).map(|t| &t.kind) {
            segments.push(name);
            i += 1;
            if self.tokens.get(i).map(|t| &t.kind) != Some(&TokenKind::Punct(Punct::Dot)) {
                break;
            }
            i += 1;
        }
        let module = segments.join(".");
        Layer::of_module(&module).map(|_| (module, i))
    }
}

/// The parenthesis and bracket depth after the token `t`, at the depth `nesting` before it.
fn nested(nesting: usize, t: &Token) -> usize {
    match t.kind {
        TokenKind::Punct(Punct::LBracket | Punct::LParen) => nesting + 1,
        TokenKind::Punct(Punct::RBracket | Punct::RParen) => nesting.saturating_sub(1),
        _ => nesting,
    }
}

/// The name of the head of the type or trait written by `tokens`: its first identifier outside brackets and
/// parentheses (`File`, `BufReader` of `BufReader[R]`, `char` of `[]char`, `T` of `T: int`); `None` for types such as
/// `[T]` that have none.
fn head_name(tokens: &[Token]) -> Option<String> {
    let mut nesting = 0usize;
    tokens.iter().find_map(|t| {
        let outside = nesting == 0;
        nesting = nested(nesting, t);
        match &t.kind {
            TokenKind::Ident(name) if outside => Some(name.clone()),
            _ => None,
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scans_find_imports_members_and_foreign_impls() {
        let source = "use .codes\nuse std.io::{\n    Read\n}\nuse u32 as Id\n\
                      pub trait Shape { f32 .area()\n u32 SIDES }\n\
                      impl Shape for [char] { f32 .area() { helper(1.0) } }\n\
                      impl u32 { pub u32 LIMIT = 7\n pub u1 .small[T](T x) { x < f\"{Self::LIMIT}\" } }\n\
                      @impl(Fmt) struct Point(u32 x)\nimpl Point { u32 .own() { 1 } }\n\
                      impl Eq for u8 { u1 .eq(&Self o) { o.own() } }\n";
        let s = scan("sal.probe", source);
        assert_eq!(s.imports, ["sal.codes", "std.io"]);
        assert_eq!(s.members, ["area", "SIDES", "LIMIT", "small"], "trait members and those of impls for other types");
        assert!(s.foreign_impl, "Eq is implemented for u8 in a module declaring neither");
        assert!(s.uses.names.contains("helper") && s.uses.names.contains("Id"));
        assert!(s.uses.members.contains("LIMIT") && s.uses.members.contains("own"), "after `::` and `.`");
        assert!(!s.uses.names.contains("Read"), "the names of a `use` of a module are not uses");
        assert!(!scan("std.probe", "trait T { u0 .f() }\nimpl T for [u8] { u0 .f() {} }\n").foreign_impl);
    }

    #[test]
    fn io_is_deferrable_and_provided_by_its_traits_and_methods() {
        let index = PreludeIndex::of(Library::embedded());
        let deferrable: Vec<&str> = index.deferrable().collect();
        assert!(deferrable.contains(&"std.io") && deferrable.contains(&"std.str"), "{deferrable:?}");
        assert!(!deferrable.iter().any(|m| IMPLICIT_MODULES.contains(m)), "{deferrable:?}");
        let io = ["std.io".to_string()];
        assert!(index.names["Read"] == io && index.names["Write"] == io);
        assert!(index.members["read_to_end"] == io && index.members["write_line"] == io);
        assert!(!index.members.contains_key("rest"), "a method of a type of std.io is reached through its values");
        assert!(index.members["trim"].contains(&"std.str".to_string()));
    }

    #[test]
    fn imports_with_foreign_impls_are_not_deferred() {
        let prelude = Library::embedded().source(PRELUDE).unwrap();
        let library = Library::embedded()
            .with_module(PRELUDE, &format!("{prelude}\nuse std.probe\n"))
            .with_module("std.probe", "use .probe_impls\npub u32 .twice(u32 x) { x * 2 }\n")
            .with_module("std.probe_impls", "impl Fmt for u32 { u0 .fmt(&Self v, &mut Formatter f) {} }\n");
        let deferrable: Vec<String> = PreludeIndex::of(&library).deferrable().map(String::from).collect();
        assert!(!deferrable.contains(&"std.probe".to_string()), "{deferrable:?}");
        assert!(deferrable.contains(&"std.io".to_string()), "{deferrable:?}");
    }
}
