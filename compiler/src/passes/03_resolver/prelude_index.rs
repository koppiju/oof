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
//! traits, the type of range values), or if one of the modules it brings in implements a trait it does not declare for a type it does not
//! declare (such an impl could be used through an operator or a generic bound in code that names neither).
//!
//! The index is built from the tokens of the modules, not their syntax trees: lexing is several times cheaper than
//! parsing, and the point is not to parse the modules a program does not need. For the embedded library, the build
//! script builds it (`build.rs` includes this module and the lexer) together with the deferrable modules each library
//! module needs, and the compiler reads it back ([`PreludeIndex::from_text`]); so checking a program lexes only the
//! program's own modules a second time.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::OnceLock;

use crate::passes::lexer::{FPart, Keyword, Punct, Token, TokenKind, lex};

/// The modules declaring the items the compiler uses implicitly (operators, f-strings, built-in methods; see
/// `find_lang_items` of the type checker): the prelude always loads them.
const IMPLICIT_MODULES: [&str; 4] = ["std.cmp", "std.fmt", "std.hash", "std.range"];

/// The deferrable modules of a prelude, the names and members that make a program need them, and the deferrable
/// modules that library modules need.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct PreludeIndex {
    /// the deferrable modules, by dotted name
    deferrable: BTreeSet<String>,
    /// the names re-exported from deferrable modules, each with the modules providing it
    names: BTreeMap<String, Vec<String>>,
    /// the members provided by deferrable modules, each with the modules providing it
    members: BTreeMap<String, Vec<String>>,
    /// the deferrable modules that library modules need, by their names
    needs: BTreeMap<String, Vec<String>>,
}

impl PreludeIndex {
    /// The modules the prelude imports that are loaded only when needed.
    pub fn deferrable(&self) -> impl Iterator<Item = &str> {
        self.deferrable.iter().map(String::as_str)
    }

    /// The deferrable modules providing a name or member that the code of the module `name` (with the source text
    /// `source`) uses.
    pub fn needed_by(&self, name: &str, source: &str) -> Vec<String> {
        match self.needs.get(name) {
            Some(needs) => needs.clone(),
            None => self.needs(&scan(name, source).uses),
        }
    }

    /// The deferrable modules providing one of the names or members `uses`.
    fn needs(&self, uses: &Uses) -> Vec<String> {
        let names = uses.names.iter().chain(&uses.members).filter_map(|n| self.names.get(n));
        let members = uses.members.iter().filter_map(|m| self.members.get(m));
        let needed: BTreeSet<&String> = names.chain(members).flatten().collect();
        needed.into_iter().cloned().collect()
    }

    /// The index of the prelude `prelude` of a library whose modules have the sources `source` (by dotted name), with
    /// the needs of the modules it reaches and of the modules `others`.
    pub fn build<'a>(
        prelude: &str,
        source: &dyn Fn(&str) -> Option<&'a str>,
        others: impl IntoIterator<Item = &'a str>,
    ) -> PreludeIndex {
        let mut scans = Scans { source, scanned: HashMap::new() };
        scans.add_closure([prelude]);
        let imports = prelude_imports(scans.get(prelude));
        let mut index = PreludeIndex::default();
        for (module, below) in deferrable_modules(prelude, &imports, &scans) {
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
        scans.add_closure(others);
        index.needs = scans.scanned.iter().map(|(name, scan)| (name.clone(), index.needs(&scan.uses))).collect();
        index
    }

    /// The index as text, one entry per line (`deferrable std.io`, `name Read std.io`, `member trim std.str`,
    /// `needs std.io std.mem std.slice`), for [`PreludeIndex::from_text`].
    #[allow(dead_code, reason = "the build script writes the index of the embedded library with it")]
    pub fn to_text(&self) -> String {
        let mut out = String::new();
        for module in &self.deferrable {
            out.push_str(&format!("deferrable {module}\n"));
        }
        let lists = [("name", &self.names), ("member", &self.members), ("needs", &self.needs)];
        for (kind, map) in lists {
            for (key, modules) in map {
                out.push_str(&format!("{kind} {key}{}\n", modules.iter().map(|m| format!(" {m}")).collect::<String>()));
            }
        }
        out
    }

    /// The index written by [`PreludeIndex::to_text`].
    pub fn from_text(text: &str) -> PreludeIndex {
        let mut index = PreludeIndex::default();
        for line in text.lines() {
            let mut words = line.split(' ');
            let (Some(kind), Some(key)) = (words.next(), words.next()) else { continue };
            let modules: Vec<String> = words.map(String::from).collect();
            let map = match kind {
                "deferrable" => {
                    index.deferrable.insert(key.to_string());
                    continue;
                }
                "name" => &mut index.names,
                "member" => &mut index.members,
                "needs" => &mut index.needs,
                _ => continue,
            };
            map.insert(key.to_string(), modules);
        }
        index
    }
}

/// The modules the prelude (scanned as `prelude`) imports, each with the names it re-exports from the module (empty
/// for a private `use`), or `None` if the import cannot be deferred (see the module documentation).
fn prelude_imports(prelude: &ModuleScan) -> BTreeMap<String, Option<Vec<String>>> {
    let mut out: BTreeMap<String, Option<Vec<String>>> = BTreeMap::new();
    for item in &prelude.use_items {
        let names = match &item.names {
            _ if IMPLICIT_MODULES.contains(&item.module.as_str()) => None,
            None => None,
            Some(names) if item.is_pub => Some(names.clone()),
            Some(_) => Some(Vec::new()),
        };
        let entry = out.entry(item.module.clone()).or_insert_with(|| Some(Vec::new()));
        match (entry.as_mut(), names) {
            (Some(known), Some(names)) => known.extend(names),
            (_, None) => *entry = None,
            (None, Some(_)) => {}
        }
    }
    out
}

/// The deferrable modules among the `imports` of the module `prelude`, each with the modules it brings in that are
/// not loaded anyway: itself and the modules below it, up to the modules loaded with the prelude and the other
/// deferrable ones.
fn deferrable_modules<'i>(
    prelude: &str,
    imports: &'i BTreeMap<String, Option<Vec<String>>>,
    scans: &Scans,
) -> BTreeMap<&'i str, BTreeSet<String>> {
    // the imports loaded with the prelude; a module that turns out not deferrable joins them
    let mut eager: BTreeSet<&str> = imports.iter().filter(|(_, i)| i.is_none()).map(|(m, _)| m.as_str()).collect();
    loop {
        let mut loaded = scans.closure(eager.iter().copied(), &BTreeSet::new());
        loaded.insert(prelude.to_string());
        let deferred = |m: &&str| !eager.contains(m) && !loaded.contains(*m) && scans.scanned.contains_key(*m);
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

/// The scans of library modules, by dotted name.
struct Scans<'s, 'a> {
    source: &'s dyn Fn(&str) -> Option<&'a str>,
    scanned: HashMap<String, ModuleScan>,
}

impl Scans<'_, '_> {
    /// Scans the modules `roots` and the modules they import, transitively (those the library has).
    fn add_closure<'r>(&mut self, roots: impl IntoIterator<Item = &'r str>) {
        let mut todo: Vec<String> = roots.into_iter().map(String::from).collect();
        while let Some(name) = todo.pop() {
            if self.scanned.contains_key(&name) {
                continue;
            }
            let Some(source) = (self.source)(&name) else { continue };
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
    fn closure<'r>(&self, roots: impl IntoIterator<Item = &'r str>, stop: &BTreeSet<&str>) -> BTreeSet<String> {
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
    /// the dotted names of the modules named by its `use` and `ext` items
    imports: Vec<String>,
    /// its `use` items naming a module
    use_items: Vec<UseItem>,
    /// the members it provides: those declared in its traits and in its impls for types it does not declare
    /// (a superset: see [`Scanner::member_name`])
    members: Vec<String>,
    /// it implements a trait it does not declare for a type it does not declare
    foreign_impl: bool,
    /// the identifiers of its code, except the names it declares as members and those of `use` items naming a module
    uses: Uses,
}

/// A `use` item naming a module: the module and the names it binds (`None` for a glob).
#[derive(Debug, Clone)]
struct UseItem {
    module: String,
    is_pub: bool,
    names: Option<Vec<String>>,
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
            Keyword::Trait | Keyword::Struct | Keyword::Enum | Keyword::Class => {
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

    /// Records the `use` item at `i`, which names a module, and skips its tokens; returns the index of the first token
    /// after it (the first token at depth 0 on a later line).
    fn use_item(&mut self, i: usize) -> usize {
        if let Some((module, after)) = self.module_path(i + 1) {
            let is_pub = i > 0 && self.tokens[i - 1].kind == TokenKind::Keyword(Keyword::Pub);
            let names = self.use_tree(after, &module);
            self.out.imports.push(module.clone());
            self.out.use_items.push(UseItem { module, is_pub, names });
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

    /// The names bound by the tree of a `use` item of `module` that starts at `i`: `::{ a, b as c }` binds `a` and
    /// `c`, `as m` binds `m`, nothing the last segment of the module path; `None` for a glob (`::*`).
    fn use_tree(&self, i: usize, module: &str) -> Option<Vec<String>> {
        let kind = |j: usize| self.tokens.get(j).map(|t| &t.kind);
        let ident = |j: usize| match kind(j) {
            Some(TokenKind::Ident(name)) => Some(name.clone()),
            _ => None,
        };
        match (kind(i), kind(i + 1)) {
            (Some(TokenKind::Punct(Punct::ColonColon)), Some(TokenKind::Punct(Punct::LBrace))) => {
                let mut names = Vec::new();
                let mut j = i + 2;
                while let Some(name) = ident(j) {
                    let aliased = kind(j + 1) == Some(&TokenKind::Keyword(Keyword::As));
                    let (bound, next) = if aliased { (ident(j + 2), j + 3) } else { (Some(name), j + 1) };
                    names.extend(bound);
                    j = if kind(next) == Some(&TokenKind::Punct(Punct::Comma)) { next + 1 } else { next };
                }
                Some(names)
            }
            (Some(TokenKind::Punct(Punct::ColonColon)), _) => None,
            (Some(TokenKind::Keyword(Keyword::As)), _) => Some(ident(i + 1).into_iter().collect()),
            _ => Some(module.rsplit('.').next().map(String::from).into_iter().collect()),
        }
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

    /// The dotted name of the module named by the path starting at `i` (`.codes` in `sal.fs` is `sal.codes`) and the
    /// index after the path; `None` if no module path starts there.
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
        Some((segments.join("."), i))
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
        let source = "use .codes\npub use std.io::{\n    Read, Write as W\n}\nuse u32 as Id\nuse cix.math as m\n\
                      pub trait Shape { f32 .area()\n u32 SIDES }\n\
                      impl Shape for [char] { f32 .area() { helper(1.0) } }\n\
                      impl u32 { pub u32 LIMIT = 7\n pub u1 .small[T](T x) { x < f\"{Self::LIMIT}\" } }\n\
                      @impl(Fmt) struct Point(u32 x)\nimpl Point { u32 .own() { 1 } }\n\
                      impl Eq for u8 { u1 .eq(&Self o) { o.own() } }\n";
        let s = scan("sal.probe", source);
        assert_eq!(s.imports, ["sal.codes", "std.io", "cix.math"]);
        let uses: Vec<(&str, bool, Option<Vec<String>>)> =
            s.use_items.iter().map(|u| (u.module.as_str(), u.is_pub, u.names.clone())).collect();
        let names = |n: &[&str]| Some(n.iter().map(|n| n.to_string()).collect::<Vec<_>>());
        assert_eq!(uses, [("sal.codes", false, names(&["codes"])), ("std.io", true, names(&["Read", "W"])), ("cix.math", false, names(&["m"]))]);
        assert_eq!(s.members, ["area", "SIDES", "LIMIT", "small"], "trait members and those of impls for other types");
        assert!(s.foreign_impl, "Eq is implemented for u8 in a module declaring neither");
        assert!(s.uses.names.contains("helper") && s.uses.names.contains("Id"));
        assert!(s.uses.members.contains("LIMIT") && s.uses.members.contains("own"), "after `::` and `.`");
        assert!(!s.uses.names.contains("Read"), "the names of a `use` of a module are not uses");
        assert!(!scan("std.probe", "trait T { u0 .f() }\nimpl T for [u8] { u0 .f() {} }\n").foreign_impl);
    }

    /// An index over the library modules `modules` (dotted names and sources), with the prelude `std.prelude`.
    fn index(modules: &[(&str, &str)]) -> PreludeIndex {
        let source = |name: &str| modules.iter().find(|(n, _)| *n == name).map(|(_, s)| *s);
        PreludeIndex::build("std.prelude", &source, [])
    }

    #[test]
    fn imports_are_provided_by_reexports_and_reachable_members() {
        let index = index(&[
            ("std.prelude", "pub use std.cmp::{ Eq }\npub use std.io::{ Read }\nuse std.text\n"),
            ("std.cmp", "pub trait Eq { u1 .eq(&Self o) }\n"),
            ("std.io", "use sal.fs\npub trait Read { u0 mut.read_all() }\nstruct Buf(u8 b)\nimpl Buf { u0 .fill() {} }\n"),
            ("sal.fs", "impl []u8 { u0 .sync() {} }\n"),
            ("std.text", "impl []char { u0 .trim() { x.sync() } }\n"),
        ]);
        assert_eq!(index.deferrable().collect::<Vec<_>>(), ["std.io", "std.text"], "std.cmp is used implicitly");
        let io = ["std.io".to_string()];
        assert_eq!((&index.names["Read"], &index.members["read_all"], &index.members["sync"]), (&io[..].to_vec(), &io.to_vec(), &io.to_vec()));
        assert!(!index.members.contains_key("fill"), "a method of a type of std.io is reached through its values");
        assert_eq!(index.needed_by("std.text", ""), io, "`x.sync()` may call the method of sal.fs");
        assert_eq!(index.needed_by("src.main", "u0 f() { trim() }\n"), Vec::<String>::new(), "not a member");
        assert_eq!(index.needed_by("src.main", "u0 f() { s.trim() }\n"), ["std.text"]);
        assert_eq!(PreludeIndex::from_text(&index.to_text()), index);
    }

    #[test]
    fn imports_with_foreign_impls_are_not_deferred() {
        let index = index(&[
            ("std.prelude", "use std.probe\nuse std.io\n"),
            ("std.probe", "use .probe_impls\npub u32 twice(u32 x) { x * 2 }\n"),
            ("std.probe_impls", "impl Fmt for u32 { u0 .fmt(&Self v, &mut Formatter f) {} }\n"),
            ("std.io", "pub trait Read { u0 mut.read_all() }\n"),
        ]);
        assert_eq!(index.deferrable().collect::<Vec<_>>(), ["std.io"]);
    }
}
