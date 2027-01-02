//! The code that generators produced (D239, `docs/language-reference/src/items/annotations.md#expansion`), as the
//! rest of the pipeline sees it: appended to the source of the module of the requesting type, in a *region* that
//! the user never wrote.
//!
//! - **Scopes (hygiene):** names in a region resolve where the code that produced them was written. The parts that
//!   came from a template resolve in the generator's module (it may name the library's private items); the parts
//!   spliced from the user's declaration (`s.ty`, `f.name`) resolve in the user's module. A scope is a span of a
//!   module whose paths resolve in another module ([`Expansions::scope_at`]); the expansion pass also uses scopes
//!   for the functions it adds while it runs generators.
//! - **Locations:** a diagnostic or report entry located in a region is shown at the `@impl(Trait)` that requested
//!   the code ([`Expansions::relocate`], `utils::items::location`), with the generated line as a note; editors never
//!   see an offset beyond the file the user wrote.

use std::cmp::Reverse;

use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Label};
use crate::utils::excerpt;

/// The code one generator produced for one `@impl(Trait)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expansion {
    /// the module of the requesting type, whose source the code is appended to
    pub module: ModuleId,
    /// the generated code in that module's source
    pub region: Span,
    /// the trait's name in the `@impl(..)` attribute
    pub request: Span,
    pub trait_name: String,
    pub type_name: String,
    /// the generator's name, for messages
    pub generator: String,
    /// the generator failed or reported an error: the region is an impl that stands in for the missing code, and
    /// nothing about it is shown
    pub missing: bool,
}

/// A span of a module whose names resolve in another module.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Scope {
    pub module: ModuleId,
    pub span: Span,
    /// where the names in `span` resolve
    pub resolves_in: ModuleId,
    /// whether the code in `span` can use the variables of the code around it (see [`Origin`])
    pub origin: Origin,
    /// where the user wrote the code in `span`, in the source of `module`, if it is a part of the user and that is known
    pub written: Option<Span>,
    /// for a part of the user: the name of the type that asked for the code. The types declared inside this type need no
    /// prefix in `span`, as in its declaration.
    pub declared_for: Option<Span>,
}

impl Scope {
    /// The scope of code of a generator, or of the compiler, at `span` of `module`, whose names resolve in `resolves_in`.
    pub fn own(module: ModuleId, span: Span, resolves_in: ModuleId) -> Scope {
        Scope { module, span, resolves_in, origin: Origin::Own, written: None, declared_for: None }
    }
}

/// Who wrote a piece of code. This tells the variables it can use: code sees those that code of the same origin
/// declares, since equal names of different origins are different names (hygiene). It also tells what it may do: only
/// [`Origin::Own`] code of a generator sees the private items of the generator's module ([`Expansions::privileged_at`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Origin {
    /// code outside of the expansions, or of the template
    Own,
    /// a name, type or condition of the user's declaration: a condition sees the variables that the template declares
    /// with the names of the fields
    User,
    /// an expression of the user's declaration that stands for itself, a default value: it sees no variable around it.
    /// Expressions are told apart by their offsets
    UserExpr(usize),
}

/// The expansions of a program and the scopes of the code they added.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Expansions {
    pub list: Vec<Expansion>,
    /// by module and start, a scope before those in it: two scopes are apart, or one contains the other
    scopes: Vec<Scope>,
    /// per scope the index of the innermost one around it
    around: Vec<Option<usize>>,
}

impl Expansions {
    /// The expansions `list` with the `scopes` of their code. Of two scopes of the same code, that of a part from the user is
    /// the inner one: the generator returned nothing else.
    pub fn new(list: Vec<Expansion>, mut scopes: Vec<Scope>) -> Expansions {
        scopes.sort_by_key(|s| (s.module, s.span.lo, Reverse(s.span.hi), s.origin != Origin::Own));
        let mut around = Vec::with_capacity(scopes.len());
        let mut open: Vec<usize> = Vec::new();
        for (i, s) in scopes.iter().enumerate() {
            while open.last().is_some_and(|&o| scopes[o].module != s.module || !scopes[o].span.contains(s.span)) {
                open.pop();
            }
            around.push(open.last().copied());
            open.push(i);
        }
        Expansions { list, scopes, around }
    }

    /// Whether the program has no generated code.
    pub fn is_empty(&self) -> bool {
        self.list.is_empty() && self.scopes.is_empty()
    }

    /// The module where the names at `span` of `module` resolve: `module` itself unless a scope says otherwise.
    pub fn scope_at(&self, module: ModuleId, span: Span) -> ModuleId {
        self.innermost(module, span).map_or(module, |s| s.resolves_in)
    }

    /// The modules among `privileged` whose private items the code at `span` of `module` sees too: all of them, or none if a
    /// generator spliced a part from the user's declaration into it. That part sees what the user sees, wherever it is put,
    /// and so does an expression that contains it: `$(source) + 0` is a value of the user too.
    pub fn privileged_at<'a>(&self, module: ModuleId, span: Span, privileged: &'a [ModuleId]) -> &'a [ModuleId] {
        if self.overlapping(module, span).any(|s| s.origin != Origin::Own) { &[] } else { privileged }
    }

    /// The innermost scope that contains `span` of `module`.
    fn innermost(&self, module: ModuleId, span: Span) -> Option<&Scope> {
        self.around(module, span.lo).find(|s| s.span.contains(span))
    }

    /// The scopes that start at or before the offset `at` of `module` and may contain it, the innermost first.
    fn around(&self, module: ModuleId, at: usize) -> impl Iterator<Item = &Scope> {
        let last = self.scopes.partition_point(|s| (s.module, s.span.lo) <= (module, at)).checked_sub(1);
        std::iter::successors(last, |i| self.around[*i]).map(|i| &self.scopes[i]).filter(move |s| s.module == module)
    }

    /// The scopes that overlap `span` of `module`.
    fn overlapping(&self, module: ModuleId, span: Span) -> impl Iterator<Item = &Scope> {
        let first = self.scopes.partition_point(|s| (s.module, s.span.lo) <= (module, span.lo));
        let inside = self.scopes[first..].iter().take_while(move |s| s.module == module && s.span.lo < span.hi);
        self.around(module, span.lo).filter(move |s| span.lo < s.span.hi && s.span.lo < span.hi).chain(inside)
    }

    /// The part of generated code that contains `span` of `module` and came from the user's declaration.
    pub fn user_part_at(&self, module: ModuleId, span: Span) -> Option<Span> {
        self.innermost(module, span).filter(|s| s.origin != Origin::Own).map(|s| s.span)
    }

    /// Where the user wrote the code at `span` of `module`, if it lies in a part of generated code that came from the user.
    fn written_at(&self, module: ModuleId, span: Span) -> Option<Span> {
        self.innermost(module, span).and_then(|s| s.written)
    }

    /// The place in `module` whose nested types the code at `span` can name without a prefix: for a part of generated code
    /// that came from the user, the declaration it came from.
    pub fn nested_types_seen_from(&self, module: ModuleId, span: Span) -> Span {
        self.innermost(module, span).and_then(|s| s.declared_for).unwrap_or(span)
    }

    /// Whether the code at `span` of `module` is a part of generated code that came from the user.
    pub fn is_spliced(&self, module: ModuleId, span: Span) -> bool {
        self.origin_at(module, span) != Origin::Own
    }

    /// Who wrote the code at `span` of `module`.
    pub fn origin_at(&self, module: ModuleId, span: Span) -> Origin {
        self.innermost(module, span).map_or(Origin::Own, |s| s.origin)
    }

    /// The modules other than `module` that names resolve in somewhere within `span` of `module` (in a scope that
    /// overlaps it).
    pub fn modules_within(&self, module: ModuleId, span: Span) -> Vec<ModuleId> {
        let mut found: Vec<ModuleId> = Vec::new();
        for s in self.overlapping(module, span).filter(|s| s.resolves_in != module) {
            if !found.contains(&s.resolves_in) {
                found.push(s.resolves_in);
            }
        }
        found
    }

    /// The expansion whose region contains the offset `at` of `module`.
    pub fn at(&self, module: ModuleId, at: usize) -> Option<&Expansion> {
        self.list.iter().find(|e| e.module == module && e.region.lo <= at && at < e.region.hi.max(e.region.lo + 1))
    }

    /// The location to show for the offset `at` of `module`: the `@impl(..)` of the expansion it lies in, else
    /// itself.
    pub fn shown_at(&self, module: ModuleId, at: usize) -> usize {
        self.at(module, at).map_or(at, |e| e.request.lo)
    }

    /// The diagnostic `d` with its locations moved out of generated code (see the module documentation): the primary
    /// location to where the user wrote the code, or else to the `@impl(..)`, with a note that quotes the generated line;
    /// a label inside generated code is moved likewise. `source` gives the text of a module.
    pub fn relocate<'s>(&self, mut d: Diag, source: &dyn Fn(ModuleId) -> &'s str) -> Diag {
        if self.list.is_empty() {
            return d;
        }
        if let Some(e) = self.at(d.module, d.span.lo) {
            let line = generated_line(source(e.module), e, d.span.lo);
            d.notes.insert(
                0,
                format!(
                    "in the code `{}` generated for `@impl({})` on `{}`: `{}`",
                    e.generator, e.trait_name, e.type_name, line
                ),
            );
            let used = Label {
                module: e.module,
                span: e.request,
                msg: format!("`{}` uses this code for `@impl({})`", e.generator, e.trait_name),
            };
            let written = self.written_at(d.module, d.span);
            d.labels.extend(written.is_some().then_some(used));
            d.span = written.unwrap_or(e.request);
            d.fixes.clear();
        }
        for l in &mut d.labels {
            if let Some(e) = self.at(l.module, l.span.lo) {
                l.span = self.written_at(l.module, l.span).unwrap_or(e.request);
                l.msg = format!("{} (in the code generated for `@impl({})`)", l.msg, e.trait_name);
            }
        }
        if let Some(parts) = d.parts.take() {
            let parts: Vec<Diag> = parts.into_iter().map(|p| self.relocate(p, source)).collect();
            d.parts = Some(Box::new(parts));
        }
        d
    }
}

impl Expansions {
    /// [`Expansions::relocate`] for every diagnostic of `diags`, in `program`, without those about code that stands in
    /// for missing code.
    pub fn relocate_all(&self, diags: Vec<Diag>, program: &Program) -> Vec<Diag> {
        if self.list.is_empty() {
            return diags;
        }
        let shown = |d: &Diag| !self.at(d.module, d.span.lo).is_some_and(|e| e.missing);
        diags.into_iter().filter(shown).map(|d| self.relocate(d, &|m| program.module(m).source.as_str())).collect()
    }
}

/// The line of the generated code `e` (in the module source `source`) that contains the offset `at`, or the part of a long
/// line around it.
fn generated_line(source: &str, e: &Expansion, at: usize) -> String {
    let region = &source[e.region.lo.min(source.len())..e.region.hi.min(source.len())];
    let at = at.saturating_sub(e.region.lo).min(region.len());
    let start = region[..at].rfind('\n').map_or(0, |i| i + 1);
    let end = region[at..].find('\n').map_or(region.len(), |i| at + i);
    let line = &region[start..end];
    let indent = line.len() - line.trim_start().len();
    excerpt::around(line.trim(), (at - start).saturating_sub(indent))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expansions() -> Expansions {
        let (user, library) = (ModuleId(0), ModuleId(3));
        let e = Expansion {
            module: user,
            region: Span::new(20, 60),
            request: Span::new(2, 8),
            trait_name: "Parser".into(),
            type_name: "Opts".into(),
            generator: "derive".into(),
            missing: false,
        };
        let scope = Scope::own(user, Span::new(20, 60), library);
        let inner = Scope { origin: Origin::User, written: Some(Span::new(12, 16)), ..Scope::own(user, Span::new(30, 34), user) };
        Expansions::new(vec![e], vec![inner, scope])
    }

    #[test]
    fn names_resolve_in_the_innermost_scope() {
        let x = expansions();
        assert_eq!(x.scope_at(ModuleId(0), Span::new(22, 25)), ModuleId(3));
        assert_eq!(x.scope_at(ModuleId(0), Span::new(31, 33)), ModuleId(0));
        assert_eq!(x.scope_at(ModuleId(0), Span::new(2, 5)), ModuleId(0));
        assert_eq!(x.scope_at(ModuleId(1), Span::new(22, 25)), ModuleId(1));
        assert_eq!(x.origin_at(ModuleId(0), Span::new(22, 25)), Origin::Own);
        assert_eq!(x.origin_at(ModuleId(0), Span::new(31, 33)), Origin::User);
    }

    #[test]
    fn scopes_are_found_behind_others_and_around_them() {
        let own = |module, lo, hi, of| Scope::own(ModuleId(module), Span::new(lo, hi), ModuleId(of));
        let user = |lo, hi| Scope { origin: Origin::User, ..own(1, lo, hi, 1) };
        // two regions of the module 1 (the second is nothing but a part of the user) and one of the module 2
        let scopes = vec![user(80, 90), own(1, 80, 90, 7), user(30, 34), user(12, 14), own(1, 10, 50, 5), own(2, 10, 99, 6)];
        let x = Expansions::new(Vec::new(), scopes);
        let at = |module, lo, hi| x.scope_at(ModuleId(module), Span::new(lo, hi)).0;
        assert_eq!([at(1, 9, 10), at(1, 12, 13), at(1, 20, 21), at(1, 33, 35), at(1, 40, 41), at(1, 60, 61)], [1, 1, 5, 5, 5, 1]);
        assert_eq!([at(1, 85, 86), at(2, 12, 13), at(0, 12, 13), at(3, 12, 13)], [1, 6, 0, 3]);
        assert_eq!(x.modules_within(ModuleId(1), Span::new(0, 100)), [ModuleId(5), ModuleId(7)]);
        assert_eq!(x.modules_within(ModuleId(1), Span::new(12, 13)), [ModuleId(5)]);
        assert!(x.modules_within(ModuleId(1), Span::new(50, 80)).is_empty());
    }

    #[test]
    fn code_with_a_part_of_the_user_has_no_privileges() {
        let (x, library) = (expansions(), [ModuleId(3)]);
        let at = |lo, hi| x.privileged_at(ModuleId(0), Span::new(lo, hi), &library);
        assert_eq!((at(22, 25), at(22, 30), at(34, 36)), (&library[..], &library[..], &library[..]));
        for (lo, hi) in [(31, 33), (30, 34), (25, 31), (33, 40), (22, 40)] {
            assert!(at(lo, hi).is_empty(), "{lo}..{hi}");
        }
    }

    #[test]
    fn diagnostics_in_generated_code_move_to_the_request() {
        let x = expansions();
        let source = format!("{:20}impl Parser for Opts {{\n    x := 1\n}}{:10}", "", "");
        let d = Diag::error(ModuleId(0), Span::new(48, 49), "unknown name");
        let d = x.relocate(d, &|_| source.as_str());
        assert_eq!(d.span, Span::new(2, 8));
        assert_eq!(d.notes[0], "in the code `derive` generated for `@impl(Parser)` on `Opts`: `x := 1`");
        // to the code of the user in it, if the error is there
        let d = x.relocate(Diag::error(ModuleId(0), Span::new(31, 32), "unknown name"), &|_| source.as_str());
        assert_eq!((d.span, d.labels[0].span), (Span::new(12, 16), Span::new(2, 8)));
        assert_eq!(x.shown_at(ModuleId(0), 50), 2);
        assert_eq!(x.shown_at(ModuleId(0), 10), 10);
    }
}
