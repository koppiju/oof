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

use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;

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
}

/// The expansions of a program and the scopes of the code they added.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Expansions {
    pub list: Vec<Expansion>,
    pub scopes: Vec<Scope>,
}

impl Expansions {
    /// Whether the program has no generated code.
    pub fn is_empty(&self) -> bool {
        self.list.is_empty() && self.scopes.is_empty()
    }

    /// The module where the names at `span` of `module` resolve: `module` itself unless a scope says otherwise.
    pub fn scope_at(&self, module: ModuleId, span: Span) -> ModuleId {
        let containing = self.scopes.iter().filter(|s| s.module == module && s.span.contains(span));
        // (of two scopes of the same code, the generator returned nothing but a part from the user)
        containing.min_by_key(|s| (s.span.hi - s.span.lo, s.resolves_in != module)).map_or(module, |s| s.resolves_in)
    }

    /// The modules among `privileged` whose private items the code at `span` of `module` sees too: all of them, or none if a
    /// generator spliced a part from the user's declaration into it. That part sees what the user sees, wherever it is put,
    /// and so does an expression that contains it: `$(source) + 0` is a value of the user too.
    pub fn privileged_at<'a>(&self, module: ModuleId, span: Span, privileged: &'a [ModuleId]) -> &'a [ModuleId] {
        let overlaps = |s: &Scope| s.span.lo < span.hi && span.lo < s.span.hi;
        let spliced = self.scopes.iter().any(|s| s.module == module && s.resolves_in == module && overlaps(s));
        if spliced { &[] } else { privileged }
    }

    /// Whether the text at `span` of `module` is a part of generated code that came from the user's declaration.
    pub fn is_spliced(&self, module: ModuleId, span: Span) -> bool {
        let Some(e) = self.at(module, span.lo) else { return false };
        self.scopes.iter().any(|s| s.module == module && s.span != e.region && s.span.contains(span))
    }

    /// The modules other than `module` that names resolve in somewhere within `span` of `module` (in a scope that
    /// overlaps it).
    pub fn modules_within(&self, module: ModuleId, span: Span) -> Vec<ModuleId> {
        let mut found: Vec<ModuleId> = Vec::new();
        let overlaps = |s: &Scope| s.span.lo < span.hi && span.lo < s.span.hi;
        for s in self.scopes.iter().filter(|s| s.module == module && overlaps(s) && s.resolves_in != module) {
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
    /// location to the `@impl(..)`, with a note that quotes the generated line; a label inside generated code is
    /// moved likewise. `source` gives the text of a module.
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
            d.span = e.request;
            d.fixes.clear();
        }
        for l in &mut d.labels {
            if let Some(e) = self.at(l.module, l.span.lo) {
                l.span = e.request;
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

/// The line of the generated code `e` (in the module source `source`) that contains the offset `at`, trimmed.
fn generated_line<'s>(source: &'s str, e: &Expansion, at: usize) -> &'s str {
    let region = &source[e.region.lo.min(source.len())..e.region.hi.min(source.len())];
    let at = at.saturating_sub(e.region.lo).min(region.len());
    let start = region[..at].rfind('\n').map_or(0, |i| i + 1);
    let end = region[at..].find('\n').map_or(region.len(), |i| at + i);
    region[start..end].trim()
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
        let scope = Scope { module: user, span: Span::new(20, 60), resolves_in: library };
        let inner = Scope { module: user, span: Span::new(30, 34), resolves_in: user };
        Expansions { list: vec![e], scopes: vec![scope, inner] }
    }

    #[test]
    fn names_resolve_in_the_innermost_scope() {
        let x = expansions();
        assert_eq!(x.scope_at(ModuleId(0), Span::new(22, 25)), ModuleId(3));
        assert_eq!(x.scope_at(ModuleId(0), Span::new(31, 33)), ModuleId(0));
        assert_eq!(x.scope_at(ModuleId(0), Span::new(2, 5)), ModuleId(0));
        assert_eq!(x.scope_at(ModuleId(1), Span::new(22, 25)), ModuleId(1));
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
        assert_eq!(x.shown_at(ModuleId(0), 50), 2);
        assert_eq!(x.shown_at(ModuleId(0), 10), 10);
    }
}
