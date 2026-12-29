//! Library operations in the program's own terms. A runtime operation inside a library function (std, sal, cix)
//! is caused by the program's calls that reach it, so the report lists its entry at those calls: the outermost
//! calls from the program's own code into the library ([`CallGraph::reaching`]), with the library location as a
//! secondary location. The links that may point into the elements a relocation check guards are shown where the
//! program's code gets them ([`CallGraph::link_sources`]): at its own link creations, or at its calls of library
//! functions that return such links.

use std::collections::{BTreeSet, HashMap, HashSet};

use super::checked_operations;
use crate::datastructures::instrumentation::{LinkOrigin, SourceSite};
use crate::datastructures::ir::mir::Body;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::call_summaries::calls_and_destructions;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path, short_location};

/// A call of a function with a body: by name, or a destruction that runs it as a destructor.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(super) struct Call {
    pub caller: DefId,
    pub span: Span,
    pub callee: DefId,
    pub destroys: bool,
}

/// The known call graph of the program, read backwards.
pub(super) struct CallGraph<'p> {
    program: &'p Program,
    /// per function, its calls
    calls_of: HashMap<DefId, Vec<Call>>,
    /// the functions whose result is a link (or slice), possibly optional or fallible
    returns_link: HashSet<DefId>,
    /// the functions whose result is a link to a value that is copied on transfer: a copy could be returned
    /// instead
    returns_link_to_copy: HashSet<DefId>,
}

impl<'p> CallGraph<'p> {
    /// The call graph of the bodies (after hybrid borrow checking) of `program`.
    pub fn new(program: &'p Program, typed: &Typed, bodies: &FxHashMap<DefId, Body>) -> CallGraph<'p> {
        let tcx = TyCx::new(program, typed);
        let rel = TypeRel::new(&tcx);
        let mut calls_of: HashMap<DefId, Vec<Call>> = HashMap::new();
        let mut returns_link = HashSet::new();
        let mut returns_link_to_copy = HashSet::new();
        for (f, body) in bodies {
            for (span, callee, destroys) in calls_and_destructions(&rel, body) {
                calls_of.entry(callee).or_default().push(Call { caller: *f, span, callee, destroys });
            }
            let ret = body.locals[0].ty;
            if rel.is_linkish(ret) {
                returns_link.insert(*f);
                if rel.carried_link_targets(ret).is_some_and(|ts| !ts.is_empty() && ts.iter().all(|t| tcx.is_copy(*t))) {
                    returns_link_to_copy.insert(*f);
                }
            }
        }
        for calls in calls_of.values_mut() {
            calls.sort();
            calls.dedup();
        }
        CallGraph { program, calls_of, returns_link, returns_link_to_copy }
    }

    /// The path of the item `f`.
    pub fn item(&self, f: DefId) -> String {
        item_path(self.program, f)
    }

    /// How to remove the check of an integer operation inside the library function `f`.
    pub fn library_hint(&self, f: DefId) -> String {
        checked_operations::library_hint(self.program, f)
    }

    /// Whether `f` belongs to the library (liboof: std, sal, cix).
    pub fn is_library(&self, f: DefId) -> bool {
        self.program.module(def_module(self.program, f)).is_library()
    }

    /// The outermost calls from the program's own code through which the library function `f` is reached: going
    /// up the callers of `f` through the library functions for which `through` holds, the calls made by functions
    /// outside the library. In source order.
    fn calls_from_program(&self, f: DefId, through: &dyn Fn(DefId) -> bool) -> Vec<Call> {
        let mut out = BTreeSet::new();
        let mut seen = HashSet::from([f]);
        let mut work = vec![f];
        while let Some(g) = work.pop() {
            for c in self.calls_of.get(&g).into_iter().flatten() {
                if !self.is_library(c.caller) {
                    out.insert(*c);
                } else if through(c.caller) && seen.insert(c.caller) {
                    work.push(c.caller);
                }
            }
        }
        let mut out: Vec<Call> = out.into_iter().collect();
        out.sort_by_key(|c| (def_module(self.program, c.caller), c.span.lo, c.callee));
        out
    }

    /// The outermost calls from the program's own code that reach the library function `f`.
    pub fn reaching(&self, f: DefId) -> Vec<Call> {
        self.calls_from_program(f, &|_| true)
    }

    /// Where the links created at `origins` (link creations that may point into the elements of a growable array)
    /// reach the program's own code: its own link creations, and its calls of library functions that return such a
    /// link (directly, or from a library function they call that returns it in turn). A link created in a library
    /// function that does not return it ends there, so it is not shown. `check`: the id of the check the links may
    /// make fail. In source order, without duplicates.
    pub fn link_sources(&self, origins: &[LinkOrigin], check: &str) -> Vec<SourceSite> {
        let mut out: Vec<(DefId, Span, String)> = Vec::new();
        for o in origins {
            if !self.is_library(o.owner) {
                out.push((o.owner, o.span, format!("creates a link that may point into the elements ({check})")));
            } else if self.returns_link.contains(&o.owner) {
                let returning = |g: DefId| self.returns_link.contains(&g);
                for c in self.calls_from_program(o.owner, &returning).into_iter().filter(|c| !c.destroys) {
                    let what = format!("returns a link that may point into the elements ({check})");
                    out.push((c.caller, c.span, what));
                }
            }
        }
        out.sort_by_key(|(f, span, _)| (def_module(self.program, *f), span.lo, span.hi));
        out.dedup_by_key(|(f, span, _)| (*f, *span));
        out.into_iter().map(|(f, span, what)| self.site(f, span, what)).collect()
    }

    /// The source site of `span` in the function `f`, with the label `what`.
    pub fn site(&self, f: DefId, span: Span, what: String) -> SourceSite {
        let module = def_module(self.program, f);
        let (file, line, col) = short_location(self.program, module, span.lo);
        SourceSite {
            item: item_path(self.program, f),
            location: format!("{file}:{line}:{col}"),
            code: code(self.program.module(module).source.get(span.lo..span.hi).unwrap_or("")),
            what,
            site: (module, span),
        }
    }

    /// The library function the call at `site` calls, if it returns a link to a copyable value and the library has
    /// a function of the same type that returns a copy instead (named like it with `_copy`, e.g. `get_copy` for
    /// `get`): that function's name and the name of the called one.
    pub fn copy_alternative(&self, site: &SourceSite) -> Option<(String, String)> {
        let calls = self.calls_of.values().flatten();
        let call = calls.filter(|c| !c.destroys).find(|c| (def_module(self.program, c.caller), c.span) == site.site)?;
        if !self.returns_link_to_copy.contains(&call.callee) || !self.is_library(call.callee) {
            return None;
        }
        // the name of an instance of a generic function is its path in the instantiated type (`Map[K, V]::get`)
        let path = without_type_arguments(&item_path(self.program, call.callee));
        let name = path.rsplit("::").next().unwrap_or(&path).to_string();
        let copy = format!("{name}_copy");
        let path = format!("{path}_copy");
        let module = def_module(self.program, call.callee);
        let exists = (0..self.program.defs.len() as u32).map(DefId).any(|d| {
            let def = self.program.defs.get(d);
            def.name == copy && def.module == module && def.is_pub && item_path(self.program, d) == path
        });
        exists.then_some((copy, name))
    }
}

/// The source text of a site on one line: the first line, trimmed, shortened to at most 60 characters.
fn code(text: &str) -> String {
    let line = text.lines().next().unwrap_or("").trim();
    match line.char_indices().nth(60) {
        Some((i, _)) => format!("{} ..", &line[..i]),
        None => line.to_string(),
    }
}

/// An item path without the type arguments of its segments: `collections::Map[usize, usize]::get` →
/// `collections::Map::get`.
fn without_type_arguments(path: &str) -> String {
    let mut out = String::new();
    let mut depth = 0usize;
    for c in path.chars() {
        match c {
            '[' => depth += 1,
            ']' => depth = depth.saturating_sub(1),
            _ if depth == 0 => out.push(c),
            _ => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{code, without_type_arguments};

    #[test]
    fn type_arguments_are_removed_from_paths() {
        assert_eq!(without_type_arguments("collections::Map[usize, usize]::get"), "collections::Map::get");
        assert_eq!(without_type_arguments("a::B[[u8], C[u8]]::f"), "a::B::f");
        assert_eq!(without_type_arguments("main"), "main");
    }

    #[test]
    fn code_is_one_short_line() {
        assert_eq!(code("m.get(&n)"), "m.get(&n)");
        assert_eq!(code("f(\n  x)"), "f(");
        assert_eq!(code(&"x".repeat(70)), format!("{} ..", "x".repeat(60)));
    }
}
