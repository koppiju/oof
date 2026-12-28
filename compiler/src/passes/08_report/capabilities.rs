//! The capability check (D170; book: `items/capabilities.md`): a function declared `@nowait`,
//! `@nopanic` or `@noalloc` must not wait, panic or allocate, neither itself nor through anything it may call.
//!
//! **Sites** ([`sites`]) are what a function does itself: a contended `lock` block, a join, a runtime check that
//! remains after hybrid borrow checking, an integer operation whose overflow is not excluded, `new`, `push`, a call
//! of a foreign function or through a function pointer whose declaration or type does not promise the capability.
//! **Calls** of functions with bodies (and the destructors that destructions run) pass the callee's sites on to the
//! caller (`hbc::call_summaries`, a least fixpoint over the call graph after devirtualization), except calls of
//! functions that declare the capability themselves: those are checked where they are declared, so that every
//! violation is reported once, at the declaration it breaks.
//!
//! The check reads the final bodies, so it runs in optimized mode only, like static mode: full instrumentation
//! keeps every check and every lock on purpose. A generic function is checked for each instance the program uses.
//!
//! Each violation is one error at the function, with the attribute, the sites of the function itself and, for each
//! call that leads to a site, the chain of calls down to it (D87).

pub(crate) mod sites;

use std::collections::{BTreeMap, HashMap};

use self::sites::{Site, Sites};
use crate::datastructures::capabilities::Capability;
use crate::datastructures::instrumentation::InstrTable;
use crate::datastructures::ir::mir::Body;
use crate::datastructures::span::Span;
use crate::datastructures::stack::StackPlan;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::call_summaries::{self, Summary, Wording, known_calls};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Fix};
use super::wording::how_to_remove;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path, short_location};

/// At most this many sites of the function itself and this many calls are labelled in one error.
const MAX_LABELS: usize = 6;

/// One error per function and capability it declares but does not keep. `bodies` are the bodies after hybrid
/// borrow checking, `table` and `stack` its classified instrumentation and stack checks.
pub fn violations(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    table: &InstrTable,
    stack: &StackPlan,
) -> Vec<Diag> {
    let declares = |f: DefId, c: Capability| typed.fns.get(&f).is_some_and(|s| s.caps.caps.contains(c));
    if !bodies.keys().any(|f| Capability::ALL.into_iter().any(|c| declares(*f, c))) {
        return Vec::new();
    }
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    let finder = Sites::new(&rel, table, stack, bodies);
    let sites: HashMap<DefId, Vec<Site>> = bodies.iter().map(|(f, b)| (*f, finder.of(b))).collect();
    let mut diags = Vec::new();
    for cap in Capability::ALL {
        let check = Check { program, rel: &rel, bodies, finder: &finder, sites: &sites, cap, summary: Summary::default() };
        let own = |b: &Body| check.own(b.owner).map(|s| ((), s.span)).collect();
        let summary = call_summaries::summarize(&rel, bodies, &own, &|g| declares(g, cap));
        let check = Check { summary, ..check };
        for f in sorted_defs(bodies).into_iter().filter(|f| declares(*f, cap) && check.summary.contains_key(f)) {
            diags.push(check.violation(typed, f));
        }
    }
    diags
}

/// The sites of the program that break `cap`, one line each, by function: `file:line:col: in `f`: what`
/// (`--report=waits`, `--report=panics`, `--report=allocs`). Calls are not listed: every site is listed in the
/// function that contains it.
pub fn sites_text(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    table: &InstrTable,
    stack: &StackPlan,
    cap: Capability,
) -> String {
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    let finder = Sites::new(&rel, table, stack, bodies);
    let mut lines = Vec::new();
    for f in sorted_defs(bodies) {
        let module = def_module(program, f);
        let name = item_path(program, f);
        for s in finder.of(&bodies[&f]).into_iter().filter(|s| s.cap == cap) {
            let (file, line, col) = short_location(program, module, s.span.lo);
            let mut text = format!("{file}:{line}:{col}: in `{name}`: {}\n", s.what);
            if let Some(a) = finder.advice(&bodies[&f], &s) {
                text += &format!("  Why: {}.\n  {}\n", a.why, how_to_remove(&a.remedy.hint));
            }
            lines.push(text);
        }
    }
    format!("{}{} {}\n", lines.concat(), plural_sites(lines.len()), cap.violation())
}

/// `1 site`, `2 sites`.
fn plural_sites(n: usize) -> String {
    format!("{n} site{}", if n == 1 { "" } else { "s" })
}

/// The check of one capability.
struct Check<'c> {
    program: &'c Program,
    rel: &'c TypeRel<'c>,
    bodies: &'c FxHashMap<DefId, Body>,
    finder: &'c Sites<'c>,
    sites: &'c HashMap<DefId, Vec<Site>>,
    cap: Capability,
    /// the functions that may break the capability, with why
    summary: Summary<()>,
}

impl Check<'_> {
    /// The sites of `f` itself that break the capability.
    fn own(&self, f: DefId) -> impl Iterator<Item = &Site> {
        let cap = self.cap;
        self.sites.get(&f).into_iter().flatten().filter(move |s| s.cap == cap)
    }

    /// The error of `f`, which declares the capability but breaks it.
    fn violation(&self, typed: &Typed, f: DefId) -> Diag {
        let (program, cap) = (self.program, self.cap);
        let module = def_module(program, f);
        let name = item_path(program, f);
        let decl = &typed.fns[&f].caps;
        // a lambda declares the capabilities of the function type it is converted to
        let msg = match decl.attr(cap) {
            Some(_) => format!("`{name}` is declared `{cap}`, but it {}", cap.violation()),
            None => format!("this lambda is converted to a `{cap}` function type, but it {}", cap.violation()),
        };
        let mut d = Diag::error(module, program.def(f).span, msg);
        if let Some(at) = decl.attr(cap) {
            d = d.label(module, at, format!("`{cap}` is declared here"));
        }
        let mut advice = Vec::new();
        for site in self.own(f).take(MAX_LABELS) {
            d = d.label(module, site.span, site.what.clone());
            advice.extend(self.finder.advice(&self.bodies[&f], site));
        }
        // each callee that breaks the capability once, with one chain down to a site
        let mut callees = BTreeMap::new();
        for (span, g) in known_calls(self.rel, &self.bodies[&f]) {
            if self.summary.contains_key(&g) && !typed.fns.get(&g).is_some_and(|s| s.caps.caps.contains(cap)) {
                callees.entry(g).or_insert(span);
            }
        }
        let here = |at: DefId, span, _: &str| self.site_text(at, span);
        let which = cap.violation();
        let w = Wording { here: &here, which };
        for (g, span) in callees.into_iter().take(MAX_LABELS) {
            let callee = item_path(program, g);
            d = d.label(module, span, format!("`{name}` calls `{callee}` here, which {which}"));
            d = call_summaries::explain(program, &self.summary, (g, &()), &w, d);
        }
        d = d.note(note(cap));
        // the preconditions that remove sites of the function itself (D242) come before the general hint
        for a in advice {
            d = d.note(format!("{}.", capitalized(&a.why))).hint(a.remedy.hint.clone());
            if let Some(i) = a.remedy.insertion {
                d = d.fix(Fix::replace(i.title.clone(), i.span(), i.text));
            }
        }
        d.hint(hint(cap))
    }

    /// The text of the site of `f` at `span`.
    fn site_text(&self, f: DefId, span: Span) -> String {
        let what = self.own(f).find(|s| s.span == span).map(|s| s.what.clone());
        format!("in `{}`: {}", item_path(self.program, f), what.unwrap_or_else(|| self.cap.violation().into()))
    }
}

/// The sentence with its first letter in upper case.
fn capitalized(s: &str) -> String {
    let mut chars = s.chars();
    chars.next().map(|c| c.to_uppercase().chain(chars).collect()).unwrap_or_default()
}

/// Why the capability matters.
fn note(cap: Capability) -> &'static str {
    match cap {
        Capability::NoWait => {
            "`@nowait` promises that the function never blocks, nor does anything it calls: no `lock` block that \
             another thread may hold, no join, no blocking system call (interrupt handlers and code that must stay \
             responsive rely on it)"
        }
        Capability::NoPanic => {
            "`@nopanic` promises that the function never panics, nor does anything it calls: every runtime check \
             must be proven, every integer operation free of overflow, every error handled, and nothing allocated \
             (an allocation panics when memory is exhausted)"
        }
        Capability::NoAlloc => {
            "`@noalloc` promises that the function never allocates heap memory, nor does anything it calls"
        }
    }
}

/// How to keep the capability.
fn hint(cap: Capability) -> &'static str {
    match cap {
        Capability::NoWait => {
            "move the waiting operation out of the function (or out of the functions it calls), or remove `@nowait`; \
             a foreign function or a function pointer type that never blocks can be declared `@nowait`"
        }
        Capability::NoPanic => {
            "prove the checks (the report, `--report`, says why each remains), use wrapping (`+%`) or saturating (`+|`) \
             arithmetic where overflow is intended, handle errors instead of `!!`, or remove `@nopanic`"
        }
        Capability::NoAlloc => {
            "allocate before the call and pass the storage in (a slice or a link), or remove `@noalloc`; a foreign \
             function or a function pointer type that never allocates can be declared `@noalloc`"
        }
    }
}
