//! The capability check (D170; book: `items/capabilities.md`): a function declared `@nowait`,
//! `@nopanic` or `@noalloc` must not wait, panic or allocate, neither itself nor through anything it may call.
//! `@pure` (D213) is checked by [`purity`], before hybrid borrow checking.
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
//! call that leads to a site, the chain of calls down to it (D87). The terminal shows that one error with a few of
//! its sites; editors show its parts instead ([`Diag::parts`]): one error at every site and at every call that
//! breaks the capability, so that each of them is marked where it is.

pub mod inferred;
pub mod purity;
pub(crate) mod remedies;
pub(crate) mod sites;
mod spare;

use std::collections::{BTreeMap, HashMap};

use self::sites::{Site, Sites};
use super::checked_operations;
use super::{probe, quick_fix};
use crate::datastructures::capabilities::Capability;
use crate::datastructures::ir::mir::Body;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{Def, DefId, DefKind, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::HbcOutput;
use crate::passes::hbc::call_summaries::{self, Summary, Wording, calls_and_destructions, known_calls};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Label};
use super::wording::how_to_remove;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::{def_module, item_path, location, short_location};

/// At most this many sites of the function itself and this many calls are labelled in one error.
const MAX_LABELS: usize = 6;

/// One error per function and capability it declares but does not keep. `bodies` are the bodies after hybrid
/// borrow checking, `hbc` what it found.
pub fn violations(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    hbc: &HbcOutput,
) -> Vec<Diag> {
    if !bodies.keys().any(|f| Capability::EFFECTS.into_iter().any(|c| declares(typed, *f, c))) {
        return Vec::new();
    }
    with_checks(program, typed, bodies, hbc, |checks| {
        let mut diags = Vec::new();
        for check in checks {
            let broken = |f: &DefId| declares(typed, *f, check.cap) && check.summary.contains_key(f);
            diags.extend(sorted_defs(bodies).into_iter().filter(broken).map(|f| check.violation(f)));
        }
        diags
    })
}

/// Whether the function `f` declares the capability `c`.
fn declares(typed: &Typed, f: DefId, c: Capability) -> bool {
    typed.fns.get(&f).is_some_and(|s| s.caps.caps.contains(c))
}

/// Finds the sites of every body and hands one [`Check`] per effect capability ([`Capability::EFFECTS`], in that
/// order) to `read`, each with the functions that break the capability.
fn with_checks<R>(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    hbc: &HbcOutput,
    read: impl FnOnce(&[Check]) -> R,
) -> R {
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    rel.record_exchanged(bodies);
    let finder = Sites::new(&rel, hbc, bodies);
    let sites: HashMap<DefId, Vec<Site>> = bodies.iter().map(|(f, b)| (*f, finder.of(b))).collect();
    let checks: Vec<Check> = Capability::EFFECTS
        .into_iter()
        .map(|cap| {
            let summary = Summary::default();
            let check = Check { program, typed, rel: &rel, bodies, finder: &finder, sites: &sites, cap, summary };
            let own = |b: &Body| check.own(b.owner).map(|s| ((), s.span)).collect();
            let summary = call_summaries::summarize(&rel, bodies, &own, &|g| declares(typed, g, cap));
            Check { summary, ..check }
        })
        .collect();
    read(&checks)
}

/// The sites of the program that break `cap`, one line each, by function: `file:line:col: in `f`: what`
/// (`--report=waits`, `--report=panics`, `--report=allocs`). Calls are not listed: every site is listed in the
/// function that contains it. Each of the `findings` of test runs (`--report=panics`, [`probe`]) follows the first
/// site where it panicked, indented; one that panicked elsewhere follows the sites on a line of its own.
pub fn sites_text(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    hbc: &HbcOutput,
    cap: Capability,
    findings: &[probe::Finding],
) -> String {
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    let finder = Sites::new(&rel, hbc, bodies);
    let mut lines = Vec::new();
    let mut sites = 0;
    let mut placed = vec![false; findings.len()];
    for f in sorted_defs(bodies) {
        let module = def_module(program, f);
        let name = item_path(program, f);
        for s in finder.of(&bodies[&f]).into_iter().filter(|s| s.cap == cap) {
            let (file, line, col) = short_location(program, module, s.span.lo);
            let mut text = format!("{file}:{line}:{col}: in `{name}`: {}\n", s.what);
            if let Some(a) = finder.advice(&bodies[&f], &s) {
                text += &format!("  Why: {}.\n  {}\n", a.why, how_to_remove(&a.hint()));
            }
            let (file, line, col) = location(program, module, s.span.lo);
            let at = format!("{file}:{line}:{col}");
            for (finding, placed) in findings.iter().zip(&mut placed).filter(|(f, p)| !**p && f.location == at) {
                *placed = true;
                text.extend(finding_lines(finding));
            }
            lines.push(text);
            sites += 1;
        }
    }
    for (finding, _) in findings.iter().zip(&placed).filter(|(_, placed)| !**placed) {
        let (at, message, function) = (finding.short_location(program), &finding.message, &finding.function);
        lines.push(format!("{at}: panics: {message} (in a test run of `{function}`)\n"));
        lines.extend(finding_lines(finding));
    }
    format!("{}{} {}\n", lines.concat(), plural_sites(sites), cap.violation())
}

/// The lines of a finding of the test runs, indented under the site.
fn finding_lines(finding: &probe::Finding) -> impl Iterator<Item = String> + '_ {
    finding.lines.iter().map(|l| format!("  {l}\n"))
}

/// `1 site`, `2 sites`.
fn plural_sites(n: usize) -> String {
    format!("{n} site{}", if n == 1 { "" } else { "s" })
}

/// The check of one capability.
struct Check<'c> {
    program: &'c Program,
    typed: &'c Typed,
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

    /// The error of `f`, which declares the capability but breaks it: one diagnostic for the terminal, with at most
    /// [`MAX_LABELS`] own sites and callees as labels, and with all of them as its [`Diag::parts`] for editors.
    fn violation(&self, f: DefId) -> Diag {
        let (program, cap) = (self.program, self.cap);
        let module = def_module(program, f);
        let name = item_path(program, f);
        let attr = self.typed.fns[&f].caps.attr(cap);
        // a lambda declares the capabilities of the function type it is converted to
        let subject = match attr {
            Some(_) => format!("`{name}` is declared `{cap}`"),
            None => format!("this lambda is converted to a `{cap}` function type"),
        };
        let declared = attr.map(|span| Label { module, span, msg: format!("`{cap}` is declared here") });
        let msg = format!("{subject}, but it {}", cap.violation());
        let mut d = Diag::error(module, program.def(f).span, msg).with_label_opt(declared.clone());
        let own: Vec<&Site> = self.own(f).collect();
        let mut advice = Vec::new();
        let mut remedies = Vec::new();
        for site in own.iter().take(MAX_LABELS) {
            d = d.label(module, site.span, site.what.clone());
            let found = self.finder.advice(&self.bodies[&f], site);
            remedies.push(self.site_remedy(module, site, found.is_some()));
            advice.extend(found);
        }
        // each callee that breaks the capability once, with one chain down to a site
        let mut callees = BTreeMap::new();
        for (span, g) in known_calls(self.rel, &self.bodies[&f]) {
            if self.breaks(g) {
                callees.entry(g).or_insert(span);
            }
        }
        let which = cap.violation();
        for (g, span) in callees.iter().take(MAX_LABELS) {
            let callee = item_path(program, *g);
            d = d.label(module, *span, format!("`{name}` calls `{callee}` here, which {which}"));
            d = self.explain(*g, d);
            remedies.push(self.call_remedy(*g));
        }
        let hidden = (own.len().saturating_sub(MAX_LABELS), callees.len().saturating_sub(MAX_LABELS));
        let report = format!("--report={}", report_name(cap));
        let more = more_text(hidden);
        if let Some((more, verb)) = &more {
            d = d.note(format!(
                "{more} of `{name}` {verb} not shown here: `{report}` lists every site of the program, and the \
                 language server marks each of them"
            ));
        }
        d = d.note(note(cap));
        // the tests and preconditions that remove sites of the function itself (D242) come before the general hint
        for a in advice {
            d = d.note(format!("{}.", capitalized(&a.why)));
            for r in a.remedies {
                d = d.hint(&r.hint);
                if let Some(i) = r.insertion {
                    d = d.fix(quick_fix(&i));
                }
            }
        }
        let help = remedies::help(cap, remedies, more.map(|_| report.as_str()));
        d.hint(help).with_parts(self.parts(f, &subject, declared))
    }

    /// The errors an editor shows for the violation of `f` instead of the grouped one: one at each site of `f`
    /// itself and one at each call of a function that breaks the capability, all of them. `subject` says what
    /// declares the capability ("`f` is declared `@nopanic`"), `declared` labels the attribute. An operation whose
    /// check remains carries the explanation and quick fix of its note in the editor
    /// ([`checked_operations::note`]), the other sites the general hint.
    fn parts(&self, f: DefId, subject: &str, declared: Option<Label>) -> Vec<Diag> {
        let (program, cap) = (self.program, self.cap);
        let module = def_module(program, f);
        let body = &self.bodies[&f];
        let headline = |what: &str| format!("this {}, but {subject}: {what}", cap.violation());
        let mut parts = Vec::new();
        for site in self.own(f) {
            // a stack check belongs to the whole body: it is marked at the name of the function
            let span = if site.span == body.span { program.def(f).span } else { site.span };
            let d = Diag::error(module, span, headline(&site.what)).with_label_opt(declared.clone());
            parts.push(match checked_operations::note(self.rel, self.finder, body, module, site) {
                Some(note) => Diag { notes: note.notes, fixes: note.fixes, ..d },
                None => d.hint(remedies::help(cap, [self.site_remedy(module, site, false)], None)),
            });
        }
        let mut seen = FxHashSet::default();
        for (span, g, destroys) in calls_and_destructions(self.rel, body) {
            if !self.breaks(g) || !seen.insert((span, g)) {
                continue;
            }
            let callee = item_path(program, g);
            let what = match destroys {
                true => format!("runs the destructor `{callee}`, which {}", cap.violation()),
                false => format!("calls `{callee}`, which {}", cap.violation()),
            };
            let d = Diag::error(module, span, headline(&what)).with_label_opt(declared.clone());
            parts.push(self.explain(g, d).hint(remedies::help(cap, [self.call_remedy(g)], None)));
        }
        parts
    }

    /// Whether a call of `g` breaks the capability in the caller: `g` breaks it and does not declare it (a function
    /// that declares it is checked where it is declared).
    fn breaks(&self, g: DefId) -> bool {
        self.summary.contains_key(&g) && !declares(self.typed, g, self.cap)
    }

    /// How to remove `site`, a site of a function of `module`; `advised`: the error already says which test or
    /// precondition removes it.
    fn site_remedy(&self, module: ModuleId, site: &Site, advised: bool) -> String {
        let Some(module) = self.program.modules.get(module.0 as usize) else { return String::new() };
        remedies::of_site(self.cap, site, module, advised)
    }

    /// How to remove a call of `g`, which breaks the capability: with the `try_` form of `g` if it has one (a
    /// function of the same name with the prefix `try_` next to it).
    fn call_remedy(&self, g: DefId) -> String {
        let defs = &self.program.defs;
        let fallible = ((g.0 as usize) < defs.len()).then(|| defs.get(g)).and_then(|def| {
            let name = format!("try_{}", def.name);
            let next_to = |d: &Def| d.parent == def.parent && d.module == def.module && d.name == name;
            defs.iter().find(|(_, d)| next_to(d) && matches!(d.kind, DefKind::Fn | DefKind::AssocFn))
        });
        let fallible = fallible.map(|(t, _)| item_path(self.program, t));
        remedies::of_call(self.cap, &item_path(self.program, g), fallible.as_deref())
    }

    /// `d` with the chain of calls from `g` down to a site that breaks the capability, as labels.
    fn explain(&self, g: DefId, d: Diag) -> Diag {
        let here = |at, span, _: &str| self.site_text(at, span);
        let w = Wording { here: &here, which: self.cap.violation() };
        call_summaries::explain(self.program, &self.summary, (g, &()), &w, d)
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

/// "2 more sites", "1 more callee", "2 more sites and 1 more callee": the sites and callees of a violation
/// beyond [`MAX_LABELS`] that are not labelled, with the verb ("is", "are"); `None` if all are labelled.
fn more_text((sites, calls): (usize, usize)) -> Option<(String, &'static str)> {
    let count = |n: usize, what: &str| (n > 0).then(|| format!("{n} more {what}{}", if n == 1 { "" } else { "s" }));
    let parts: Vec<String> = [count(sites, "site"), count(calls, "callee")].into_iter().flatten().collect();
    let verb = if sites + calls == 1 { "is" } else { "are" };
    (!parts.is_empty()).then(|| (parts.join(" and "), verb))
}

/// The name of the report that lists the sites of every function that break `cap`.
fn report_name(cap: Capability) -> &'static str {
    match cap {
        Capability::NoWait => "waits",
        Capability::NoPanic => "panics",
        Capability::NoAlloc => "allocs",
        Capability::Pure => unreachable!("`@pure` is checked by `purity`, before hybrid borrow checking"),
        Capability::Halts => "termination",
    }
}

/// Why the capability matters.
pub(super) fn note(cap: Capability) -> &'static str {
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
        Capability::Pure => unreachable!("`@pure` is checked by `purity`, before hybrid borrow checking"),
        Capability::Halts => {
            "`@halts` promises that every call of the function ends, and so does everything it calls: it returns, \
             raises its error or panics after finitely many steps (a panic ends it too: together with `@nopanic` \
             every call returns)"
        }
    }
}

#[cfg(test)]
mod tests {
    use super::more_text;

    #[test]
    fn the_unlabelled_sites_and_callees_are_counted() {
        assert_eq!(more_text((0, 0)), None);
        assert_eq!(more_text((1, 0)), Some(("1 more site".into(), "is")));
        assert_eq!(more_text((2, 1)), Some(("2 more sites and 1 more callee".into(), "are")));
    }
}
