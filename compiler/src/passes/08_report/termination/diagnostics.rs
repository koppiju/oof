//! The diagnostics of the termination inference (D-2026-12-13b): the advice on functions that are not proven to
//! halt, and the errors where they must be.
//!
//! **Advice** ([`advice`]). In a function of the program itself that declares nothing, every site is a note: what
//! it is, the places that make it one, why it is not proven and how to prove it (D87). A call of a function that
//! runs forever on purpose (declared `@diverges`, or of type `never`) is such a site, so that running forever does
//! not spread silently; the call of a function that merely has a site of its own is not (the site itself is
//! marked). A function declared `@diverges` that is proven to halt gets a note as well.
//!
//! **Errors** ([`violations`]). A function declared `@halts` that is not proven is one error, at the function,
//! with its sites and, for each call that leads to a site, the chain of calls down to it; editors show its parts
//! instead, one error at every site and call. With [`HaltsMode::All`] every function of the program itself is
//! checked like that unless it is declared `@diverges` or runs forever by its type, and each of its foreign
//! functions must say `@halts` or `@diverges`.

use std::collections::BTreeMap;

use super::declared::Group;
use super::{Assumptions, Inferred, Kind, Site, Strictness, wording};
use crate::datastructures::capabilities::{Capability, HaltsMode};
use crate::datastructures::ir::mir::Body;
use crate::datastructures::span::Span;
use crate::datastructures::stack::StackPlan;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::hbc::call_summaries::{self, Wording};
use crate::passes::hbc::sorted_defs;
use crate::passes::report::capabilities;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Label, Severity};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::def_module;

/// At most this many sites of the function itself and this many calls are labelled in one error.
const MAX_LABELS: usize = 6;

/// What `--halts=all` asks for, for the notes of its errors.
const ALL_NOTE: &str = "with `halts = \"all\"` (`--halts=all`) every function of the program must be proven to halt, \
                        unless it is declared `@diverges` or has the return type `never`";

/// The errors of the functions that must halt but are not proven to: those declared `@halts` and, with
/// [`HaltsMode::All`], the functions and foreign functions of the program itself.
pub fn violations(
    program: &Program,
    typed: &Typed,
    code: (&FxHashMap<DefId, Body>, &StackPlan),
    mode: HaltsMode,
    assumptions: Assumptions,
) -> Vec<Diag> {
    // `@halts(input)` must be proven as well, once its inputs arrive
    let declares = |f: &DefId| {
        typed.fns.get(f).is_some_and(|s| s.caps.caps.contains(Capability::Halts) || s.caps.halts_input.is_some())
    };
    if mode != HaltsMode::All && !code.0.keys().any(declares) {
        return Vec::new();
    }
    Inferred::with(program, typed, code, assumptions, |inferred| {
        let all = mode == HaltsMode::All;
        let mut diags = if all { undeclared_foreign(inferred, typed) } else { Vec::new() };
        for f in sorted_defs(inferred.bodies) {
            if inferred.must_halt(f, all) && !inferred.result.proven_at(f, inferred.strictness(f)) {
                diags.extend(inferred.violation(f, all));
            }
        }
        unique(diags)
    })
}

/// The advice on the functions of the program itself that are not proven to halt (see the module).
pub fn advice(
    program: &Program,
    typed: &Typed,
    code: (&FxHashMap<DefId, Body>, &StackPlan),
    assumptions: Assumptions,
) -> Vec<Diag> {
    Inferred::with(program, typed, code, assumptions, |inferred| inferred.advice())
}

/// The diagnostics without those that repeat another one (the instances of a generic function share their sites).
fn unique(diags: Vec<Diag>) -> Vec<Diag> {
    let mut seen = FxHashSet::default();
    diags.into_iter().filter(|d| seen.insert((d.module, d.span, d.msg.clone()))).collect()
}

/// The errors of the foreign functions of the program itself that say neither `@halts` nor `@diverges`.
fn undeclared_foreign(inferred: &Inferred, typed: &Typed) -> Vec<Diag> {
    let (program, declared) = (inferred.program, inferred.declared);
    let own = |f: &DefId| (f.0 as usize) < program.defs.len() && Group::of(program, *f) == Group::Program;
    let mut foreign: Vec<DefId> =
        typed.fns.keys().copied().filter(|f| declared.foreign(*f) && !declared.says(*f) && own(f)).collect();
    foreign.sort();
    let error = |f: DefId| {
        let msg = format!("the foreign function `{}` says neither `@halts` nor `@diverges`", inferred.name(f));
        Diag::error(def_module(program, f), program.def(f).span, msg)
            .note("the compiler does not see the body of a foreign function, so its declaration has to say whether \
                   every call of it returns")
            .note(format!("{ALL_NOTE}; a foreign function is otherwise taken to return"))
            .hint("declare it `@halts` if every call returns, `@halts(input)` if a call waits for input (a read of \
                   the console, a pipe or a socket), `@diverges` if a call may block forever or never come back")
    };
    foreign.into_iter().map(error).collect()
}

impl Inferred<'_> {
    /// Whether `f` has to be proven: it promises `@halts`, or every function of the program must halt (`all`) and
    /// `f` is one that does not say or show that it runs forever.
    fn must_halt(&self, f: DefId, all: bool) -> bool {
        let unmarked = self.declared.diverges(f).is_none() && !self.endless(f);
        let declared = self.declared.halts(f) || self.declared.halts_input(f).is_some();
        declared || (all && unmarked && Group::of(self.program, f) == Group::Program)
    }

    /// How strictly `f`, which must halt, must halt: in any case if it promises `@halts`, otherwise once its inputs
    /// arrive (`@halts(input)`, and `halts = "all"`, which leaves the waits for input alone like the advice).
    fn strictness(&self, f: DefId) -> Strictness {
        if self.declared.halts(f) { Strictness::Always } else { Strictness::GivenInput }
    }

    /// The notes on the functions of the program that declare nothing, and on those declared `@diverges` without
    /// need.
    pub(super) fn advice(&self) -> Vec<Diag> {
        let own = |f: &DefId| Group::of(self.program, *f) == Group::Program;
        let defs: Vec<DefId> = sorted_defs(self.bodies).into_iter().filter(own).collect();
        let mut notes = Vec::new();
        for f in defs.iter().copied().filter(|f| !self.declared.says(*f) && !self.endless(*f)) {
            let expectation = format!(
                "every function is expected to halt: declare `{}` `@diverges` if it may run forever, or `@halts` \
                 to make whatever is not proven an error",
                self.name(f)
            );
            let how = Strictness::GivenInput;
            let own = self.result.own(f).iter().filter(|s| how.counts(s));
            let sites = own.map(|s| self.site_diag(Severity::Note, f, s, None));
            let endless = self.unproven_calls(f, how).into_iter().filter(|(_, g)| self.endless(*g));
            let calls = endless.map(|(span, g)| self.call_diag(Severity::Note, f, (span, g), None, how));
            notes.extend(sites.chain(calls).map(|d| d.note(expectation.clone())));
        }
        notes.extend(self.needless_diverges(&defs));
        unique(notes)
    }

    /// The notes on the `@diverges` declarations of functions that are proven to halt (in each of their instances).
    fn needless_diverges(&self, defs: &[DefId]) -> Vec<Diag> {
        let mut proven: BTreeMap<Span, (DefId, bool)> = BTreeMap::new();
        for f in defs {
            let Some(attr) = self.declared.diverges(*f) else { continue };
            proven.entry(attr).or_insert((*f, true)).1 &= self.result.proven(*f);
        }
        let note = |(attr, (f, _)): (Span, (DefId, bool))| {
            let msg = format!("`{}` is declared `@diverges`, but it is proven to halt", self.name(f));
            Diag::new(Severity::Note, def_module(self.program, f), attr, msg)
                .note("every loop and recursion of the function, and of everything it calls, is proven to end")
                .note("`@diverges` keeps code declared `@halts` from calling the function and makes its callers \
                       say `@diverges` too")
                .hint("remove `@diverges`; keep it only if a later version of the function may run forever")
        };
        proven.into_iter().filter(|(_, (_, proven))| *proven).map(note).collect()
    }

    /// What declares that `f` halts, for messages, and the label of the declaration: the attribute, the trait member
    /// it implements, the function type of a lambda, or the setting.
    fn subject(&self, f: DefId) -> (String, Option<Label>) {
        let name = self.name(f);
        let module = def_module(self.program, f);
        if let Some(span) = self.declared.halts_input(f) {
            let label = Label { module, span, msg: "`@halts(input)` is declared here".into() };
            return (format!("`{name}` is declared `@halts(input)`"), Some(label));
        }
        match self.declared.halts_attr(f) {
            Some(span) => {
                let label = Label { module, span, msg: "`@halts` is declared here".into() };
                (format!("`{name}` is declared `@halts`"), Some(label))
            }
            None if let Some((member, span)) = self.declared.halts_member(f) => {
                let member_name = self.name(member);
                let msg = format!("`{member_name}` is declared `@halts` here");
                let label = Label { module: def_module(self.program, member), span, msg };
                (format!("`{name}` implements `{member_name}`, which is declared `@halts`"), Some(label))
            }
            None if self.declared.halts(f) => ("this lambda is converted to a `@halts` function type".into(), None),
            None => (format!("`{name}` must halt (`halts = \"all\"`)"), None),
        }
    }

    /// The error of `f`, which must halt but is not proven to: one diagnostic for the terminal, with at most
    /// [`MAX_LABELS`] sites and calls as labels, and with all of them as its parts for editors. The calls of
    /// functions that must halt themselves are left out (each has its own error); `None` if nothing remains.
    fn violation(&self, f: DefId, all: bool) -> Option<Diag> {
        let module = def_module(self.program, f);
        let (subject, declared) = self.subject(f);
        let msg = format!("{subject}, but it is not proven to halt");
        let mut d = Diag::error(module, self.program.def(f).span, msg).with_label_opt(declared.clone());
        let how = self.strictness(f);
        let own: Vec<&Site> = self.result.own(f).iter().filter(|s| how.counts(s)).collect();
        let mut calls = self.unproven_calls(f, how);
        calls.retain(|(_, g)| !self.must_halt(*g, all));
        if own.is_empty() && calls.is_empty() {
            return None;
        }
        let mut explained = Vec::new();
        for site in own.iter().take(MAX_LABELS) {
            let (what, why, how) = self.words(site);
            d = self.related(d.label(module, site.span, what), site);
            if !explained.contains(&site.kind) {
                explained.push(site.kind);
                d = d.note(format!("{}.", capitalized(why))).hint(how);
            }
        }
        for (span, g) in calls.iter().take(MAX_LABELS) {
            d = self.explain(*g, d.label(module, *span, self.call_text(f, *g)), how);
        }
        let hidden = own.len().saturating_sub(MAX_LABELS) + calls.len().saturating_sub(MAX_LABELS);
        if hidden > 0 {
            d = d.note(format!(
                "{hidden} more sites and calls of `{}` are not shown here: `--report=termination` lists every site \
                 of the program, and the language server marks each of them",
                self.name(f)
            ));
        }
        let waits = |g: DefId| self.result.proven_at(g, Strictness::GivenInput);
        if calls.iter().any(|(_, g)| !waits(*g)) {
            d = d.hint("prove the functions it calls as well (declare them `@halts` to see what is missing there)");
        }
        // the hint of a wait for input of the function itself says it already
        let hinted = own.iter().take(MAX_LABELS).any(|s| s.waits_for_input());
        if how == Strictness::Always && !hinted && calls.iter().any(|(_, g)| waits(*g)) {
            d = d.hint(format!(
                "if `{}` may wait for input, declare it `@halts(input)`: it then has to halt once its inputs arrive",
                self.name(f)
            ));
        }
        d = d.note(if declared.is_some() || self.declared.halts(f) { capabilities::note(Capability::Halts) } else { ALL_NOTE });
        let parts = own.iter().map(|s| self.site_diag(Severity::Error, f, s, Some(&subject)));
        let calls = calls.iter().map(|c| self.call_diag(Severity::Error, f, *c, Some(&subject), how));
        let parts: Vec<Diag> = parts.chain(calls).map(|p| p.with_label_opt(declared.clone())).collect();
        Some(d.with_parts(parts))
    }

    /// The words of a site: what it is, why it is not proven, how to prove it.
    pub(super) fn words(&self, site: &Site) -> (String, &'static str, &'static str) {
        let callee = site.callee.map(|g| self.name(g));
        wording::of(site.kind, callee.as_deref())
    }

    /// `d` with the other places of `site` as labels, and the declaration of the function a diverging call calls.
    fn related(&self, d: Diag, site: &Site) -> Diag {
        let d = site.related.iter().fold(d, |d, (span, what)| d.local_label(*span, what.clone()));
        let declaration = site.callee.filter(|_| site.kind == Kind::DivergingCall).and_then(|g| {
            let msg = format!("`{}` is declared `@diverges` here", self.name(g));
            Some(Label { module: def_module(self.program, g), span: self.declared.diverges(g)?, msg })
        });
        d.with_label_opt(declaration)
    }

    /// The diagnostic of the site `site` of `f`: a note (the advice), or an error where `subject` says that `f`
    /// must halt.
    fn site_diag(&self, severity: Severity, f: DefId, site: &Site, subject: Option<&str>) -> Diag {
        let (what, why, how) = self.words(site);
        let msg = match subject {
            Some(subject) => format!("{subject}: {what}"),
            None => what,
        };
        let d = Diag::new(severity, def_module(self.program, f), site.span, msg);
        self.related(d, site).note(format!("{}.", capitalized(why))).hint(how)
    }

    /// What the call of `g` in `f` is: "`f` calls `g` here, which is not proven to halt".
    fn call_text(&self, f: DefId, g: DefId) -> String {
        let runs = call_summaries::runs(self.program, g);
        format!("`{}` {runs} `{}` here, which {}", self.name(f), self.name(g), self.shortcoming(g))
    }

    /// What is wrong with calling `g` where halting matters.
    fn shortcoming(&self, g: DefId) -> &'static str {
        match () {
            _ if self.endless(g) => "never returns",
            _ if self.result.proven_at(g, Strictness::GivenInput) => "waits for input",
            _ => "is not proven to halt",
        }
    }

    /// The diagnostic of the call of `g` at `span` in `f`, with the chain of calls from `g` down to a site.
    fn call_diag(
        &self,
        severity: Severity,
        f: DefId,
        (span, g): (Span, DefId),
        subject: Option<&str>,
        how: Strictness,
    ) -> Diag {
        let callee = self.name(g);
        let runs = call_summaries::runs(self.program, g);
        let what = format!("this {runs} `{callee}`, which {}", self.shortcoming(g));
        let msg = match subject {
            Some(subject) => format!("{subject}: {what}"),
            None => what,
        };
        let d = self.explain(g, Diag::new(severity, def_module(self.program, f), span, msg), how);
        match self.endless(g) {
            true => d
                .note(format!(
                    "`{callee}` has the return type `never` and is not proven to halt: it is meant to run forever, \
                     so a call of it does not come back"
                ))
                .hint("if this function is meant to run forever too, give it the return type `never` or declare \
                       it `@diverges`"),
            false if self.result.proven_at(g, Strictness::GivenInput) => d.hint(format!(
                "`{callee}` halts once its inputs arrive: declare this function `@halts(input)` if it may wait for \
                 input"
            )),
            false => d.hint(format!("prove `{callee}`: declare it `@halts` to see what is missing there")),
        }
    }

    /// `d` with the chain of calls from `g` down to a site that is not proven at the strictness `how`, as labels.
    fn explain(&self, g: DefId, d: Diag, how: Strictness) -> Diag {
        let here = |at: DefId, span: Span, name: &str| {
            let site = self.result.own(at).iter().find(|s| s.span == span);
            let what = site.map_or("this is not proven to end".to_string(), |s| self.words(s).0);
            format!("in `{name}`: {what}")
        };
        let w = Wording { here: &here, which: "is not proven to halt" };
        call_summaries::explain(self.program, self.result.unproven_at(how), (g, &()), &w, d)
    }
}

/// The sentence with its first letter in upper case.
fn capitalized(s: &str) -> String {
    let mut chars = s.chars();
    chars.next().map(|c| c.to_uppercase().chain(chars).collect()).unwrap_or_default()
}
