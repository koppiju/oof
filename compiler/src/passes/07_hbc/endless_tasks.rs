//! The static rule that no code around a task starts a task (D-2026-12-25b, book: `items/globals.md`): neither the
//! initializer of a `@tls` global nor the destructor of its value.
//!
//! The thread of every task initializes its own `@tls` globals when the task starts and destroys them when it ends
//! ([`task_code`](super::task_code)): such a function that starts a task would run again on the thread of that task and
//! start another one, without end. (The initialization order reports most initializers before: `mir_build::init_order`
//! follows calls by name.)
//!
//! A function *may start a task* if it has a context start, or runs a function that may start one: by name, as a
//! destructor, or one that no call names ([`foreign_calls`](super::foreign_calls)). A call through a function pointer
//! runs a function whose type converts to that of the pointer. That may be a foreign function, which calls back in
//! turn; if foreign code may have written the pointer, it may be a foreign function that the program does not name.
//! Conditions are not looked at, as for the initializers.

use super::call_summaries::{self, Summary, Wording, summarize};
use super::foreign_calls::{Run, Unnamed, calls_back, noescape_hint, runs};
use super::targets::FnKey;
use super::task_code::around_tasks_for;
use super::types::TypeRel;
use crate::datastructures::ir::mir::{Body, Callee, Operand, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::item_path;

/// How a function may come to start a task.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Via {
    /// a context start
    Start,
    /// a call through a function pointer of this type (`None`: it is not known)
    Pointer(Option<TyId>),
    /// a call of this foreign function, which may call back
    Foreign(DefId),
}

/// The errors for the `@tls` globals whose initializer or destructors may start a task, one per global.
pub(crate) fn check(rel: &TypeRel, program: &Program, bodies: &FxHashMap<DefId, Body>) -> Vec<Diag> {
    let mut globals: Vec<DefId> = rel.tcx.typed.tls_statics.iter().copied().collect();
    if globals.is_empty() {
        return Vec::new();
    }
    globals.sort();
    let summary = summarize(rel, bodies, &|body| sites(rel, body), &|_| false);
    let starts = Starts { rel, summary, unnamed: Unnamed::of(rel, bodies) };
    let error = |g: DefId| {
        let mut seen = FxHashSet::default();
        let way = around_tasks_for(rel, g).into_iter().find_map(|f| starts.way(f, &mut seen))?;
        Some(starts.error(program, g, &way))
    };
    globals.into_iter().filter_map(error).collect()
}

/// The sites of the body itself that may start a task.
fn sites(rel: &TypeRel, body: &Body) -> Vec<(Via, Span)> {
    let ty = |pointer: &Operand| pointer.place().and_then(|p| rel.place_ty(&body.locals, p));
    let site = |callee: &Callee| match callee {
        Callee::Spawn(_) => Some(Via::Start),
        Callee::Indirect(pointer) => Some(Via::Pointer(ty(pointer))),
        _ => runs(rel, callee).into_iter().find_map(|run| match run {
            Run::Foreign(f) => Some(Via::Foreign(f)),
            Run::Fn(_) | Run::Pointer => None,
        }),
    };
    let calls = body.blocks.iter().filter_map(|bb| match &bb.terminator.kind {
        TerminatorKind::Call { callee, .. } => Some((site(callee)?, bb.terminator.origin.span)),
        _ => None,
    });
    calls.collect()
}

/// The functions that may start a task, and how.
struct Starts<'r> {
    rel: &'r TypeRel<'r>,
    /// what every function may do itself or through the functions it calls by name
    summary: Summary<Via>,
    /// the functions that the calls run which name none
    unnamed: Unnamed,
}

/// How a function comes to a context start: the functions entered one after the other, each by the unknown call of the
/// one before it, with what leads out of it. The last one reaches the start by calls by name.
type Way = Vec<(DefId, Via)>;

impl Starts<'_> {
    /// The way from `f` to a context start, if there is one that enters no function of `seen` (from which none starts).
    fn way(&self, f: DefId, seen: &mut FxHashSet<DefId>) -> Option<Way> {
        if !seen.insert(f) {
            return None;
        }
        let mut ways: Vec<Via> = self.summary.get(&f).into_iter().flat_map(|ways| ways.keys().copied()).collect();
        // (a foreign function has no body: it is reached through a pointer)
        ways.extend(calls_back(self.rel, f).map(|_| Via::Foreign(f)));
        if ways.contains(&Via::Start) {
            return Some(vec![(f, Via::Start)]);
        }
        ways.into_iter().find_map(|via| {
            let mut way = self.targets(via).into_iter().find_map(|t| self.way(t, seen))?;
            way.insert(0, (f, via));
            Some(way)
        })
    }

    /// The functions that a call `via` may run.
    fn targets(&self, via: Via) -> Vec<DefId> {
        match via {
            Via::Start => Vec::new(),
            Via::Foreign(f) => self.unnamed.targets(Run::Foreign(f)).to_vec(),
            Via::Pointer(ty) => {
                let foreign = ty.is_none_or(|ty| self.rel.may_hold_foreign_function(ty));
                let called_back = self.unnamed.called_back().iter().filter(|_| foreign);
                let held = self.unnamed.targets(Run::Pointer).iter().filter(|t| self.may_hold(ty, **t));
                held.chain(called_back).copied().collect()
            }
        }
    }

    /// Whether a function pointer of the type `ty` (`None`: not known) may hold the function `target`.
    fn may_hold(&self, ty: Option<TyId>, target: DefId) -> bool {
        match (ty.map(|ty| self.rel.kind(ty)), self.rel.tcx.typed.fns.get(&target)) {
            (Some(TyKind::Fn(to)), Some(sig)) => FnKey::of(&sig.fn_ty()).may_become(self.rel, &FnKey::of(to)),
            _ => true,
        }
    }

    /// The error for the `@tls` global `g`, whose initializer or destructor (the first function of `way`) may start a
    /// task.
    fn error(&self, program: &Program, g: DefId, way: &Way) -> Diag {
        let global = program.def(g);
        let first = way[0].0;
        let (what, when, starts_or_ends) = match first == g {
            true => ("initializer", "initialized", "starts"),
            false => ("destructor", "destroyed", "ends"),
        };
        let msg = format!("the {what} of the `@tls` global `{}` spawns a thread", global.name);
        let label = format!("`{}` is {when} on every thread when the thread {starts_or_ends}", global.name);
        let mut d = Diag::error(global.module, global.span, msg).label(global.module, global.span, label);
        if first != g {
            let run = program.def(first);
            let label = format!("its destruction runs this destructor, `{}`", item_path(program, first));
            d = d.label(run.module, run.span, label);
        }
        for (k, (f, via)) in way.iter().enumerate() {
            let next = way.get(k + 1).map(|(f, _)| item_path(program, *f)).unwrap_or_default();
            let here = |_, _, name: &str| match via {
                Via::Start => format!("the thread is spawned here, in `{name}`"),
                Via::Pointer(_) => format!("`{name}` calls a function pointer here, which may be `{next}`"),
                Via::Foreign(c) => {
                    let c = &program.def(*c).name;
                    format!("`{name}` calls the C function `{c}` here, which may call `{next}`")
                }
            };
            let which = match via {
                Via::Start => "may spawn a thread",
                Via::Pointer(_) => "may call a function pointer",
                Via::Foreign(_) => "may call a C function",
            };
            d = match via {
                Via::Foreign(c) if c == f => {
                    let declared = program.def(*f);
                    let label = format!("the C function `{}`, declared here, may call `{next}`", declared.name);
                    d.label(declared.module, declared.span, label)
                }
                _ => call_summaries::explain(program, &self.summary, (*f, via), &Wording { here: &here, which }, d),
            };
        }
        let foreign = way.iter().filter_map(|(_, via)| match via {
            Via::Foreign(f) => noescape_hint(program, *f),
            Via::Start | Via::Pointer(_) => None,
        });
        d = foreign.fold(d, |d, hint| d.hint(hint));
        if first == g {
            return d
                .note(
                    "a spawned task initializes its own `@tls` globals when it starts, so it would run this initializer \
                     again and spawn another thread, without end",
                )
                .hint(format!(
                    "spawn the thread in `main` or in the functions it calls, or make `{}` a global shared by all threads",
                    global.name
                ));
        }
        d.note(
            "a spawned task destroys its own `@tls` globals when it ends, so it would run this destructor again and spawn \
             another thread, without end",
        )
        .hint(format!(
            "do the work before the task ends, in a function that the task calls last, or make `{}` a `sync` global, which \
             is destroyed only once, after `main`",
            global.name
        ))
    }
}
