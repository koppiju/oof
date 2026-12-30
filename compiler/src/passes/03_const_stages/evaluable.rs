//! Which functions compile-time evaluation runs (D238): those that need nothing of the running program. A function
//! is *const-evaluable* unless it, or a function it reaches, calls a function of the program declared `extern`, uses
//! `unsafe` code of the program, uses shared storage (`lock` blocks, `sync` globals) or tasks, or reads a global whose
//! value is not a constant (a mutable global, or one initialized at run time). Of the immutable globals, a stage keeps
//! those whose initializers are constant expressions (`Typed::statics`), texts and arrays too.
//!
//! The check runs on the monomorphized bodies of a stage, so a generic function is checked as instantiated. The
//! library's own `unsafe` code and its externs are trusted: what of them is unavailable at compile time (input and
//! output, and everything only a run of the program has, such as its arguments, files and the clock) stops the
//! evaluation when it is reached, with the reason (`interpreter::Sandbox`; [`reached`] says where).

use crate::datastructures::ir::hir::{ExprKind, Intrinsic};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::driver::Checked;
use crate::interpreter::{OnlyAtRunTime, StopFrame};
use crate::passes::resolver::Program;
use crate::utils::fx_hash::FxHashSet;
use crate::utils::items::item_path;

/// Why a function is not const-evaluable: what it does, where, and the chain of calls that reaches it.
#[derive(Debug, Clone)]
pub struct NotEvaluable {
    /// what the function does ("calls the foreign function `strlen`")
    pub what: String,
    /// where it does it
    pub at: (ModuleId, Span),
    /// the functions from the evaluated one to the one that does it, as messages name them
    pub chain: Vec<String>,
}

/// Where the evaluation of `checked` stopped because it needed something of the program's run: in the program's own
/// code, with the calls that lead from there to the first function of the library.
pub fn reached(checked: &Checked, stop: &OnlyAtRunTime) -> NotEvaluable {
    let program = &checked.program;
    let library = |f: &StopFrame| program.module(program.def(f.function).module).is_library();
    let entered = stop.frames.iter().position(library).unwrap_or(stop.frames.len());
    let last = &stop.frames[entered.saturating_sub(1)];
    let block = &checked.mir.bodies[&last.function].blocks[last.block];
    let origin = last.statement.map_or(&block.terminator.origin, |i| &block.statements[i].origin);
    let called = stop.frames.iter().take(entered + 1).skip(1);
    NotEvaluable {
        what: stop.what.to_string(),
        at: (program.def(last.function).module, origin.span),
        chain: called.map(|f| item_path(program, f.function)).collect(),
    }
}

/// Checks that `root` and everything it reaches are const-evaluable (see the module documentation).
pub fn check(program: &Program, typed: &Typed, root: DefId) -> Result<(), NotEvaluable> {
    let mut seen = FxHashSet::default();
    // each function with the chain of calls that reached it
    let mut work = vec![(root, Vec::new())];
    while let Some((f, chain)) = work.pop() {
        if !seen.insert(f) {
            continue;
        }
        let Some(body) = typed.bodies.get(&f) else { continue };
        let module = program.def(f).module;
        let user = !program.module(module).is_library();
        let mut chain = chain;
        if f != root {
            chain.push(item_path(program, f));
        }
        let fail = |what: String, span: Span| Err(NotEvaluable { what, at: (module, span), chain: chain.clone() });
        if user && typed.fns.get(&f).is_some_and(|s| s.is_unsafe) {
            return fail("is an `unsafe` function".to_string(), program.def(f).span);
        }
        for e in &body.exprs {
            if let Some(what) = forbidden(program, typed, &e.kind, user) {
                return fail(what, e.span);
            }
            if let ExprKind::Call { callee, .. } | ExprKind::FnRef { def: callee, .. } = &e.kind {
                work.push((*callee, chain.clone()));
            }
        }
    }
    Ok(())
}

/// What the expression `kind` of a function does that compile-time evaluation cannot (`user`: the function is the
/// program's own, not the library's).
fn forbidden(program: &Program, typed: &Typed, kind: &ExprKind, user: bool) -> Option<String> {
    let name = |d: &DefId| item_path(program, *d);
    match kind {
        ExprKind::Call { callee, .. } | ExprKind::FnRef { def: callee, .. }
            if typed.fns.get(callee).is_some_and(|s| s.is_extern)
                && !program.module(program.def(*callee).module).is_library() =>
        {
            Some(format!("calls the foreign function `{}`", name(callee)))
        }
        ExprKind::Unsafe(_) if user => Some("uses `unsafe` code".to_string()),
        ExprKind::Lock { .. } => Some("locks shared storage (`lock`)".to_string()),
        ExprKind::Spawn { .. }
        | ExprKind::Context { .. }
        | ExprKind::Intrinsic { kind: Intrinsic::Join | Intrinsic::Cancel, .. } => {
            Some("starts or joins a task".to_string())
        }
        ExprKind::Static(g)
            if typed.sync_statics.contains(g) || typed.mut_statics.contains(g) || typed.tls_statics.contains(g) =>
        {
            Some(format!("reads the global `{}`, which can change while the program runs", name(g)))
        }
        ExprKind::Static(g) if !typed.statics.contains_key(g) => {
            Some(format!("reads the global `{}`, whose value is only known at run time", name(g)))
        }
        _ => None,
    }
}
