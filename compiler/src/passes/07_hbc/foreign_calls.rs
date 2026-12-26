//! What a call may run: the one place that says so for all analyses.
//!
//! A call runs the function it names ([`Run::Fn`]). Two kinds of calls run functions they do not name:
//!
//! - a call through a function pointer ([`Run::Pointer`]) runs one of [`TypeRel::called_indirectly`]. That may be a
//!   foreign function, which may call back in turn: whoever follows a pointer into functions without a body asks
//!   [`calls_back`] for them too;
//! - a call of a foreign function that may call back ([`Run::Foreign`]) runs any of [`TypeRel::called_back`]: foreign
//!   code runs functions of the program only during a foreign call, on the thread of the call, and only through
//!   function pointers it was given (`unsafe.md`, obligation 11). The pointer may have been given to it by an
//!   earlier call.
//!
//! The functions of the second kind are among those of the first, so an analysis that does not need the difference
//! takes [`TypeRel::called_indirectly`] for both ([`Run::named`] is `None`).

use std::collections::HashSet;

use super::types::TypeRel;
use crate::datastructures::ir::mir::{BasicBlock, Body, Callee, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::resolver::{Layer, Program};
use crate::utils::diag::Diag;
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::{def_module, item_path};

/// The functions declared by the library that may call back: `exit` runs the handlers registered with `atexit`. (That
/// the others do not is checked by hand; `library_externs_that_may_call_back` in `tests/liboof.rs` lists them.)
const CALLING_BACK: [&str; 1] = ["exit"];

/// What a call may run.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Run {
    /// the function that the call names
    Fn(DefId),
    /// the target of a function pointer
    Pointer,
    /// a function of the program that this foreign function calls back
    Foreign(DefId),
}

impl Run {
    /// The function if it is known, `None` for one of the functions of [`TypeRel::called_indirectly`].
    pub fn named(self) -> Option<DefId> {
        match self {
            Run::Fn(f) => Some(f),
            Run::Pointer | Run::Foreign(_) => None,
        }
    }
}

/// What the call `callee` runs on its own thread before it returns. (Intrinsics run nothing; the start of a task runs
/// its function on another thread.)
pub(crate) fn runs(rel: &TypeRel, callee: &Callee) -> Vec<Run> {
    match callee {
        Callee::Fn(f) => std::iter::once(Run::Fn(*f)).chain(calls_back(rel, *f)).collect(),
        Callee::Indirect(_) => vec![Run::Pointer],
        Callee::Intrinsic { .. } | Callee::Spawn(_) => Vec::new(),
    }
}

/// What the function `f` runs besides its body: a foreign function may call back.
pub(crate) fn calls_back(rel: &TypeRel, f: DefId) -> Option<Run> {
    may_call_back(rel, f).then_some(Run::Foreign(f))
}

/// Whether `f` is a foreign function that may call functions of the program: the program gives foreign code some
/// ([`TypeRel::gives_away_functions`]), and `f` does not promise with `@noescape` that it calls none (of those the
/// library declares without this promise, only [`CALLING_BACK`] do).
pub(crate) fn may_call_back(rel: &TypeRel, f: DefId) -> bool {
    let quiet_in_library = || {
        let def = rel.tcx.program.def(f);
        rel.tcx.program.module(def.module).is_library() && !CALLING_BACK.contains(&def.name.as_str())
    };
    rel.tcx.typed.fns.get(&f).is_some_and(|sig| sig.is_extern && !sig.noescape)
        && rel.gives_away_functions()
        && !quiet_in_library()
}

/// The functions that the calls run which name none.
pub(crate) struct Unnamed {
    pointer: Vec<DefId>,
    foreign: Vec<DefId>,
}

impl Unnamed {
    pub fn of(rel: &TypeRel, bodies: &FxHashMap<DefId, Body>) -> Unnamed {
        let sorted = |functions: HashSet<DefId>| {
            let mut functions: Vec<DefId> = functions.into_iter().collect();
            functions.sort();
            functions
        };
        Unnamed { pointer: sorted(rel.called_indirectly(bodies)), foreign: sorted(rel.called_back(bodies)) }
    }

    /// The functions that foreign code may call ([`TypeRel::called_back`]).
    pub fn called_back(&self) -> &[DefId] {
        &self.foreign
    }

    /// The functions that `run` may stand for, if it names none.
    pub fn targets(&self, run: Run) -> &[DefId] {
        match run {
            Run::Fn(_) => &[],
            Run::Pointer => &self.pointer,
            Run::Foreign(_) => &self.foreign,
        }
    }
}

/// A call of a foreign function that may call back.
#[derive(Debug, Clone, Copy)]
pub(crate) struct ForeignCall {
    /// the function that calls it
    pub caller: DefId,
    pub span: Span,
    pub callee: DefId,
}

impl ForeignCall {
    /// The first such call that the functions `from` reach through calls by name and destructions.
    pub fn below(
        rel: &TypeRel,
        bodies: &FxHashMap<DefId, Body>,
        from: impl IntoIterator<Item = DefId>,
    ) -> Option<ForeignCall> {
        let mut seen: FxHashSet<DefId> = FxHashSet::default();
        let mut todo: Vec<DefId> = from.into_iter().collect();
        while let Some(caller) = todo.pop() {
            let Some(body) = bodies.get(&caller).filter(|_| seen.insert(caller)) else { continue };
            for bb in &body.blocks {
                if let TerminatorKind::Call { callee: Callee::Fn(callee), .. } = &bb.terminator.kind
                    && may_call_back(rel, *callee)
                {
                    return Some(ForeignCall { caller, span: bb.terminator.origin.span, callee: *callee });
                }
            }
            todo.extend(super::summaries::callees(rel, body).into_iter().flatten());
        }
        None
    }

    /// The call through a pointer in `body` that runs the foreign function `callee`, if `callee` may call back.
    pub fn through_pointer(rel: &TypeRel, body: &Body, callee: DefId) -> Option<ForeignCall> {
        let call = |bb: &BasicBlock| match &bb.terminator.kind {
            TerminatorKind::Call { callee: Callee::Indirect(_), .. } => Some(bb.terminator.origin.span),
            _ => None,
        };
        let span = body.blocks.iter().find_map(call).filter(|_| may_call_back(rel, callee))?;
        Some(ForeignCall { caller: body.owner, span, callee })
    }

    /// `d` with the call as a reason and how to say that it is none.
    pub fn explain(self, program: &Program, d: Diag) -> Diag {
        let name = &program.def(self.callee).name;
        let caller = item_path(program, self.caller);
        let label = format!("`{caller}` calls the C function `{name}` here, which may call back into the program");
        let d = d.label(def_module(program, self.caller), self.span, label);
        match noescape_hint(program, self.callee) {
            Some(hint) => d.hint(hint),
            None => d,
        }
    }
}

/// How to say that the foreign function `f` calls nothing of the program (`None` for one that the library declares).
pub(crate) fn noescape_hint(program: &Program, f: DefId) -> Option<String> {
    let def = program.def(f);
    Layer::of_module(&program.module(def.module).name).is_none().then(|| {
        format!(
            "if `{}` never calls a function of the program and keeps none of its pointer arguments, declare it \
             `@noescape`",
            def.name
        )
    })
}
