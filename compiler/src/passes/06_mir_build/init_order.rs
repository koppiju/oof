//! The initialization order of the globals with run-time initializers (D103,
//! `docs/language-reference/src/items/globals.md#initialization-order`): an initializer may only read the globals
//! initialized before it ([`Typed::init_order`]), also through the functions it calls.
//!
//! Runs on the lifted, monomorphized HIR, where every call names its (concrete) callee. A function is *reached* by
//! an initializer if it is called, started as a context or referred to as a function value (it may be called through
//! the pointer) by the initializer or by a reached function, or by the initializer of a constant global they read.
//! An initializer that reaches a read of a global that comes later in the order (or of its own global) is an error;
//! calls through function pointers are covered by the function values they come from.
//!
//! A context runs on a thread of its own, which first initializes its `@tls` globals: the code of a context reached
//! from an initializer may read the `@tls` globals (its thread's instances are initialized), and the `@tls`
//! initializers are reached with it. The initializer of a `@tls` global must not start a context at all: the new
//! thread would run the initializer again.

use std::collections::{HashMap, HashSet};

use crate::datastructures::ir::hir::ExprKind;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::{def_module, item_path};

/// The thread on which code reached from an initializer runs.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Thread {
    /// the thread running the initializer
    Initializing,
    /// the thread of a context started by the initializer (or by code it reaches)
    Context,
}

/// A place in the code reached from an initializer: the read of a global or the start of a context.
struct Site {
    /// the function (or global initializer) containing the site, and its span
    at: (DefId, Span),
    /// where the initializer leaves its own body towards the site (a call or a context), if it does
    via: Option<Span>,
}

/// A read of a global by code reached from an initializer.
struct Read {
    global: DefId,
    thread: Thread,
    site: Site,
}

/// What the initializer of a global reaches.
#[derive(Default)]
struct Reached {
    /// the reads of globals (the first one of each global per thread)
    reads: Vec<Read>,
    /// the first context started on the initializing thread
    context: Option<Site>,
}

/// The errors of the initializers that read globals not initialized yet, and of the `@tls` initializers that start
/// contexts.
pub(super) fn check(program: &Program, typed: &Typed) -> Vec<Diag> {
    let position: HashMap<DefId, usize> = typed.init_order.iter().enumerate().map(|(i, d)| (*d, i)).collect();
    let mut diags = Vec::new();
    for &g in typed.init_order.iter().filter(|d| typed.runtime_inits.contains(d)) {
        let reached = reached(typed, g);
        if let Some(context) = reached.context.as_ref().filter(|_| typed.tls_statics.contains(&g)) {
            diags.push(context_error(program, g, context));
            continue;
        }
        let premature = reached.reads.iter().find(|r| position.get(&r.global).is_some_and(|p| *p >= position[&g]));
        if let Some(read) = premature {
            diags.push(read_error(program, typed, g, read));
        }
    }
    diags
}

/// The code reached from the initializer of `g`.
fn reached(typed: &Typed, g: DefId) -> Reached {
    let body_of = |d: DefId| typed.bodies.get(&d).or_else(|| typed.statics.get(&d).map(|(_, b)| b));
    let mut seen = HashSet::from([(g, Thread::Initializing)]);
    // the bodies to visit, with the thread they run on and the span of the initializer that leads to them
    let mut queue: Vec<(DefId, Thread, Option<Span>)> = vec![(g, Thread::Initializing, None)];
    let mut visit = |d: DefId, thread: Thread, via: Option<Span>, queue: &mut Vec<_>| {
        if seen.insert((d, thread)) {
            queue.push((d, thread, via));
        }
    };
    let mut out = Reached::default();
    while let Some((d, thread, via)) = queue.pop() {
        let Some(body) = body_of(d) else { continue };
        for e in &body.exprs {
            let via = via.or_else(|| (d == g).then_some(e.span));
            let site = || Site { at: (d, e.span), via: via.filter(|_| d != g) };
            match &e.kind {
                ExprKind::Static(s) => {
                    // a context's thread has initialized its own `@tls` globals
                    let own_instance = thread == Thread::Context && typed.tls_statics.contains(s);
                    if !own_instance && !out.reads.iter().any(|r| r.global == *s && r.thread == thread) {
                        out.reads.push(Read { global: *s, thread, site: site() });
                    }
                    // a constant global may hold function values
                    if !typed.runtime_inits.contains(s) {
                        visit(*s, thread, via, &mut queue);
                    }
                }
                ExprKind::Spawn { func, .. } => {
                    if thread == Thread::Initializing && out.context.is_none() {
                        out.context = Some(site());
                    }
                    // the new thread initializes its `@tls` globals, then runs the context
                    for &t in typed.init_order.iter().filter(|t| typed.tls_statics.contains(t)) {
                        visit(t, Thread::Context, via, &mut queue);
                    }
                    visit(*func, Thread::Context, via, &mut queue);
                }
                ExprKind::Call { callee: f, .. } | ExprKind::FnRef { def: f, .. } => visit(*f, thread, via, &mut queue),
                _ => {}
            }
        }
    }
    out
}

/// The error for the initializer of `g` reaching `read` of a global that is not initialized yet.
fn read_error(program: &Program, typed: &Typed, g: DefId, read: &Read) -> Diag {
    let (decl, other) = (program.def(g), program.def(read.global));
    let (reader, at) = read.site.at;
    let tls_read = typed.tls_statics.contains(&read.global) && !typed.tls_statics.contains(&g);
    let msg = if read.global == g {
        format!("the initializer of `{}` reads `{}` itself before it is initialized", decl.name, decl.name)
    } else if tls_read {
        let (g, t) = (&decl.name, &other.name);
        format!("the initializer of `{g}` reads the `@tls` global `{t}`, which is initialized after it")
    } else {
        format!("the initializer of `{}` reads `{}`, which is initialized after it", decl.name, other.name)
    };
    let mut d = Diag::error(def_module(program, g), read.site.via.unwrap_or(at), msg).label(
        decl.module,
        decl.span,
        format!("`{}` is initialized {}", decl.name, ordinal(typed, g)),
    );
    if read.global != g {
        d = d.label(
            other.module,
            other.span,
            format!("`{}` is initialized {}", other.name, ordinal(typed, read.global)),
        );
    }
    if read.site.via.is_some() {
        d = d.label(
            def_module(program, reader),
            at,
            format!("`{}` is read here, in `{}`", other.name, item_path(program, reader)),
        );
    }
    d = d.note(
        "the globals with run-time initializers are initialized before `main`, module by module (a module after the \
         modules it uses) in declaration order, and the `@tls` globals after them, on every thread when it starts; a \
         global read before its initializer has run holds no value yet",
    );
    if read.thread == Thread::Context {
        d = d.note(format!(
            "the read is made by a context, which runs before the initializer of `{}` has finished",
            decl.name
        ));
    }
    d.hint(if read.global == g {
        format!("compute the value of `{}` without reading `{}`", decl.name, decl.name)
    } else if tls_read {
        format!("read `{}` in `main` or in the functions it calls, or compute the value without it", other.name)
    } else {
        format!(
            "declare `{}` before `{}`, or compute the value without reading `{}`",
            other.name, decl.name, other.name
        )
    })
}

/// The error for the initializer of the `@tls` global `g` reaching the start of `context`.
fn context_error(program: &Program, g: DefId, context: &Site) -> Diag {
    let decl = program.def(g);
    let (starter, at) = context.at;
    let msg = format!("the initializer of the `@tls` global `{}` starts a context", decl.name);
    let mut d = Diag::error(def_module(program, g), context.via.unwrap_or(at), msg).label(
        decl.module,
        decl.span,
        format!("`{}` is initialized on every thread when the thread starts", decl.name),
    );
    if context.via.is_some() {
        d = d.label(
            def_module(program, starter),
            at,
            format!("the context is started here, in `{}`", item_path(program, starter)),
        );
    }
    d.note(
        "the thread of the context initializes its own `@tls` globals when it starts, so it would run this \
         initializer again and start another context, without end",
    )
    .hint(format!(
        "start the context in `main` or in the functions it calls, or make `{}` a global shared by all threads",
        decl.name
    ))
}

/// When `g` is initialized: "1st", "2nd", .. in the initialization order, counting the run-time initializers of
/// the same group (the globals shared by all threads, or the `@tls` globals).
fn ordinal(typed: &Typed, g: DefId) -> String {
    let tls = typed.tls_statics.contains(&g);
    if !typed.runtime_inits.contains(&g) {
        return "on every thread when the thread starts".into();
    }
    let n = typed
        .init_order
        .iter()
        .filter(|d| typed.runtime_inits.contains(d) && typed.tls_statics.contains(d) == tls)
        .position(|d| *d == g)
        .map_or(0, |i| i + 1);
    let suffix = match (n % 10, n % 100) {
        (1, 11) | (2, 12) | (3, 13) => "th",
        (1, _) => "st",
        (2, _) => "nd",
        (3, _) => "rd",
        _ => "th",
    };
    let group = if tls { " of `@tls` globals" } else { "" };
    format!("{n}{suffix} among the run-time initializers{group}")
}
