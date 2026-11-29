//! The initialization order of the globals with run-time initializers (D103,
//! `docs/language-reference/src/items/globals.md#initialization-order`): an initializer may only read the globals
//! initialized before it ([`Typed::init_order`]), also through the functions it calls.
//!
//! Runs on the lifted, monomorphized HIR, where every call names its (concrete) callee. A function is *reached* by
//! an initializer if it is called, started as a context or referred to as a function value (it may be called through
//! the pointer) by the initializer or by a reached function, or by the initializer of a constant global they read.
//! An initializer that reaches a read of a global that comes later in the order (or of its own global) is an error;
//! calls through function pointers are covered by the function values they come from.

use std::collections::{HashMap, HashSet};

use crate::datastructures::ir::hir::ExprKind;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::{def_module, item_path};

/// A read of a global by code reached from an initializer.
struct Read {
    global: DefId,
    /// the read itself
    at: (DefId, Span),
    /// where the initializer leaves its own body towards the read (a call), if it does
    via: Option<Span>,
}

/// The errors of the initializers that read globals not initialized yet.
pub(super) fn check(program: &Program, typed: &Typed) -> Vec<Diag> {
    let position: HashMap<DefId, usize> = typed.init_order.iter().enumerate().map(|(i, d)| (*d, i)).collect();
    let mut diags = Vec::new();
    for &g in typed.init_order.iter().filter(|d| typed.runtime_inits.contains(d)) {
        let reads = reads_reached(typed, g);
        let premature = reads.iter().find(|r| position.get(&r.global).is_some_and(|p| *p >= position[&g]));
        if let Some(read) = premature {
            diags.push(read_error(program, typed, g, read));
        }
    }
    diags
}

/// The reads of globals reached from the initializer of `g` (the first one of each global).
fn reads_reached(typed: &Typed, g: DefId) -> Vec<Read> {
    let body_of = |d: DefId| typed.bodies.get(&d).or_else(|| typed.statics.get(&d).map(|(_, b)| b));
    let mut seen = HashSet::from([g]);
    // the bodies to visit, with the call of the initializer that leads to them
    let mut queue: Vec<(DefId, Option<Span>)> = vec![(g, None)];
    let mut out: Vec<Read> = Vec::new();
    while let Some((d, via)) = queue.pop() {
        let Some(body) = body_of(d) else { continue };
        for e in &body.exprs {
            let via = via.or_else(|| (d == g).then_some(e.span));
            match &e.kind {
                ExprKind::Static(s) => {
                    if !out.iter().any(|r| r.global == *s) {
                        out.push(Read { global: *s, at: (d, e.span), via: via.filter(|_| d != g) });
                    }
                    // a constant global may hold function values
                    if !typed.runtime_inits.contains(s) && seen.insert(*s) {
                        queue.push((*s, via));
                    }
                }
                ExprKind::Call { callee: f, .. } | ExprKind::FnRef { def: f, .. } | ExprKind::Spawn { func: f, .. }
                    if seen.insert(*f) =>
                {
                    queue.push((*f, via));
                }
                _ => {}
            }
        }
    }
    out
}

/// The error for the initializer of `g` reaching `read` of a global that is not initialized yet.
fn read_error(program: &Program, typed: &Typed, g: DefId, read: &Read) -> Diag {
    let (decl, other) = (program.def(g), program.def(read.global));
    let (reader, at) = read.at;
    let tls_read = typed.tls_statics.contains(&read.global) && !typed.tls_statics.contains(&g);
    let msg = if read.global == g {
        format!("the initializer of `{}` reads `{}` itself before it is initialized", decl.name, decl.name)
    } else if tls_read {
        let (g, t) = (&decl.name, &other.name);
        format!("the initializer of `{g}` reads the `@tls` global `{t}`, which is initialized after it")
    } else {
        format!("the initializer of `{}` reads `{}`, which is initialized after it", decl.name, other.name)
    };
    let mut d = Diag::error(def_module(program, g), read.via.unwrap_or(at), msg).label(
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
    if read.via.is_some() {
        d = d.label(
            def_module(program, reader),
            at,
            format!("`{}` is read here, in `{}`", other.name, item_path(program, reader)),
        );
    }
    d.note(
        "the globals with run-time initializers are initialized before `main`, module by module (a module after the \
         modules it uses) in declaration order, and the `@tls` globals after them, on every thread when it starts; a \
         global read before its initializer has run holds no value yet",
    )
    .hint(if read.global == g {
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
