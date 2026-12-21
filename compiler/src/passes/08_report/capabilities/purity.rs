//! The purity check (D213; book: `items/capabilities.md#pure-functions-pure`): a function declared `@pure` has no
//! side effects, so that conditions and `assume` may call it (`hbc::conditions` treats such a call as a value of its
//! arguments).
//!
//! The type checker enforces the rules it sees in the source: no mutable link parameter and no `mut` receiver, no
//! read of a mutable, `@tls` or `sync` global, calls through function pointers only of `@pure` function types
//! (`type_checker::purity`). This check reads the MIR bodies of the monomorphized program, in every mode and before
//! hybrid borrow checking (the conditions analysis relies on it), so it sees every call, also the implicit ones. A
//! `@pure` body must not
//!
//! - call a function that is not `@pure`, also a destructor that a destruction runs implicitly: purity is not
//!   inferred along calls, every callee declares it; a foreign function counts only if it is declared `@pure`;
//! - write text, wait for a task, start one, acquire a lock, ask whether its task is cancelled or ask the memory
//!   predicates (their answers change without an argument changing), or call a `cix` operation that accesses memory
//!   (atomic, volatile and raw memory operations; the arithmetic ones are pure);
//! - take a raw address or turn a value into a raw pointer: the result could depend on where a value is stored,
//!   not only on the value (the conditions analysis treats links to places with equal values as equal arguments),
//!   and a raw pointer made of a shared link is the start of every write through one (`hbc::shared_writes`);
//! - dereference a raw pointer, to read or to write: unsafe code could reach any memory through it. An `unsafe`
//!   block is allowed otherwise, so that unsafe `@pure` operations keep a function pure;
//! - take a parameter that holds a mutable link (an instance of a generic function, or a lambda converted to a
//!   `@pure` function type that captures a variable by mutable link).
//!
//! It may allocate and panic (`@noalloc` and `@nopanic` exclude those), and it may change its own locals and the
//! values moved into it. A generic function is checked for each instance; an implementation of a `@pure` trait
//! member is `@pure` itself and checked like a declared one.
//!
//! *What the conditions analysis relies on.* A call of a `@pure` function changes no memory its caller can reach
//! (it receives no mutable link and makes no writable pointer, and everything it calls keeps that promise), and its
//! result is a function of the values its arguments reach and of constant globals: it reads no other storage.
//!
//! Each `@pure` function that breaks a rule is one error, with the attribute, every site (up to a limit) and, for
//! calls, the declaration of the callee (D87).

use crate::datastructures::capabilities::Capability;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{Body, Callee, Operand, Place, Projection, RtOpKind, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::summaries::destroyed_places;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::{def_module, item_path};

/// At most this many sites and callees are labelled in one error.
const MAX_LABELS: usize = 6;

/// What a `@pure` function promises (the note of the errors).
const PURE_NOTE: &str = "a `@pure` function has no side effects: it writes nothing its caller can see, reads no \
                         mutable global, does no I/O, never waits or locks, and calls only `@pure` functions, so that \
                         conditions and `assume` may call it";

/// Something a `@pure` function does that is a side effect: where, what (a label text), and for a call of a
/// function that is not `@pure`, the callee.
struct Impurity {
    span: Span,
    what: String,
    callee: Option<DefId>,
}

/// One error per `@pure` function whose body has side effects.
pub fn violations(program: &Program, typed: &Typed, bodies: &FxHashMap<DefId, Body>) -> Vec<Diag> {
    let declared: Vec<DefId> = sorted_defs(bodies).into_iter().filter(|f| is_pure(typed, *f)).collect();
    if declared.is_empty() {
        return Vec::new();
    }
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    declared
        .into_iter()
        .filter_map(|f| {
            let found = impurities(&rel, &bodies[&f]);
            (!found.is_empty()).then(|| violation(program, typed, f, &found))
        })
        .collect()
}

/// Whether the function is `@pure`: declared, implementing a `@pure` trait member, or a lambda converted to a
/// `@pure` function type.
pub(crate) fn is_pure(typed: &Typed, f: DefId) -> bool {
    typed.fns.get(&f).is_some_and(|s| s.caps.caps.contains(Capability::Pure))
}

/// The side effects of the body, in the order of its blocks.
fn impurities(rel: &TypeRel, body: &Body) -> Vec<Impurity> {
    let mut out = mutable_link_params(rel, body);
    for bb in &body.blocks {
        for st in &bb.statements {
            statement_impurities(rel, body, &st.kind, st.origin.span, &mut out);
        }
        let TerminatorKind::Call { callee, args, destination, .. } = &bb.terminator.kind else { continue };
        let span = bb.terminator.origin.span;
        let mut places = args.iter().filter_map(Operand::place).chain(std::iter::once(destination));
        if places.any(|p| through_raw_pointer(rel, body, p)) {
            out.push(raw_deref(span));
        }
        out.extend(call_impurity(rel, body, callee).map(|(what, callee)| Impurity { span, what, callee }));
    }
    out
}

/// The side effects of a statement at `span`, appended to `out`.
fn statement_impurities(rel: &TypeRel, body: &Body, st: &StatementKind, span: Span, out: &mut Vec<Impurity>) {
    let typed = rel.tcx.typed;
    let places: Vec<&Place> = match st {
        StatementKind::Assign(dest, rv) => {
            std::iter::once(dest).chain(rv.operands().into_iter().filter_map(Operand::place)).chain(rv.place()).collect()
        }
        StatementKind::SetNone(p) => vec![p],
        _ => Vec::new(),
    };
    if places.into_iter().any(|p| through_raw_pointer(rel, body, p)) {
        out.push(raw_deref(span));
    }
    let what = match st {
        StatementKind::Assign(_, Rvalue::RawAddr { .. }) => {
            Some("takes a raw address, so its result could depend on where a value is stored")
        }
        StatementKind::Assign(_, Rvalue::Cast(o, to)) if o.place().is_some() && matches!(rel.kind(*to), TyKind::Raw { .. }) => {
            Some("turns a value into a raw pointer, which unsafe code could write through")
        }
        StatementKind::Rt(op) if matches!(op.kind, RtOpKind::AcquireLocks { .. } | RtOpKind::InnerLock { .. }) => {
            Some("acquires a lock (a `lock` block)")
        }
        _ => None,
    };
    out.extend(what.map(|w| Impurity { span, what: w.into(), callee: None }));
    for p in destroyed_places(st).map(|(ps, _)| ps).unwrap_or_default() {
        let destructors = rel.place_ty(&body.locals, p).map(|t| rel.destructors(t)).unwrap_or_default();
        for d in destructors.into_iter().filter(|d| !is_pure(typed, *d)) {
            let what = format!("runs the destructor `{}`, which is not `@pure`", item_path(rel.tcx.program, d));
            out.push(Impurity { span, what, callee: Some(d) });
        }
    }
}

/// What a call of `callee` does that a `@pure` function must not, with the callee if it is a function that is not
/// `@pure`.
fn call_impurity(rel: &TypeRel, body: &Body, callee: &Callee) -> Option<(String, Option<DefId>)> {
    let typed = rel.tcx.typed;
    match callee {
        Callee::Fn(g) if !is_pure(typed, *g) => {
            let name = item_path(rel.tcx.program, *g);
            let foreign = if typed.fns.get(g).is_some_and(|s| s.is_extern) { "a foreign function " } else { "" };
            Some((format!("calls `{name}`, {foreign}not declared `@pure`"), Some(*g)))
        }
        Callee::Fn(_) => None,
        Callee::Indirect(op) => {
            let ty = op.place().and_then(|p| rel.place_ty(&body.locals, p));
            let pure = matches!(ty.map(|t| rel.kind(t)), Some(TyKind::Fn(f)) if f.caps.contains(Capability::Pure));
            let name = ty.map(|t| rel.name(t)).unwrap_or_else(|| "fn".into());
            (!pure).then(|| (format!("calls through a pointer of type `{name}`, which does not promise `@pure`"), None))
        }
        Callee::Spawn(_) => Some(("starts a task (a `context` block)".into(), None)),
        Callee::Intrinsic { kind, .. } => impure_intrinsic(*kind).map(|w| (w, None)),
    }
}

/// The impurity of a dereference of a raw pointer at `span`.
fn raw_deref(span: Span) -> Impurity {
    let what = "dereferences a raw pointer (unsafe code may read or write any memory through it)".into();
    Impurity { span, what, callee: None }
}

/// Whether the place is reached through a raw pointer.
fn through_raw_pointer(rel: &TypeRel, body: &Body, p: &Place) -> bool {
    (0..p.projection.len()).filter(|k| p.projection[*k] == Projection::Deref).any(|k| {
        let holder = Place { projection: p.projection[..k].to_vec(), ..p.clone() };
        rel.place_ty(&body.locals, &holder).is_some_and(|t| matches!(rel.kind(t), TyKind::Raw { .. }))
    })
}

/// What the intrinsic does that a `@pure` function must not, if anything. `replace`, `swap`, `push` and `pop` only
/// change what the function's own mutable links reach: its own locals and the values moved into it.
fn impure_intrinsic(kind: Intrinsic) -> Option<String> {
    let what = match kind {
        Intrinsic::Print | Intrinsic::Println => "writes text (I/O)".to_string(),
        Intrinsic::Join | Intrinsic::Cancel => format!("waits for a task to end (`{}`)", kind.name()),
        Intrinsic::Cancelled => {
            "asks whether its task is cancelled, which may change between two calls with the same arguments".into()
        }
        k if k.is_memory_predicate() => format!(
            "asks the memory predicate `{}`, whose answer may change between two calls with the same arguments",
            k.name()
        ),
        Intrinsic::Cix(call) if !call.op.is_pure() => {
            format!("calls the `cix` operation `{}` (an atomic, volatile or raw memory access)", kind.name())
        }
        _ => return None,
    };
    Some(what)
}

/// The parameters that hold a mutable link: of an instance of a generic function whose type arguments are or
/// contain mutable links, or of a lambda that captures a variable by mutable link. (The type checker reports those
/// of the declared signature.)
fn mutable_link_params(rel: &TypeRel, body: &Body) -> Vec<Impurity> {
    let mutable = |k: &TyKind| {
        matches!(
            k,
            TyKind::Link { mutable: true, .. }
                | TyKind::Slice { mutable: true, .. }
                | TyKind::Raw { mutable: true, .. }
                | TyKind::Sync { writable: true, .. }
        )
    };
    (1..=body.arg_count)
        .filter_map(|i| {
            let d = &body.locals[i];
            let ty = rel.tcx.find_stored(d.ty, true, &mutable)?;
            let name = d.name.clone().unwrap_or_else(|| format!("#{i}"));
            let what = format!("takes `{name}`, which holds the mutable link `{}`", rel.name(ty));
            Some(Impurity { span: d.span, what, callee: None })
        })
        .collect()
}

/// The error of the `@pure` function `f` whose body has the side effects `found`.
fn violation(program: &Program, typed: &Typed, f: DefId, found: &[Impurity]) -> Diag {
    let module = def_module(program, f);
    let name = item_path(program, f);
    let decl = &typed.fns[&f].caps;
    let msg = match (decl.attr(Capability::Pure), decl.pure_member) {
        (Some(_), _) => format!("`{name}` is declared `@pure`, but it has side effects"),
        (None, Some(m)) => {
            format!("`{name}` implements `{}`, which is declared `@pure`, but it has side effects", item_path(program, m))
        }
        (None, None) => "this lambda is converted to a `@pure` function type, but it has side effects".to_string(),
    };
    let mut d = Diag::error(module, program.def(f).span, msg);
    if let Some(at) = decl.attr(Capability::Pure) {
        d = d.label(module, at, "`@pure` is declared here");
    } else if let Some(m) = decl.pure_member {
        d = d.label(def_module(program, m), program.def(m).span, "the trait member is declared `@pure` here");
    }
    for site in found.iter().take(MAX_LABELS) {
        d = d.label(module, site.span, site.what.clone());
    }
    let mut callees: Vec<DefId> = found.iter().filter_map(|s| s.callee).collect();
    callees.sort();
    callees.dedup();
    for g in callees.iter().take(MAX_LABELS) {
        let callee = item_path(program, *g);
        d = d.label(def_module(program, *g), program.def(*g).span, format!("`{callee}` is declared here without `@pure`"));
    }
    if found.len() > MAX_LABELS {
        d = d.note(format!("{} more side effects of `{name}` are not shown here", found.len() - MAX_LABELS));
    }
    let d = d.note(PURE_NOTE);
    match callees.first() {
        Some(g) => d.hint(format!(
            "mark `{}` `@pure` if it has no side effects, move the effect out of `{name}`, or remove `@pure`",
            item_path(program, *g)
        )),
        None => d.hint(format!("move the effect out of `{name}` (to its caller), or remove `@pure`")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::datastructures::library::LibraryFns;
    use crate::passes::resolver::load_source;
    use crate::passes::type_checker::check_program;
    use crate::passes::{mir_build, monomorphization};
    use crate::utils::diag::Diags;

    /// The purity errors of `src`, which must pass the passes before.
    fn errors(src: &str) -> Vec<Diag> {
        let mut diags = Diags::default();
        let mut program = load_source(src, &mut diags);
        let typed = check_program(&program, &mut diags);
        let front: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
        assert!(front.is_empty(), "front end errors: {front:#?}");
        let (mut typed, mono) = monomorphization::run(&mut program, typed, LibraryFns::Reached);
        assert!(mono.is_empty(), "{mono:#?}");
        assert!(mir_build::lift(&mut program, &mut typed).is_empty());
        let mir = mir_build::build(&program, &typed);
        violations(&program, &typed, &mir.bodies)
    }

    /// The one error of `src`: its message contains `msg`, and it has a label containing each of `labels`.
    #[track_caller]
    fn impure(src: &str, msg: &str, labels: &[&str]) -> Diag {
        let errors = errors(src);
        assert_eq!(errors.len(), 1, "{errors:#?}");
        let d = errors.into_iter().next().unwrap();
        assert!(d.msg.contains(msg), "expected {msg:?} in {:?}", d.msg);
        for l in labels {
            assert!(d.labels.iter().any(|x| x.msg.contains(l)), "expected a label {l:?} in {:#?}", d.labels);
        }
        d
    }

    #[test]
    fn pure_functions_may_allocate_panic_and_change_their_locals() {
        let src = "@pure\nu32 sum([]u32 xs) {\n mut [u32] copy = new [u32]\n for x in xs { copy.push(x) }\n \
                   mut u32 s = 0\n for x in copy { s += x }\n s\n}\n\
                   @pure\nu32 first([]u32 xs) { xs[0] }\n\
                   u8 main() { [u32; 2] a = [1, 2]\n (sum(a[..]) + first(a[..])) as u8 }";
        assert!(errors(src).is_empty(), "{:#?}", errors(src));
    }

    #[test]
    fn pure_functions_call_only_pure_functions() {
        let d = impure(
            "u32 helper(u32 x) { x + 1 }\n@pure\nu32 f(u32 x) { helper(x) }\nu8 main() { f(1) as u8 }",
            "`f` is declared `@pure`, but it has side effects",
            &["`@pure` is declared here", "calls `helper`, not declared `@pure`", "`helper` is declared here without `@pure`"],
        );
        assert!(d.hints().iter().any(|h| h.contains("mark `helper` `@pure`")), "{:?}", d.notes);
        let ext = "extern \"C\" {\n i32 abs(i32 x)\n}\n@pure\ni32 f(i32 x) { unsafe abs(x) }\nu8 main() { f(1) as u8 }";
        impure(ext, "has side effects", &["calls `abs`, a foreign function not declared `@pure`"]);
        let declared = "extern \"C\" {\n @pure\n i32 abs(i32 x)\n}\n@pure\ni32 f(i32 x) { unsafe abs(x) }\nu8 main() { f(1) as u8 }";
        assert!(errors(declared).is_empty());
    }

    #[test]
    fn pure_functions_do_no_io_never_wait_and_never_lock() {
        impure("use std.io\n@pure\nu0 f() { io::println(\"x\") }\nu8 main() { f()\n 0 }", "has side effects", &["writes text (I/O)"]);
        impure(
            "use std.thread\n@pure\nu32 f() { p := thread::spawn { 1u32 }\n p->join() }\nu8 main() { f() as u8 }",
            "has side effects",
            &["starts a task", "waits for a task to end"],
        );
        impure(
            "@pure\nu32 f() {\n sync u32 c = 0\n lock c as mut v { v += 1 }\n 0\n}\nu8 main() { f() as u8 }",
            "has side effects",
            &["acquires a lock"],
        );
    }

    #[test]
    fn pure_functions_do_not_use_raw_pointers() {
        impure("@pure\nu8 f(#u8 p) { unsafe { *p } }\nu8 main() { 0 }", "has side effects", &["dereferences a raw pointer"]);
        impure("@pure\nusize f(&u8 p) { (p as #u8) as usize }\nu8 main() { 0 }", "has side effects", &["into a raw pointer"]);
    }

    #[test]
    fn implementations_and_lambdas_are_checked_like_declared_functions() {
        let eq = "use std.io\nstruct P(u32 a)\nimpl Eq for P {\n u1 .eq(&P o) { io::println(\"eq\")\n this.a == o.a }\n}\n\
                  u8 main() { if P(1) == P(1) { 0 } else { 1 } }";
        impure(eq, "which is declared `@pure`, but it has side effects", &["writes text (I/O)", "the trait member is declared `@pure` here"]);
        let lambda = "use std.io\nu8 main() {\n @pure fn u0 () f = () => io::println(\"x\")\n f()\n 0\n}";
        impure(lambda, "this lambda is converted to a `@pure` function type, but it has side effects", &["writes text"]);
    }
}
