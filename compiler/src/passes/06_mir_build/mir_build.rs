//! MIR construction (pass 6): translates typed HIR into MIR with full instrumentation and elaborates drops.
//!
//! **Input:** the loaded program and the concrete typed HIR of every function body and global initializer ([`Typed`]
//! after monomorphization, pass 5).
//!
//! **Output:** [`MirOutput`]: one [`mir::Body`] per function and global initializer, the table of all
//! instrumentation sites ([`InstrInfo`], sorted by id) and the diagnostics of the definite-initialization analysis.
//! Every runtime check and every piece of bookkeeping the hybrid borrow checking model requires (book:
//! `hbc/runtime-checks.md`) is present; pass 7 (`hbc`) later erases what it proves unnecessary.
//!
//! **Phases** (see [`build`]):
//! 0. lifting ([`lift`], run by the driver before [`build`], HIR → HIR): every lambda becomes a function of its
//!    own, referred to by [`hir::ExprKind::FnRef`] or, if it captures locals, by [`hir::ExprKind::Closure`]
//!    ([`lambdas`]); closures are then removed by specializing the functions they are passed to ([`closures`]); then
//!    every `context` block becomes a function of its own, started by [`hir::ExprKind::Spawn`] ([`contexts`]);
//! 1. lowering of all bodies ([`lower`]): HIR → control-flow graph. Scope exits are emitted as unelaborated
//!    `DestroyGroup { check: None }` statements listing every local of the exited scopes (reverse declaration
//!    order); overwrites of values that need destruction are preceded by a `Drop(place)` marker. Runtime
//!    operations (`l`, `O`, `o`, `B`, `R`, `a`, `A`) are inserted with provisional ids. At the end of lowering, the
//!    locals that only hold links get a `Drop` marker right after their last use ([`last_use`], D124);
//! 2. over all bodies: the moves out of fields that a user destructor reads are errors
//!    ([`lower::moved_fields_read_by_destructors`]), and so is the unpacking of the receiver of a destructor whose
//!    values may be linked ([`lower::unpacked_linked_receivers`]);
//! 3. per body, drop elaboration ([`elaborate`]): definite-initialization analysis (maybe-init / maybe-uninit /
//!    maybe-moved per move path), diagnostics for uses of uninitialized or moved places, and the elaboration of
//!    drops: drops of definitely uninitialized places are removed, drops of maybe-initialized places get drop
//!    flags, partially moved structs run their destructor (told which fields are available), scope-exit groups get
//!    their lifetime check `L`, overwrites destroy the old value as a group of its own; then unreachable blocks are
//!    removed ([`cfg`]); then the frozen checks `F` go before the operations that change ownership through links
//!    ([`frozen_checks`]);
//! 4. finalization: the access checks on globals no view is held on are removed ([`viewed_globals`]), and per body
//!    instrumentation ids get their final ordinals ([`sites`]).
//!
//! **Invariants of the output:** every block is reachable; every `DestroyGroup` is elaborated (only places that
//! are definitely initialized where it runs, or guarded by a drop flag); no `Drop` marker of an initialized place
//! remains; instrumentation ordinals are dense per item and kind.
//!
//! **Files:**
//! - `lambdas.rs`: lambda lifting,
//! - `captures.rs`: how a `context` block or a capturing lambda uses the locals of the enclosing body,
//! - `closures.rs`: closure specialization, with the sub-modules in `closures/`: `rewrite` (one body), `instances`
//!   (specialized functions) and `escapes` (the errors for closures that escape),
//! - `init_order.rs`: the initialization order of the globals with run-time initializers (D103),
//! - `contexts.rs`: context lifting, with the sub-modules in `contexts/`: `structured` (structured contexts) and
//!   `storage` (links and futures in shared-mutable storage and globals),
//! - `ty_cx.rs`: type queries on places ([`TyCx`]: place types, destruction needs, ownership containers, place
//!   descriptions), shared with `hbc` and code generation,
//! - `freers.rs`: the functions that free an owning raw pointer (for hints, and completion in the language server),
//! - `frozen_checks.rs`: the frozen checks `F` before changes of ownership through links,
//! - `last_use.rs`: links held in local variables end at their last use (liveness), with the sub-module `passed`
//!   (links into locals that are only passed to calls),
//! - `lower.rs`: lowering, with the sub-modules in `lower/`: `scopes`, `places`, `operands`, `rvalues`,
//!   `instrumentation`, `expr`, `statements`, `control_flow`, `loops`, `patterns`, `calls`, `errors` (handled
//!   calls of fallible functions, `oof`), `access` and `receiver_moves`,
//! - `write_access.rs`: the errors for copies and links that take write access out of a frozen value,
//! - `elaborate.rs`: drop elaboration, with the sub-modules in `elaborate/`: `move_paths`, `dataflow`,
//!   `diagnostics`, `plan` and `rewrite`,
//! - `generic_check.rs`: the errors of generic items found once, at their definition, on their check instances,
//! - `viewed_globals.rs`: the globals a view may be held on,
//! - `sites.rs`: instrumentation sites and their final numbering,
//! - `cfg.rs`: control-flow graph helpers (successors, reachability),
//! - `pretty.rs`: the textual form of MIR (debugging, snapshot tests, `OOFC_DUMP_MIR`).

mod captures;
mod cfg;
mod closures;
mod contexts;
mod elaborate;
mod freers;
mod frozen_checks;
mod generic_check;
mod guard_links;
mod init_order;
mod lambdas;
mod last_use;
mod linear_arguments;
mod lower;
mod open_views;
mod pattern_modes;
pub mod pretty;
mod single_assignments;
mod sites;
mod ty_cx;
mod view_links;
mod viewed_globals;
mod write_access;

use crate::datastructures::capabilities::CapDecl;
use crate::datastructures::ir::hir;
use crate::datastructures::ir::mir;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{Def, DefId, DefKind, ModuleId};
use crate::datastructures::types::sigs::{FnSig, ParamSig, Typed};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::resolver::Program;
use crate::utils::cancel;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;

pub use crate::datastructures::instrumentation::InstrInfo;
pub use self::generic_check::check_generic;
pub(crate) use self::cfg::{predecessors, reachable, successors, successors_mut};
pub(crate) use self::lambdas::is_lifted;
pub(crate) use self::linear_arguments::array_at_instantiation;
pub(crate) use self::last_use::{effect_of, mentions_of_terminator};
pub(crate) use self::open_views::{OpenView, step_views};
pub(crate) use self::single_assignments::SingleAssignments;
pub(crate) use self::sites::Sites;
pub(crate) use self::ty_cx::{Freezer, PTy, TyCx};
pub(crate) use self::viewed_globals::viewed_globals;

/// The MIR of a program.
#[derive(Debug, Default)]
pub struct MirOutput {
    pub bodies: FxHashMap<DefId, mir::Body>,
    /// all instrumentation sites, sorted by id
    pub instrs: Vec<InstrInfo>,
    /// errors of the definite-initialization analysis
    pub diags: Vec<Diag>,
    /// the values given up by error-path destructors at error exits, in body order
    pub error_releases: Vec<mir::ErrorRelease>,
}

/// Phase 0 (HIR → HIR, before [`build`]): decides the modes of in-place bindings ([`pattern_modes`]), lifts every
/// lambda into a function of its own, specializes the functions closures are passed to, then lifts every `context`
/// block. Returns the errors of lambda lifting (captures a lambda cannot make), of closure specialization (closures
/// that escape, see [`closures`]), of context lifting (see [`contexts::lift`]) and of the initialization order of the
/// globals ([`init_order`], which needs the lifted bodies).
pub fn lift(program: &mut Program, typed: &mut Typed) -> Vec<Diag> {
    pattern_modes::infer(program, typed);
    let mut diags = lambdas::lift(program, typed);
    diags.extend(closures::specialize(program, typed));
    diags.extend(contexts::lift(program, typed));
    diags.extend(init_order::check(program, typed));
    // hybrid borrow checking hands a thread-local global down as a link (`hbc::lifetime::thread_locals`): the type
    // of that link exists even if the program never writes it
    let thread_locals: Vec<TyId> = typed.tls_statics.iter().filter_map(|g| Some(typed.statics.get(g)?.0)).collect();
    for ty in thread_locals {
        typed.types.link(true, ty);
    }
    view_links::add_types(typed);
    intern_sequence_links(typed);
    diags
}

/// Interns the types of the links that `for` loops iterating in place hold to their sequences
/// (`lower::loops`, `Builder::held_sequence`): the link to the sequence's place, or to the target of a sequence that is
/// a link or an owner. An expression reached through a read-only link has the type `[]T` where its place holds a
/// `[]mut T`; the loop links to the place.
fn intern_sequence_links(typed: &mut Typed) {
    let mut links: Vec<(bool, TyId)> = Vec::new();
    for body in typed.bodies.values() {
        for e in &body.exprs {
            let hir::ExprKind::For { iter: hir::ForIter::Elements { seq, access }, .. } = &e.kind else { continue };
            let mutable = match access {
                hir::ElemAccess::Link { mutable } => *mutable,
                hir::ElemAccess::Copy => false,
            };
            let ty = body.exprs[seq.0 as usize].ty;
            links.push((mutable, ty));
            match *typed.types.kind(ty) {
                TyKind::Link { target, .. } | TyKind::Owner { target, .. } => links.push((mutable, target)),
                TyKind::Slice { mutable: false, elem } => {
                    let writable = typed.types.find(&TyKind::Slice { mutable: true, elem });
                    links.extend(writable.map(|slice| (mutable, slice)));
                }
                _ => {}
            }
        }
    }
    for (mutable, ty) in links {
        typed.types.link(mutable, ty);
    }
}

/// Adds the signature of the function `name` lifted out of the function `def` (named `<def>::<name>`) and returns
/// it. The lifted function is part of `def`, so it inherits its static mode; it is not a method, cannot fail and is
/// not `unsafe`. It declares no capabilities (a lambda takes those of its function type, see `lambdas`).
fn add_lifted_fn(
    program: &mut Program,
    typed: &mut Typed,
    def: DefId,
    name: String,
    span: Span,
    params: Vec<ParamSig>,
    ret: TyId,
) -> DefId {
    // a function lifted out of a global's initializer is a plain function
    let kind = match program.def(def).kind {
        DefKind::Static => DefKind::Fn,
        kind => kind,
    };
    let module = program.def(def).module;
    let lifted = program.defs.add(Def { kind, name, module, parent: Some(def), is_pub: false, span });
    let static_mode = typed.fns.get(&def).map(|s| s.static_mode).unwrap_or_default();
    let sig = FnSig {
        params,
        ret,
        receiver: None,
        self_ty: None,
        error_ty: None,
        result: ret,
        is_unsafe: false,
        is_extern: false,
        noescape: false,
        stack_size: None,
        readonly: false,
        entry_hook: false,
        export: None,
        static_mode,
        caps: CapDecl::default(),
        postcondition: None,
        postcondition_checked: false,
        decreases: None,
        diverges: None,
    };
    typed.fns.insert(lifted, sig);
    lifted
}

/// The type of a sized place of `body` (implicit dereferences of fields and indices included), for tools and tests
/// that inspect the MIR.
pub fn place_ty(program: &Program, typed: &Typed, body: &mir::Body, place: &mir::Place) -> Option<TyId> {
    TyCx::new(program, typed).place_ty_id(&body.locals, place)
}

/// Lowers every function body and every global initializer of the program to MIR.
pub fn build(program: &Program, typed: &Typed) -> MirOutput {
    let tcx = TyCx::new(program, typed);
    let mut out = MirOutput::default();

    // phase 1: lowering of all bodies
    let (lowered, errors) = lower_all(&tcx);
    out.diags.extend(errors);
    // phase 2: over all bodies
    out.diags.extend(lower::moved_fields_read_by_destructors(&tcx, lowered.iter().map(|l| (l.module, &l.body))));
    out.diags.extend(linear_arguments::forgotten_in_blocks(&tcx));
    out.diags.extend(lower::unpacked_linked_receivers(&tcx, lowered.iter().map(|l| (l.module, &l.body))));
    let unpacked = lower::structs_unpacked_by_destructor(&tcx, lowered.iter().map(|l| &l.body));
    // phase 3 per body
    let mut elaborated_bodies = Vec::new();
    for Lowered { module, mut body, mut sites } in lowered {
        cancel::checkpoint();
        let elaborated = elaborate::elaborate(&tcx, &unpacked, &mut body, &mut sites, module);
        out.diags.extend(elaborated.diags);
        out.diags.extend(elaborated.linearity);
        for r in elaborated.releases {
            // the instances of a generic function release the same values
            if !out.error_releases.iter().any(|o| (o.module, o.span, &o.value) == (r.module, r.span, &r.value)) {
                out.error_releases.push(r);
            }
        }
        cfg::remove_unreachable(&mut body);
        frozen_checks::insert(&tcx, &mut body, &mut sites);
        elaborated_bodies.push((body, sites));
    }
    // phase 4
    let viewed = viewed_globals(typed, elaborated_bodies.iter().map(|(body, _)| body));
    for (mut body, sites) in elaborated_bodies {
        viewed_globals::strip_unviewed(&tcx, &mut body, &viewed);
        sites::renumber(&mut body, &sites, &mut out.instrs);
        out.bodies.insert(body.owner, body);
    }
    out.instrs.sort_by_key(|i| i.id);
    out
}

/// A body after phase 1 (lowering), with the module of its item and its instrumentation sites.
struct Lowered {
    module: ModuleId,
    body: mir::Body,
    sites: Sites,
}

/// Phase 1: lowers every body of `tcx.typed` ([`items`]); returns the lowered bodies and the errors of lowering.
fn lower_all(tcx: &TyCx) -> (Vec<Lowered>, Vec<Diag>) {
    let held = lower::held_types(tcx);
    let mut lowered = Vec::new();
    let mut diags = Vec::new();
    for (def, hir_body, ret) in items(tcx.typed) {
        cancel::checkpoint();
        let module = tcx.def_module(def);
        let mut sites = Sites::default();
        let (body, errors) = lower::lower_body(tcx, def, hir_body, ret, &held, &mut sites);
        diags.extend(errors);
        lowered.push(Lowered { module, body, sites });
    }
    (lowered, diags)
}

/// The bodies to lower, sorted by item: functions (with the type of their result, `Result` for fallible
/// functions) and global initializers (with the global's type).
fn items(typed: &Typed) -> Vec<(DefId, &hir::Body, TyId)> {
    let mut items: Vec<(DefId, &hir::Body, TyId)> = Vec::new();
    for (def, body) in &typed.bodies {
        let ret = typed.fns.get(def).map(|s| s.result).unwrap_or_else(|| body.expr(body.value).ty);
        items.push((*def, body, ret));
    }
    for (def, (ty, body)) in &typed.statics {
        items.push((*def, body, *ty));
    }
    items.sort_by_key(|(d, _, _)| *d);
    items
}
