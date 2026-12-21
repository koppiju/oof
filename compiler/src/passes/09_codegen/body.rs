//! C code of MIR bodies: one C function per body, one label per basic block.
//!
//! Locals become C locals `_N`; locals with a header (see [`Cx::find_headered`]) are stored as
//! `struct { oofrt_frame_header h; T v; } _N_r` and accessed as `_N_r.v`. Every place is translated into a C lvalue
//! together with the header expression of the storage root it lies in ([`PlaceC`]), which runtime operations and
//! links need.
//!
//! **Files** (sub-modules in `body/`, each an `impl Cx` block): `places` (places and storage roots), `operands`
//! (operands, constants, optional values), `rvalues` (assignments), `arith` (checked arithmetic, casts),
//! `runtime_ops` (runtime operations, destruction groups), `terminators` (control flow, calls), `intrinsics`
//! (printing, growable arrays, ...), `concurrency` (context starts, joins, locks).

mod arith;
mod cix;
mod concurrency;
mod intrinsics;
mod mirrors;
mod operands;
mod places;
mod rvalues;
mod runtime_ops;
mod terminators;

use std::collections::HashSet;
use std::fmt::Write as _;

pub(crate) use self::intrinsics::c_spec;
use super::symbols::{ORIGINAL_PARAM, UNPACKED_PARAM, lending_flag};
use super::{Cx, c_str};
use crate::datastructures::ir::mir::{
    BasicBlock, Body, Lent, Local, Operand, Origin, Place, Projection, RETURN_PLACE, RtOpKind, Rvalue, StatementKind,
};
use crate::datastructures::layout::Metadata;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::items;

/// Type of a place: a sized oof type, or the unsized target of a slice / buffer.
#[derive(Debug, Clone)]
enum PlaceTy {
    Ty(TyId),
    /// `*s` for a slice `s`; the string is the C expression of the slice value
    SliceTarget { elem: TyId, fat: String },
    /// `*b` for a buffer `b`; the string is the C lvalue of the `oofrt_buffer`
    BufferTarget { elem: TyId, buf: String },
    /// variant `vi` of the enum `def` (after `Downcast`); the place's expression is the enum value
    Variant { def: DefId, vi: u32 },
}

/// A place translated to C.
#[derive(Debug, Clone)]
struct PlaceC {
    /// C lvalue (meaningless for unsized targets)
    expr: String,
    ty: PlaceTy,
    /// C expression of the `oofrt_header *` of the storage root containing the place (may be `NULL`)
    root: String,
    /// the place lies in the target of a raw pointer (not behind a link or owner reached from there): its root is
    /// not known statically and `root` is `NULL`; a link created to it looks the root up among the exposed objects
    /// ([`Cx::with_exposed_root`])
    in_raw: bool,
}

impl PlaceC {
    /// A sized place with the root `NULL`.
    fn unrooted(expr: String, ty: TyId, in_raw: bool) -> PlaceC {
        PlaceC { expr, ty: PlaceTy::Ty(ty), root: "NULL".into(), in_raw }
    }
}

/// The destination of an assignment: its C lvalue and its type.
#[derive(Debug, Clone, Copy)]
struct Dest<'d> {
    expr: &'d str,
    ty: TyId,
}

/// Root expression marking the frame storage of the place's local (used to find the locals that need a header).
const LOCAL_ROOT: &str = "@local";

/// The state of generating one C function.
struct FnCx<'b> {
    body: &'b Body,
    module: ModuleId,
    /// locals stored with a header
    headered: HashSet<Local>,
    out: String,
    /// site of the last relocation check, used for buffer growth inside `push`
    last_r_site: Option<String>,
    /// the binding of the atomically lowered `lock` block whose update is open: the code is inside its
    /// compare-and-swap loop (`Cx::atomic_access`)
    update: Option<Local>,
    /// the statement being generated
    at: mirrors::Position,
}

impl<'b> FnCx<'b> {
    fn new(body: &'b Body, module: ModuleId) -> FnCx<'b> {
        FnCx {
            body,
            module,
            headered: HashSet::new(),
            out: String::new(),
            last_r_site: None,
            update: None,
            at: (0, 0),
        }
    }
}

impl Cx<'_> {
    /// The C function of a body.
    pub(crate) fn gen_body(&mut self, body: &Body) -> String {
        let module = items::def_module(self.program, body.owner);
        let mut f = FnCx::new(body, module);
        self.find_headered(&mut f);

        let proto = self.body_prototype(body);
        let mut out = String::new();
        let _ = writeln!(out, "/* {} */", items::item_path(self.program, body.owner));
        // a function that checks the stack keeps a frame of its own: the bounds are computed per function (also one
        // that checks before calls that enter a recursion bounded by the input: the check measures from its frame)
        let stack_check = self.stack_checks.get(&body.owner).copied();
        let attribute = if stack_check.is_some() || self.checks_stack_before_calls(body.owner) {
            "__attribute__((noinline)) "
        } else {
            ""
        };
        let _ = writeln!(out, "{attribute}{proto} {{");
        for (i, decl) in body.locals.iter().enumerate() {
            if self.is_zst(decl.ty) {
                continue;
            }
            let cty = self.cty(decl.ty);
            let comment = decl.name.as_ref().map(|n| format!(" /* {n} */")).unwrap_or_default();
            if f.headered.contains(&Local(i as u32)) {
                let _ = writeln!(out, "    {}{comment}", self.frame_root_decl(i as u32, &cty, decl.sync));
            } else {
                let _ = writeln!(out, "    {cty} _{i};{comment}");
            }
        }
        for arg in body.args() {
            if self.is_zst(body.local(arg).ty) {
                continue;
            }
            let _ = writeln!(out, "    {} = p{};", local_expr(&f, arg), arg.0);
        }
        if let Some(reported) = stack_check {
            let site = self.stack_site(body.owner, module, reported.lo);
            let _ = writeln!(out, "    OOFRT_STACK_CHECK(&{site});");
        }
        // the result of a fallible function is a success until a failure is assigned (see `mir::RETURN_PLACE`)
        if let TyKind::Result { .. } = self.kind(body.local(RETURN_PLACE).ty) {
            let _ = writeln!(out, "    {}.err = 0;", local_expr(&f, RETURN_PLACE));
        }
        for k in 0..body.pinned.len() {
            let _ = writeln!(out, "    oofrt_pin_state oof_pin_{k};");
        }
        for (i, block) in body.blocks.iter().enumerate() {
            f.last_r_site = None;
            f.at = (i, 0);
            let _ = writeln!(f.out, "bb{i}: ;");
            self.gen_block(&mut f, block);
        }
        out.push_str(&f.out);
        out.push_str("}\n");
        out
    }

    /// The target types of the links that `body` creates into places with a root expression other than `NULL`
    /// (`link_repr::decide`).
    pub(crate) fn rooted_link_targets(&mut self, body: &Body) -> Vec<TyId> {
        let module = items::def_module(self.program, body.owner);
        let mut f = FnCx::new(body, module);
        self.find_headered(&mut f);
        let mut targets = Vec::new();
        for stmt in body.blocks.iter().flat_map(|b| &b.statements) {
            if let StatementKind::Assign(dest, Rvalue::Link { place, .. }) = &stmt.kind
                && self.linked_place(&f, place).root != "NULL"
                && let dest = self.place(&f, dest)
                && let Some(ty) = self.place_ty(&dest)
            {
                targets.push(self.link_target(ty));
            }
        }
        targets
    }

    /// The locals of `body` that are stored as roots, with a header (see [`Cx::find_headered`]): another backend
    /// stores the same locals as roots (`passes::llvm`).
    pub(crate) fn headered_locals(&mut self, body: &Body) -> HashSet<Local> {
        let module = items::def_module(self.program, body.owner);
        let mut f = FnCx::new(body, module);
        self.find_headered(&mut f);
        f.headered
    }

    /// Locals that are the storage root of a linked place or of a place inspected by a runtime operation.
    fn find_headered(&mut self, f: &mut FnCx) {
        let mut places: Vec<&Place> = Vec::new();
        for block in &f.body.blocks {
            for stmt in &block.statements {
                match &stmt.kind {
                    // links into roots that hybrid borrow checking proved uncounted carry a null root
                    StatementKind::Assign(_, rv) => {
                        if let Some(place) = rv.linked_place()
                            && (place.global.is_some() || !f.body.uncounted_roots.contains(&place.local))
                        {
                            places.push(place)
                        }
                    }
                    StatementKind::Rt(op) => match &op.kind {
                        RtOpKind::CheckUnlinked { place }
                        | RtOpKind::EnterView { place, .. }
                        | RtOpKind::ExitView { place, .. }
                        | RtOpKind::CheckAccess { place, .. }
                        => places.push(place),
                        RtOpKind::SetParent { parent_place: Some(p), .. } => places.push(p),
                        RtOpKind::AcquireLocks { targets } => places.extend(targets.iter().map(|(p, _)| p)),
                        RtOpKind::CheckLockOrder { targets } => places.extend(targets),
                        RtOpKind::CheckDistinctLocks { pairs } => {
                            places.extend(pairs.iter().flat_map(|(a, b)| [a, b]))
                        }
                        // a check that only descends the moved value reads no header
                        RtOpKind::CheckNotAncestor { destination, .. } if self.ownership.reads_forest_words(op.id) => {
                            places.push(destination)
                        }
                        _ => {}
                    },
                    _ => {}
                }
            }
        }
        for p in places {
            if p.global.is_some() || self.is_zst(f.body.local(p.local).ty) {
                continue;
            }
            if self.walk_place(f, p, Some(LOCAL_ROOT)).root == LOCAL_ROOT {
                f.headered.insert(p.local);
            }
        }
    }

    /// `oofrt_panic(msg, file, line, col)`.
    fn panic_call(&mut self, f: &FnCx, msg: &str, origin: Origin) -> String {
        let (file, line, col) = self.location(f.module, origin.span.lo);
        format!("oofrt_panic({}, {}, {line}, {col})", c_str(msg.as_bytes()), c_str(file.as_bytes()))
    }

    fn gen_block(&mut self, f: &mut FnCx, block: &BasicBlock) {
        for (i, stmt) in block.statements.iter().enumerate() {
            let origin = stmt.origin;
            f.at.1 = i;
            match &stmt.kind {
                StatementKind::Assign(place, rv) => {
                    let write = self.assign_write(f, f.at, place, rv).unwrap_or_default();
                    f.out.push_str(&write.before);
                    let code = match self.atomic_access(f, place, rv, origin, &block.statements[i + 1..]) {
                        Some(code) => code,
                        None => self.assign(f, place, rv, origin),
                    };
                    if !code.is_empty() {
                        let _ = writeln!(f.out, "    {code}");
                    }
                    if let Some(consumed) = self.receiver_unpacked(f, rv) {
                        let _ = writeln!(f.out, "    {consumed}");
                    }
                    f.out.push_str(&write.after);
                }
                StatementKind::StorageLive(l) => {
                    if f.headered.contains(l) {
                        let _ = writeln!(f.out, "    {}", self.frame_root_reset(l.0, f.body.local(*l).sync));
                    }
                }
                StatementKind::StorageDead(l) => {
                    if let Some(forget) = self.forget_frame(f, *l) {
                        let _ = writeln!(f.out, "    {forget}");
                    }
                }
                StatementKind::ReleaseInner { root, .. } => {
                    let code = self.inner_unlock(f, root);
                    let _ = writeln!(f.out, "    {code}");
                }
                StatementKind::ReleaseLocks { targets } => {
                    let code = self.unlock(f, targets);
                    if !code.is_empty() {
                        let _ = writeln!(f.out, "    {code}");
                    }
                }
                // obligations are proven (and removed) by hybrid borrow checking
                StatementKind::EmptyObligation(_)
                | StatementKind::CondObligation(_)
                | StatementKind::Nop => {}
                StatementKind::SetNone(place) => {
                    let pc = self.place(f, place);
                    if let Some(ty) = self.place_ty(&pc) {
                        let none = self.none_expr(ty);
                        let _ = writeln!(f.out, "    {} = {none};", pc.expr);
                        if let Some(original) = self.receiver_field_in_original(f, place, &pc.expr) {
                            let _ = writeln!(f.out, "    {original} = {none};");
                        }
                    }
                }
                StatementKind::DestroyGroup { places, partial, check } => {
                    let code = self.destroy_group(f, places, partial, *check, origin);
                    f.out.push_str(&code);
                }
                StatementKind::Drop(place) => {
                    let pc = self.place(f, place);
                    if let Some(ty) = self.place_ty(&pc)
                        && self.needs_drop(ty)
                        && !uncounted_holder(f.body, place)
                    {
                        let g = self.glue(ty);
                        let _ = writeln!(f.out, "    {g}(&{});", pc.expr);
                    }
                }
                StatementKind::Rt(op) => {
                    let code = self.rt_op(f, op, origin);
                    let _ = writeln!(f.out, "    {code}");
                }
            }
        }
        self.terminator(f, block);
    }

    /// The C statement that takes the frame storage of the local `l` out of the exposed objects when it ends (none
    /// if `l` has no header or the program exposes nothing): the stack memory is reused afterwards.
    fn forget_frame(&self, f: &FnCx, l: Local) -> Option<String> {
        let registry = self.exposes && self.headers.metadata() == Metadata::Header;
        (registry && f.headered.contains(&l)).then(|| format!("oofrt_forget(&_{}_r.v, {});", l.0, self.frame_root(l.0)))
    }

    /// The C statements (each followed by a space) that end the storage of the locals stored as roots when the
    /// function returns.
    fn end_frame(&self, f: &FnCx) -> String {
        let mut headered: Vec<_> = f.headered.iter().copied().collect();
        headered.sort();
        let ends = headered.into_iter().flat_map(|l| [self.forget_frame(f, l), self.frame_root_end(l.0)]);
        ends.flatten().map(|c| c + " ").collect()
    }

    /// In an implicit destructor, the C statements after `rv` if it moves the receiver as a whole (which only the
    /// unpacking of the receiver does, see `mir::Body::unpacked`): the destroyed value is consumed, so it becomes the
    /// empty value, and the destruction is told not to destroy its parts (see `symbols::UNPACKED_PARAM`).
    fn receiver_unpacked(&mut self, f: &FnCx, rv: &Rvalue) -> Option<String> {
        self.typed.implicit_destructor_owner(f.body.owner)?;
        if *rv != Rvalue::Use(Operand::Move(Place::local(Local(1)))) {
            return None;
        }
        let cty = self.cty(f.body.local(Local(1)).ty);
        Some(format!("*({cty} *){ORIGINAL_PARAM} = ({cty}){{0}}; *{UNPACKED_PARAM} = true;"))
    }

    /// In an implicit destructor, the C lvalue of the field `place` of the receiver (`expr` in the receiver, a copy)
    /// in the destroyed value itself (see `symbols::ORIGINAL_PARAM`).
    fn receiver_field_in_original(&mut self, f: &FnCx, place: &Place, expr: &str) -> Option<String> {
        self.typed.implicit_destructor_owner(f.body.owner)?;
        let fields_only = place.projection.iter().all(|p| matches!(p, Projection::Field(_)));
        if place.global.is_some() || place.local != Local(1) || place.projection.is_empty() || !fields_only {
            return None;
        }
        let receiver = local_expr(f, Local(1));
        let suffix = expr.strip_prefix(receiver.as_str())?;
        let cty = self.cty(f.body.local(Local(1)).ty);
        Some(format!("(*({cty} *){ORIGINAL_PARAM}){suffix}"))
    }
}

/// Whether `place` is a whole link holder whose link is not counted (destroying it releases nothing).
fn uncounted_holder(body: &Body, place: &Place) -> bool {
    place.whole_local().is_some_and(|l| body.uncounted_links.contains(&l))
}

/// The C value of a lending flag (D193): a constant, or the flag of the running function's parameter.
fn lent_expr(lent: &Lent) -> String {
    match lent {
        Lent::No => "false".to_string(),
        Lent::Yes => "true".to_string(),
        Lent::IfLent(p) => lending_flag(*p),
    }
}

/// The C lvalue of a local.
fn local_expr(f: &FnCx, l: Local) -> String {
    if f.headered.contains(&l) { format!("_{}_r.v", l.0) } else { format!("_{}", l.0) }
}
