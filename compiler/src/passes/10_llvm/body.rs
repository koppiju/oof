//! The IR of MIR bodies: one function per body, one block per basic block.
//!
//! Every local with a value has stack storage (an `alloca`); a local that is the storage root of a linked place
//! (`Cx::headered_locals` decides which) is stored as a root with its metadata ([`frame_storage`]). Every place is
//! translated into its address together with the storage root it lies in (`places.rs`).
//!
//! **Files** (sub-modules in `body/`, each an `impl Ll` block): `places` (addresses and storage roots), `operands`
//! (operands, constants, optional values), `statements` (what goes around assignments, drops), `rvalues`
//! (assignments), `arith` (checked arithmetic, comparisons, casts), `bulk` (loops that copy or repeat elements),
//! `runtime_ops` (runtime operations, destruction groups), `terminators` (control flow, calls),
//! `intrinsics` (printing, growable arrays, `cix`, ...), `concurrency` (context starts, joins, locks), `frames`
//! (variables stored as roots, the stack check).

mod arith;
mod bulk;
mod concurrency;
mod frames;
mod intrinsics;
mod operands;
mod places;
mod runtime_ops;
mod rvalues;
mod statements;
mod terminators;

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write as _;

use super::abi::FnAbi;
use super::bulk_loops::{BulkLoop, bulk_loops};
use super::ir::{FnBuilder, Scalar, Value, global};
use super::layout::Repr;
use super::{Gen, Ll};
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Callee, Local, Operand, Place, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind,
};
use crate::datastructures::types::def::ModuleId;
use crate::datastructures::types::ty::TyKind;
use crate::utils::items;

pub(crate) use self::frames::frame_storage;
pub(crate) use self::places::{PlaceLl, PlaceTy, Root};

/// The state of generating one function.
pub(crate) struct FnLl<'b> {
    pub(crate) body: &'b Body,
    pub(crate) module: ModuleId,
    pub(crate) b: FnBuilder,
    /// the address of the value of each local that has one
    locals: Vec<Option<Value>>,
    /// the locals stored as roots, with the address of their storage
    pub(crate) frames: BTreeMap<Local, Value>,
    /// the lending flags (D193) of the parameters that take one
    pub(crate) lending: HashMap<Local, Value>,
    /// in an implicit destructor: the availability mask, the address of the destroyed value and the flag that the
    /// destructor unpacked its receiver (`c_parts::symbols::AVAIL_PARAM` and the two after it)
    pub(crate) destructor: Option<[Value; 3]>,
    /// the address the result is returned through (internal functions with an aggregate result)
    ret_addr: Option<Value>,
    /// the locals whose address the body takes ([`addressed_locals`]): a call cannot write its result into one
    /// directly
    pub(crate) addressed: HashSet<Local>,
    /// the loops whose iterations are made at once where they are entered, by their headers
    pub(crate) bulk_loops: HashMap<BlockId, BulkLoop>,
    /// the site of the last relocation check, which `push` reports when it grows the array
    pub(crate) last_r_site: Option<String>,
    /// the storage of the pin state of each pinned window (`hbc::pins`)
    pub(crate) pins: Vec<Value>,
    /// the private cells of the bindings of `lock` blocks lowered to atomic accesses
    pub(crate) cells: HashMap<Local, Value>,
    /// the update of such a block whose compare-and-swap loop is open
    pub(crate) update: Option<self::concurrency::Update>,
    /// the block being generated
    pub(crate) block: usize,
    /// where the function is in the debug information, if the module has debug information
    pub(crate) scope: Option<super::debug::Scope>,
}

impl FnLl<'_> {
    /// The address of the value of the local `l` (`None`: it has no value).
    pub(crate) fn local(&self, l: Local) -> Option<&Value> {
        self.locals[l.0 as usize].as_ref()
    }

    /// Whether the function is an implicit destructor (with the hidden parameters of one).
    pub(crate) fn in_destructor(&self) -> bool {
        self.destructor.is_some()
    }
}

impl Ll<'_, '_> {
    /// Generates the IR function of `body`.
    pub(crate) fn function(&mut self, body: &Body) -> Gen<()> {
        let abi = self.body_abi(body);
        if abi.internal {
            self.define_adapter(body, &abi);
        }
        let module = items::def_module(self.cx.program, body.owner);
        let addressed = addressed_locals(body);
        // in a debugger, a loop is executed step by step
        let bulk_loops =
            if self.debug.is_some() { HashMap::new() } else { bulk_loops(&self.cx.tcx(), body, &addressed) };
        let mut f = FnLl {
            body,
            module,
            b: FnBuilder::default(),
            locals: Vec::new(),
            frames: BTreeMap::new(),
            lending: HashMap::new(),
            destructor: None,
            ret_addr: None,
            addressed,
            bulk_loops,
            last_r_site: None,
            pins: Vec::new(),
            cells: HashMap::new(),
            update: None,
            block: 0,
            scope: None,
        };
        let headered = self.cx.headered_locals(body);
        self.allocate_locals(&mut f, &headered, &abi);
        let name = abi.callee.trim_start_matches('@').to_string();
        self.debug_function(&mut f, &name);
        f.b.label("start");
        self.bind_params(&mut f, &abi);
        self.init_frames(&mut f);
        let stack_check = self.cx.stack_checks.get(&body.owner).copied();
        if let Some(reported) = stack_check {
            self.stack_check(&mut f, reported.lo);
        }
        // the result of a fallible function is a success until a failure is assigned (see `mir::RETURN_PLACE`)
        if let TyKind::Result { .. } = self.cx.kind(body.local(RETURN_PLACE).ty)
            && let Some(ret) = f.local(RETURN_PLACE).cloned()
        {
            f.b.store(&Value::int(Scalar::I32, 0), &ret);
        }
        for _ in &body.pinned {
            let state = f.b.alloca(PIN_STATE_BYTES, 16);
            f.pins.push(state);
        }
        for (i, block) in body.blocks.iter().enumerate() {
            f.block = i;
            f.b.label(&format!("bb{i}"));
            self.block(&mut f, block)?;
        }
        let checks = stack_check.is_some() || self.cx.checks_stack_before_calls(body.owner);
        let mut attrs = if checks { " noinline nounwind" } else { " nounwind" }.to_string();
        if let Some(scope) = &f.scope {
            attrs += &format!(" !dbg {}", scope.subprogram);
        }
        let signature = format!("hidden {} {}({})", abi.ret_type(), abi.callee, abi.param_list());
        let path = items::item_path(self.cx.program, body.owner);
        let mut text = format!("; {path}\ndefine {signature}{attrs} {{\n{}}}\n", f.b.finish());
        let mut declaration = format!("declare {signature}");
        if let Some(symbol) = self.cx.typed.fns.get(&body.owner).and_then(|s| s.export.clone()) {
            self.export(&abi, &symbol, &mut text, &mut declaration);
        }
        self.module.define(&name, declaration, text);
        Ok(())
    }

    /// Exports the function of `abi` under the C symbol `symbol` (`@export`): an alias next to its definition
    /// `text`, declared like the function itself in the other parts of a split module (`declaration`). The C parts
    /// call the runtime by that symbol; an exported function has a C signature, so its IR function has the C ABI.
    /// The alias is weak: the runtime library's definition (`runtime_library`), when a build links it, wins.
    fn export(&mut self, abi: &FnAbi, symbol: &str, text: &mut String, declaration: &mut String) {
        let alias = global(symbol);
        let _ = writeln!(text, "{alias} = weak hidden alias {}, ptr {}", abi.fn_type(), abi.callee);
        let _ = write!(declaration, "\ndeclare hidden {} {alias}({})", abi.ret_type(), abi.param_list());
        self.module.mark_defined(symbol);
    }

    /// Gives every local with a value its storage (as a root if it is in `headered`).
    /// An aggregate result kept in no frame lives in the address it is returned through (`%ret`, see
    /// [`FnAbi::call`]): the function builds it in place, and `return` copies nothing.
    fn allocate_locals(&mut self, f: &mut FnLl, headered: &HashSet<Local>, abi: &FnAbi) {
        let metadata = self.cx.headers.metadata();
        for (i, decl) in f.body.locals.iter().enumerate() {
            let layout = match self.repr(decl.ty) {
                Repr::Zst => {
                    f.locals.push(None);
                    continue;
                }
                r => r.layout(),
            };
            if let Repr::Aggregate(_) = self.repr(decl.ty) {
                self.layouts.layout(self.cx, decl.ty);
            }
            let local = Local(i as u32);
            if headered.contains(&local) {
                let (storage, offset) = frame_storage(metadata, layout);
                let start = f.b.alloca(storage.size, storage.align);
                let value = f.b.entry_offset(&start, offset);
                self.layouts.frame(decl.ty, storage.size);
                f.frames.insert(local, start);
                f.locals.push(Some(value));
            } else if local == RETURN_PLACE && matches!(abi.ret, Repr::Aggregate(_)) {
                f.locals.push(Some(Value::ptr(RESULT_ADDRESS)));
            } else {
                f.locals.push(Some(f.b.alloca(layout.size, layout.align)));
            }
        }
    }

    /// Stores the parameters into the storage of their locals and names the hidden parameters.
    fn bind_params(&mut self, f: &mut FnLl, abi: &FnAbi) {
        let mut params = abi.params.iter().enumerate();
        if let Repr::Aggregate(_) = abi.ret {
            f.ret_addr = Some(Value::ptr(RESULT_ADDRESS));
        }
        for arg in f.body.args() {
            let Some(addr) = f.local(arg).cloned() else { continue };
            let (i, repr) = params.next().expect("a parameter per argument with a value");
            match repr {
                Repr::Scalar(s) => f.b.store(&Value::new(s.ty, format!("%a{i}")), &addr),
                _ => f.b.memcpy(&addr, &Value::ptr(format!("%a{i}")), repr.layout().size),
            }
        }
        let mut hidden = params.map(|(i, r)| Value::new(r.scalar().unwrap_or(Scalar::Ptr), format!("%a{i}")));
        if self.cx.typed.implicit_destructor_owner(f.body.owner).is_some() {
            let mut next = || hidden.next().expect("the hidden parameters of a destructor");
            f.destructor = Some([next(), next(), next()]);
        }
        for p in &f.body.lending_flags {
            f.lending.insert(*p, hidden.next().expect("a lending flag"));
        }
    }

    /// The statements and the terminator of a block.
    fn block(&mut self, f: &mut FnLl, block: &BasicBlock) -> Gen<()> {
        for (i, stmt) in block.statements.iter().enumerate() {
            let origin = stmt.origin;
            self.debug_location(f, origin);
            match &stmt.kind {
                StatementKind::Assign(place, rv) => self.assign_statement(f, (block, i), place, rv, origin)?,
                StatementKind::StorageLive(l) => {
                    if f.frames.contains_key(l) {
                        self.frame_reset(f, *l);
                    }
                }
                StatementKind::StorageDead(l) => self.forget_frame(f, *l),
                StatementKind::ReleaseInner { root, .. } => self.inner_unlock(f, root)?,
                StatementKind::ReleaseLocks { targets } => self.unlock(f, targets)?,
                // obligations are proven (and removed) by hybrid borrow checking
                StatementKind::EmptyObligation(_)
                | StatementKind::CondObligation(_)
                | StatementKind::Nop
                | StatementKind::OverwriteEnd(_) => {}
                StatementKind::SetNone(place) => self.set_none(f, place)?,
                StatementKind::DestroyGroup { places, partial, check } => {
                    self.destroy_group(f, places, partial, *check, origin)?
                }
                StatementKind::Drop(place) => self.drop_place(f, place)?,
                StatementKind::Rt(op) => self.rt_op(f, op, origin)?,
            }
        }
        self.debug_location(f, block.terminator.origin);
        self.terminator(f, block)
    }

    /// The address and type of the result of the function being generated, for a `return`.
    fn return_value(&mut self, f: &mut FnLl) -> Option<Value> {
        let addr = f.local(RETURN_PLACE)?.clone();
        let ty = f.body.local(RETURN_PLACE).ty;
        match self.repr(ty) {
            Repr::Scalar(s) => Some(f.b.load(s.ty, &addr)),
            Repr::Aggregate(l) => {
                let ret = f.ret_addr.clone().expect("an aggregate result is returned through an address");
                // a result kept in a frame is copied out; any other one was built in place
                if ret.text != addr.text {
                    f.b.memcpy(&ret, &addr, l.size);
                }
                None
            }
            Repr::Zst => None,
        }
    }
}

/// The result address parameter of a function with an aggregate result (`FnAbi::param_list`).
const RESULT_ADDRESS: &str = "%ret";

/// The bytes the backend reserves for the pin state of a pinned window (`oofrt_pin_state`; the bridge checks that
/// it fits).
pub(crate) const PIN_STATE_BYTES: u64 = 64;

/// The locals of `body` whose address it takes: by a link, a raw address or a slice of (part of) the local, or by
/// passing it to an intrinsic or a spawned context, which may keep the address. The others are reached only through
/// their own name, so a call may write its aggregate result straight into one (`terminators::call`).
pub(super) fn addressed_locals(body: &Body) -> HashSet<Local> {
    let mut out = HashSet::new();
    let mut add = |place: &Place| {
        if place.global.is_none() {
            out.insert(place.local);
        }
    };
    for block in &body.blocks {
        for statement in &block.statements {
            // no `_` arm: a new kind of statement must decide whether it hands out the address of a place. The
            // others use their places within the statement; a runtime operation that records the root of a place
            // only compares that address or finds metadata kept outside the value (a local with its metadata in a
            // header is kept in a frame, which `terminators::writable_by_call` excludes)
            match &statement.kind {
                StatementKind::Assign(_, rvalue) => addressed_place(rvalue).into_iter().for_each(&mut add),
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::SetNone(_)
                | StatementKind::Drop(_)
                | StatementKind::DestroyGroup { .. }
                | StatementKind::Rt(_)
                | StatementKind::EmptyObligation(_)
                | StatementKind::CondObligation(_)
                | StatementKind::ReleaseLocks { .. }
                | StatementKind::ReleaseInner { .. }
                | StatementKind::Nop | StatementKind::OverwriteEnd(_) => {}
            }
        }
        if let TerminatorKind::Call { callee, args, .. } = &block.terminator.kind {
            // no `_` arm: a new kind of callee must decide whether it keeps the addresses of its arguments
            let keeps = match callee {
                Callee::Intrinsic { .. } | Callee::Spawn(_) => true,
                Callee::Fn(_) | Callee::Indirect(_) => false,
            };
            if keeps {
                args.iter().filter_map(Operand::place).for_each(&mut add);
            }
        }
    }
    out
}

/// The place whose address `rvalue` takes, if any. No `_` arm: a new kind of rvalue must decide whether it takes
/// an address.
fn addressed_place(rvalue: &Rvalue) -> Option<&Place> {
    match rvalue {
        Rvalue::Link { place, .. } | Rvalue::RawAddr { place, .. } | Rvalue::SliceOf { place, .. } => Some(place),
        Rvalue::Use(_)
        | Rvalue::Unary(..)
        | Rvalue::Binary(..)
        | Rvalue::UncheckedBinary(..)
        | Rvalue::Overflows(..)
        | Rvalue::Cast(..)
        | Rvalue::Some(_)
        | Rvalue::Aggregate(..)
        | Rvalue::Repeat(..)
        | Rvalue::New(_)
        | Rvalue::NewBuffer
        | Rvalue::Len(_)
        | Rvalue::IsSome(_)
        | Rvalue::Discriminant(_)
        | Rvalue::Failure(..)
        | Rvalue::SizeOf(_) => None,
    }
}
