//! Textual form of MIR, used for debugging and snapshot tests.
//!
//! `Display for mir::Body` prints locals as `_N` (with their source names in comments) and types as `tN`
//! (type ids); [`body_to_string`] prints types by name.

use std::collections::BTreeSet;
use std::fmt::{self, Display, Formatter, Write as _};

use crate::datastructures::ir::mir::*;
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{EnumSetTy, FloatTy, TyId, TyKind};

impl Display for Body {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(&render(self, &|t| format!("t{}", t.0)))
    }
}

/// The body with type names (needs the front end's type table).
pub fn body_to_string(body: &Body, typed: &Typed) -> String {
    render(body, &|t| ty_name(typed, t))
}

/// The name of a type as printed in MIR (structs and enums by `DefId`).
pub fn ty_name(typed: &Typed, t: TyId) -> String {
    let n = |t: TyId| ty_name(typed, t);
    match typed.types.kind(t) {
        TyKind::Unit => "u0".into(),
        TyKind::Bool => "u1".into(),
        TyKind::Char => "char".into(),
        TyKind::Int(i) => i.name().into(),
        TyKind::Float(FloatTy::F32) => "f32".into(),
        TyKind::Float(FloatTy::F64) => "f64".into(),
        TyKind::Struct { def, .. } => format!("struct#{}", def.0),
        TyKind::Enum { def, .. } => format!("enum#{}", def.0),
        TyKind::Ext { def, .. } => format!("ext#{}", def.0),
        TyKind::EnumSet(EnumSetTy { atoms, .. }) => {
            let atoms: Vec<String> = atoms.iter().map(|d| format!("enum#{}", d.0)).collect();
            format!("set({})", atoms.join(" | "))
        }
        TyKind::Result { ok, err } => format!("result({} !{})", n(*ok), n(*err)),
        TyKind::Array { elem, len } => format!("[{}; {}]", n(*elem), len.value()),
        TyKind::Tuple(elems) => format!("({})", elems.iter().map(|e| n(*e)).collect::<Vec<_>>().join(", ")),
        TyKind::Optional(i) => format!("?{}", n(*i)),
        TyKind::Owner { target: i, .. } => format!("*{}", n(*i)),
        TyKind::Buffer(i) => format!("[{}]", n(*i)),
        TyKind::Link { mutable, target } => format!("&{}{}", mut_prefix(*mutable), n(*target)),
        TyKind::Slice { mutable, elem } => format!("[]{}{}", mut_prefix(*mutable), n(*elem)),
        TyKind::Raw { own: true, target, .. } => format!("#own {}", n(*target)),
        TyKind::Raw { mutable, target, .. } => format!("#{}{}", mut_prefix(*mutable), n(*target)),
        TyKind::Fn(_) => "fn".into(),
        TyKind::Future(i) => format!("Future[{}]", n(*i)),
        TyKind::Sync { writable, inner } => format!("{}sync {}", mut_prefix(*writable), n(*inner)),
        TyKind::Param { name, .. } => name.clone(),
        TyKind::ConstValue(v) => v.render(),
        TyKind::ConstExpr { .. } => "{const}".into(),
        TyKind::Never => "never".into(),
        TyKind::IntVar(_) => "{integer}".into(),
        TyKind::FloatVar(_) => "{float}".into(),
        TyKind::Error => "{error}".into(),
    }
}

fn render(body: &Body, ty: &dyn Fn(TyId) -> String) -> String {
    let mut s = String::new();
    let args: Vec<String> = body.args().map(|a| format!("_{}: {}", a.0, ty(body.local(a).ty))).collect();
    let _ = writeln!(s, "fn#{}({}) -> {} {{", body.owner.0, args.join(", "), ty(body.local(RETURN_PLACE).ty));
    for (i, d) in body.locals.iter().enumerate() {
        if i >= 1 && i <= body.arg_count {
            continue;
        }
        let m = if d.mutable && d.name.is_some() { "mut " } else { "" };
        let name = d.name.as_ref().map(|n| format!(" // {n}")).unwrap_or_default();
        let _ = writeln!(s, "    let {m}_{i}: {};{name}", ty(d.ty));
    }
    // decisions of hybrid borrow checking (empty before it runs and with full instrumentation)
    let list = |set: &BTreeSet<Local>| {
        set.iter().map(|l| format!("_{}", l.0)).collect::<Vec<_>>().join(", ")
    };
    if !body.uncounted_roots.is_empty() {
        let _ = writeln!(s, "    // header-free: {}", list(&body.uncounted_roots));
    }
    if !body.uncounted_links.is_empty() {
        let _ = writeln!(s, "    // uncounted links: {}", list(&body.uncounted_links));
    }
    for (i, b) in body.blocks.iter().enumerate() {
        let _ = writeln!(s, "    bb{i}: {{");
        for st in &b.statements {
            let _ = writeln!(s, "        {};", statement(&st.kind, ty));
        }
        let _ = writeln!(s, "        {};", terminator(&b.terminator.kind, ty));
        let _ = writeln!(s, "    }}");
    }
    s.push('}');
    s.push('\n');
    s
}

/// `_N.f[_i]` notation of a place.
pub fn place(p: &Place) -> String {
    let mut s = match p.global {
        Some(g) => format!("global#{}", g.0),
        None => format!("_{}", p.local.0),
    };
    for proj in &p.projection {
        s = match proj {
            Projection::Field(i) => format!("{s}.{i}"),
            Projection::Index(l) => format!("{s}[_{}]", l.0),
            Projection::ConstIndex(i) => format!("{s}[{i}]"),
            Projection::Deref => format!("(*{s})"),
            Projection::Payload => format!("({s} as some)"),
            Projection::Downcast(v) => format!("({s} as v{v})"),
            Projection::ErrorValue => format!("({s} as err)"),
        };
    }
    s
}

fn constant(c: &Const, ty: &dyn Fn(TyId) -> String) -> String {
    match c {
        Const::Int { value, ty: t } => format!("{}_{}", *value as i128, ty(*t)),
        Const::Float { value, ty: t } => format!("{value:?}_{}", ty(*t)),
        Const::Bool(b) => b.to_string(),
        Const::Char(c) => format!("{:?}", *c as char),
        Const::Unit => "()".into(),
        Const::Str { bytes: b, .. } => format!("{:?}", String::from_utf8_lossy(b)),
        Const::Fn(d) => format!("fn#{}", d.0),
        Const::Def(d) => format!("def#{}", d.0),
        Const::VariantId(d) => format!("id(def#{})", d.0),
        Const::None { .. } => "none".into(),
        Const::EmptySequence { .. } => "[]".into(),
    }
}

/// `copy p`, `move p` or `const c`.
pub fn operand(o: &Operand, ty: &dyn Fn(TyId) -> String) -> String {
    match o {
        Operand::Copy(p) => format!("copy {}", place(p)),
        Operand::Move(p) => format!("move {}", place(p)),
        Operand::Const(c) => format!("const {}", constant(c, ty)),
    }
}

/// `mut ` after `&` or `#` of mutable links, slices and raw pointers.
fn mut_prefix(mutable: bool) -> &'static str {
    if mutable { "mut " } else { "" }
}

fn rvalue(rv: &Rvalue, ty: &dyn Fn(TyId) -> String) -> String {
    let op = |o: &Operand| operand(o, ty);
    match rv {
        Rvalue::Use(o) => op(o),
        Rvalue::Link { mutable, place: p } => format!("&{}{}", mut_prefix(*mutable), place(p)),
        Rvalue::RawAddr { mutable, place: p } => format!("#{}{}", mut_prefix(*mutable), place(p)),
        // operators print as their variant names (`Neg`, `Add`, ...)
        Rvalue::Unary(u, o) => format!("{u:?}({})", op(o)),
        Rvalue::Binary(b, x, y) => format!("{b:?}({}, {})", op(x), op(y)),
        Rvalue::UncheckedBinary(b, x, y) => format!("unchecked {b:?}({}, {})", op(x), op(y)),
        Rvalue::Overflows(b, x, y) => format!("overflows {b:?}({}, {})", op(x), op(y)),
        Rvalue::Cast(o, t) => format!("{} as {}", op(o), ty(*t)),
        Rvalue::Some(o) => format!("some({})", op(o)),
        Rvalue::Aggregate(k, ops) => {
            let ops: Vec<String> = ops.iter().map(op).collect();
            match k {
                AggregateKind::Struct(d) => format!("struct#{}({})", d.0, ops.join(", ")),
                AggregateKind::Array(_) => format!("[{}]", ops.join(", ")),
                AggregateKind::Variant(d) => format!("variant#{}({})", d.0, ops.join(", ")),
            }
        }
        Rvalue::Repeat(o, n) => format!("[{}; {n}]", op(o)),
        Rvalue::New(o) => format!("new({})", op(o)),
        Rvalue::NewBuffer => "new_buffer".into(),
        Rvalue::SizeOf(t) => format!("sizeof({})", ty(*t)),
        Rvalue::Len(p) => format!("len({})", place(p)),
        Rvalue::IsSome(p) => format!("is_some({})", place(p)),
        Rvalue::Discriminant(p) => format!("discriminant({})", place(p)),
        Rvalue::Failure(o, exit) => {
            let exit = match exit {
                ErrorExit::Raise => "raise",
                ErrorExit::Rethrow => "rethrow",
                ErrorExit::Forward => "forward",
                ErrorExit::Convert => "convert",
            };
            format!("failure({}, {exit})", op(o))
        }
        Rvalue::SliceOf { mutable, place: p, lo, hi, checked } => format!(
            "&{}{}[{}..{}]{}",
            mut_prefix(*mutable),
            place(p),
            op(lo),
            hi.as_ref().map(op).unwrap_or_default(),
            if *checked { "" } else { " (unchecked)" }
        ),
    }
}

/// The code of an instrumentation id (e.g. `L3`).
pub fn instr_id(id: &InstrId) -> String {
    id.to_string()
}

fn rt(op: &RtOp, ty: &dyn Fn(TyId) -> String) -> String {
    let k = match &op.kind {
        RtOpKind::Retain { link } => format!("retain({})", place(link)),
        RtOpKind::Release { link } => format!("release({})", place(link)),
        RtOpKind::Replace { new, old } => format!("replace({}, {})", place(new), place(old)),
        RtOpKind::Expose { link, pointer } => format!("expose({}, {})", place(link), place(pointer)),
        RtOpKind::CheckUnlinked { place: p } => format!("check_unlinked({})", place(p)),
        RtOpKind::CheckIsolated { place: p } => format!("check_isolated({})", place(p)),
        RtOpKind::CheckBufferUnlinked { buffer } => format!("check_buffer_unlinked({})", place(buffer)),
        RtOpKind::CheckNotFrozen { place: p } => format!("check_not_frozen({})", place(p)),
        RtOpKind::EnterView { place: p, mutable, .. } => format!("enter_view({}, mut={mutable})", place(p)),
        RtOpKind::ExitView { place: p, mutable, .. } => format!("exit_view({}, mut={mutable})", place(p)),
        RtOpKind::CheckAccess { place: p, part: _, write, moves, lent, beside } => {
            let beside = if beside.is_empty() { String::new() } else { format!(", beside={}", beside.len()) };
            let moves = if *moves { ", moves" } else { "" };
            format!("check_access({}, write={write}{moves}{}{beside})", place(p), lent_suffix(lent))
        }
        RtOpKind::SetParent { owner, parent_place } => format!(
            "set_parent({}, {})",
            place(owner),
            parent_place.as_ref().map(place).unwrap_or_else(|| "none".into())
        ),
        RtOpKind::CheckNotAncestor { owner, destination } => {
            format!("check_not_ancestor({}, {})", place(owner), place(destination))
        }
        RtOpKind::CheckBounds { index, len } => format!("check_bounds({}, {})", operand(index, ty), operand(len, ty)),
        RtOpKind::CheckMeasure { new, old } => format!("check_measure({} < {})", operand(new, ty), operand(old, ty)),
        RtOpKind::AcquireLocks { targets } => format!("acquire_locks({})", lock_targets(targets)),
        RtOpKind::InnerMark { root, place: p, depth, write, .. } => {
            format!("inner_mark({}: {} @{depth}, write={write})", place(root), place(p))
        }
        RtOpKind::InnerLock { root, targets, .. } => {
            let ts: Vec<String> = targets.iter().map(|t| format!("{} @{} {:?}", place(&t.place), t.depth, t.mode)).collect();
            format!("inner_lock({}: {})", place(root), ts.join(", "))
        }
        RtOpKind::CheckNoLocksHeld => "check_no_locks_held".to_string(),
        RtOpKind::CheckLockOrder { targets } => {
            format!("check_lock_order({})", targets.iter().map(place).collect::<Vec<_>>().join(", "))
        }
        RtOpKind::CheckOpenedRoot { opened, beside } => {
            let beside: Vec<String> = beside.iter().map(place).collect();
            format!("check_opened_root({} after {})", place(opened), beside.join(", "))
        }
        RtOpKind::CheckOpenedElement { opened, beside, .. } => {
            format!("check_opened_element({} after {})", place(opened), place(beside))
        }
        RtOpKind::CheckDistinctLocks { pairs } => {
            let pairs: Vec<String> = pairs.iter().map(|(a, b)| format!("{} != {}", place(a), place(b))).collect();
            format!("check_distinct_locks({})", pairs.join(", "))
        }
        RtOpKind::FailAssumption { cond, .. } => format!("fail_assumption(_{})", cond.0),
        RtOpKind::FailPrecondition { cond, .. } => format!("fail_precondition(_{})", cond.0),
        RtOpKind::FailUnreachable { .. } => "fail_unreachable".to_string(),
    };
    format!("rt {} {k}", instr_id(&op.id))
}

fn statement(s: &StatementKind, ty: &dyn Fn(TyId) -> String) -> String {
    match s {
        StatementKind::Assign(p, rv) => format!("{} = {}", place(p), rvalue(rv, ty)),
        StatementKind::StorageLive(l) => format!("StorageLive(_{})", l.0),
        StatementKind::StorageDead(l) => format!("StorageDead(_{})", l.0),
        StatementKind::SetNone(p) => format!("SetNone({})", place(p)),
        StatementKind::Drop(p) => format!("Drop({})", place(p)),
        StatementKind::DestroyGroup { places, partial, check } => {
            let member = |(i, p)| match partial.iter().find(|(k, _)| *k == i).map(|(_, m)| m) {
                Some(PartialMember::Shell) => format!("shell({})", place(p)),
                Some(PartialMember::Storage) => format!("storage({})", place(p)),
                Some(PartialMember::Block(_)) => format!("block({})", place(p)),
                Some(PartialMember::Elements(count)) => format!("elements({}, _{})", place(p), count.0),
                Some(PartialMember::Destructor(fields)) => {
                    let fs: Vec<String> = fields.iter().map(field_availability).collect();
                    format!("destructor({}, [{}])", place(p), fs.join(", "))
                }
                None => place(p),
            };
            let ps: Vec<String> = places.iter().enumerate().map(member).collect();
            match check {
                Some(id) => format!("DestroyGroup([{}], check {})", ps.join(", "), instr_id(id)),
                None => format!("DestroyGroup([{}])", ps.join(", ")),
            }
        }
        StatementKind::Rt(op) => rt(op, ty),
        StatementKind::EmptyObligation(p) => format!("EmptyObligation({})", place(p)),
        StatementKind::CondObligation(o) => format!("CondObligation({})", o.cond.render(&place)),
        StatementKind::ReleaseLocks { targets } => format!("ReleaseLocks({})", lock_targets(targets)),
        StatementKind::ReleaseInner { root, .. } => format!("ReleaseInner({})", place(root)),
        StatementKind::Nop => "nop".into(),
        StatementKind::OverwriteEnd(ps) => {
            format!("OverwriteEnd({})", ps.iter().map(place).collect::<Vec<_>>().join(", "))
        }
    }
}

/// `p mut, q` for the targets of a `lock` block on shared-mutable storage.
fn lock_targets(targets: &[(Place, LockMode)]) -> String {
    let ts: Vec<String> = targets
        .iter()
        .map(|(p, m)| match m {
            LockMode::Read => place(p),
            LockMode::Write => format!("{} mut", place(p)),
            LockMode::Frame => format!("{} frame", place(p)),
        })
        .collect();
    ts.join(", ")
}

/// `avail`, `moved` or the drop flags a field's availability depends on (`_3&_4`).
fn field_availability(a: &FieldAvailability) -> String {
    match a {
        FieldAvailability::Available => "avail".into(),
        FieldAvailability::MovedOut => "moved".into(),
        FieldAvailability::Flags(fs) => fs.iter().map(|f| format!("_{}", f.0)).collect::<Vec<_>>().join("&"),
    }
}

fn terminator(t: &TerminatorKind, ty: &dyn Fn(TyId) -> String) -> String {
    match t {
        TerminatorKind::Goto(b) => format!("goto bb{}", b.0),
        TerminatorKind::If { cond, then, else_ } => {
            format!("if {} -> [true: bb{}, false: bb{}]", operand(cond, ty), then.0, else_.0)
        }
        TerminatorKind::Switch { value, targets, otherwise } => {
            let ts: Vec<String> = targets.iter().map(|(v, b)| format!("{v}: bb{}", b.0)).collect();
            format!("switch {} -> [{}, otherwise: bb{}]", operand(value, ty), ts.join(", "), otherwise.0)
        }
        TerminatorKind::Call { callee, args, destination, target, lent } => {
            let c = match callee {
                Callee::Fn(d) => format!("fn#{}", d.0),
                Callee::Indirect(o) => format!("({})", operand(o, ty)),
                Callee::Intrinsic { kind, site } => match site {
                    Some(id) => format!("{kind:?}[{}]", instr_id(id)),
                    None => format!("{kind:?}"),
                },
                Callee::Spawn(s) => {
                    let sites: Vec<String> = s
                        .args
                        .iter()
                        .map(|a| {
                            let ids: Vec<String> = a.view.iter().chain(a.isolation.iter()).map(instr_id).collect();
                            format!("{:?}{}", a.mode, if ids.is_empty() { String::new() } else { format!(" {}", ids.join(" ")) })
                        })
                        .collect();
                    format!("spawn fn#{}[{}]", s.func.0, sites.join(", "))
                }
            };
            let a: Vec<String> = args.iter().map(|o| operand(o, ty)).collect();
            let flags: String = lent.iter().map(lent_suffix).collect();
            format!("{} = {c}({}{flags}) -> bb{}", place(destination), a.join(", "), target.0)
        }
        TerminatorKind::Return => "return".into(),
        TerminatorKind::Panic(m) => format!("panic({m:?})"),
        TerminatorKind::PanicError { error, call, .. } => match call {
            Some(c) => format!("panic_error({}, call: {c:?})", operand(error, ty)),
            None => format!("panic_error({})", operand(error, ty)),
        },
        TerminatorKind::Unreachable => "unreachable".into(),
    }
}

/// `, lent` / `, lent if _3` for a lent access or lending flag (D193), nothing for one that is not lent.
fn lent_suffix(lent: &Lent) -> String {
    match lent {
        Lent::No => String::new(),
        Lent::Yes => ", lent".to_string(),
        Lent::IfLent(p) => format!(", lent if _{}", p.0),
    }
}
