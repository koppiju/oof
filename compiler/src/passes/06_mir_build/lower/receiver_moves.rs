//! Fields that a destructor reads cannot be moved out (book: `hbc/destruction.md`, "Partially moved objects").
//!
//! A struct whose field has been moved out (and not reassigned) still runs its destructor when it is destroyed; the
//! destroying code tells the destructor which fields are available. A destructor is compiled once for all
//! destructions, so the compiler requires, statically, that no field the destructor reads is ever moved out of a
//! value of the struct: moving such a field out is a compile error at the move, which names the destructor's read.
//! Optional fields are exempt (taking one leaves `none`, which is available). Until 0.0.5 the destructor checked such
//! reads at run time instead (the initialization checks `I`).

use std::collections::{BTreeMap, BTreeSet};

use crate::datastructures::ir::mir::{Body, Local, Operand, Place, Projection, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::TyKind;
use crate::passes::mir_build::{PTy, TyCx};
use crate::utils::diag::Diag;

/// The receiver `self` of a destructor.
const RECEIVER: Local = Local(1);

/// A move out of a field of a struct with an implicit destructor.
struct FieldMove {
    /// the struct and the field's index
    field: (DefId, u32),
    /// the source text of the struct value the field is moved out of, if it is written in the source (`g`, `a.b`)
    value: Option<String>,
    module: ModuleId,
    span: Span,
}

/// How an implicit destructor reads its receiver: the first read of each field (by index), and the first use of the
/// receiver as a whole (a link to it could reach every field).
#[derive(Default)]
struct ReceiverReads {
    fields: BTreeMap<u32, Span>,
    whole: Option<Span>,
}

/// One error per move out of a field that the implicit destructor of its struct reads (see the module documentation).
/// `bodies` are the lowered bodies with their modules.
pub(crate) fn moved_fields_read_by_destructors<'b>(
    tcx: &TyCx,
    bodies: impl IntoIterator<Item = (ModuleId, &'b Body)> + Clone,
) -> Vec<Diag> {
    let mut reads: BTreeMap<DefId, (ModuleId, ReceiverReads)> = BTreeMap::new();
    for (module, body) in bodies.clone() {
        if let Some(def) = tcx.destructor_owners().implicit_destructor_owner(body.owner) {
            reads.insert(def, (module, receiver_reads(body)));
        }
    }
    let mut reported = BTreeSet::new();
    let mut out = Vec::new();
    for (module, body) in bodies {
        for m in field_moves(tcx, module, body) {
            let Some((dtor_module, r)) = reads.get(&m.field.0) else { continue };
            let read = r.fields.get(&m.field.1).map(|s| (*s, false)).or(r.whole.map(|s| (s, true)));
            if let Some((at, whole)) = read
                && reported.insert((m.module, m.span.lo))
            {
                out.push(error(tcx, &m, *dtor_module, at, whole));
            }
        }
    }
    out
}

/// The error for the move `m` of a field that the destructor reads at `read` (in `dtor_module`; `whole`: it uses the
/// whole receiver there).
fn error(tcx: &TyCx, m: &FieldMove, dtor_module: ModuleId, read: Span, whole: bool) -> Diag {
    let (def, index) = m.field;
    let name = &tcx.program.def(def).name;
    let field = tcx.typed.structs.get(&def).and_then(|s| s.fields.get(index as usize));
    let fname = field.map(|f| f.name.clone()).unwrap_or_default();
    let msg = format!("cannot move the field `{fname}` out of a `{name}`: the destructor of `{name}` reads it");
    let at = match whole {
        true => format!("the destructor uses `self` as a whole here, which reaches `{fname}`"),
        false => format!("the destructor reads `self.{fname}` here"),
    };
    let d = Diag::error(m.module, m.span, msg)
        .label(dtor_module, read, at)
        .note(
            "the destructor also runs on values whose fields have been moved out, so a field it reads must never be \
             moved out",
        )
        .hint(format!(
            "do not read `{fname}` in the destructor, or declare the field optional (`?T`) and take its value (which \
             leaves `none`), or exchange the value with `replace` or `swap`"
        ))
        .hint(format!(
            "or unpack the whole value instead, which skips the destructor: `{}`",
            tcx.unpacking(def, m.value.as_deref().unwrap_or("value"))
        ));
    match field {
        Some(f) => {
            let decl = tcx.program.def(f.def);
            d.label(decl.module, decl.span, format!("`{name}.{fname}` is declared here"))
        }
        None => d,
    }
}

/// The moves of `body` out of a (part of a) field of a struct with an implicit destructor, except takes of optionals.
fn field_moves(tcx: &TyCx, module: ModuleId, body: &Body) -> Vec<FieldMove> {
    let receiver_of_destructor = tcx.destructor_owners().implicit_destructor_owner(body.owner).is_some();
    let mut out = Vec::new();
    for bb in &body.blocks {
        let stmts = bb.statements.iter().flat_map(|st| match &st.kind {
            StatementKind::Assign(_, rv) => rv.operands().into_iter().map(|o| (o, st.origin.span)).collect(),
            _ => vec![],
        });
        let term: Vec<(&Operand, Span)> = match &bb.terminator.kind {
            TerminatorKind::Call { args, .. } => args.iter().map(|o| (o, bb.terminator.origin.span)).collect(),
            _ => vec![],
        };
        for (o, span) in stmts.chain(term) {
            // moving the fields out of an unpacked value consumes it as a whole; moves out of the receiver of a
            // destructor are errors of their own (`moves`)
            let Operand::Move(p) = o else { continue };
            if body.unpacked.contains(&p.local) || (receiver_of_destructor && p.local == RECEIVER) {
                continue;
            }
            // taking an optional (or its payload) leaves `none`, which is available
            let taken = matches!(tcx.place_kind(&body.locals, p), Some(TyKind::Optional(_)))
                || matches!(p.projection.last(), Some(Projection::Payload));
            if p.global.is_some() || taken {
                continue;
            }
            let mut t = PTy::Ty(body.locals[p.local.0 as usize].ty);
            for (k, proj) in p.projection.iter().enumerate() {
                if let (Projection::Field(i), PTy::Ty(ty)) = (proj, t)
                    && let TyKind::Struct { def, .. } = tcx.kind(ty)
                    && tcx.typed.implicit_destructor(*def).is_some()
                {
                    let prefix = Place { local: p.local, projection: p.projection[..k].to_vec(), global: None };
                    let value = source_name(&tcx.place_desc(&body.locals, &prefix));
                    out.push(FieldMove { field: (*def, *i), value, module, span });
                }
                t = tcx.project_ty(t, proj);
            }
        }
    }
    out
}

/// `desc` if it names a place written in the source (a variable with fields), not a temporary.
fn source_name(desc: &str) -> Option<String> {
    let ident = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    desc.split('.').all(ident).then(|| desc.to_string())
}

/// The reads of the receiver in the body of an implicit destructor.
fn receiver_reads(body: &Body) -> ReceiverReads {
    let mut r = ReceiverReads::default();
    let mut note = |p: &Place, span: Span| {
        if p.local != RECEIVER || p.global.is_some() {
            return;
        }
        match p.projection.first() {
            None => {
                r.whole.get_or_insert(span);
            }
            Some(Projection::Field(i)) => {
                r.fields.entry(*i).or_insert(span);
            }
            Some(_) => {}
        }
    };
    for bb in &body.blocks {
        for st in &bb.statements {
            let used: Vec<&Place> = match &st.kind {
                StatementKind::Assign(dest, rv) => {
                    rv.operands().into_iter().filter_map(Operand::place).chain(rv.place()).chain([dest]).collect()
                }
                StatementKind::Drop(p) | StatementKind::SetNone(p) => vec![p],
                _ => vec![],
            };
            used.into_iter().for_each(|p| note(p, st.origin.span));
        }
        let used: Vec<&Place> = match &bb.terminator.kind {
            TerminatorKind::Call { args, destination, .. } => {
                args.iter().filter_map(Operand::place).chain([destination]).collect()
            }
            TerminatorKind::If { cond: o, .. } | TerminatorKind::Switch { value: o, .. } => {
                o.place().into_iter().collect()
            }
            _ => vec![],
        };
        used.into_iter().for_each(|p| note(p, bb.terminator.origin.span));
    }
    r
}
