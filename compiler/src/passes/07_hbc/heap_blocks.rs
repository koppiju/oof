//! Blocks of `sal.heap` need the metadata table (book: `unsafe.md`, "Values in raw memory").
//!
//! The links into a block are counted beside its memory. With `--metadata=header`, a root has its count in front of it, but
//! a link made from a raw pointer cannot find it there: the block would be freed while links lead into it. So a program
//! that uses its functions is an error in this mode. The standard library itself uses no such blocks.

use crate::datastructures::ir::mir::{Body, Callee, Const, Operand, StatementKind, TerminatorKind};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::fx_hash::FxHashMap;
use crate::utils::items::def_module;

/// The module whose blocks these are.
const HEAP: &str = "sal.heap";

/// The error for a program without the metadata table whose `bodies` use functions of `sal.heap`: at the first use, with
/// the others.
pub fn blocks_without_table(program: &Program, bodies: &FxHashMap<DefId, Body>) -> Option<Diag> {
    let of_heap = |f: DefId| program.module(def_module(program, f)).name == HEAP;
    let mut uses: Vec<(ModuleId, Span)> = Vec::new();
    for (f, body) in bodies.iter().filter(|(f, _)| !of_heap(**f)) {
        let spans = functions_used(body).into_iter().filter(|(used, _)| of_heap(*used)).map(|(_, span)| span);
        uses.extend(spans.map(|span| (def_module(program, *f), span)));
    }
    uses.sort_by_key(|(module, span)| (*module, span.lo, span.hi));
    // (the instances of a generic function are at the same places)
    uses.dedup();
    let ((module, span), others) = uses.split_first()?;
    let error = Diag::error(*module, *span, "blocks of `sal.heap` need the metadata table");
    let error = others.iter().fold(error, |d, (module, span)| d.label(*module, *span, "a block is used here, too"));
    Some(
        error
            .note("the compiler counts the links into a block in this table, so that the block is not freed while one is left")
            .note("with `--metadata=header`, there is no table")
            .hint(
                "remove the option `--metadata=header`, or `metadata = \"header\"` from `poof.toml`: the table is the \
                 default",
            ),
    )
}

/// The functions that `body` calls or takes as values, with the places.
fn functions_used(body: &Body) -> Vec<(DefId, Span)> {
    let value = |operand: &Operand| match operand {
        Operand::Const(Const::Fn(f)) => Some(*f),
        _ => None,
    };
    let mut out = Vec::new();
    for block in &body.blocks {
        for statement in &block.statements {
            if let StatementKind::Assign(_, rv) = &statement.kind {
                let taken = rv.operands().into_iter().filter_map(value);
                out.extend(taken.map(|f| (f, statement.origin.span)));
            }
        }
        if let TerminatorKind::Call { callee, args, .. } = &block.terminator.kind {
            let called = if let Callee::Fn(f) = callee { Some(*f) } else { None };
            let span = block.terminator.origin.span;
            out.extend(called.into_iter().chain(args.iter().filter_map(value)).map(|f| (f, span)));
        }
    }
    out
}
