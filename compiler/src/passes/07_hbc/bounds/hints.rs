//! What a residual bounds check lacks, as a change to the program (D87). The classes are those of the census of the
//! residual bounds checks: an index that is a parameter (a precondition proves it), an index below a bound that is
//! not tied to the length (iterate over the length, or test the bound), the same index expression computed twice
//! (bind it once), and an index read from data (test it, or use `get`). A remedy is given only where the facts at
//! the check show the cause; otherwise the report gives the generic advice of the kind.

use std::collections::HashMap;

use super::order::Order;
use super::{Bounds, Fact, State, Val};
use crate::datastructures::instrumentation::{Insertion, Remedy};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::hir::Intrinsic;
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Place, Projection, Rvalue, StatementKind, TerminatorKind,
};
use crate::passes::mir_build::successors;
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::versioning::assigned_locals;
use crate::utils::items::item_path;

/// How a local of the body gets its value: its one definition, if it has exactly one.
#[derive(Clone)]
enum Def {
    Rvalue(Rvalue),
    /// the destination of a call
    Call,
}

/// The facts the remedies are computed from: the body's definitions and the order facts at the check.
pub(super) struct Hints<'b, 'r> {
    bounds: &'b Bounds<'r>,
    /// the definition of each local assigned exactly once
    defs: HashMap<Local, Def>,
    /// how many times each local is assigned as a whole
    assignments: Vec<usize>,
}

impl<'b, 'r> Hints<'b, 'r> {
    pub(super) fn new(bounds: &'b Bounds<'r>) -> Hints<'b, 'r> {
        let body = bounds.body;
        let mut assignments = vec![0; body.locals.len()];
        let mut defs = HashMap::new();
        for bb in &body.blocks {
            for l in assigned_locals(bb) {
                assignments[l.0 as usize] += 1;
            }
            for st in &bb.statements {
                if let StatementKind::Assign(dest, rv) = &st.kind
                    && let Some(l) = dest.whole_local()
                {
                    defs.insert(l, Def::Rvalue(rv.clone()));
                }
            }
            if let TerminatorKind::Call { destination, .. } = &bb.terminator.kind
                && let Some(l) = destination.whole_local()
            {
                defs.insert(l, Def::Call);
            }
        }
        defs.retain(|l, _| assignments[l.0 as usize] == 1);
        Hints { bounds, defs, assignments }
    }

    /// The change that proves the check `index < len` at a point with the facts `s`, if the facts show what is
    /// missing.
    /// `block`: the block of the check.
    pub(super) fn remedy(&self, s: &State, block: usize, index: &Val, len: &Val) -> Option<Remedy> {
        let order = Order::new(s);
        let array = order.sequence_of(len).and_then(|p| self.source_place(p))?;
        if let Some(c) = order.constant_of(index) {
            return Some(self.data(&c.to_string(), &array));
        }
        let Val::L(i) = index else { return None };
        self.parameter(&order, index, &array)
            .or_else(|| self.repeated(s, &order, *i, len))
            .or_else(|| {
                let lost = self.length_lost_in_loop(block, &array.place);
                self.bound(&order, index, &array).filter(|_| !lost)
            })
            .or_else(|| self.data_index(&order, *i, &array))
    }

    /// The index is (a copy of) a parameter that the body never assigns, and the array is reached from a parameter:
    /// the precondition `p < a.len` on the parameter proves the check.
    fn parameter(&self, order: &Order, index: &Val, array: &SourcePlace) -> Option<Remedy> {
        array.from_parameter.then_some(())?;
        let p = self.unchanged_parameters().find(|p| order.equal(&Val::L(*p), index))?;
        self.precondition(p, &format!("{} < {}.len", self.name(p)?, array.text))
    }

    /// The index is known to be below a named value `n` that is not known to be at most the length: a precondition
    /// `n <= a.len` (if `n` is an unchanged parameter), or iterating over the length / testing the bound.
    fn bound(&self, order: &Order, index: &Val, array: &SourcePlace) -> Option<Remedy> {
        let named = |l: &Local| self.name(*l).is_some() && !order.equal(&Val::L(*l), index);
        let below = |l: &Local| order.holds(index, &Val::L(*l), true);
        if array.from_parameter
            && let Some(n) = self.unchanged_parameters().filter(named).find(below)
        {
            return self.precondition(n, &format!("{} <= {}.len", self.name(n)?, array.text));
        }
        let locals = (1..self.bounds.body.locals.len()).map(|l| Local(l as u32));
        let n = locals.filter(named).find(below)?;
        let (n, a) = (self.name(n)?, &array.text);
        Some(advice(format!(
            "the index is below `{n}`, which is not known to be at most `{a}.len`: iterate with `for i in 0..{a}.len`, \
             or test `{n} <= {a}.len` before the index is used."
        )))
    }

    /// Whether the length of `array` may change in a loop around `block`: it is volatile, and a block on a cycle
    /// through `block` calls code the analysis does not see, resizes an array or writes something that may hold a
    /// length through a link. A test of the bound before the loop would not reach the check then.
    fn length_lost_in_loop(&self, block: usize, array: &Place) -> bool {
        let lengths = &self.bounds.lengths;
        if !lengths.volatile(array) {
            return false;
        }
        let body = self.bounds.body;
        let around = blocks_on_cycles_through(body, block);
        around.into_iter().any(|b| {
            let bb = &body.blocks[b];
            let call = match &bb.terminator.kind {
                TerminatorKind::Call { callee, .. } => !matches!(
                    callee,
                    Callee::Intrinsic { kind: Intrinsic::Println | Intrinsic::Print | Intrinsic::Len, .. }
                ),
                _ => false,
            };
            let write = bb.statements.iter().any(|st| match &st.kind {
                StatementKind::Assign(dest, _) => lengths.through_pointer(dest) && lengths.write_may_resize(dest),
                _ => false,
            });
            call || write
        })
    }

    /// The index is computed by the same expression from the same values as the index of a bounds check that passed
    /// earlier (the facts relate the two only through a variable): binding the expression once proves the check.
    fn repeated(&self, s: &State, order: &Order, i: Local, len: &Val) -> Option<Remedy> {
        let Some(Def::Rvalue(rv)) = self.defs.get(&i) else { return None };
        if !matches!(rv, Rvalue::Cast(..) | Rvalue::Binary(..)) || !rv.operands().iter().all(|o| self.stable(o)) {
            return None;
        }
        let checked_before = s.iter().any(|f| match f {
            Fact::Checked { index: Val::L(t), len: n, .. } => {
                *t != i && order.equal(n, len) && matches!(self.defs.get(t), Some(Def::Rvalue(r)) if r == rv)
            }
            _ => false,
        });
        checked_before.then_some(())?;
        let expr = self.text_of(i)?;
        Some(advice(format!(
            "bind `{expr}` to a variable once and index with it: the earlier bounds check of the same index then \
             covers this one."
        )))
    }

    /// The index is read from memory (a field, an element, a link) or returned by a call: test it against the length
    /// before indexing, or use `get`.
    fn data_index(&self, order: &Order, i: Local, array: &SourcePlace) -> Option<Remedy> {
        let root = self.root_definition(i)?;
        let from_data = match root {
            Def::Call => true,
            Def::Rvalue(Rvalue::Use(Operand::Copy(p) | Operand::Move(p))) => !p.projection.is_empty(),
            Def::Rvalue(Rvalue::Binary(BinOp::Rem, ..)) => true,
            Def::Rvalue(_) => false,
        };
        from_data.then_some(())?;
        let named = (1..self.bounds.body.locals.len())
            .map(|l| Local(l as u32))
            .find(|l| self.name(*l).is_some() && order.equal(&Val::L(*l), &Val::L(i)));
        let text = match named {
            Some(l) => self.name(l)?,
            None => self.text_of(i)?,
        };
        Some(self.data(&text, array))
    }

    /// The remedy for an index the program reads or computes: a test, or `get`.
    fn data(&self, index: &str, array: &SourcePlace) -> Remedy {
        let a = &array.text;
        let plain = index.chars().all(|c| c.is_alphanumeric() || c == '_');
        if plain {
            return advice(format!(
                "test `{index} < {a}.len` before indexing (`if {index} < {a}.len {{ .. }}`), or use \
                 `{a}.get({index})`, which returns `none` instead of panicking."
            ));
        }
        // the compiler follows tests of variables: a test of a field or of an expression says nothing about a later
        // read or computation of it (a write through a link may change a field in between)
        advice(format!(
            "read `{index}` into a variable, then test it before indexing (`k := {index}`, \
             `if k < {a}.len {{ .. {a}[k] .. }}`), or use `{a}.get({index})`, which returns `none` instead of panicking."
        ))
    }

    /// The precondition `cond` on the parameter `p`, with the quick fix that writes it if `p` has no precondition yet;
    /// `None` if `p` has it already (the fact is lost on the way to the check, which a precondition does not change).
    fn precondition(&self, p: Local, cond: &str) -> Option<Remedy> {
        let name = self.name(p).unwrap_or_default();
        let function = item_path(self.bounds.rel.tcx.program, self.bounds.body.owner);
        let hint = format!(
            "add the precondition `{cond}` to the parameter `{name}` of `{function}`; the callers then show it where \
             they call `{function}`."
        );
        let decl = self.bounds.body.local(p);
        let source = self.source();
        let rest = source.get(decl.span.hi..).unwrap_or_default();
        let has_condition = rest.trim_start().starts_with(':');
        let condition = rest.split([',', ')']).next().unwrap_or_default();
        if has_condition && condition.contains(cond) {
            return None;
        }
        let insertion = (!has_condition && source.get(decl.span.lo..decl.span.hi) == Some(name.as_str())).then(|| {
            Insertion { title: format!("add the precondition `{cond}`"), at: decl.span.hi, text: format!(": {cond}") }
        });
        Some(Remedy { hint, insertion })
    }

    /// The parameters the body never assigns.
    fn unchanged_parameters(&self) -> impl Iterator<Item = Local> + '_ {
        self.bounds.body.args().filter(|p| self.assignments[p.0 as usize] == 0 && self.is_unsigned(*p))
    }

    /// Whether the operand has the same value wherever the body reads it: a constant, or a local assigned at most
    /// once (a parameter that is never assigned, or a temporary).
    fn stable(&self, o: &Operand) -> bool {
        match o {
            Operand::Const(_) => true,
            Operand::Copy(p) | Operand::Move(p) => p.whole_local().is_some_and(|l| self.assignments[l.0 as usize] <= 1),
        }
    }

    /// The definition a value comes from, through copies and casts of locals defined once.
    fn root_definition(&self, mut l: Local) -> Option<Def> {
        for _ in 0..16 {
            let def = self.defs.get(&l)?;
            match def {
                Def::Rvalue(Rvalue::Use(o) | Rvalue::Cast(o, _))
                    if let Some(next) = o.place().and_then(Place::whole_local) =>
                {
                    l = next
                }
                _ => return Some(def.clone()),
            }
        }
        None
    }

    /// The source text of the expression a temporary is defined by (`first as usize`).
    fn text_of(&self, l: Local) -> Option<String> {
        let body = self.bounds.body;
        let span = body.blocks.iter().flat_map(|bb| &bb.statements).find_map(|st| match &st.kind {
            StatementKind::Assign(dest, _) if dest.whole_local() == Some(l) => Some(st.origin.span),
            _ => None,
        })?;
        let text = self.source().get(span.lo..span.hi)?.split_whitespace().collect::<Vec<_>>().join(" ");
        (!text.is_empty() && !text.contains('\n') && text.len() <= 60).then_some(text)
    }

    /// The array place as it is written in the source (`verts`, `this.toks`), and whether it is reached from a
    /// parameter; `None` for places of temporaries and places with indices.
    fn source_place(&self, p: &Place) -> Option<SourcePlace> {
        let body = self.bounds.body;
        if p.global.is_some() || p.projection.iter().any(|x| !matches!(x, Projection::Field(_) | Projection::Deref)) {
            return None;
        }
        self.name(p.local)?;
        let text = self.bounds.rel.tcx.place_desc(&body.locals, p);
        let text = text.strip_prefix('*').unwrap_or(&text).to_string();
        let from_parameter = body.args().any(|a| a == p.local) && self.assignments[p.local.0 as usize] == 0;
        Some(SourcePlace { place: p.clone(), text, from_parameter })
    }

    fn name(&self, l: Local) -> Option<String> {
        self.bounds.body.local(l).name.clone()
    }

    fn is_unsigned(&self, l: Local) -> bool {
        matches!(self.bounds.rel.kind(self.bounds.body.local(l).ty), TyKind::Int(i) if !i.is_signed())
    }

    /// The source of the module of the body.
    fn source(&self) -> &str {
        let tcx = self.bounds.rel.tcx;
        &tcx.program.module(tcx.def_module(self.bounds.body.owner)).source
    }
}

/// The blocks that lie on a cycle of the control-flow graph through `block` (none if it is in no loop).
fn blocks_on_cycles_through(body: &Body, block: usize) -> Vec<usize> {
    let reach = |from: usize| {
        let mut seen = vec![false; body.blocks.len()];
        let next = |b: usize| successors(&body.blocks[b].terminator.kind).into_iter().map(|s| s.0 as usize);
        let mut work: Vec<usize> = next(from).collect();
        while let Some(b) = work.pop() {
            if !std::mem::replace(&mut seen[b], true) {
                work.extend(next(b));
            }
        }
        seen
    };
    let from_block = reach(block);
    (0..body.blocks.len()).filter(|&b| from_block[b] && reach(b)[block]).collect()
}

/// An array as written in the source.
struct SourcePlace {
    /// the place of the array
    place: Place,
    text: String,
    /// the place is a parameter or reached through one, and the body never assigns the parameter
    from_parameter: bool,
}

/// A remedy that is advice only (no single insertion makes it).
fn advice(hint: String) -> Remedy {
    Remedy { hint, insertion: None }
}
