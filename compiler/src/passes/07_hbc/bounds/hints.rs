//! What a residual bounds check lacks, as a change to the program (D87), where no precondition proves it
//! ([`super::preconditions`]). The classes are those of the census of the residual bounds checks: an index below a
//! bound that is not tied to the length (iterate over the length, or test the bound), the same index expression
//! computed twice (bind it once), and an index read from data (test it, or use `get`). Advice is given only where the
//! facts at the check show the cause, with why the check is not proven in that case; otherwise the report gives the
//! generic advice of the kind.

use std::collections::HashMap;

use super::order::Order;
use super::preconditions::more_than;
use super::{Bounds, Fact, State, Val};
use crate::datastructures::instrumentation::Remedy;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Body, Callee, Local, Operand, Place, Rvalue, StatementKind, TerminatorKind};
use crate::datastructures::types::def::DefId;
use crate::passes::mir_build::successors;
use crate::passes::hbc::preconditions::{Advice, place_text};
use crate::passes::hbc::versioning::assigned_locals;
use crate::utils::items::item_path;

/// What changes the length of an array in a loop.
#[derive(Clone, Copy)]
enum LengthChange {
    /// a call of the function, or of code the compiler does not see (`None`: a function pointer, a context, ..)
    Call(Option<DefId>),
    /// a write through a link
    ThroughLink,
    /// a write to elements of a growable array in a local that links from elsewhere may lead to
    LinkedElements,
}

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

    /// Why the check `index < len` at a point with the facts `s` is not proven and the change that proves it, if
    /// the facts show what is missing. `block`: the block of the check.
    pub(super) fn advice(&self, s: &State, block: usize, index: &Val, len: &Val) -> Option<Advice> {
        let order = self.bounds.order(s);
        let array = order.sequence_of(len).and_then(|p| self.source_place(p))?;
        if let Some(c) = order.constant_of(index) {
            let why = format!("the index is {c}, and nothing shows that `{}` {}", array.text, more_than(c));
            return Some(Advice { why, remedy: self.data(&c.to_string(), &array), alternative: None, condition: None });
        }
        let Val::L(i) = index else { return None };
        let change = self.length_change_in_loop(block, &array.place);
        self.repeated(s, &order, *i, len)
            .or_else(|| self.bound(&order, index, &array).filter(|_| change.is_none()))
            .or_else(|| self.data_index(&order, *i, &array))
            .or_else(|| Some(self.changed_in_loop(change?, &array)))
    }

    /// The length of `array` is tested by the loop around the check, but `change` in the loop may change it: the
    /// remedy keeps such operations out of the loop (a `for x in a` that the program already writes would not help).
    fn changed_in_loop(&self, change: LengthChange, array: &SourcePlace) -> Advice {
        let a = &array.text;
        let what = match change {
            LengthChange::Call(Some(f)) => format!("the loop calls `{}`", item_path(self.bounds.rel.tcx.program, f)),
            LengthChange::Call(None) => "the loop calls code the compiler does not see".to_string(),
            LengthChange::ThroughLink => "the loop writes through a link".to_string(),
            LengthChange::LinkedElements => "the loop writes elements that links may lead to".to_string(),
        };
        Advice {
            why: format!(
                "{what}, which may change the length of `{a}` (it may resize or replace arrays of its type that it \
                 reaches through links), so the length known before does not hold at the access"
            ),
            remedy: advice(format!(
                "keep calls that resize or replace arrays of the type of `{a}` out of the loop, or index a slice of \
                 `{a}` taken before the loop: no call changes the length of a slice."
            )),
            alternative: None,
            condition: None,
        }
    }

    /// The index is known to be below a named local `n` that is not known to be at most the length: iterate over the
    /// length, or test the bound. (A parameter `n` is a precondition: [`super::preconditions`].)
    fn bound(&self, order: &Order, index: &Val, array: &SourcePlace) -> Option<Advice> {
        let named = |l: &Local| self.name(*l).is_some() && !order.equal(&Val::L(*l), index);
        let below = |l: &Local| order.holds(index, &Val::L(*l), true);
        let locals = (1..self.bounds.body.locals.len()).map(|l| Local(l as u32));
        let n = locals.filter(named).find(below)?;
        let (n, a) = (self.name(n)?, &array.text);
        Some(Advice {
            why: format!("the index is below `{n}`, which is not known to be at most `{a}.len`"),
            remedy: advice(format!(
                "iterate with `for i in 0..{a}.len`, or test `{n} <= {a}.len` before the index is used."
            )),
            alternative: None,
            condition: None,
        })
    }

    /// What may change the length of `array` in a loop around `block`, if anything: the length is volatile, and a
    /// block on a cycle through `block` calls code that may resize arrays, or writes something that may hold a length
    /// where links may lead to. A test of the bound before the loop would not reach the check then.
    fn length_change_in_loop(&self, block: usize, array: &Place) -> Option<LengthChange> {
        let lengths = &self.bounds.lengths;
        if !lengths.volatile(array) {
            return None;
        }
        let body = self.bounds.body;
        let around = blocks_on_cycles_through(body, block);
        around.into_iter().find_map(|b| {
            let bb = &body.blocks[b];
            let write = bb.statements.iter().find_map(|st| match &st.kind {
                StatementKind::Assign(dest, _) if lengths.may_be_linked(dest) && lengths.write_may_resize(dest) => {
                    Some(match lengths.through_pointer(dest) {
                        true => LengthChange::ThroughLink,
                        false => LengthChange::LinkedElements,
                    })
                }
                _ => None,
            });
            match &bb.terminator.kind {
                TerminatorKind::Call { callee, .. }
                    if !callee.keeps_facts() && !lengths.survives_call(callee, array) =>
                {
                    let f = match callee {
                        Callee::Fn(f) => Some(*f),
                        _ => None,
                    };
                    Some(LengthChange::Call(f))
                }
                _ => write,
            }
        })
    }

    /// The index is computed by the same expression from the same values as the index of a bounds check that passed
    /// earlier (the facts relate the two only through a variable): binding the expression once proves the check.
    fn repeated(&self, s: &State, order: &Order, i: Local, len: &Val) -> Option<Advice> {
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
        Some(Advice {
            why: format!(
                "`{expr}` is computed again here, and the compiler does not see that it equals the index checked \
                 before"
            ),
            remedy: advice(format!(
                "bind `{expr}` to a variable once and index with it: the earlier bounds check of the same index then \
                 covers this one."
            )),
            alternative: None,
            condition: None,
        })
    }

    /// The index is read from memory (a field, an element, a link) or returned by a call: test it against the length
    /// before indexing, or use `get`.
    fn data_index(&self, order: &Order, i: Local, array: &SourcePlace) -> Option<Advice> {
        let root = self.root_definition(i)?;
        let from_data = match &root {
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
        let source = match root {
            Def::Call => "returned by a call",
            Def::Rvalue(Rvalue::Binary(BinOp::Rem, ..)) => "a remainder",
            Def::Rvalue(_) => "read from memory",
        };
        let why = format!("the index `{text}` is {source}, and nothing compares it with `{}.len`", array.text);
        Some(Advice { why, remedy: self.data(&text, array), alternative: None, condition: None })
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

    /// The array place as it is written in the source (`verts`, `this.toks`, also the sequence a loop holds); `None` for
    /// places of other temporaries and places with indices.
    fn source_place(&self, p: &Place) -> Option<SourcePlace> {
        let (rel, body) = (self.bounds.rel, self.bounds.body);
        let text = place_text(rel, body, p).or_else(|| rel.tcx.sequence_ref(body, p))?;
        Some(SourcePlace { place: p.clone(), text })
    }

    fn name(&self, l: Local) -> Option<String> {
        self.bounds.body.local(l).name.clone()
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
        let next = |b: usize| successors(&body.blocks[b].terminator.kind).map(|s| s.0 as usize);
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
}

/// A remedy that is advice only (no single insertion makes it).
fn advice(hint: String) -> Remedy {
    Remedy { hint, insertion: None }
}
