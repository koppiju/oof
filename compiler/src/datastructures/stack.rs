//! Stack use of a program: what hybrid borrow checking decides about it on the MIR ([`StackPlan`],
//! `passes::hbc::stack`) and the bounds computed on the generated code ([`StackUse`],
//! `passes::codegen::stack_usage`); book: `hbc/stack.md`.

use std::collections::BTreeSet;

use serde::Serialize;

use crate::datastructures::ir::mir::{Place, Projection};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;

/// The report id of the stack check of a function (a function has at most one).
pub const STACK_CHECK_ID: &str = "P0001";

/// What hybrid borrow checking decides about the stack use of a program.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct StackPlan {
    /// the functions that check the stack when they are entered, by definition order
    pub checks: Vec<StackCheck>,
    /// the recursive functions whose depth is proven bounded
    pub bounded: Vec<BoundedRecursion>,
    /// the recursions whose depth a measure bounds by the input: checked once, at the calls that enter them
    pub measured: Vec<MeasuredRecursion>,
    /// the functions a call through a function pointer that stayed in the program may reach
    pub pointer_targets: BTreeSet<DefId>,
    /// the functions started as contexts (each runs on a stack of its own)
    pub contexts: BTreeSet<DefId>,
    /// the checks if no recursion counts as bounded: one at the head of every cycle of calls
    /// ([`StackPlan::forget_depths`])
    pub checks_of_all_cycles: Vec<StackCheck>,
}

/// A residual stack check: `func` is the head of a cycle of the call graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StackCheck {
    pub func: DefId,
    /// the function in the source
    pub span: Span,
    /// a cycle through `func`: the functions called in turn, starting with `func` (which the last one calls again)
    pub cycle: Vec<DefId>,
    /// the calls of the cycle: `calls[i]` is the call of the next function of the cycle in `cycle[i]`
    pub calls: Vec<CycleCall>,
    /// whether a call of the cycle goes through a function pointer with unknown targets
    pub through_pointer: bool,
    /// the measure that bounds the depth of the recursion, if the check stays only because the build knows no frame
    /// sizes to turn the depth into bytes ([`StackPlan::forget_depths`])
    pub depth_without_frames: Option<String>,
}

/// A call of a cycle of the call graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CycleCall {
    /// the function the call is in
    pub caller: DefId,
    /// where: the call, or the statement that destroys the value
    pub span: Span,
    /// `Some(t)`: no call in the source, but the destruction of a value that contains a value of the struct or
    /// enum `t`, which runs the destructor of `t`
    pub destroys: Option<DefId>,
}

/// A recursion with a proven depth: functions that call each other (or one function that calls itself) with a
/// measure that shrinks on every cycle of calls and has a known bound.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundedRecursion {
    /// the functions of the recursion, by definition order
    pub funcs: Vec<DefId>,
    /// the measure as written in the source: a parameter (`fuel`), or a cursor (`ts.tokens.len - ts.pointer`)
    pub measure: String,
    /// the largest number of nested *rounds*: in each round every function of `funcs` has at most one activation
    /// (for one function, the largest number of its nested activations)
    pub depth: u64,
}

/// A recursion whose depth a cursor measure bounds, with no bound known when the program is built
/// (`passes::hbc::stack::measure`): its functions check nothing; every call that enters it from outside checks once
/// that the stack holds as many rounds of its functions as the measure allows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MeasuredRecursion {
    /// the functions of the recursion, by definition order
    pub funcs: Vec<DefId>,
    /// the measure as written in the source (`ts.tokens.len - ts.pointer`)
    pub measure: String,
    /// the rounds that preconditions bound the depth to, if they do: more than a proven depth may have
    pub bound: Option<u64>,
    /// the calls that enter the recursion, by caller and block
    pub entries: Vec<NeedCheck>,
}

/// The stack check before a call that enters a [`MeasuredRecursion`]: at most `seq.len - pos + 1` rounds of the
/// recursion's functions run (one round if `pos > seq.len`), for the position and the sequence behind the link
/// argument `arg`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NeedCheck {
    pub caller: DefId,
    /// the block whose terminator is the call
    pub block: u32,
    /// the called function
    pub callee: DefId,
    /// the call in the source
    pub span: Span,
    /// the argument holding the link to the struct of the cursor
    pub arg: usize,
    /// the fields from the struct to the position
    pub pos: Vec<u32>,
    /// the fields from the struct to the sequence
    pub seq: Vec<u32>,
    /// the report id of the check in its caller (`P0002` if the caller also checks the stack when it is entered)
    pub id: String,
}

impl NeedCheck {
    /// The position behind the link argument `link` of the call.
    pub fn pos_place(&self, link: &Place) -> Place {
        fields_behind(link, &self.pos)
    }

    /// The sequence behind the link argument `link` of the call.
    pub fn seq_place(&self, link: &Place) -> Place {
        fields_behind(link, &self.seq)
    }
}

/// `(*link).f.g..` for the field path `fields`.
fn fields_behind(link: &Place, fields: &[u32]) -> Place {
    link.project(Projection::Deref).project_all(&fields.iter().map(|f| Projection::Field(*f)).collect::<Vec<_>>())
}

/// The report id of the stack check number `n` (from 1) of a function: its own check (if it has one) comes first,
/// then those before calls that enter measured recursions.
pub fn stack_check_id(n: usize) -> String {
    format!("P{n:04}")
}

impl StackPlan {
    /// The checks before calls that enter measured recursions, each with the index of its recursion.
    pub fn need_checks(&self) -> impl Iterator<Item = (usize, &NeedCheck)> {
        self.measured.iter().enumerate().flat_map(|(k, m)| m.entries.iter().map(move |e| (k, e)))
    }

    /// The stack checks that the depths of the bounded and measured recursions leave out: the heads of cycles of
    /// calls that check the stack without a depth bound ([`StackPlan::forget_depths`]) but not with one. Those proofs
    /// hold only for a build whose C compiler reports frame sizes.
    pub fn checks_left_out_by_depths(&self) -> usize {
        let kept: BTreeSet<DefId> = self.checks.iter().map(|c| c.func).collect();
        self.checks_of_all_cycles.iter().filter(|c| !kept.contains(&c.func)).count()
    }

    /// Drops the depths of the bounded and measured recursions, for a build whose C compiler reports no frame sizes:
    /// a depth bounds the stack of a recursion only together with the sizes of its frames, so every cycle of calls
    /// checks the stack again at its head, like a recursion without a bound. Each such check names the measure.
    pub fn forget_depths(&mut self) {
        let bounded = std::mem::take(&mut self.bounded).into_iter().map(|b| (b.funcs, b.measure));
        let measured = std::mem::take(&mut self.measured).into_iter().map(|m| (m.funcs, m.measure));
        let depths: Vec<(Vec<DefId>, String)> = bounded.chain(measured).collect();
        self.checks = std::mem::take(&mut self.checks_of_all_cycles);
        for check in &mut self.checks {
            let recursion = depths.iter().find(|(funcs, _)| funcs.contains(&check.func));
            check.depth_without_frames = recursion.map(|(_, measure)| measure.clone());
        }
    }
}

/// The stack bounds of a built program, in bytes of the target the program was built for.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct StackUse {
    /// one bound per entry point: `main` first, then the contexts
    pub entries: Vec<EntryStack>,
    /// what must remain below the frame of a function whose stack check passes: the largest need of the code
    /// between two checks (`None`: the program has no stack check, or the need is not bounded)
    pub reserve: Option<u64>,
    /// the allowance for each call of a function whose frames the compiler does not know (the C library, `extern`
    /// functions); part of the bounds
    pub external: u64,
    /// the budget of the checks before the calls that enter each recursion bounded by the input (by its index in the
    /// stack plan): bytes per round of the recursion, bytes once (`None`: no budget is known, the default holds)
    pub budgets: Vec<Option<[u64; 2]>>,
}

/// The stack bound of one entry point.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EntryStack {
    /// `main`, or the path of the function a context was lifted from
    pub entry: String,
    /// the stack the entry point needs — up to its stack checks, if it reaches any (`None`: not bounded)
    pub bytes: Option<u64>,
    /// whether the entry point reaches a stack check: its whole need then depends on the depth of a recursion,
    /// and the checks keep it inside the stack
    pub checked: bool,
    /// why there is no bound
    pub unbounded: Option<String>,
}

impl StackUse {
    /// Whether every entry point has a bound that depends on no stack check: the stack use is proven.
    pub fn proven(&self) -> bool {
        self.entries.iter().all(|e| e.bytes.is_some() && !e.checked)
    }
}
