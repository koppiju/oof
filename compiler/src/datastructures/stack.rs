//! Stack use of a program: what hybrid borrow checking decides about it on the MIR ([`StackPlan`],
//! `passes::hbc::stack`) and the bounds computed on the generated code ([`StackUse`],
//! `passes::codegen::stack_usage`); book: `hbc/stack.md`.

use std::collections::BTreeSet;

use serde::Serialize;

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
    /// the functions a call through a function pointer that stayed in the program may reach
    pub pointer_targets: BTreeSet<DefId>,
    /// the functions started as contexts (each runs on a stack of its own)
    pub contexts: BTreeSet<DefId>,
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
