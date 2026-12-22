//! The errors for uses of closures that specialization cannot remove (see [`super`]): each names the use, labels the
//! closure and the variable it captures, says why closures are restricted and how to fix the code. A closure with
//! too many captures has an error of its own ([`too_many_captures`]).

use super::{MAX_CAPTURES, MAX_DEPTH, MAX_INSTANCES, Origin};
use crate::datastructures::ir::hir::ExprKind;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::passes::resolver::Program;
use crate::utils::diag::Diag;
use crate::utils::items::item_path;

/// A use of a closure other than a call, a binding to an immutable local and passing it to a function that only
/// calls it or passes it on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Escape {
    /// returned from the function
    Returned,
    /// stored in a field, an array, a tuple, an optional or through an assignment
    Stored,
    /// the initializer of a `mut` variable
    MutVariable,
    /// linked (`&f`, also by a lambda that uses the variable in place) or assigned to
    Linked,
    /// the value of a block other than the function body
    BlockValue,
    /// a statement of its own
    Unused,
    /// passed to a function pointer
    UnknownCallee,
    /// passed to a function without a body (declared `extern`)
    External(DefId),
    /// a closure that moves a captured value, passed to the function
    MovingPassed(DefId),
    /// passed to the function wrapped in more than `MAX_DEPTH` closures
    TooDeep(DefId),
    /// passed to the function when the program has `MAX_INSTANCES` instances already
    TooManyInstances(DefId),
    /// used in a `thread::spawn` block that does not contain its binding
    Spawned,
    /// converted or used as an operand otherwise
    Value,
}

impl Escape {
    /// The use that an expression of kind `parent` makes of its operands.
    pub(super) fn of_parent(parent: &ExprKind) -> Escape {
        match parent {
            ExprKind::Return(_) => Escape::Returned,
            ExprKind::Link { .. } => Escape::Linked,
            ExprKind::Assign { .. }
            | ExprKind::StructInit { .. }
            | ExprKind::Tuple(_)
            | ExprKind::VariantInit { .. }
            | ExprKind::List(_)
            | ExprKind::Repeat { .. }
            | ExprKind::Some(_)
            | ExprKind::New(_) => Escape::Stored,
            _ => Escape::Value,
        }
    }

    /// The error for this use, at `span` of `module`, of the closure written at `origin`.
    pub(super) fn diag(self, program: &Program, module: ModuleId, span: Span, origin: &Origin) -> Diag {
        let (name, capture) = &origin.capture;
        let (what, hint) = self.texts(program);
        let mut d = Diag::error(module, span, format!("a closure cannot be {what}"))
            .label(origin.module, origin.span, "the closure is written here")
            .label(origin.module, *capture, format!("it captures `{name}` here"));
        for (m, at, callee) in &origin.passed {
            d = d.label(*m, *at, format!("the closure is passed to `{}` here", item_path(program, *callee)));
        }
        d.note(
                "a lambda that uses variables of the enclosing function is a closure: it takes them at every call, so \
                 it can only be called while they exist — called directly, or passed to a function that only calls it \
                 or passes it on (D169)",
            )
            .hint(hint)
    }

    /// What happens to the closure, and how to avoid it.
    fn texts(self, program: &Program) -> (String, String) {
        let pass_params = "pass the captured values as parameters of the lambda instead, then it captures nothing";
        let name = |f: DefId| item_path(program, f);
        match self {
            Escape::Returned => ("returned: it would outlive the variables it captures".into(), pass_params.into()),
            Escape::Stored => ("stored: it could be called after the variables it captures are gone".into(), pass_params.into()),
            Escape::MutVariable => (
                "stored in a `mut` variable: each call must know the closure statically".into(),
                "declare the variable without `mut` (`f := (..) => ..`), or use a lambda without captures".into(),
            ),
            Escape::Linked => (
                "linked or assigned: a link to the variable holding it could call it where its captures are unknown"
                    .into(),
                "call the closure or pass it on directly; to choose between functions, use lambdas without captures"
                    .into(),
            ),
            Escape::BlockValue => (
                "the value of a block or branch: each call must know the closure statically".into(),
                "bind the closure to a variable (`f := (..) => ..`) and call or pass that variable".into(),
            ),
            Escape::Unused => ("used as a statement".into(), "call it: `f(..)`, or remove it".into()),
            Escape::UnknownCallee => (
                "passed to a function pointer: the function called is not known, so it could keep the closure".into(),
                "call a named function, or " .to_string() + pass_params,
            ),
            Escape::External(f) => (
                format!("passed to `{}`, which has no oof body that could be checked", name(f)),
                pass_params.into(),
            ),
            Escape::MovingPassed(f) => (
                format!("passed to `{}`: it moves a captured value, and `{}` could call it twice", name(f), name(f)),
                "call the closure directly (once), or let it use the value by link instead of moving it".into(),
            ),
            Escape::TooDeep(f) => (
                format!(
                    "passed to `{}` here: it would be nested in more than {MAX_DEPTH} closures; a recursive function \
                     that wraps its function parameter in a new closure at every call needs an instance for every level",
                    name(f)
                ),
                "pass the function parameter itself on, and the extra values as further parameters".into(),
            ),
            Escape::TooManyInstances(f) => (
                format!(
                    "passed to `{}` here: the program would need more than {MAX_INSTANCES} instances of functions \
                     specialized for closures; recursive functions that wrap their function parameters in new \
                     closures multiply them",
                    name(f)
                ),
                "pass function parameters on unchanged, and the extra values as further parameters, or use lambdas \
                 without captures here"
                    .into(),
            ),
            Escape::Spawned => (
                "used in a `thread::spawn` block: the block runs on another thread while the variables it captures may change".into(),
                "write the lambda inside the block, so that the block captures the variables itself".into(),
            ),
            Escape::Value => ("used as a value here: it can only be called or passed to a function".into(), pass_params.into()),
        }
    }
}

/// A closure that captures one of the closures it uses.
pub(super) struct NestedCapture {
    /// the name of the variable holding the nested closure
    pub(super) name: String,
    /// the use of the variable in the lambda
    pub(super) span: Span,
    /// the number of values it captures
    pub(super) size: usize,
}

/// The error for the closure written at `span` of `module`, which would have `size` captures (more than
/// [`MAX_CAPTURES`]), most of them those of the closures `nested` it uses.
pub(super) fn too_many_captures(module: ModuleId, span: Span, size: usize, nested: &[NestedCapture]) -> Diag {
    let mut d = Diag::error(
        module,
        span,
        format!("this closure would take {size} captured values, more than the {MAX_CAPTURES} a closure may take"),
    )
    .label(module, span, "the closure is written here");
    for n in nested {
        let text = format!("it uses the closure `{}`, which takes {} captured values", n.name, n.size);
        d = d.label(module, n.span, text);
    }
    d.note(
        "a closure takes the values it captures at every call, also those of the closures it uses: a closure that uses \
         several closures, which each use several others, takes exponentially many values in the nesting (D169)",
    )
    .hint(
        "use fewer closures in this lambda, or turn the nested lambdas into named functions that take the values they \
         need as parameters",
    )
}
