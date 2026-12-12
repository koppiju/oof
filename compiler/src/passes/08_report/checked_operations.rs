//! The integer operations and slices whose checks remain, as notes for editors (preview). Their checks are no
//! instrumentation sites, so the instrumentation report does not list them: an overflow of `+`, `-`, `*` or of the
//! negation of a signed integer, a division or remainder by zero (or `MIN / -1`), a shift by an amount out of range
//! and the bounds of a slice `a[lo..hi]`. They are the operations of the panic sites (`--report=panics`, D170) that
//! hybrid borrow checking did not prove ([`super::capabilities::sites`]), so the same operations are shown, with the
//! missing precondition of D242 where there is one. The functions of the library are left out: their files get no
//! diagnostics in the editor.

use super::capabilities::sites::{CheckedOperation, OperationCheck, Site, Sites};
use super::quick_fix;
use super::wording::how_to_remove;
use crate::datastructures::instrumentation::InstrTable;
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Body, Rvalue, StatementKind};
use crate::datastructures::stack::StackPlan;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{IntTy, TyKind};
use crate::passes::hbc::preconditions::arithmetic::quoted_operation;
use crate::passes::hbc::preconditions::place_text;
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Severity};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::{def_module, item_path};

/// The notes of the operations whose checks remain, by kind: editors show the arithmetic ones less prominently.
#[derive(Debug, Default)]
pub struct Notes {
    /// overflows, divisions, shifts and negations: usually harmless, and often intended to panic
    pub arithmetic: Vec<Diag>,
    /// the bounds of slices, which guard memory accesses like the bounds checks of the instrumentation report
    pub slices: Vec<Diag>,
}

/// One note per integer operation or slice of the program's own functions whose check remains in the final
/// `bodies` (after hybrid borrow checking, which classified `table` and planned the stack checks `stack`): what is
/// checked, why the compiler could not prove it and how to make it static. The instances of a generic function
/// share their notes.
pub fn notes(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    table: &InstrTable,
    stack: &StackPlan,
) -> Notes {
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    let sites = Sites::new(&rel, table, stack, bodies);
    let mut seen = FxHashSet::default();
    let mut out = Notes::default();
    for f in sorted_defs(bodies) {
        let module = def_module(program, f);
        if program.module(module).is_library() {
            continue;
        }
        let body = &bodies[&f];
        for site in sites.checked_operations(body) {
            let Some(op) = site.checked.filter(|op| seen.insert((module, site.span, op.check))) else { continue };
            let list = if op.check == OperationCheck::SliceBounds { &mut out.slices } else { &mut out.arithmetic };
            list.extend(note(&rel, &sites, body, module, &site));
        }
    }
    out
}

/// The note of the site `site` of `body` (in `module`) if it is an operation whose check remains ([`Site::checked`]):
/// what is checked, why it is not proven and how to remove the check, with the quick fix of a precondition. The
/// capability check reuses it for the errors at the sites of a `@nopanic` function.
pub(crate) fn note(rel: &TypeRel, sites: &Sites, body: &Body, module: ModuleId, site: &Site) -> Option<Diag> {
    let op = site.checked?;
    Some(Operation { rel, body, module, site, op }.note(sites))
}

/// An operation whose check remains, with what the note needs to describe it.
struct Operation<'a> {
    rel: &'a TypeRel<'a>,
    body: &'a Body,
    module: ModuleId,
    site: &'a Site,
    op: CheckedOperation,
}

impl Operation<'_> {
    /// The note: the headline, what is checked, why it is not proven and how to remove the check: the precondition
    /// of D242 where one proves it (as a quick fix where it is one insertion), else the guards and operators that
    /// need no check.
    fn note(&self, sites: &Sites) -> Diag {
        let program = self.rel.tcx.program;
        let expr = quoted_operation(&program.module(self.module).source, self.site.span);
        let advice = sites.advice(self.body, self.site);
        let headline = format!("runtime check in `{}`: {}", item_path(program, self.body.owner), self.headline(&expr));
        let d = Diag::new(Severity::Note, self.module, self.site.span, headline)
            .note(format!("What is checked: {}", self.checked(&expr)));
        let why = advice.as_ref().map_or_else(|| self.why(&expr), |a| format!("{}.", a.why));
        let d = d.note(format!("Why it can't be proven: {why}"));
        // the precondition that proves the check, else the general ways
        let hint = advice.as_ref().map_or_else(|| self.hint(), |a| a.remedy.hint.clone());
        let d = d.note(how_to_remove(&hint));
        match advice.and_then(|a| a.remedy.insertion) {
            Some(i) => d.fix(quick_fix(&i)),
            None => d,
        }
    }

    /// The headline after "runtime check in `f`: ".
    fn headline(&self, expr: &str) -> String {
        let ty = self.int_name();
        match self.op.check {
            OperationCheck::Overflow(_) => {
                format!("{expr} may overflow, and the compiler cannot prove that the result fits in `{ty}`")
            }
            OperationCheck::Division(_) => {
                format!("{expr} divides by a value that may be 0, and the compiler cannot prove that it is not")
            }
            OperationCheck::ShiftAmount(_) => format!(
                "the amount of the shift {expr} may be out of range, and the compiler cannot prove that it is not"
            ),
            OperationCheck::Negation => format!(
                "{expr} overflows if its operand is the minimum of `{ty}`, and the compiler cannot prove that it is not"
            ),
            OperationCheck::SliceBounds => format!(
                "slice of {}, and the compiler cannot prove that the bounds are within its length",
                self.sequence()
            ),
        }
    }

    /// The sentence after "What is checked: ".
    fn checked(&self, expr: &str) -> String {
        let int = self.int();
        let ty = self.int_name();
        let (min, max) = int.map_or((0, 0), IntTy::range);
        match self.op.check {
            OperationCheck::Overflow(_) => format!(
                "the program checks at run time that the result of {expr} fits in `{ty}` (from {min} to {max}); \
                 otherwise it panics."
            ),
            OperationCheck::Division(op) => {
                let what = if op == BinOp::Rem { "taking the remainder" } else { "dividing" };
                let min_by_minus_one = match int.is_some_and(IntTy::is_signed) {
                    true => format!(
                        ", and that it does not divide {min}, the minimum of `{ty}`, by -1 (the quotient does not fit)"
                    ),
                    false => String::new(),
                };
                format!(
                    "before {what}, the program checks at run time that the divisor is not 0{min_by_minus_one}; \
                     otherwise it panics."
                )
            }
            OperationCheck::ShiftAmount(_) => format!(
                "before shifting, the program checks at run time that the amount is from 0 to {} (smaller than the \
                 width of `{ty}`); otherwise it panics.",
                self.bits() - 1
            ),
            OperationCheck::Negation => format!(
                "before negating, the program checks at run time that the operand is not {min}, the minimum of \
                 `{ty}`, whose negation does not fit; otherwise it panics."
            ),
            OperationCheck::SliceBounds => format!(
                "before the slice is taken, the program checks at run time that its start is not greater than its end \
                 and its end not greater than the length of {}; otherwise it panics.",
                self.sequence()
            ),
        }
    }

    /// The sentence after "Why it can't be proven: " where no precondition is suggested.
    fn why(&self, expr: &str) -> String {
        let follows = "the compiler follows the ranges of integer values through constants, conversions, masks, \
                       remainders and the tests and preconditions before an operation, and nothing there";
        match self.op.check {
            OperationCheck::Overflow(_) => format!("{follows} bounds the operands of {expr} so that the result fits."),
            OperationCheck::Division(_) => format!("{follows} excludes 0 for the divisor of {expr}."),
            OperationCheck::ShiftAmount(_) => format!("{follows} bounds the amount of {expr} below {}.", self.bits()),
            OperationCheck::Negation => format!("{follows} excludes the minimum for the operand of {expr}."),
            OperationCheck::SliceBounds => format!(
                "the bounds are computed at run time, and nothing before the slice (a test or a precondition) shows \
                 that they are ordered and within the length of {}.",
                self.sequence()
            ),
        }
    }

    /// The sentence after "How to remove it: ": the guards the analysis uses, and the operators that need no check.
    fn hint(&self) -> String {
        let ty = self.int_name();
        match self.op.check {
            OperationCheck::Overflow(op) => {
                let mut ways = vec![
                    "bound the operands by a test before the operation or by preconditions of the function (`if a <= \
                     1000 && b <= 1000`)"
                        .to_string(),
                ];
                let wider = self.int().filter(|i| i.bits() < 64).map(|i| if i.is_signed() { "i64" } else { "u64" });
                if let Some(wider) = wider {
                    let symbol = match op {
                        BinOp::Sub => "-",
                        BinOp::Mul => "*",
                        _ => "+",
                    };
                    ways.push(format!("compute in a wider type (`a as {wider} {symbol} b as {wider}`)"));
                }
                ways.push(match op {
                    BinOp::Add => "use the wrapping `+%` or the saturating `+|` if that result is intended".into(),
                    BinOp::Sub => "use the wrapping `-%` or the saturating `-|` if that result is intended".into(),
                    _ => "use the wrapping `*%` if that result is intended".into(),
                });
                format!("{}.", or_list(&ways))
            }
            OperationCheck::Division(_) => {
                let test = match self.int().is_some_and(IntTy::is_signed) {
                    true => "`if d > 0`, which also excludes `MIN / -1`",
                    false => "`if d != 0`",
                };
                format!("test the divisor before the operation ({test}), or require it with a precondition.")
            }
            OperationCheck::ShiftAmount(_) => {
                let bits = self.bits();
                format!("test the amount before the shift (`if s < {bits}`) or mask it (`s & {}`).", bits - 1)
            }
            OperationCheck::Negation => format!(
                "test the operand before the negation (`if x > {}`), or write `0 -% x` if wrapping is intended for the \
                 minimum of `{ty}`.",
                self.int().map_or(0, |i| i.range().0)
            ),
            OperationCheck::SliceBounds => format!(
                "test the bounds before slicing (`if lo <= hi && hi <= {}.len`), or require them with preconditions of \
                 the function.",
                self.sequence_name().as_deref().unwrap_or("a")
            ),
        }
    }

    /// The integer type of the result of the operation (`None` for a slice).
    fn int(&self) -> Option<IntTy> {
        let StatementKind::Assign(dest, _) = self.statement() else { return None };
        match self.rel.kind(self.rel.place_ty(&self.body.locals, dest)?) {
            TyKind::Int(i) => Some(*i),
            _ => None,
        }
    }

    fn int_name(&self) -> &'static str {
        self.int().map_or("the integer type", IntTy::name)
    }

    fn bits(&self) -> u32 {
        self.int().map_or(64, IntTy::bits)
    }

    fn statement(&self) -> &StatementKind {
        &self.body.blocks[self.op.block].statements[self.op.statement].kind
    }

    /// "`a`": the sequence a slice is taken of, or "the sequence" where it has no name in the source.
    fn sequence(&self) -> String {
        self.sequence_name().map_or_else(|| "the sequence".into(), |n| format!("`{n}`"))
    }

    fn sequence_name(&self) -> Option<String> {
        let StatementKind::Assign(_, Rvalue::SliceOf { place, .. }) = self.statement() else { return None };
        place_text(self.rel, self.body, place)
    }
}

/// "a, b or c".
fn or_list(items: &[String]) -> String {
    match items.split_last() {
        Some((last, [])) => last.clone(),
        Some((last, rest)) => format!("{} or {last}", rest.join(", ")),
        None => String::new(),
    }
}
