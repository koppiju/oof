//! The integer operations and slices whose checks remain. Their checks are no instrumentation sites: they are the
//! operations of the panic sites (`--report=panics`, D170) that hybrid borrow checking did not prove
//! ([`super::capabilities::sites`]): an overflow of `+`, `-`, `*` or of the negation of a signed integer, a division
//! or remainder by zero (or `MIN / -1`), a shift by an amount out of range and the bounds of a slice `a[lo..hi]`.
//! Each is described with the missing precondition of D242 where there is one, in four forms:
//! - the arithmetic ones as checks of the instrumentation report (D-2026-12-17a, [`arithmetic_entries`]): an
//!   overflow, a shift amount or a negation with the letter [`OVERFLOW_CODE`], a division with [`DIVISION_CODE`],
//!   both of the category [`CATEGORY`] (`--no-arith-report` leaves them out);
//! - as errors of static and strict mode (`super::static_mode`): the arithmetic ones for `arith`, the slices for
//!   `bounds` ([`remaining_entries`]);
//! - the slices as notes for editors ([`slice_notes`]; the editor shows the arithmetic ones as report entries);
//! - as the sites of a `@nopanic` function that break it (`super::capabilities`, through [`note`]).
//!
//! The library keeps integer checks only where they depend on the values of the program (the sum of `xs.sum()` in
//! `std.array`); the report lists them at the program's calls, like the other checks in library functions
//! (`super::attribution`). The slices of library functions are left out of the notes: their files get no diagnostics
//! in the editor, and the program cannot change their code.

use super::capabilities::sites::{CheckedOperation, OperationCheck, Site, Sites};
use super::capabilities::remedies::{Form, forms};
use super::wording::how_to_remove;
use super::{SortKey, entry_fix, quick_fix};
use crate::datastructures::instrumentation::{CheckCategory, EntryKind, Insertion, ReportEntry};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Body, Const, Operand, Rvalue, StatementKind};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{IntTy, TyKind};
use crate::passes::hbc::HbcOutput;
use crate::passes::hbc::preconditions::arithmetic::quoted_operation;
use crate::passes::hbc::preconditions::{place_text, variable_text};
use crate::passes::hbc::sorted_defs;
use crate::passes::hbc::types::TypeRel;
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Severity};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};
use crate::utils::items::{def_module, item_path, short_location};

/// The letter of the ids of the report entries of overflows, shift amounts and negations (`V0001`).
pub const OVERFLOW_CODE: char = 'V';

/// The letter of the ids of the report entries of divisions and remainders (`Z0001`).
pub const DIVISION_CODE: char = 'Z';

/// The category of the report entries of integer operations.
pub const CATEGORY: &str = "arithmetic";

/// One note per slice of the program's own functions whose bounds check remains in the final `bodies` (after hybrid
/// borrow checking, which found `hbc`): what is checked, why the compiler could not prove it and how to make it
/// static. The instances of a generic function share their notes. (The integer operations are entries of the
/// report, [`arithmetic_entries`].)
pub fn slice_notes(program: &Program, typed: &Typed, bodies: &FxHashMap<DefId, Body>, hbc: &HbcOutput) -> Vec<Diag> {
    let mut seen = FxHashSet::default();
    let mut out = Vec::new();
    each_remaining(program, typed, bodies, hbc, |f| is_own(program, f), |sites, op| {
        if op.category() == CheckCategory::Bounds && seen.insert((op.module, op.site.span)) {
            out.push(op.note(sites));
        }
    });
    out
}

/// The entry of an integer operation or a slice whose check remains.
pub(super) struct CheckedEntry {
    /// the function of the operation
    pub item: DefId,
    /// the category that forbids the check in static and strict mode
    pub category: CheckCategory,
    pub key: SortKey,
    pub entry: ReportEntry,
    /// the condition that proves the check where it holds right before the operation, if it can be written
    pub condition: Option<String>,
}

/// The report entries of the integer operations whose checks remain (D-2026-12-17a), in library functions too.
pub(super) fn arithmetic_entries(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    hbc: &HbcOutput,
) -> Vec<CheckedEntry> {
    remaining_entries(program, typed, bodies, hbc, |_, c| c == CheckCategory::Arith)
}

/// The entries of the integer operations and slices whose checks remain, for the functions and categories that
/// `include` accepts, in source order. The integer operations are numbered per function and letter; the slices, which
/// are no entries of the report, have no id. Every instance of a generic function has entries of its own, like the
/// other checks of the report.
pub(super) fn remaining_entries(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    hbc: &HbcOutput,
    include: impl Fn(DefId, CheckCategory) -> bool,
) -> Vec<CheckedEntry> {
    let mut out: Vec<CheckedEntry> = Vec::new();
    let mut seen = FxHashSet::default();
    let any = |f| [CheckCategory::Bounds, CheckCategory::Arith].into_iter().any(|c| include(f, c));
    each_remaining(program, typed, bodies, hbc, any, |sites, op| {
        let (item, category) = (op.body.owner, op.category());
        if include(item, category) {
            let (mut entry, condition) = op.entry(sites);
            entry.in_loop_copy = !seen.insert((item, op.site.span, op.statement_text()));
            let code = op.code().map_or(0, |c| c as u8);
            out.push(CheckedEntry { item, category, key: (op.site.span.lo, code, 0), entry, condition });
        }
    });
    out.sort_by_key(|a| (a.item, a.key));
    let mut ordinals: FxHashMap<(DefId, u8), u32> = FxHashMap::default();
    for CheckedEntry { item, key, entry, .. } in out.iter_mut().filter(|e| e.key.1 != 0) {
        let n = ordinals.entry((*item, key.1)).or_default();
        *n += 1;
        key.2 = *n;
        entry.id = format!("{}{n:04}", key.1 as char);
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

/// The prefixes of the library's integer functions that have no overflow check (`wrapping_add`, `wrapping_sum`), each
/// with what the function does where the result does not fit.
const UNCHECKED_FORMS: [(&str, &str); 3] = [
    ("try", "`none` if the result does not fit"),
    ("wrapping", "wraps around"),
    ("saturating", "stops at the limit of the type"),
];

/// How to remove the check of an integer operation inside the library function `f`: the program can change neither the
/// operation nor its operands, but call one of the [`UNCHECKED_FORMS`] of `f` that its module declares. An instance with
/// type arguments of its own (`sum[u64]`, the sum of the results of a function) has no such form.
pub(super) fn library_hint(program: &Program, f: DefId) -> String {
    let def = program.def(f);
    // the instance of a method of a generic `impl` is named with its type: `[]i32::sum`
    let own_name = def.name.rsplit("::").next().unwrap_or(&def.name);
    let declared = |name: &str| program.defs.iter().any(|(_, d)| d.module == def.module && d.is_pub && d.name == name);
    let forms: Vec<String> = (UNCHECKED_FORMS.iter())
        .map(|(prefix, effect)| (format!("{prefix}_{own_name}"), effect))
        .filter(|(name, _)| declared(name))
        .map(|(name, effect)| format!("`{name}` ({effect})"))
        .collect();
    let calls_a_form = if forms.is_empty() { String::new() } else { format!("calls {}, or ", or_list(&forms)) };
    format!(
        "the check is part of `{}`: it disappears if your code {calls_a_form}calculates the value itself instead of \
         calling this function. Where the result always fits, the check never fails, and the call is fine as written.",
        item_path(program, f)
    )
}

/// Whether `f` is one of the program's own functions (not of the library).
pub(super) fn is_own(program: &Program, f: DefId) -> bool {
    !program.module(def_module(program, f)).is_library()
}

/// Calls `visit` with every integer operation and slice whose check remains in the final `bodies` of the functions
/// that `include` accepts, by function (in the order of their ids) and in the order of their blocks.
fn each_remaining(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    hbc: &HbcOutput,
    include: impl Fn(DefId) -> bool,
    mut visit: impl FnMut(&Sites, &Operation),
) {
    let tcx = TyCx::new(program, typed);
    let rel = TypeRel::new(&tcx);
    let sites = Sites::new(&rel, hbc, bodies);
    for f in sorted_defs(bodies).into_iter().filter(|f| include(*f)) {
        let module = def_module(program, f);
        let body = &bodies[&f];
        for site in sites.checked_operations(body) {
            if let Some(op) = site.checked {
                visit(&sites, &Operation { rel: &rel, body, module, site: &site, op });
            }
        }
    }
}

/// An operation whose check remains, with what the note needs to describe it.
struct Operation<'a> {
    rel: &'a TypeRel<'a>,
    body: &'a Body,
    module: ModuleId,
    site: &'a Site,
    op: CheckedOperation,
}

/// What is said about an operation whose check remains ([`Operation::explain`]).
struct Explanation {
    /// the operation quoted (`` `a + b` ``)
    expr: String,
    /// the headline: what may go wrong and what the compiler cannot prove
    message: String,
    /// the sentence after "What is checked: "
    checked: String,
    /// the sentence after "Why it can't be proven: "
    why: String,
    /// the sentence after "How to remove it: "
    hint: String,
    /// the quick fixes of the hint
    insertions: Vec<Insertion>,
    /// the condition that proves the check where it holds right before the operation, if it can be written
    condition: Option<String>,
}

impl Operation<'_> {
    /// The category of the check: `bounds` for a slice, else `arith`.
    fn category(&self) -> CheckCategory {
        match self.op.check {
            OperationCheck::SliceBounds => CheckCategory::Bounds,
            _ => CheckCategory::Arith,
        }
    }

    /// The letter of the operation's report entry ([`OVERFLOW_CODE`] or [`DIVISION_CODE`]); `None` for a slice.
    fn code(&self) -> Option<char> {
        match self.op.check {
            OperationCheck::SliceBounds => None,
            OperationCheck::Division(_) => Some(DIVISION_CODE),
            _ => Some(OVERFLOW_CODE),
        }
    }

    /// The note: the headline, what is checked, why it is not proven and how to remove the check: the precondition
    /// of D242 where one proves it (as a quick fix where it is one insertion), else the guards and operators that
    /// need no check.
    fn note(&self, sites: &Sites) -> Diag {
        let program = self.rel.tcx.program;
        let e = self.explain(sites);
        let headline = format!("runtime check in `{}`: {}", item_path(program, self.body.owner), e.message);
        let d = Diag::new(Severity::Note, self.module, self.site.span, headline)
            .note(format!("What is checked: {}", e.checked))
            .note(format!("Why it can't be proven: {}", e.why))
            .note(how_to_remove(&e.hint));
        e.insertions.iter().fold(d, |d, i| d.fix(quick_fix(i)))
    }

    /// The report entry of the operation, without its id (the caller numbers the entries of a function), and the
    /// condition that proves its check.
    fn entry(&self, sites: &Sites) -> (ReportEntry, Option<String>) {
        let program = self.rel.tcx.program;
        let e = self.explain(sites);
        let (file, line, col) = short_location(program, self.module, self.site.span.lo);
        let entry = ReportEntry {
            id: String::new(),
            kind: EntryKind::Check,
            category: CATEGORY.to_string(),
            location: format!("{file}:{line}:{col}"),
            operation: e.expr,
            message: e.message,
            explanation: vec![format!("What is checked: {}", e.checked), format!("Why it can't be proven: {}", e.why)],
            checks: Some(e.checked),
            reasons: vec![e.why],
            unproven: Vec::new(),
            hints: vec![e.hint],
            observed_by: Vec::new(),
            rt: None,
            site: (self.module, self.site.span),
            related: Vec::new(),
            fixes: e.insertions.into_iter().map(|i| entry_fix(program, self.module, i)).collect(),
            inside: None,
            called_at: Vec::new(),
            links_from: Vec::new(),
            in_loop_copy: false,
        };
        (entry, e.condition)
    }

    /// What the note and the report entry say: the precondition of D242 where one proves the check, else the general
    /// reason and the guards and operators that need no check.
    fn explain(&self, sites: &Sites) -> Explanation {
        let program = self.rel.tcx.program;
        let expr = quoted_operation(&program.module(self.module).source, self.site.span);
        let advice = sites.advice(self.body, self.site);
        let why = advice.as_ref().map_or_else(|| self.why(&expr), |a| format!("{}.", a.why));
        let (hint, insertions, condition) = match advice {
            Some(a) => (a.hint(), a.remedies.into_iter().filter_map(|r| r.insertion).collect(), a.condition),
            None => (self.hint(), Vec::new(), self.condition()),
        };
        Explanation { message: self.headline(&expr), checked: self.checked(&expr), why, hint, insertions, condition, expr }
    }

    /// The condition on the variables of the operation that proves its check without a precondition, where one that
    /// the analysis follows is known: on the divisor, the subtrahend, the amount of a shift, the negated value or the
    /// bounds of a slice.
    fn condition(&self) -> Option<String> {
        let (op, x, y) = match self.statement() {
            StatementKind::Assign(_, Rvalue::Binary(op, x, y)) => (*op, x, y),
            StatementKind::Assign(_, Rvalue::Unary(_, x)) if self.op.check == OperationCheck::Negation => {
                let (min, _) = self.int()?.range();
                return Some(format!("{} > {min}", variable_text(self.body, x)?));
            }
            StatementKind::Assign(_, Rvalue::SliceOf { lo, hi, .. }) => return self.slice_condition(lo, hi.as_ref()),
            _ => return None,
        };
        let signed = |o: &Operand| {
            let ty = self.rel.place_ty(&self.body.locals, o.place()?)?;
            match self.rel.kind(ty) {
                TyKind::Int(i) => Some(i.is_signed()),
                _ => None,
            }
        };
        let rhs = variable_text(self.body, y)?;
        match self.op.check {
            // (`!= 0` leaves `MIN / -1` of a signed type)
            OperationCheck::Division(_) => Some(format!("{rhs} {} 0", if signed(y)? { ">" } else { "!=" })),
            OperationCheck::Overflow(_) if op == BinOp::Sub && !signed(y)? => {
                Some(format!("{rhs} <= {}", variable_text(self.body, x)?))
            }
            OperationCheck::ShiftAmount(_) if !signed(y)? => Some(format!("{rhs} < {}", self.bits())),
            _ => None,
        }
    }

    /// The condition that proves the bounds `lo..hi` of a slice (`lo..` without `hi`), if they are constants or
    /// variables: `lo <= hi && hi <= a.len`, without a comparison of constants.
    fn slice_condition(&self, lo: &Operand, hi: Option<&Operand>) -> Option<String> {
        let len = format!("{}.len", self.sequence_name()?);
        let constant = |o: &Operand| match o {
            Operand::Const(Const::Int { value, .. }) => Some(*value),
            _ => None,
        };
        let text = |o: &Operand| constant(o).map(|v| v.to_string()).or_else(|| variable_text(self.body, o));
        let Some(hi) = hi else { return Some(format!("{} <= {len}", text(lo)?)) };
        let (start, end) = (text(lo)?, text(hi)?);
        match (constant(lo), constant(hi)) {
            (Some(l), Some(h)) if l > h => None,
            (Some(0), _) | (Some(_), Some(_)) => Some(format!("{end} <= {len}")),
            _ => Some(format!("{start} <= {end} && {end} <= {len}")),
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
                let named = |kind: &str, form: Option<Form>| form.map(|f| format!("the {kind} {}", f.name()));
                let intended = forms(self.op.check).map(|f| [named("wrapping", f.wrapping), named("saturating", f.saturating)]);
                let intended: Vec<String> = intended.into_iter().flatten().flatten().collect();
                ways.push(format!("use {} if that result is intended", intended.join(" or ")));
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

    /// The statement with its variables, written out: equal only for the copies of one statement.
    fn statement_text(&self) -> String {
        format!("{:?}", self.statement())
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

#[cfg(test)]
mod tests {
    use crate::datastructures::instrumentation::Report;
    use crate::driver::{BackEnd, Options, back_end};
    use crate::passes::report::{Contents, build, residual_diags};
    use crate::passes::resolver::{Library, load_source_with};
    use crate::passes::type_checker::check_program;
    use crate::utils::diag::Diags;

    /// A module of the library with a function that keeps an overflow check, one that calls it, one that is called
    /// by no program and one whose operation cannot panic.
    const PROBE: &str = "/// a\npub u32 twice(u32 x) { x * 2 }\n/// b\npub u32 relay(u32 x) { twice(x) }\n\
                         /// c\npub u32 unused(u32 x) { x - 1 }\n/// d\npub u32 wrapped(u32 x) { x *% 2 }\n\
                         /// e\npub u32 thrice(u32 x) { x * 3 }\n/// f\npub u32 wrapping_thrice(u32 x) { x *% 3 }\n";

    /// The report of the program `src`, which may use [`PROBE`] as `std.probe`.
    fn report(src: &str) -> Report {
        let mut diags = Diags::default();
        let library = Library::embedded().with_module("std.probe", PROBE);
        let mut program = load_source_with(src, &library, &mut diags);
        let typed = check_program(&program, &mut diags);
        let errors: Vec<&String> = diags.errors().map(|d| &d.msg).collect();
        assert!(errors.is_empty(), "{errors:#?}");
        let BackEnd { typed, mir, hbc, .. } =
            back_end(&mut program, typed, Vec::new(), Options::default()).unwrap_or_else(|d| panic!("{d:#?}"));
        let contents = Contents { explicit: false, assumptions: false, arithmetic: true, group_arithmetic: true };
        build(&program, &typed, &hbc, &mir.bodies, contents)
    }

    /// The entries of the report, each with the function it is listed in, the library function it is inside of and
    /// the calls that reach it.
    fn listed(report: &Report) -> Vec<(&str, Option<&str>, Vec<&str>)> {
        report
            .items
            .iter()
            .flat_map(|i| i.entries.iter().map(move |e| (i.item.as_str(), e)))
            .map(|(item, e)| {
                let inside = e.inside.as_ref().map(|l| l.item.as_str());
                (item, inside, e.called_at.iter().map(|s| s.code.as_str()).collect())
            })
            .collect()
    }

    /// Loop versioning compiles the loop twice: the report lists and counts the check of `sum += i * i` in both
    /// versions, and an editor marks the operation once.
    #[test]
    fn the_copy_of_a_versioned_loop_is_listed_but_not_marked_again() {
        let report = report(
            "u64 total(u64 n) {\n    mut u64 sum = 0\n    for i in 0..n { sum += i * i }\n    sum\n}\n\
             u8 main() {\n    discard total(3)\n    0\n}\n",
        );
        let entries: Vec<(&str, bool)> =
            report.items.iter().flat_map(|i| &i.entries).map(|e| (e.operation.as_str(), e.in_loop_copy)).collect();
        assert_eq!(entries, [("`sum += i * i`", false), ("`sum += i * i`", true), ("`i * i`", false)]);
        assert_eq!(report.summary.checks, 3);
        let of_editor = Report { group_arithmetic: false, ..report };
        assert_eq!(residual_diags(&of_editor).len(), 2);
    }

    #[test]
    fn a_check_in_a_library_function_is_listed_at_the_call() {
        let r = report("use std.probe::{twice}\nu32 f(u32 a) { twice(a) }\nu8 main() { f(1) as u8 }");
        assert_eq!(listed(&r), [("f", Some("probe::twice"), vec!["twice(a)"])]);
        assert_eq!((r.summary.checks, r.summary.by_category["arithmetic"]), (1, 1), "{:?}", r.summary);
        // the advice is about the call, not about changing the library
        let entry = &r.items[0].entries[0];
        assert!(entry.hints.len() == 1 && entry.hints[0].contains("part of `probe::twice`"), "{:?}", entry.hints);
        assert!(entry.fixes.is_empty(), "{:?}", entry.fixes);
    }

    /// The advice names the forms of the function that have no check, if the library has some.
    #[test]
    fn the_advice_for_a_library_function_names_its_forms_without_a_check() {
        let r = report("use std.probe::{thrice}\nu32 f(u32 a) { thrice(a) }\nu8 main() { f(1) as u8 }");
        let hint = &r.items[0].entries[0].hints[0];
        let ways = "if your code calls `wrapping_thrice` (wraps around), or calculates the value itself instead";
        assert!(hint.contains(ways) && !hint.contains("try_thrice"), "{hint}");
    }

    /// The check is one entry with every call of the program that leads to it: directly, or through another function
    /// of the library, where the call in the program is listed and not the one in the library.
    #[test]
    fn a_check_reached_through_another_library_function_is_listed_at_the_call_of_the_program() {
        let nested = report("use std.probe::{relay}\nu32 f(u32 a) { relay(a) }\nu8 main() { f(1) as u8 }");
        assert_eq!(listed(&nested), [("f", Some("probe::twice"), vec!["relay(a)"])]);
        let both = report(
            "use std.probe::{relay, twice}\nu32 f(u32 a) { relay(a) }\nu32 g(u32 a) { twice(a) }\n\
             u8 main() { (f(1) +% g(2)) as u8 }",
        );
        assert_eq!(listed(&both), [("f", Some("probe::twice"), vec!["relay(a)", "twice(a)"])]);
        assert_eq!(both.summary.checks, 1, "{:?}", both.summary);
    }

    #[test]
    fn library_functions_without_a_check_or_a_call_have_no_entry() {
        let r = report("use std.probe\nu32 f(u32 a) { probe::wrapped(a) }\nu8 main() { f(1) as u8 }");
        assert_eq!(listed(&r), []);
        assert_eq!(r.summary.checks, 0, "{:?}", r.summary);
    }
}
