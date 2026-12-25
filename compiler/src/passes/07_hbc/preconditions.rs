//! Missing preconditions (D242): the fact about a parameter without which a check is not proven.
//!
//! A check that the analysis cannot prove often lacks one fact that only the callers know: `players.len > 0` for
//! `players[top]` where `top` starts at 0 and the loop that moves it up may not run, `i < a.len` for `a[i]`, `d != 0`
//! for `n / d`. The report then names that fact, says which case fails without it, and offers it as a precondition
//! of the parameter, with a quick fix that writes it ([`suggestion`]).
//!
//! The search tries *candidates* ([`Candidate`]): comparisons of a few forms over the parameters (`p.len > k`,
//! `i < p.len`, `n <= p.len`, `x <= c`, `x != 0`, `y <= x`), which the analysis of the check proposes. A candidate is
//! suggested only if that analysis proves the check on the body *with the candidate assumed*: the body is changed
//! the way MIR construction lowers a precondition (the condition is evaluated and branched on, and the `false` edge
//! is unreachable; [`assumed`]), and the analysis runs again on it. So a suggested precondition is one after which
//! the check is proven: the compiler sees the same facts once the condition is written in the signature. The
//! analyses try the candidates of a form from the weakest to the strongest and keep the first that proves the check.
//!
//! The search only advises: it changes no verdict, and a candidate that is not suggested costs nothing but the time
//! of the analysis run. It runs for residual checks in the program's own functions only (a precondition in a library
//! function is not the program's to write).

pub(crate) mod arithmetic;

use super::types::TypeRel;
use super::versioning::assigned_locals;
use crate::datastructures::instrumentation::{Insertion, Remedy};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{
    BasicBlock, BlockId, Body, Const, Local, LocalDecl, Operand, Place, Projection, Rvalue, Statement, StatementKind,
    Terminator, TerminatorKind,
};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::successors_mut;
use crate::datastructures::ir::hir::is_source_name;
use crate::datastructures::span::Span;
use crate::utils::items::item_path;

/// What the report says about a residual check where the analysis shows the cause (D87): why it is not proven (the
/// failing case, where known), and the change after which it is.
#[derive(Debug, Clone)]
pub(crate) struct Advice {
    pub why: String,
    pub remedy: Remedy,
    /// what the function can do instead of requiring a precondition, if `remedy` does not say it already
    pub alternative: Option<String>,
    /// the condition that proves the check where it holds right before the operation, if the cause shows one
    /// ([`Reason::condition`](crate::datastructures::instrumentation::Reason::condition))
    pub condition: Option<Condition>,
}

/// A condition as it can be written anywhere in the body of the function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Condition {
    /// `n <= 10`
    pub holds: String,
    /// its negation, `n > 10`
    pub fails: String,
    /// whether the condition holds for all operands with which the operation does not panic, so that a test of it
    /// excludes no others
    pub exact: bool,
}

/// A term of a candidate precondition.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) enum Term {
    /// the length of the sequence at the place (reached from a parameter through fields and links)
    Len(Place),
    /// the value of an integer parameter
    Param(Local),
    /// the value of an integer field reached from a parameter (`this.n`)
    Field(Place),
    /// the product of two integer parameters (`n * n`, the size of a square grid stored row by row)
    Product(Local, Local),
    /// a constant, of the type of the other term
    Int(u128),
}

/// A candidate precondition `lhs op rhs` (`op` a comparison), written on the parameter `param`.
#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct Candidate {
    pub lhs: Term,
    pub op: BinOp,
    pub rhs: Term,
    /// the parameter whose declaration carries the condition: the one the condition constrains
    pub param: Local,
}

impl Candidate {
    pub(crate) fn new(lhs: Term, op: BinOp, rhs: Term, param: Local) -> Candidate {
        Candidate { lhs, op, rhs, param }
    }

    /// The condition as written in the source (`players.len > 0`), `None` if a place has no source form.
    pub(crate) fn text(&self, rel: &TypeRel, body: &Body) -> Option<String> {
        self.render(rel, body, self.op)
    }

    /// The negation of the condition as written in the source (`players.len <= 0`): the failing case.
    pub(crate) fn negated_text(&self, rel: &TypeRel, body: &Body) -> Option<String> {
        let negated = match self.op {
            BinOp::Lt => BinOp::Ge,
            BinOp::Le => BinOp::Gt,
            BinOp::Gt => BinOp::Le,
            BinOp::Ge => BinOp::Lt,
            BinOp::Eq => BinOp::Ne,
            _ => BinOp::Eq,
        };
        self.render(rel, body, negated)
    }

    /// The condition as it can be written anywhere in the body, if no other variable of the body has the name of one it
    /// mentions. `exact`: see [`Condition::exact`].
    pub(crate) fn condition(&self, rel: &TypeRel, body: &Body, exact: bool) -> Option<Condition> {
        let unique = |l: Local| {
            let name = body.local(l).name.as_deref();
            name.is_some_and(is_source_name) && body.locals.iter().filter(|d| d.name.as_deref() == name).count() == 1
        };
        let names_one = |t: &Term| match t {
            Term::Len(p) | Term::Field(p) => unique(p.local),
            Term::Param(l) => unique(*l),
            Term::Product(a, b) => unique(*a) && unique(*b),
            Term::Int(_) => true,
        };
        if !names_one(&self.lhs) || !names_one(&self.rhs) {
            return None;
        }
        Some(Condition { holds: self.text(rel, body)?, fails: self.negated_text(rel, body)?, exact })
    }

    fn render(&self, rel: &TypeRel, body: &Body, op: BinOp) -> Option<String> {
        let term = |t: &Term| match t {
            Term::Len(p) => Some(format!("{}.len", place_text(rel, body, p)?)),
            Term::Param(l) => body.local(*l).name.clone(),
            Term::Field(p) => place_text(rel, body, p),
            Term::Product(a, b) => Some(format!("{} * {}", body.local(*a).name.clone()?, body.local(*b).name.clone()?)),
            Term::Int(c) => Some(c.to_string()),
        };
        Some(format!("{} {} {}", term(&self.lhs)?, op_text(op), term(&self.rhs)?))
    }
}

/// The source form of a comparison operator.
pub(crate) fn op_text(op: BinOp) -> &'static str {
    match op {
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        _ => "?",
    }
}

/// The place as it is written in the source (`verts`, `p.nodes`), if it is a local with a name followed by fields
/// and dereferences (links are dereferenced implicitly in the source).
pub(crate) fn place_text(rel: &TypeRel, body: &Body, p: &Place) -> Option<String> {
    if p.global.is_some() || p.projection.iter().any(|x| !matches!(x, Projection::Field(_) | Projection::Deref)) {
        return None;
    }
    body.local(p.local).name.as_ref()?;
    let text = rel.tcx.place_desc(&body.locals, p);
    Some(text.strip_prefix('*').unwrap_or(&text).to_string())
}

/// The locals the operand `o` copies its value from: its own, then, as long as that is assigned once, as a copy of
/// another local, that one.
pub(crate) fn copied_from<'b>(body: &'b Body, o: &Operand) -> impl Iterator<Item = Local> + use<'b> {
    let source = |l: &Local| {
        let mut defs = body.blocks.iter().flat_map(|bb| &bb.statements).filter_map(|st| match &st.kind {
            StatementKind::Assign(d, rv) if d.whole_local() == Some(*l) => Some(rv),
            _ => None,
        });
        match (defs.next(), defs.next()) {
            (Some(Rvalue::Use(Operand::Copy(p) | Operand::Move(p))), None) => p.whole_local(),
            _ => None,
        }
    };
    std::iter::successors(o.place().and_then(Place::whole_local), source).take(8)
}

/// The name of the variable that the operand `o` reads, if the source names one there (`i` in `xs[i]`; not in
/// `xs[i + 1]`, `xs[p.i]`).
pub(crate) fn variable_text(body: &Body, o: &Operand) -> Option<String> {
    let name = copied_from(body, o).find_map(|l| body.local(l).name.clone())?;
    is_source_name(&name).then_some(name)
}

/// The parameters of the body that it never assigns as a whole (their values, and the lengths of the sequences
/// reached from them, are what the callers pass).
pub(crate) fn unchanged_parameters(body: &Body) -> Vec<Local> {
    let mut assigned = vec![false; body.locals.len()];
    for l in body.blocks.iter().flat_map(assigned_locals) {
        assigned[l.0 as usize] = true;
    }
    body.args().filter(|p| !assigned[p.0 as usize]).collect()
}

/// Whether the local has an unsigned integer type.
pub(crate) fn is_unsigned(rel: &TypeRel, body: &Body, l: Local) -> bool {
    matches!(rel.kind(body.local(l).ty), TyKind::Int(i) if !i.is_signed())
}

/// Whether the search runs for the body: a function of the program itself (not of the library).
pub(crate) fn searched(rel: &TypeRel, body: &Body) -> bool {
    let program = rel.tcx.program;
    !program.module(rel.tcx.def_module(body.owner)).is_library()
}

/// The block the statements of the entry block of `body` are in after [`assumed`] (`block` itself otherwise).
pub(crate) fn moved(body: &Body, block: usize, conjuncts: usize) -> usize {
    if block == 0 { body.blocks.len() + conjuncts - 1 } else { block }
}

/// `body` with the conditions `conds` assumed at its start, lowered as MIR construction lowers preconditions: each
/// is evaluated into a new temporary and branched on, and its `false` edge leads to an unreachable block. The new
/// entry block evaluates the first condition; the old entry block moves to the end ([`moved`]), followed by the
/// unreachable block; every other block keeps its number.
pub(crate) fn assumed(rel: &TypeRel, body: &Body, conds: &[Candidate]) -> Body {
    let mut out = body.clone();
    if conds.is_empty() || out.blocks.is_empty() {
        return out;
    }
    let n = body.blocks.len();
    let entry = BlockId(moved(body, 0, conds.len()) as u32);
    let never = BlockId(entry.0 + 1);
    for bb in &mut out.blocks {
        for b in successors_mut(&mut bb.terminator.kind) {
            if b.0 == 0 {
                *b = entry;
            }
        }
    }
    let mut tests = Vec::new();
    for (i, c) in conds.iter().enumerate() {
        let next = if i + 1 == conds.len() { entry } else { BlockId((n + i) as u32) };
        tests.push(Lowering { rel, body: &mut out, statements: Vec::new() }.test(c, next, never));
    }
    let origin = body.blocks[0].terminator.origin;
    let old_entry = std::mem::replace(&mut out.blocks[0], tests.remove(0));
    out.blocks.extend(tests);
    out.blocks.push(old_entry);
    out.blocks.push(BasicBlock {
        statements: Vec::new(),
        terminator: Terminator { kind: TerminatorKind::Unreachable, origin },
    });
    out
}

/// The lowering of one assumed condition into a block of its own (see [`assumed`]).
struct Lowering<'a, 'r> {
    rel: &'a TypeRel<'r>,
    body: &'a mut Body,
    statements: Vec<Statement>,
}

impl Lowering<'_, '_> {
    /// The block that tests `c` and continues at `holds` if it holds, at `never` otherwise.
    fn test(mut self, c: &Candidate, holds: BlockId, never: BlockId) -> BasicBlock {
        let usize_ty = self.rel.tcx.typed.common.usize;
        let ty_of = |t: &Term| match t {
            Term::Len(_) | Term::Int(_) => usize_ty,
            Term::Param(l) | Term::Product(l, _) => self.body.local(*l).ty,
            Term::Field(p) => self.rel.place_ty(&self.body.locals, p).unwrap_or(usize_ty),
        };
        let const_ty = if matches!(c.lhs, Term::Int(_)) { ty_of(&c.rhs) } else { ty_of(&c.lhs) };
        let a = self.operand(&c.lhs, const_ty);
        let b = self.operand(&c.rhs, const_ty);
        let test = self.temp(self.rel.tcx.typed.common.bool, Rvalue::Binary(c.op, a, b));
        let origin = self.body.blocks[0].terminator.origin;
        let terminator = Terminator { kind: TerminatorKind::If { cond: test, then: holds, else_: never }, origin };
        BasicBlock { statements: self.statements, terminator }
    }

    fn operand(&mut self, t: &Term, const_ty: TyId) -> Operand {
        match t {
            Term::Len(p) => self.temp(self.rel.tcx.typed.common.usize, Rvalue::Len(p.clone())),
            Term::Param(l) => Operand::Copy(Place::local(*l)),
            Term::Field(p) => Operand::Copy(p.clone()),
            Term::Product(a, b) => {
                // as MIR construction computes the arithmetic of a precondition: without a check (Q101)
                let ty = self.body.local(*a).ty;
                let (a, b) = (Operand::Copy(Place::local(*a)), Operand::Copy(Place::local(*b)));
                self.temp(ty, Rvalue::UncheckedBinary(BinOp::Mul, a, b))
            }
            Term::Int(v) => Operand::Const(Const::Int { value: *v, ty: const_ty }),
        }
    }

    /// A new temporary assigned `rv`, as an operand.
    fn temp(&mut self, ty: TyId, rv: Rvalue) -> Operand {
        let t = Local(self.body.locals.len() as u32);
        let span = self.body.span;
        self.body.locals.push(LocalDecl { ty, mutable: false, sync: false, name: None, span, cond: None });
        let origin = self.body.blocks[0].terminator.origin;
        self.statements.push(Statement { kind: StatementKind::Assign(Place::local(t), rv), origin });
        Operand::Copy(Place::local(t))
    }
}

/// The advice to add the precondition `c` (with the source text `cond`) to its parameter, with the quick fix that
/// writes it, followed by `alternative` (another way to remove the check).
pub(crate) fn suggestion(rel: &TypeRel, body: &Body, c: &Candidate, cond: &str, alternative: &str) -> Remedy {
    let decl = body.local(c.param);
    let name = decl.name.clone().unwrap_or_default();
    let function = item_path(rel.tcx.program, body.owner);
    if is_capture(rel.tcx.program.def(body.owner).span, decl, &name) {
        return capture_suggestion(&name, &function, cond);
    }
    let ty = rel.name(decl.ty);
    let source = &rel.tcx.program.module(rel.tcx.def_module(body.owner)).source;
    let declared = source.get(decl.span.lo..decl.span.hi) == Some(name.as_str());
    let existing = declared.then(|| existing_condition(source, decl.span.hi)).flatten();
    let (written, insertion) = match existing {
        Some((old, end)) => (
            format!("{ty} {name}: {old} && {cond}"),
            Insertion::new(format!("add the precondition `{cond}`"), end, format!(" && {cond}")),
        ),
        None => (
            format!("{ty} {name}: {cond}"),
            Insertion::new(format!("add the precondition `{cond}`"), decl.span.hi, format!(": {cond}")),
        ),
    };
    let hint = format!(
        "add the precondition `{cond}` to the parameter `{name}` of `{function}` (`{written}`); the callers then show \
         it where they call `{function}`. {alternative}"
    );
    Remedy { hint: hint.trim_end().to_string(), insertion: declared.then_some(insertion) }
}

/// Whether the parameter `decl` (named `name`) of the function declared at `item` is no parameter written in its
/// signature but a variable of the enclosing code that a closure or a task captures (declared before the lambda or
/// block the function is lifted from), or a capture an instance for a closure takes (named `f.v` after the closure
/// parameter `f`, D169).
fn is_capture(item: Span, decl: &LocalDecl, name: &str) -> bool {
    !is_source_name(name) || decl.span.lo < item.lo
}

/// The advice for a check that a precondition on the captured variable `name` of `function` would remove: such a
/// variable has no signature to write the precondition in, so the code that uses it tests the condition.
fn capture_suggestion(name: &str, function: &str, cond: &str) -> Remedy {
    let variable = name.rsplit('.').next().unwrap_or(name);
    let hint = format!(
        "`{variable}` is a variable of the enclosing code that `{function}` captures, so it has no precondition: test \
         `{cond}` in the lambda before the operation (`if {cond} {{ .. }}`) and skip it otherwise, or pass the value \
         as a parameter of the lambda and give that parameter the precondition"
    );
    Remedy { hint, insertion: None }
}

/// The condition written after a parameter name that ends at `at` (`: i < a.len` in `usize i: i < a.len, ..`), with
/// the offset of its end; `None` if the parameter has no condition.
fn existing_condition(source: &str, at: usize) -> Option<(String, usize)> {
    let rest = source.get(at..)?;
    let after_colon = rest.trim_start().strip_prefix(':')?;
    let start = source.len() - after_colon.len();
    let mut depth = 0i32;
    let mut end = source.len();
    for (i, ch) in after_colon.char_indices() {
        match ch {
            '(' | '[' => depth += 1,
            ')' | ']' if depth > 0 => depth -= 1,
            ',' | ')' | '{' if depth == 0 => {
                end = start + i;
                break;
            }
            _ => {}
        }
    }
    let text = source[start..end].trim_end();
    let end = start + text.len();
    let text = text.trim_start();
    (!text.is_empty()).then(|| (text.to_string(), end))
}

/// The other way to remove a check that the precondition `cond` removes: handle the case in the function itself, with
/// the result that its type has for a failure (`none`, `false`, an error). `case`: what the callers would pass then
/// ("an empty `players`", "`d == 0`"). Empty where the function has no such result: it never returns.
pub(crate) fn alternative(rel: &TypeRel, body: &Body, cond: &str, case: &str) -> String {
    let function = item_path(rel.tcx.program, body.owner);
    let ret = body.locals[0].ty;
    let otherwise = match rel.kind(ret) {
        TyKind::Never => return String::new(),
        TyKind::Unit => format!("test `{cond}` in `{function}` and skip the operation otherwise"),
        TyKind::Optional(_) => format!("test `{cond}` and return `none` otherwise"),
        TyKind::Bool => format!("test `{cond}` and return `false` otherwise"),
        TyKind::Result { .. } => format!("test `{cond}` and return an error otherwise (`oof ..`)"),
        _ => format!("return an optional (`?{}`): test `{cond}` and return `none` otherwise", rel.name(ret)),
    };
    format!("Or, if callers may pass {case}, {otherwise}.")
}

#[cfg(test)]
mod tests {
    use super::existing_condition;

    #[test]
    fn existing_conditions_end_at_the_next_parameter() {
        let src = "u0 f(usize i: i < a.len, []i64 a) { }";
        let at = src.find("i:").unwrap() + 1;
        let (text, end) = existing_condition(src, at).unwrap();
        assert_eq!(text, "i < a.len");
        assert_eq!(&src[end..end + 1], ",");
        let src = "u0 f(usize n: (n + 1) <= 4) { }";
        let at = src.find("n:").unwrap() + 1;
        assert_eq!(existing_condition(src, at).unwrap().0, "(n + 1) <= 4");
        assert!(existing_condition("u0 f(usize n) { }", 12).is_none());
    }
}
