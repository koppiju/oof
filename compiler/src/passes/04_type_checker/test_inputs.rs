//! The inputs of parameterized tests (`docs/language-reference/src/items/functions.md#parameterized-tests`): the
//! parameters of a test and the mutable globals it assigns `test::any()` to. The runner chooses their values, so
//! each is of a type whose values it can enumerate (an integer, `u1`, `char` or an enum without payloads), and the
//! conditions that restrict them (the preconditions of the parameters, the conditions of the globals) are of the
//! fragment the runner evaluates ([`CondExpr::evaluable`]). How the runner chooses: the argument of `@test`
//! ([`TestMode`]).

use super::Checker;
use super::test_suts::sut_value;
use crate::datastructures::ir::{ast, hir};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::{CondExpr, TermBase};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::test_plans::{TestMode, TestPlan};
use crate::datastructures::types::ty::{TyId, TyKind};

/// At most this many inputs (parameters and globals) per test: the runner's limit.
const MAX_INPUTS: usize = 16;

/// What the types of the inputs may be, for messages.
const INPUT_TYPES: &str = "an integer, `u1`, `char` or an enum without payloads";

impl Checker<'_> {
    /// Checks the inputs of the test `t` (with a valid signature) and records its plan if it has any.
    pub(super) fn check_test_inputs(&mut self, t: DefId) {
        let info = &self.fn_items[&t];
        let (module, item, f) = (info.module, info.item, info.f);
        self.enter_module(module);
        let (mode, argument) = self.test_mode(item, f);
        let params = self.fns[&t].params.clone();
        for (p, ast_param) in params.iter().zip(&f.sig.params) {
            self.check_input_type(p.ty, ast_param.ty.span, &format!("the parameter `{}`", p.name));
            if let Some(c) = &p.cond {
                self.check_input_condition(&c.expr, c.span, &|b| matches!(b, TermBase::Arg(_)), "precondition");
            }
        }
        let globals = self.test_globals(t);
        let inputs = params.len() + globals.len();
        if inputs > MAX_INPUTS {
            let name = &f.sig.name.name;
            let d = self
                .err(f.sig.span, format!("the test `{name}` has {inputs} inputs, more than the runner takes"))
                .note(format!(
                    "a test takes at most {MAX_INPUTS} inputs: its parameters and the globals it assigns \
                     `test::any()` to"
                ))
                .hint("split the test, or give some of the inputs fixed values");
            self.emit(d);
        }
        if inputs == 0 {
            if let Some((span, what)) = argument {
                let d = self
                    .err(span, format!("`@test({what})` chooses inputs, but the test `{}` has none", f.sig.name.name))
                    .note("a test without parameters and without `test::any()` runs exactly once")
                    .hint("remove the argument, or give the test parameters")
                    .fix(self.removal("remove the argument", span));
                self.emit(d);
            }
            return;
        }
        self.test_plans.insert(t, TestPlan { mode, globals });
    }

    /// The mode of a test declared with the attributes of `item`, and the span and text of its argument if it has
    /// one. Reports malformed arguments (and uses [`TestMode::Auto`] then).
    fn test_mode(&mut self, item: &ast::Item, f: &ast::FnItem) -> (TestMode, Option<(Span, String)>) {
        let Some(attr) = item.attrs.iter().find(|a| a.name.name == "test") else { return (TestMode::Auto, None) };
        // `sut` names the systems under test (`test_suts`), not how inputs are chosen
        let args: Vec<&ast::Expr> = attr.args.iter().filter(|a| sut_value(a).is_none()).collect();
        let (Some(first), Some(last)) = (args.first(), args.last()) else { return (TestMode::Auto, None) };
        let span = Span::new(first.span.lo, last.span.hi);
        let text = args.iter().map(|a| self.source_text(a.span)).collect::<Vec<_>>().join(", ");
        let mode = match self.mode_of_args(&args) {
            Ok(mode) => mode,
            Err((at, why)) => {
                let d = self
                    .err(at, format!("invalid argument of `@test` on `{}`", f.sig.name.name))
                    .note(why)
                    .hint("write `@test`, `@test(exhaustive)` or `@test(sample = 10000, seed = 1)`, each with \
                           `sut = <path>` if the test names its system under test");
                self.emit(d);
                TestMode::Auto
            }
        };
        (mode, Some((span, text)))
    }

    /// The mode the arguments of `@test` name, or where and why they are malformed.
    fn mode_of_args(&self, args: &[&ast::Expr]) -> Result<TestMode, (Span, String)> {
        if let [arg] = args
            && word(arg) == Some("exhaustive")
        {
            return Ok(TestMode::Exhaustive);
        }
        let (mut count, mut seed) = (None, None);
        for arg in args {
            let (name, value) = named_number(arg).ok_or_else(|| {
                (arg.span, "the arguments are `exhaustive`, or `sample = <count>` and `seed = <number>`, each with `sut = <path>`".to_string())
            })?;
            let slot = match name {
                "sample" => &mut count,
                "seed" => &mut seed,
                _ => {
                    let why = format!("`{name}` is no argument of `@test`: `sample`, `seed` and `sut` are");
                    return Err((arg.span, why));
                }
            };
            if slot.replace(value).is_some() {
                return Err((arg.span, format!("`{name}` is given twice")));
            }
        }
        match count {
            Some(0) => Err((args[0].span, "a sample of no inputs would test nothing".to_string())),
            Some(count) => Ok(TestMode::Sample { count, seed }),
            None => Err((args[0].span, "`seed` chooses a sample: give its size with `sample = <count>`".to_string())),
        }
    }

    /// Reports an input (`what`, its type written at `span`) of a type whose values the runner cannot enumerate.
    fn check_input_type(&mut self, ty: TyId, span: Span, what: &str) {
        let ok = match self.kind_of(ty) {
            TyKind::Int(_) | TyKind::Bool | TyKind::Char => true,
            TyKind::Enum { def, args } => args.is_empty() && self.is_plain_enum_item(def),
            _ => false,
        };
        if !ok {
            let shown = self.ty_str(ty);
            let d = self
                .err(span, format!("{what} of a test has the type `{shown}`, whose values the test runner cannot choose"))
                .note(format!("the inputs of a test are of a type with finitely many plain values: {INPUT_TYPES}"))
                .hint("build the value in the test from inputs of such types");
            self.emit(d);
        }
    }

    /// Reports a condition of an input (`kind`: "precondition" or "condition") that the runner cannot evaluate: it
    /// reads more than the values of the places `known` accepts.
    fn check_input_condition(&mut self, cond: &CondExpr, span: Span, known: &dyn Fn(&TermBase) -> bool, kind: &str) {
        if !cond.evaluable(known) {
            let d = self
                .err(span, format!("the test runner cannot evaluate this {kind}"))
                .note(format!(
                    "the runner tries only inputs the {kind} admits, so it evaluates it on the inputs alone: \
                     comparisons of the input with literals and other inputs, with `+ - * / %`, `&&`, `||` and `!`"
                ))
                .hint("move the rest of the condition into the test: `if !(..) { return }`");
            self.emit(d);
        }
    }

    /// The mutable globals the test `t` assigns `test::any()` to (`g = test::any()`, statements of its body itself),
    /// in order. Reports globals that cannot be inputs and globals assigned twice.
    fn test_globals(&mut self, t: DefId) -> Vec<DefId> {
        let Some(any) = self.lang.test_any else { return Vec::new() };
        let Some(body) = self.bodies.get(&t) else { return Vec::new() };
        let assigned: Vec<(DefId, Span)> =
            test_input_assignments(body, any).into_iter().map(|(g, _, e)| (g, body.expr(e).span)).collect();
        let mut globals = Vec::new();
        for (g, span) in assigned {
            let name = self.program.def(g).name.clone();
            let Some((_, _, item)) = self.static_items.get(&g) else { continue };
            if item.modifier != ast::DeclModifier::Mut {
                let d = self
                    .err(span, format!("`test::any()` makes a mutable global an input, but `{name}` is not mutable"))
                    .with_label(self.def_label(g, format!("`{name}` is declared here")))
                    .note("a test may only assign `test::any()` to a global declared `@tls mut`")
                    .hint("give it a fixed value in the test instead");
                self.emit(d);
                continue;
            }
            if globals.contains(&g) {
                let d = self
                    .err(span, format!("`{name}` is an input of the test already"))
                    .note("each global takes one value per case of the test")
                    .hint("remove this assignment");
                self.emit(d);
                continue;
            }
            let ty = self.statics.get(&g).map(|(ty, _)| *ty);
            if let Some(ty) = ty {
                self.check_input_type(ty, span, &format!("the global `{name}`"));
            }
            if let Some(c) = self.static_conds.get(&g).cloned() {
                self.check_input_condition(&c.expr, span, &|b| *b == TermBase::Var, "condition");
            }
            globals.push(g);
        }
        globals
    }

    /// Reports every use of `test::any` that is not a call for the value of a test's global input
    /// ([`test_input_assignments`]), also as a function value or in the initializer of a global.
    pub(super) fn check_test_any_uses(&mut self) {
        let Some(any) = self.lang.test_any else { return };
        let mut misplaced = Vec::new();
        let statics = self.statics.iter().map(|(global, (_, body))| (global, body));
        for (owner, body) in self.bodies.iter().chain(statics) {
            let allowed: Vec<hir::ExprId> = match self.tests.contains(owner) {
                true => test_input_assignments(body, any).into_iter().map(|(_, call, _)| call).collect(),
                false => Vec::new(),
            };
            for (i, e) in body.exprs.iter().enumerate() {
                let names_any = match e.kind {
                    hir::ExprKind::Call { callee, .. } => callee == any,
                    hir::ExprKind::FnRef { def, .. } => def == any,
                    _ => false,
                };
                if names_any && !allowed.contains(&hir::ExprId(i as u32)) {
                    misplaced.push((*owner, e.span));
                }
            }
        }
        misplaced.sort_by_key(|(owner, span)| (*owner, span.lo));
        for (owner, span) in misplaced {
            self.enter_module(self.program.def(owner).module);
            let d = self
                .err(span, "`test::any()` is only allowed as the value of a test's global input")
                .note("it makes a mutable global an input of a test: the test runner chooses the value of each case")
                .hint("write `g = test::any()` as a statement of the body of a `@test` function");
            self.emit(d);
        }
    }
}

/// The assignments `g = test::any()` (`any`) to globals among the statements of `body` itself (not nested in other
/// expressions; the last one may be the block's value): the global, the call and the assignment, in order.
fn test_input_assignments(body: &hir::Body, any: DefId) -> Vec<(DefId, hir::ExprId, hir::ExprId)> {
    let hir::ExprKind::Block(block) = &body.expr(body.value).kind else { return Vec::new() };
    let statements = block.stmts.iter().filter_map(|s| match s {
        hir::Stmt::Expr(e) => Some(*e),
        _ => None,
    });
    let statements = statements.chain(block.tail);
    statements
        .filter_map(|e| {
            let hir::ExprKind::Assign { op: None, place, value, .. } = &body.expr(e).kind else { return None };
            let hir::ExprKind::Static(g) = body.expr(*place).kind else { return None };
            let hir::ExprKind::Call { callee, .. } = &body.expr(*value).kind else { return None };
            (*callee == any).then_some((g, *value, e))
        })
        .collect()
}

/// The argument as a single word (`exhaustive`).
fn word(arg: &ast::Expr) -> Option<&str> {
    match &arg.kind {
        ast::ExprKind::Path { path, type_args } if type_args.is_empty() && path.segments.len() == 1 => {
            Some(&path.segments[0].name)
        }
        _ => None,
    }
}

/// The argument as `name = <integer literal>`.
fn named_number(arg: &ast::Expr) -> Option<(&str, u64)> {
    let ast::ExprKind::Assign { op: None, place, value } = &arg.kind else { return None };
    match &value.kind {
        ast::ExprKind::Lit(ast::Lit::Int { value, suffix: None }) => Some((word(place)?, *value)),
        _ => None,
    }
}
