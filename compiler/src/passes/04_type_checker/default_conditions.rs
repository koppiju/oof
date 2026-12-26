//! Conditions that a default value can never satisfy (`T name: cond = value`): every call that leaves the argument out
//! would fail, so the declaration is an error. A condition that depends on other parameters or fields, and a default
//! value that is no constant, are left to the calls: there the default value is checked like a written argument.

use super::lints::constants::constant_values;
use crate::datastructures::ir::hir::{Body, Coercion, ExprId, ExprKind, Lit};
use crate::datastructures::types::conditions::{Condition, TermBase, TermStep};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::sigs::Typed;
use crate::passes::resolver::Program;
use crate::utils::diag::{Diag, Diags};

/// Reports the default values of `program`, type-checked into `typed`, that never satisfy the condition of their
/// parameter or field.
pub(super) fn check(program: &Program, typed: &Typed, diags: &mut Diags) {
    let mut found = Vec::new();
    for (owner, defaults) in typed.defaults.declared() {
        for (index, default) in defaults.iter().enumerate() {
            let Some(default) = default else { continue };
            let Some((cond, base)) = condition_of(typed, owner, index) else { continue };
            let Some(body) = typed.defaults.bodies.get(&default.def) else { continue };
            if holds(typed, cond, &base, body) == Some(false) {
                found.push(unsatisfied(program, default.def, cond));
            }
        }
    }
    found.sort_by_key(|d| (d.module, d.span.lo));
    diags.list.extend(found);
}

/// Where the terms of a condition find the value that the condition belongs to.
struct ValueBase {
    base: TermBase,
    /// the field of the struct value, for the condition of a field
    field: Option<u32>,
}

/// The condition of the parameter or field `index` of `owner`, and what its value is called in it.
fn condition_of(typed: &Typed, owner: DefId, index: usize) -> Option<(&Condition, ValueBase)> {
    if let Some(sig) = typed.fns.get(&owner).or_else(|| typed.generic.fns.get(&owner)) {
        let receiver = usize::from(sig.receiver.is_some());
        let base = ValueBase { base: TermBase::Arg((index + receiver) as u32), field: None };
        return Some((sig.params.get(index)?.cond.as_ref()?, base));
    }
    let sig = typed.structs.get(&owner)?;
    let base = ValueBase { base: TermBase::Var, field: Some(index as u32) };
    Some((sig.fields.get(index)?.cond.as_ref()?, base))
}

/// Whether `cond` holds for the default value `body`; `None` if that is not known at compile time.
fn holds(typed: &Typed, cond: &Condition, value: &ValueBase, body: &Body) -> Option<bool> {
    let constant = constant(typed, body, body.value);
    let len = length(body, body.value);
    cond.expr.holds(&typed.types, &|base: &TermBase, path: &[TermStep]| {
        if *base != value.base {
            return None;
        }
        let path = match (value.field, path) {
            (None, path) => path,
            (Some(own), [TermStep::Field { index, .. }, rest @ ..]) if *index == own => rest,
            _ => return None,
        };
        match path {
            [] => constant,
            [TermStep::Len] => len,
            _ => None,
        }
    })
}

/// The constant that the expression `e` of `body` is, in the form of [`CondExpr::holds`].
///
/// [`CondExpr::holds`]: crate::datastructures::types::conditions::CondExpr::holds
fn constant(typed: &Typed, body: &Body, e: ExprId) -> Option<i128> {
    match &body.expr(e).kind {
        ExprKind::Lit(Lit::Bool(b)) => Some(i128::from(*b)),
        ExprKind::Lit(Lit::Char(c)) => Some(i128::from(*c)),
        _ => constant_values(typed, body, [e])[0],
    }
}

/// The length of the text or list that `e` consists of, if it is written there.
fn length(body: &Body, e: ExprId) -> Option<i128> {
    match &body.expr(e).kind {
        ExprKind::Str(bytes) => Some(bytes.len() as i128),
        ExprKind::List(elems) => Some(elems.len() as i128),
        ExprKind::EmptySequence | ExprKind::NewBuffer => Some(0),
        ExprKind::Coerce { kind: Coercion::ToSlice | Coercion::ToGrowable | Coercion::LinkWeaken, expr } => length(body, *expr),
        ExprKind::Link { place, .. } => length(body, *place),
        _ => None,
    }
}

/// The error for the default value `default`, for which `cond` does not hold.
fn unsatisfied(program: &Program, default: DefId, cond: &Condition) -> Diag {
    let def = program.def(default);
    let value = program.module(def.module).source.get(def.span.lo..def.span.hi).unwrap_or_default();
    Diag::error(def.module, def.span, format!("the default value of `{}` does not satisfy its condition", def.name))
        .local_label(cond.span, format!("`{}` does not hold for `{value}`", cond.text))
        .note(format!("every call that leaves out `{}` would break the condition", def.name))
        .hint(format!("choose a default value for which `{}` holds, or change the condition", cond.text))
}
