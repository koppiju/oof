//! Watching the conditions of a function while it runs, for the counterexamples of conditions that are not proven
//! (`crate::counterexamples`): the obligations ([`CondObligation`]) in the body of the called function, which other
//! runs pass over, are evaluated on the values in memory, and those that are false are recorded.

use super::Machine;
use crate::datastructures::ir::mir::{CondObligation, Local, Place, Projection, RETURN_PLACE};
use crate::datastructures::span::Span;
use crate::datastructures::types::conditions::{CondExpr, Term, TermBase, TermStep};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::TyId;
use crate::interpreter::layout::Class;
use crate::interpreter::limits::Run;
use crate::interpreter::values::int_value;

/// A condition that was false when a run reached it.
#[derive(Debug, Clone, PartialEq)]
pub struct Broken {
    /// where the condition must hold, and its text there
    pub span: Span,
    pub text: String,
    /// the condition with its `i`-th place replaced by [`TermBase::Arg`]`(i)`
    pub cond: CondExpr,
    /// the values of the places, with their types
    pub values: Vec<(TyId, i128)>,
    /// the place among them that is the result of the function
    pub result: Option<usize>,
}

/// The watched function and what was false in its last call.
#[derive(Debug)]
pub(crate) struct Watch {
    pub(super) function: DefId,
    pub(super) broken: Vec<Broken>,
}

impl Machine<'_> {
    /// Watches the conditions of the function `f` in the calls that follow.
    pub(crate) fn watch(&mut self, f: DefId) {
        self.watch = Some(Box::new(Watch { function: f, broken: Vec::new() }));
        // (its layout says which statements are passed over)
        self.frame_layouts.remove(&f);
    }

    /// The conditions that were false since the last call of this function, each with the values of the first time.
    pub(crate) fn take_broken(&mut self) -> Vec<Broken> {
        self.watch.as_mut().map(|w| std::mem::take(&mut w.broken)).unwrap_or_default()
    }

    /// Whether the obligations in the body of `f` are evaluated.
    pub(super) fn is_watched(&self, f: DefId) -> bool {
        self.watch.as_ref().is_some_and(|w| w.function == f)
    }

    /// Evaluates the obligation `o` at `span` of the called function itself (a recursive call has other inputs), and
    /// records it if it is false. A condition whose value the interpreter cannot tell is not recorded.
    pub(super) fn watch_obligation(&mut self, o: &CondObligation, span: Span) {
        let known = |w: &Watch| w.broken.iter().any(|b| b.span == span && b.text == o.text);
        if self.frames.len() != 1 || self.watch.as_ref().is_none_or(|w| known(w)) {
            return;
        }
        let mut values: Vec<Option<(TyId, i128)>> = Vec::new();
        let mut result = None;
        let cond: CondExpr = o.cond.map_terms(&mut |base: &Place, path: &[TermStep], ty| {
            let i = values.len();
            if base.global.is_none() && base.local == RETURN_PLACE && base.projection.is_empty() && path.is_empty() {
                result = Some(i);
            }
            values.push(self.condition_value(base, path, ty).ok().flatten().map(|v| (ty, v)));
            Term::Place { base: TermBase::Arg(i as u32), path: Vec::new(), ty }
        });
        let Some(values) = values.into_iter().collect::<Option<Vec<_>>>() else { return };
        let holds = cond.holds(&self.typed.types, &|b, _| Some(values[b.arg()?].1));
        if let (Some(false), Some(watch)) = (holds, &mut self.watch) {
            watch.broken.push(Broken { span, text: o.text.clone(), cond, values, result });
        }
    }

    /// The value at the place `base` followed by `path`, of the scalar type `ty`.
    fn condition_value(&mut self, base: &Place, path: &[TermStep], ty: TyId) -> Run<Option<i128>> {
        let mut p = self.place(base)?;
        for step in path {
            p = match step {
                TermStep::Field { index, .. } => self.project(p, &Projection::Field(*index))?,
                TermStep::Deref => self.project(p, &Projection::Deref)?,
                TermStep::Len => return Ok(Some(i128::from(self.len(p)?))),
            };
        }
        let p = self.autoderef(p)?;
        let (Some(_), Some(scalar)) = (p.sized(), self.layouts.scalar(ty)) else { return Ok(None) };
        let bits = self.read(ty, p.addr)?.bits();
        Ok(Some(match scalar.class {
            Class::Signed => int_value(bits, scalar),
            _ => i128::from(bits),
        }))
    }

    /// The type of the parameter `i` of `f`.
    pub(super) fn parameter_type(&self, f: DefId, i: usize) -> Option<TyId> {
        Some(self.bodies.get(&f)?.locals.get(Local(i as u32 + 1).0 as usize)?.ty)
    }
}
