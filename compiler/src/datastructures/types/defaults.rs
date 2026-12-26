//! Default values of parameters and fields (`T name = value`,
//! `docs/language-reference/src/items/functions.md#default-values`).
//!
//! A default value is the argument of every call that leaves its parameter out. It is checked once, where it is
//! declared, as a body of its own ([`DefKind::Default`]); the type checker then copies this body into every such call
//! (`passes::type_checker::expr::default_args`), so that the later passes see ordinary arguments.
//!
//! [`DefKind::Default`]: super::def::DefKind::Default

use std::collections::HashMap;

use super::def::{DefId, Defs, ModuleId};
use crate::datastructures::ir::ast::NodeId;
use crate::datastructures::ir::hir;
use crate::datastructures::span::Span;
use crate::utils::diag::Diag;

/// A declared default value.
#[derive(Debug, Clone)]
pub struct DefaultValue {
    /// its definition, whose location is the value
    pub def: DefId,
    /// the value as written (on one line)
    pub text: String,
}

/// A call that leaves out an argument whose default value the compiler computes at run time.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct DefaultUse {
    pub module: ModuleId,
    /// the call
    pub call: Span,
    pub def: DefId,
}

/// The default values of a program.
#[derive(Debug, Clone, Default)]
pub struct DefaultValues {
    /// per function, struct and record variant that declares default values: the one of each parameter or field
    declared: HashMap<DefId, Vec<Option<DefaultValue>>>,
    /// the checked default values
    pub bodies: HashMap<DefId, hir::Body>,
    /// where default values that are no constants were copied to: a diagnostic at such a call may be about the
    /// default value ([`explain_uses`])
    pub uses: Vec<DefaultUse>,
    /// the default value that an argument inserted into a call is a copy of
    pub copies: HashMap<NodeId, DefId>,
}

impl DefaultValues {
    /// Records the default values `values` of the parameters or fields of `owner`, in declaration order.
    pub fn declare(&mut self, owner: DefId, values: Vec<Option<DefaultValue>>) {
        self.declared.insert(owner, values);
    }

    /// The default values of the parameters or fields of `owner`.
    pub fn values_of(&self, owner: DefId) -> impl Iterator<Item = &DefaultValue> {
        self.declared.get(&owner).into_iter().flatten().flatten()
    }

    /// The default value of the parameter or field `index` of `owner` (the receiver of a method is not counted).
    pub fn of(&self, owner: DefId, index: usize) -> Option<&DefaultValue> {
        self.declared.get(&owner)?.get(index)?.as_ref()
    }

    /// The default value that the node `node` of a body is a copy of, as written.
    pub fn text_of_copy(&self, node: NodeId) -> Option<&str> {
        let def = self.copies.get(&node)?;
        self.declared.values().flatten().flatten().find(|v| v.def == *def).map(|v| v.text.as_str())
    }

    /// The functions, structs and record variants that declare default values, with the one of each parameter or field.
    pub fn declared(&self) -> impl Iterator<Item = (DefId, &[Option<DefaultValue>])> {
        self.declared.iter().map(|(owner, values)| (*owner, values.as_slice()))
    }
}

/// Adds to the diagnostics in `diags` that are located at one of the calls `uses`, or at its end, where the default
/// values are declared that the call contains: the passes after the type checker see them as code written at the call.
pub fn explain_uses(uses: &[DefaultUse], defs: &Defs, diags: Vec<Diag>) -> Vec<Diag> {
    diags.into_iter().map(|d| explain(uses, defs, d)).collect()
}

fn explain(uses: &[DefaultUse], defs: &Defs, mut d: Diag) -> Diag {
    let (module, span) = (d.module, d.span);
    // the end of the call is where its temporary values are destroyed
    let concerns = |u: &DefaultUse| u.module == module && (u.call == span || (u.call.hi == span.hi && span.hi <= span.lo + 1));
    let mut explained = Vec::new();
    for u in uses.iter().filter(|u| concerns(u)) {
        if explained.contains(&u.def) {
            continue;
        }
        explained.push(u.def);
        let default = defs.get(u.def);
        let msg = format!("the call leaves out `{}`: this default value is evaluated there", default.name);
        d = d.label(default.module, default.span, msg);
    }
    if let Some(parts) = d.parts.take() {
        d.parts = Some(Box::new(explain_uses(uses, defs, *parts)));
    }
    d
}
