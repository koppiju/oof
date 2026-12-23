//! The values that compile-time evaluation computed (D238, `passes::const_stages`) for the constant expressions the
//! type checker needs (array lengths, values given for const parameters, initializers of globals), by the module and
//! span of the expression. The type checker takes a recorded value instead of evaluating the expression itself.
//!
//! While the staging pass evaluates the expressions of one stage, the expressions of later stages are *pending*: the
//! type checker gives them a placeholder without reporting anything, and checks only the bodies that the evaluated
//! functions reach ([`ConstValues::staging`]). The staging order guarantees that no reached body depends on a pending
//! expression.

use crate::datastructures::span::Span;
use crate::utils::fx_hash::FxHashMap;

/// The prefix of the names of the functions the staging pass adds to evaluate an expression (one per expression,
/// appended to the expression's module), chosen so that no program declares it.
pub const CONST_FN_PREFIX: &str = "__oofc_const_";

/// What is known about a constant expression computed at compile time.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstSite {
    /// its value
    Value(i128),
    /// evaluated in a later stage
    Pending,
}

/// The constant expressions computed at compile time, by module name and span.
#[derive(Debug, Clone, Default)]
pub struct ConstValues {
    sites: FxHashMap<String, FxHashMap<Span, ConstSite>>,
    /// a run of the staging pass: the type checker checks only the bodies of the added functions
    /// ([`CONST_FN_PREFIX`]) and of what they reach
    pub staging: bool,
}

impl ConstValues {
    /// Records what is known about the expression at `span` of the module `module`.
    pub fn insert(&mut self, module: &str, span: Span, site: ConstSite) {
        self.sites.entry(module.to_string()).or_default().insert(span, site);
    }

    /// What is known about the expression at `span` of the module `module`, if it is computed at compile time.
    pub fn get(&self, module: &str, span: Span) -> Option<ConstSite> {
        self.sites.get(module)?.get(&span).copied()
    }

    /// Whether a pending expression lies within `span` of the module `module`.
    pub fn pending_within(&self, module: &str, span: Span) -> bool {
        let Some(sites) = self.sites.get(module) else { return false };
        sites.iter().any(|(s, site)| *site == ConstSite::Pending && span.contains(*s))
    }

    /// A copy for a run of the staging pass ([`ConstValues::staging`]).
    pub fn for_stage(&self) -> ConstValues {
        ConstValues { staging: true, ..self.clone() }
    }

    /// Whether nothing is computed at compile time.
    pub fn is_empty(&self) -> bool {
        self.sites.is_empty()
    }
}

/// The prefix of the names of the functions the expansion of library annotations adds to run a generator (D239,
/// `passes::expand`), one per `@impl(..)` request, appended to the requesting type's module.
pub const EXPAND_FN_PREFIX: &str = "__oofc_expand_";

/// Whether `name` is the name of a function the staging pass or the expansion added: the roots of the bodies a stage
/// checks.
pub fn is_const_fn_name(name: &str) -> bool {
    name.starts_with(CONST_FN_PREFIX) || name.starts_with(EXPAND_FN_PREFIX)
}
