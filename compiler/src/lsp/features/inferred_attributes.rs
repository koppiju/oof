//! The attributes the compiler infers for a function (`@pure`, `@nopanic`, `@noalloc`, `@nowait`, `@halts` or
//! `@halts(input)`), whether it declares them or not: a hover section on the function (at its declaration and its
//! calls) and, if `oof.inlayHints.inferredAttributes` is on (the default), an inlay hint before its return type with
//! those it does not declare. They are read from the back end ([`ProgramAnalysis::inferred`]): the capability check,
//! the purity check and the termination inference, which run there anyway.
//!
//! The hover section names the inferred attributes, the declared ones, and for every attribute that does
//! not hold the first reason ("not `@nopanic`: `a / b`: a division by zero (or an overflow) is not excluded
//! (line 2)"). Every declared attribute holds: one that does not is an error, and the back end does not finish a
//! program with errors. Generic functions show nothing: their instances are checked, not the function itself.
//!
//! [`ProgramAnalysis::inferred`]: crate::lsp::analysis::ProgramAnalysis::inferred

use lsp_types::{InlayHint, InlayHintKind, InlayHintLabel, InlayHintTooltip, Range};

use crate::datastructures::capabilities::{Capability, CapDecl, Halting, Inferred};
use crate::datastructures::ir::ast::{FnSig, Item, ItemKind};
use crate::datastructures::types::def::DefId;

use super::FileView;

/// The capabilities in the order they are shown (`@halts` follows them).
const SHOWN: [Capability; 4] = [Capability::Pure, Capability::NoPanic, Capability::NoAlloc, Capability::NoWait];

/// The attributes about halting.
const HALTS: &str = "@halts";
const HALTS_INPUT: &str = "@halts(input)";
const DIVERGES: &str = "@diverges";

/// The attributes of one function, sorted for showing.
struct Attributes {
    /// inferred and not declared
    inferred: Vec<String>,
    /// declared (`@diverges` too)
    declared: Vec<String>,
    /// one line per attribute that does not hold: which, and why
    lacking: Vec<String>,
}

impl FileView<'_> {
    /// The hover section of the function `def`: its inferred and declared attributes and why the others do not
    /// hold; `None` before the back end ran and for generic functions.
    pub(super) fn inferred_attributes_text(&self, def: DefId) -> Option<String> {
        let attributes = self.attributes(def)?;
        let list = |attrs: &[String]| attrs.iter().map(|a| format!("`{a}`")).collect::<Vec<_>>().join(" ");
        let named = [("inferred", &attributes.inferred), ("declared", &attributes.declared)];
        let named = named.iter().filter(|(_, attrs)| !attrs.is_empty());
        let named: Vec<String> = named.map(|(what, attrs)| format!("*{what}*: {}", list(attrs))).collect();
        let mut lines = Vec::new();
        if !named.is_empty() {
            lines.push(named.join(" · "));
        }
        lines.extend(attributes.lacking.iter().map(|line| format!("- {line}")));
        (!lines.is_empty()).then(|| lines.join("\n"))
    }

    /// The inlay hints of the functions of this file that lie in `range`: the attributes inferred for each that it
    /// does not declare (`@pure @nopanic`), before its return type, with the hover section as the tooltip.
    pub(super) fn inferred_attribute_hints(&self, range: Range) -> Vec<InlayHint> {
        let module = self.analysis.program.module(self.module);
        let mut hints = Vec::new();
        for (item, sig) in module.ast.items.iter().flat_map(functions) {
            let Some(&def) = self.analysis.program.node_defs.get(&(self.module, item.id)) else { continue };
            let Some(attributes) = self.attributes(def).filter(|a| !a.inferred.is_empty()) else { continue };
            let Some(at) = self.range(sig.ret.span).map(|r| r.start) else { continue };
            if range.start <= at && at <= range.end {
                hints.push(InlayHint {
                    position: at,
                    label: InlayHintLabel::String(attributes.inferred.join(" ")),
                    kind: None::<InlayHintKind>,
                    text_edits: None,
                    tooltip: self.inferred_attributes_text(def).map(InlayHintTooltip::String),
                    padding_left: None,
                    padding_right: Some(true),
                    data: None,
                });
            }
        }
        hints
    }

    /// The attributes of the function `def`, from what the back end inferred and what the function declares.
    fn attributes(&self, def: DefId) -> Option<Attributes> {
        let inferred = self.analysis.inferred.get(&def)?;
        let sig = self.analysis.typed.as_ref()?.fns.get(&def)?;
        let mut attributes = Attributes { inferred: Vec::new(), declared: Vec::new(), lacking: Vec::new() };
        for cap in SHOWN {
            let declared = sig.caps.caps.contains(cap);
            match inferred.lacks.iter().find(|(c, _)| *c == cap) {
                Some((_, why)) => attributes.lacking.push(format!("not `{cap}`: {why}")),
                None if declared => attributes.declared.push(cap.to_string()),
                None => attributes.inferred.push(cap.to_string()),
            }
        }
        attributes.halting(inferred, &sig.caps, sig.diverges.is_some());
        Some(attributes)
    }
}

impl Attributes {
    /// Adds what the termination inference proves (`inferred.halting`) and what the function declares about
    /// halting (`caps`, and whether it is declared `@diverges`).
    fn halting(&mut self, inferred: &Inferred, caps: &CapDecl, diverges: bool) {
        let declared = if caps.caps.contains(Capability::Halts) {
            Some(HALTS)
        } else if caps.halts_input.is_some() {
            Some(HALTS_INPUT)
        } else {
            diverges.then_some(DIVERGES)
        };
        let proven = match &inferred.halting {
            Halting::Proven => Some(HALTS),
            Halting::GivenInput(_) => Some(HALTS_INPUT),
            Halting::Unproven(_) => None,
        };
        self.declared.extend(declared.map(String::from));
        self.inferred.extend(proven.filter(|p| Some(*p) != declared).map(String::from));
        match &inferred.halting {
            Halting::GivenInput(why) => self.lacking.push(format!("`{HALTS_INPUT}`, not `{HALTS}`: {why}")),
            Halting::Unproven(why) if declared != Some(DIVERGES) => self.lacking.push(format!("not `{HALTS}`: {why}")),
            Halting::Proven | Halting::Unproven(_) => {}
        }
    }
}

/// The functions with bodies that `item` declares: itself, or the members of an impl.
fn functions(item: &Item) -> Vec<(&Item, &FnSig)> {
    match &item.kind {
        ItemKind::Fn(f) if f.body.is_some() && !f.constant => vec![(item, &f.sig)],
        ItemKind::Impl(imp) => imp.items.iter().flat_map(functions).collect(),
        _ => Vec::new(),
    }
}
