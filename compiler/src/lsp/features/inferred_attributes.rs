//! The attributes the compiler infers for a function (`@pure`, `@nopanic`, `@noalloc`, `@nowait`, `@halts` or
//! `@halts(input)`), whether it declares them or not: a hover section on the function (at its declaration and its
//! calls) and those it does not declare where `oof.inferredAttributes` asks for them: as a code lens above the
//! function (the default), whose attributes are written on a line of their own when clicked, or as an inlay hint
//! before its return type. They are read from the back end ([`ProgramAnalysis::inferred`]): the capability check,
//! the purity check and the termination inference, which run there anyway.
//!
//! The code lens has one lens per attribute, the first titled `inferred: @pure`, then `@nopanic`, ..., and a last
//! one, `insert all`, if there are several: most functions should declare only some of their attributes (those that
//! callers rely on), so each is offered on its own. A lens runs the command [`INSERT_ATTRIBUTES`] with the edit that
//! writes its attributes; the server has the client apply it (`workspace/applyEdit`), so that every client with code
//! lenses can use them. What an attribute means, why it holds and what a click does is in the `data` of its lens ([`tooltip`]):
//! the protocol has no tooltips for lenses, so a client shows it on hover only if it knows this field (the VS Code
//! extension does).
//!
//! The hover section names the inferred attributes, the declared ones, and for every attribute that does
//! not hold the first reason ("not `@nopanic`: `a / b`: a division by zero (or an overflow) is not excluded
//! (line 2)"). Every declared attribute holds: one that does not is an error, and the back end does not finish a
//! program with errors. Generic functions show nothing: their instances are checked, not the function itself.
//!
//! [`ProgramAnalysis::inferred`]: crate::lsp::analysis::ProgramAnalysis::inferred

use std::collections::HashMap;

use lsp_types::{
    CodeLens, Command, InlayHint, InlayHintKind, InlayHintLabel, InlayHintTooltip, Position, Range, TextEdit, Url,
    WorkspaceEdit,
};

use serde_json::json;

use crate::datastructures::capabilities::{Capability, CapDecl, Evidence, Halting, Inferred};
use crate::datastructures::ir::ast::{FnSig, Item, ItemKind};
use crate::datastructures::types::def::DefId;

use super::FileView;
use crate::lsp::requests::to_value;

/// The command of the code lenses that writes inferred attributes; its argument is the [`WorkspaceEdit`] that
/// inserts them, which the server has the client apply.
pub const INSERT_ATTRIBUTES: &str = "oof.insertAttributes";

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
        let mut hints = Vec::new();
        for (_, sig, def, undeclared) in self.undeclared_attributes() {
            let Some(at) = self.range(sig.ret.span).map(|r| r.start) else { continue };
            if range.start <= at && at <= range.end {
                hints.push(InlayHint {
                    position: at,
                    label: InlayHintLabel::String(undeclared.join(" ")),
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

    /// The code lenses of the functions of this file, the document `uri`: above each function (and its attributes),
    /// one lens per attribute inferred for it that it does not declare, which writes the attribute on a line of its
    /// own right above the signature, and if there are several a last lens that writes them all.
    pub(super) fn inferred_attribute_lenses(&self, uri: &Url) -> Vec<CodeLens> {
        let mut lenses = Vec::new();
        for (item, sig, def, undeclared) in self.undeclared_attributes() {
            let Some(inferred) = self.analysis.inferred.get(&def) else { continue };
            let first = item.attrs.iter().map(|a| a.span).chain([item.span]).min_by_key(|span| span.lo);
            let top = first.and_then(|span| self.range(span)).map(|r| r.start);
            let (Some(top), Some(signature)) = (top, self.range(sig.ret.span)) else { continue };
            let insert = |attributes: &[String]| self.insertion(uri, signature.start.line, attributes);
            let lens = |title: String, tooltip: String, attributes: &[String]| CodeLens {
                range: Range::new(top, top),
                command: Some(Command {
                    title,
                    command: INSERT_ATTRIBUTES.to_string(),
                    arguments: Some(vec![to_value(insert(attributes))]),
                }),
                data: Some(json!({ "tooltip": tooltip })),
            };
            for (i, attribute) in undeclared.iter().enumerate() {
                let title = if i == 0 { format!("inferred: {attribute}") } else { attribute.clone() };
                lenses.push(lens(title, tooltip(attribute, inferred), std::slice::from_ref(attribute)));
            }
            if undeclared.len() > 1 {
                let tooltip = format!("Click to write all of them above the function: {}.", undeclared.join(", "));
                lenses.push(lens("insert all".to_string(), tooltip, &undeclared));
            }
        }
        lenses
    }

    /// The edit of the document `uri` that writes `attributes`, one per line, before the line `line` and with its
    /// indentation.
    fn insertion(&self, uri: &Url, line: u32, attributes: &[String]) -> WorkspaceEdit {
        let start = Position::new(line, 0);
        let source = &self.analysis.program.module(self.module).source;
        let text = self.offset(start).and_then(|offset| source.get(offset..)).unwrap_or_default();
        let indentation: String = text.chars().take_while(|c| *c == ' ' || *c == '\t').collect();
        let new_text = attributes.iter().map(|a| format!("{indentation}{a}\n")).collect();
        let edit = TextEdit { range: Range::new(start, start), new_text };
        WorkspaceEdit { changes: Some(HashMap::from([(uri.clone(), vec![edit])])), ..WorkspaceEdit::default() }
    }

    /// The functions of this file that do not declare some of the attributes inferred for them, with those
    /// attributes.
    fn undeclared_attributes(&self) -> Vec<(&Item, &FnSig, DefId, Vec<String>)> {
        let module = self.analysis.program.module(self.module);
        let mut functions_with = Vec::new();
        for (item, sig) in module.ast.items.iter().flat_map(functions) {
            let Some(&def) = self.analysis.program.node_defs.get(&(self.module, item.id)) else { continue };
            if let Some(attributes) = self.attributes(def).filter(|a| !a.inferred.is_empty()) {
                functions_with.push((item, sig, def, attributes.inferred));
            }
        }
        functions_with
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

/// The text a client shows over the lens of `attribute` (plain text, since editors do not format it there): what the
/// attribute says, why it holds for the function, and what a click does.
fn tooltip(attribute: &str, inferred: &Inferred) -> String {
    let evidence = &inferred.evidence;
    let (meaning, why) = match attribute {
        "@pure" => (
            "This function has no side effects: it changes nothing its caller can see, does no input or output, and \
             reads no global variable that may change.",
            format!("nothing in its body has a side effect{}", calls_too(evidence, "have none")),
        ),
        "@nopanic" => {
            let proven = match evidence.proven_checks {
                0 => String::new(),
                1 => " (1 runtime check is proven unnecessary)".to_string(),
                n => format!(" ({n} runtime checks are proven unnecessary)"),
            };
            let why = format!("no operation in its body can fail{proven}{}", calls_too(evidence, "never panic"));
            ("This function never panics, and neither does anything it calls.", why)
        }
        "@noalloc" => (
            "This function never allocates memory on the heap, and neither does anything it calls.",
            format!("nothing in its body creates or grows a value on the heap{}", calls_too(evidence, "never allocate")),
        ),
        "@nowait" => (
            "This function never waits, and neither does anything it calls: not for a lock, a task, or input and output.",
            format!("nothing in its body can wait{}", calls_too(evidence, "never wait")),
        ),
        HALTS => ("Every call of this function ends: it cannot run forever.", why_it_ends(evidence)),
        HALTS_INPUT => {
            let Halting::GivenInput(wait) = &inferred.halting else { unreachable!("`{HALTS_INPUT}` waits for input") };
            let why = format!("{}. It waits for input here: {}", why_it_ends(evidence), wait.replace('`', ""));
            ("Every call of this function ends once the input it waits for has arrived.", why)
        }
        _ => unreachable!("`{attribute}` is not inferred"),
    };
    format!(
        "{meaning}\n\nWhy: {why}.\n\nClick to write {attribute} above the function. The compiler then makes sure that \
         it stays true."
    )
}

/// Why a function ends: its loops, its recursion and its calls.
fn why_it_ends(evidence: &Evidence) -> String {
    let mut why = match evidence.loops {
        0 => "it has no loop".to_string(),
        1 => "its loop is proven to end".to_string(),
        n => format!("its {n} loops are proven to end"),
    };
    if evidence.recursive {
        why.push_str(", so is its recursion");
        if evidence.loops == 0 {
            why = "its recursion is proven to end".to_string();
        }
    }
    why + &calls_too(evidence, "always end")
}

/// The end of a reason: that the functions the function calls `keep` the attribute as well, or that there are none.
fn calls_too(evidence: &Evidence, keep: &str) -> String {
    /// How many functions are named; of more, all but one less.
    const NAMED: usize = 3;
    let calls = &evidence.calls;
    let (named, more) = if calls.len() > NAMED { calls.split_at(NAMED - 1) } else { (&calls[..], &[][..]) };
    let named = match (named, more.len()) {
        ([], _) if evidence.other_calls || evidence.recursive => return String::new(),
        ([], _) => return ", and it calls no other function".to_string(),
        (named, 0) => named.join(", "),
        (named, more) => format!("{} and {more} more", named.join(", ")),
    };
    format!(", and the functions it calls {keep}: {named}")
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
