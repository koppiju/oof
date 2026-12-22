//! Postfix completion: after `x->` and `x.`, the free functions that take the receiver as their first argument,
//! offered as items that rewrite the receiver into the call. Accepting one replaces the name being written by the
//! call and deletes the receiver with its `->` or `.`:
//!
//! - after `x->`, the functions taking `x` by value: `f(x)`. An owning raw pointer `p` (`#own T`, D128) also offers
//!   `ignore(p)` and the functions freeing it, which the linearity hints suggest too
//!   (`unsafe heap::dealloc(p)`, `unsafe free(p as #own u8)`: `unsafe` and the conversion only where the function
//!   needs them);
//! - after `x.`, the functions taking a link to `x`: `f(&x)`, `f(&mut x)` (a link or an owner is passed as it is).
//!
//! To keep the noise low only the functions visible here are offered: those bound by name in this module (declared,
//! imported or from the prelude) and the public functions of the modules imported by name (`heap::dealloc`). A first
//! parameter of a bare type parameter (`T value`, `&mut T place`) takes everything and is not offered. The items rank
//! after the members of the receiver.

use lsp_types::{CompletionItem, CompletionItemKind, CompletionItemLabelDetails, CompletionTextEdit, TextEdit};

use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::sigs::Typed;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::passes::resolver::Binding;

use super::super::FileView;
use super::{Rank, fn_sig, path_of, plain_item};

/// The detail of `ignore`, which has no declaration.
const IGNORE_DETAIL: &str = "u0 ignore(#own T p)";

/// How a postfix call passes its receiver.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Passing {
    /// by value, after `->`
    Value,
    /// by link, after `.`
    Link,
}

/// The receiver of a postfix call: its source text and type.
pub(super) struct Postfix<'s> {
    /// where the receiver starts
    pub start: usize,
    /// the receiver as written
    pub text: &'s str,
    pub ty: TyId,
    pub passing: Passing,
}

/// A postfix call of a function.
struct Call {
    /// the function; `None` for `ignore`, which the compiler implements
    def: Option<DefId>,
    /// the name it is called by here (`show`, `heap::dealloc`)
    name: String,
    /// the call, the text replacing the receiver (`unsafe heap::dealloc(buf)`)
    text: String,
}

impl FileView<'_> {
    /// The postfix items for `receiver`, with the name being written at `name`.
    pub(super) fn postfix_items(&self, receiver: &Postfix, name: Span) -> Vec<CompletionItem> {
        let Some(typed) = self.analysis.typed.as_ref() else { return Vec::new() };
        let mut calls: Vec<Call> = Vec::new();
        if receiver.passing == Passing::Value && matches!(typed.types.kind(receiver.ty), TyKind::Raw { own: true, .. }) {
            let ignore = format!("ignore({})", receiver.text);
            calls.push(Call { def: None, name: "ignore".into(), text: ignore });
            let tcx = TyCx { program: &self.analysis.program, typed };
            for freer in tcx.raw_freers(self.module).into_iter().filter(|f| self.calls_by(f.def, &f.name)) {
                let text = freer.call(&tcx, receiver.text, receiver.ty);
                calls.push(Call { def: Some(freer.def), name: freer.name, text });
            }
        }
        for (def, name) in self.visible_fns() {
            if calls.iter().any(|c| c.def == Some(def)) {
                continue;
            }
            let Some(sig) = fn_sig(typed, def) else { continue };
            let Some(first) = sig.params.first() else { continue };
            let Some(arg) = argument(typed, first.ty, receiver) else { continue };
            let unsafe_ = if sig.is_unsafe { "unsafe " } else { "" };
            calls.push(Call { def: Some(def), text: format!("{unsafe_}{name}({arg})"), name });
        }
        calls.into_iter().filter_map(|call| self.postfix_item(call, receiver, name)).collect()
    }

    /// The item for `call`: accepting it replaces the name being written (at `name`) by the call and deletes the
    /// receiver with its `->` or `.`. Labelled with the function's name, with the call as label description.
    fn postfix_item(&self, call: Call, receiver: &Postfix, name: Span) -> Option<CompletionItem> {
        let range = self.range(name)?;
        let receiver_range = self.range(Span::new(receiver.start, name.lo))?;
        let base = match call.def {
            Some(d) => self.def_items(std::iter::once(d), Rank::Postfix).pop()?,
            None => plain_item(&call.name, CompletionItemKind::FUNCTION, IGNORE_DETAIL, Rank::Postfix),
        };
        let short = call.name.rsplit("::").next().unwrap_or(&call.name).to_string();
        Some(CompletionItem {
            kind: Some(CompletionItemKind::FUNCTION),
            sort_text: Some(format!("{}{}", Rank::Postfix as u8, call.name)),
            filter_text: Some(short),
            label_details: Some(CompletionItemLabelDetails { detail: None, description: Some(call.text.clone()) }),
            text_edit: Some(CompletionTextEdit::Edit(TextEdit { range, new_text: call.text })),
            additional_text_edits: Some(vec![TextEdit { range: receiver_range, new_text: String::new() }]),
            label: call.name,
            ..base
        })
    }

    /// The free functions visible here with the names they are called by, sorted by name: those bound by name in this
    /// module (with the prelude's) and the public ones of the modules it imports by name, called through the module
    /// (`heap::dealloc`).
    fn visible_fns(&self) -> Vec<(DefId, String)> {
        let program = &self.analysis.program;
        let is_fn = |d: &DefId| program.def(*d).kind == DefKind::Fn;
        let fns_of = |b: &Binding| -> Vec<DefId> {
            match b {
                Binding::Def(d) => vec![*d],
                Binding::Fns(fs) => fs.clone(),
                Binding::Module(_) => Vec::new(),
            }
        };
        let mut out = Vec::new();
        for name in program.visible_names(self.module) {
            let fns = program.lookup(self.module, name).map(|b| fns_of(&b)).unwrap_or_default();
            out.extend(fns.into_iter().filter(is_fn).map(|def| (def, name.to_string())));
        }
        for (alias, binding) in &program.module(self.module).names {
            let Binding::Module(m) = binding else { continue };
            for (name, b) in &program.module(*m).names {
                if program.is_exported(*m, name, b) {
                    let fns = fns_of(b).into_iter().filter(is_fn);
                    out.extend(fns.map(|def| (def, format!("{alias}::{name}"))));
                }
            }
        }
        // the names of a module are not ordered
        out.sort_by(|a, b| a.1.cmp(&b.1));
        out
    }

    /// Whether the function `def` is called by `name` (`free`, `heap::dealloc`) here.
    fn calls_by(&self, def: DefId, name: &str) -> bool {
        match self.analysis.program.resolve_path(self.module, &path_of(name.split("::"))) {
            Some(Binding::Def(d)) => d == def,
            Some(Binding::Fns(fs)) => fs.contains(&def),
            _ => false,
        }
    }
}

/// The argument passing `receiver` to a first parameter of type `param`, if it can (see [`Passing`]).
fn argument(typed: &Typed, param: TyId, receiver: &Postfix) -> Option<String> {
    let types = &typed.types;
    let takes = |pattern: TyId, actual: TyId| {
        !matches!(types.kind(pattern), TyKind::Param { .. })
            && (pattern == actual || types.instance_args(pattern, actual).is_some())
    };
    let text = receiver.text;
    match receiver.passing {
        Passing::Value => takes(param, receiver.ty).then(|| text.to_string()),
        Passing::Link => {
            let TyKind::Link { mutable, target } = types.kind(param) else { return None };
            match types.kind(receiver.ty) {
                TyKind::Link { mutable: m, target: t } => (takes(*target, *t) && (*m || !mutable)).then(|| text.into()),
                TyKind::Owner { target: t, .. } => takes(*target, *t).then(|| text.to_string()),
                _ => {
                    let link = if *mutable { "&mut " } else { "&" };
                    takes(*target, receiver.ty).then(|| format!("{link}{text}"))
                }
            }
        }
    }
}
