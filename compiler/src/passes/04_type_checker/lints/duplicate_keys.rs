//! Duplicate keys in map literals: `Map m = [(0, "a"), (0, "b")]` gives the key `0` twice, and the later entry
//! replaces the earlier one (as a repeated `insert` does), which is most likely a mistake. Only keys that are
//! constants are compared: literals of numbers, characters, `u1` and text.

use super::{Lint, Lints};
use crate::datastructures::ir::hir::{self, Coercion, ExprId, ExprKind, ForIter, Lit};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::TyKind;
use crate::passes::resolver::Binding;
use crate::utils::diag::{Diag, Fix};

/// The value of a constant key.
#[derive(Debug, Clone, PartialEq)]
enum Key {
    Lit(Lit),
    Text(Vec<u8>),
}

impl Lints<'_> {
    pub(super) fn duplicate_keys(&mut self, def: DefId, body: &hir::Body) {
        let Some(map) = self.map_type() else { return };
        let module = self.program.def(def).module;
        for (_, e) in body.written_exprs() {
            let ExprKind::Coerce { kind: Coercion::ImplicitInit, expr } = e.kind else { continue };
            if !matches!(self.typed.types.kind(e.ty), TyKind::Struct { def, .. } if *def == map) {
                continue;
            }
            let mut seen: Vec<(Key, Span)> = Vec::new();
            for entry in entries(body, expr) {
                let Some((key, span)) = key_of(body, entry) else { continue };
                match seen.iter().find(|(k, _)| *k == key) {
                    Some((_, first)) => {
                        let text = self.text(module, span).to_string();
                        let entry_span = body.expr(entry).span;
                        self.diags.push(duplicate(module, (*first, span), entry_span, &text));
                    }
                    None => seen.push((key, span)),
                }
            }
        }
    }

    /// `std.collections::Map`, if the program uses it.
    fn map_type(&self) -> Option<DefId> {
        let m = self.program.module_named("std.collections")?;
        match self.program.module(m).names.get("Map") {
            Some(Binding::Def(d)) => Some(*d),
            _ => None,
        }
    }
}

/// The entries of the map literal whose implicit constructor call is `call`: the elements of its list (none if the
/// argument is not a list literal).
fn entries(body: &hir::Body, call: ExprId) -> Vec<ExprId> {
    let ExprKind::Call { args, .. } = &body.expr(call).kind else { return vec![] };
    let Some(ExprKind::New(list)) = args.first().map(|a| &body.expr(*a).kind) else { return vec![] };
    match &body.expr(*list).kind {
        ExprKind::List(xs) => xs.clone(),
        _ => vec![],
    }
}

/// The key of the map entry `entry` (a tuple `(key, value)`) if it is a constant, with its span.
fn key_of(body: &hir::Body, entry: ExprId) -> Option<(Key, Span)> {
    let ExprKind::Tuple(parts) = &body.expr(entry).kind else { return None };
    let key = *parts.first()?;
    Some((constant(body, key)?, body.expr(key).span))
}

/// The value of `e` if it is a literal, also after an implicit conversion (a widened number, text converted to
/// `[char]`).
fn constant(body: &hir::Body, e: ExprId) -> Option<Key> {
    match &body.expr(e).kind {
        ExprKind::Lit(l) => Some(Key::Lit(*l)),
        ExprKind::Str(bytes) => Some(Key::Text(bytes.clone())),
        ExprKind::Coerce { kind: Coercion::NumericWiden | Coercion::ToGrowable, expr } | ExprKind::Deref(expr) => {
            constant(body, *expr)
        }
        ExprKind::For { iter: ForIter::Elements { seq, .. } | ForIter::Consume { seq }, .. } => constant(body, *seq),
        _ => None,
    }
}

/// The warning for the key `text` at `again`, given before at `first`, in the entry at `entry`.
fn duplicate(module: ModuleId, (first, again): (Span, Span), entry: Span, text: &str) -> Diag {
    Diag::warning(module, again, format!("the key `{text}` is given twice in this map literal"))
        .local_label(first, "the key is first given here")
        .local_label(again, "this entry replaces the first one")
        .note(
            "a later entry with the same key replaces the earlier one, as a repeated `insert` does: the earlier value \
             is lost",
        )
        .fix(Fix::replace("remove this entry", entry, ""))
        .note(Lint::DuplicateKey.allow_note())
}
