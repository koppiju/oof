//! Which expressions may name `sync` storage (`docs/language-reference/src/concurrency.md#shared-variables`).
//!
//! `sync` storage and everything it owns can be used only in a `lock` block of it, through the binding of the block.
//! So a `sync` variable, or the target of a link to or an owner of shared storage (`*l`), may be named by exactly two
//! expressions: as the whole place of a `lock` target and as the whole operand of a `&` (which makes a `&sync T`, not
//! an access). [`SyncOperand`] is that one expression. The permission does not extend to the expressions inside of
//! it: in `&*s`, `s` is read to find the object it owns, and a block in the operand is ordinary code.

use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::type_checker::Checker;
use crate::utils::diag::{Diag, Label};

use super::unparen;

/// The expression that may name `sync` storage, with what the error for a part of such storage shows.
#[derive(Debug)]
pub(crate) struct SyncOperand {
    /// the expression itself, without parentheses
    node: ast::NodeId,
    /// the expressions its place is reached through: `s.p` and `s` for `*s.p`
    way: Vec<ast::NodeId>,
    /// the place of a `lock` target, or a whole `&` expression
    span: Span,
    /// whether the storage is locked or linked to for writing
    mutable: bool,
    locks: bool,
}

impl SyncOperand {
    /// The operand of the link expression `&operand` / `&mut operand` at `span`.
    pub(super) fn linked(operand: &ast::Expr, span: Span, mutable: bool) -> SyncOperand {
        SyncOperand { node: unparen(operand).id, way: way_to(operand), span, mutable, locks: false }
    }

    /// The place of the `lock` target `t`.
    pub(super) fn locked(t: &ast::LockTarget) -> SyncOperand {
        SyncOperand { node: unparen(&t.place).id, way: way_to(&t.place), span: t.place.span, mutable: t.mutable, locks: true }
    }
}

/// The place expressions that the place `e` is a part or the target of, from the outside in.
fn way_to(e: &ast::Expr) -> Vec<ast::NodeId> {
    let mut way = Vec::new();
    let mut e = unparen(e);
    while let ast::ExprKind::Field { base, .. }
    | ast::ExprKind::Index { base, .. }
    | ast::ExprKind::Unwrap(base)
    | ast::ExprKind::Unary { op: ast::UnOp::Deref, operand: base } = &e.kind
    {
        e = unparen(base);
        way.push(e.id);
    }
    way
}

impl<'p> Checker<'p> {
    /// Whether the expression `origin` may name `sync` storage (see the module documentation).
    pub(super) fn may_be_sync(&self, origin: ast::NodeId) -> bool {
        self.b.sync_operand.as_ref().is_some_and(|o| o.node == origin)
    }

    /// The error for the dereference `origin` at `span` if its `target` is shared storage that it may not name.
    pub(super) fn sync_access_error(&mut self, target: TyId, span: Span, origin: ast::NodeId) -> Option<Diag> {
        let refused = !self.may_be_sync(origin) && matches!(self.kind_of(target), TyKind::Sync { .. });
        refused.then(|| self.sync_outside_lock(span, origin, "`sync` storage", None))
    }

    /// The error for the expression `origin` at `span`, which names shared storage outside of a `lock` block: `what`
    /// names the storage, `declared` labels its `sync` declaration.
    pub(super) fn sync_outside_lock(
        &self,
        span: Span,
        origin: ast::NodeId,
        what: &str,
        declared: Option<Label>,
    ) -> Diag {
        let storage = self.source_text(span);
        let part_of = self.b.sync_operand.as_ref().filter(|o| o.way.contains(&origin));
        let Some(o) = part_of else {
            return self
                .err(span, format!("{what} can only be accessed in a `lock` block"))
                .with_label_opt(declared)
                .note("other threads may change `sync` storage at any time; the lock excludes them")
                .hint(format!("write `lock {storage} as v {{ .. }}` (or `as mut v` to modify it)"));
        };
        // the part in terms of the binding, also where the storage is read again in an index
        let inside = renamed(&self.source_text(o.span), &storage, "v");
        let binding = if o.mutable { "mut v" } else { "v" };
        let block = format!("lock {storage} as {binding} {{ .. }}");
        let owner = if declared.is_some() { what } else { "the storage behind this link or owner is `sync` and" };
        let owned = format!("{owner} owns this part: its lock protects everything that is reached from it");
        if o.locks {
            self.err(o.span, "a part of `sync` storage cannot be locked on its own")
                .with_label_opt(declared)
                .note(owned)
                .hint(format!("lock all of it with `{block}` and use the part as `{inside}` in the block"))
        } else {
            self.err(span, format!("{what} can only be accessed in a `lock` block"))
                .with_label_opt(declared)
                .note(owned)
                .hint(format!("write `{block}` and link to the part as `{inside}` in the block"))
        }
    }
}

/// The source text `t` with every use of the place `storage` replaced by `binding`: whole words that are no field of
/// something else. The parentheses that a dereference needed go with it (`(*o).f` becomes `v.f`).
fn renamed(t: &str, storage: &str, binding: &str) -> String {
    let in_word = |c: char| c.is_alphanumeric() || c == '_';
    let mut out = String::new();
    let mut rest = t;
    while let Some((before, mut after)) = rest.split_once(storage) {
        out.push_str(before);
        let inside_word = out.ends_with(in_word) && storage.starts_with(in_word) || after.starts_with(in_word);
        let field = out.ends_with('.') && !out.ends_with("..");
        if inside_word || field {
            out.push_str(storage);
        } else {
            let opened = out.strip_suffix('(').filter(|o| !o.ends_with(|c| in_word(c) || c == ']' || c == ')'));
            if let (Some(opened), Some(closed)) = (opened.map(str::len), after.strip_prefix(')')) {
                out.truncate(opened);
                after = closed;
            }
            out.push_str(binding);
        }
        rest = after;
    }
    out + rest
}

#[cfg(test)]
mod tests {
    use super::renamed;

    #[test]
    fn renames_uses_of_the_storage_only() {
        assert_eq!(renamed("s.a[s.n as usize]", "s", "v"), "v.a[v.n as usize]");
        assert_eq!(renamed("&mut *s.s[xs[s.i]..s.is]", "s", "v"), "&mut *v.s[xs[v.i]..v.is]");
        assert_eq!(renamed("(*o).a[*o2]", "*o", "v"), "v.a[*o2]");
        assert_eq!(renamed("s.a[at(s)]", "s", "v"), "v.a[at(v)]");
    }
}
