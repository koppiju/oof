//! Changes of places that a `lock` block holds only for reading (`docs/language-reference/src/concurrency.md`): a
//! place reached through the binding of a read lock on shared-mutable storage, or of an inner read lock in it (D142),
//! is reported with the write locks that allow the change, instead of as a place behind an immutable link.
//!
//! The diagnostic proposes an inner write lock on just the part that changes (the nearest element or struct value
//! around the changed place that is a valid inner lock target), which lets other tasks change other parts at the
//! same time, and the write lock of the whole place the block holds.

use crate::datastructures::ir::hir::{ExprId, ExprKind, LocalId};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::TyKind;
use crate::passes::type_checker::Checker;
use crate::passes::type_checker::place::Change;
use crate::utils::diag::{Diag, Edit, Label};

use super::inner_locks::HeldKind;

impl Checker<'_> {
    /// Reports the `change` at `span` of the place `e` if it is immutable because a `lock` block holds it only for
    /// reading: `e` is reached through the binding of a read lock on shared-mutable storage (or of an inner read lock
    /// in it), and that binding is what makes it read-only. Returns whether it reported.
    pub(in crate::passes::type_checker) fn report_read_locked(
        &mut self,
        e: ExprId,
        span: Span,
        change: Change<'_>,
    ) -> bool {
        let Some((base, base_use)) = self.place_base(e) else { return false };
        let Some((block, held)) = self.held(base) else { return false };
        let root = match held.kind {
            HeldKind::SyncRead => base,
            HeldKind::Inner { root, .. } => root,
            HeldKind::SyncWrite | HeldKind::View => return false,
        };
        let holder = held.text.clone();
        let frame = held.frame.is_some();
        // a read-only owner (or a link) inside the storage freezes the place under any lock
        if self.frozen(e) != Some(base_use) {
            return false;
        }
        let text = self.source_text(self.ex(e).span);
        // (the use of the frame's binding needs no report of its own)
        self.b.navigations.insert(base_use);
        let how = if frame { "locked as part of a frame" } else { "locked for reading" };
        let title = match change {
            Change::Assign(_) => format!("cannot write `{text}` here: it is only {how}"),
            Change::Other(what) => format!("{what}: `{text}` is only {how}"),
        };
        let header = self.b.held_locks[block].header;
        let root_label = self.sync_root_label(root);
        let mut d = self
            .err(span, title)
            .local_label(header, match frame {
                true => format!("this block locks `{holder}` as a frame"),
                false => format!("this block locks `{holder}` only for reading"),
            })
            .with_label_opt(root_label)
            .note(match frame {
                true => {
                    "a frame only keeps the structure of its place: other tasks may write the same part at the same \
                     time; a write lock makes the change exclusive"
                }
                false => {
                    "tasks share `sync` storage: other tasks may hold read locks on it at the same time, so a read \
                     lock keeps it unchanged; a write lock makes the change exclusive"
                }
            });
        if let Some(via) = self.root_place(root).and_then(|p| self.read_only_sync(p)) {
            let (via_text, ts) = (self.source_text(self.ex(via).span), self.ty_str(self.ety(via)));
            let d = d.hint(format!(
                "`{via_text}` has the type `{ts}`, which lends the storage only for read locks: reach it through a \
                 `&mut sync T` link or a `*mut sync T` owner, and lock the part you change for writing"
            ));
            self.emit(d);
            return true;
        }
        let part = self.inner_lock_part(e, base_use);
        if let Some(part) = part {
            d = self.with_inner_lock_hint(d, part, base, block, change);
        }
        let whole = if part.is_some() { "or lock all of" } else { "lock all of" };
        let fix = self.write_lock_fix(base, whole);
        self.emit(d.fix(fix));
        true
    }

    /// Adds the hint to change `part` (around the changed place) under an inner write lock to `d`: a fix
    /// that wraps an assignment into the inner `lock` block if the block holding `part` is the innermost one and the
    /// assignment reads no other place under the lock, the text of the block otherwise. The blocks around it that hold
    /// their places for reading, from the one with the binding `base` outwards, have to become frames.
    fn with_inner_lock_hint(
        &mut self,
        d: Diag,
        part: ExprId,
        base: LocalId,
        block: usize,
        change: Change<'_>,
    ) -> Diag {
        let part_span = self.ex(part).span;
        let part_text = self.source_text(part_span);
        let assignment = match change {
            Change::Assign(a) if a.lo == part_span.lo && part_span.hi <= a.hi => Some(a),
            _ => None,
        };
        let rest = assignment.map_or(String::new(), |a| self.source_text(Span::new(part_span.hi, a.hi)));
        let name = self.fresh_binding_name(part, &rest);
        let readers = self.reading_holders(base);
        let innermost = block + 1 == self.b.held_locks.len();
        if !innermost {
            let inner = self.source_text(self.b.held_locks[self.b.held_locks.len() - 1].header);
            let hint = format!(
                "locks nest in tree order: write it outside of the inner block `{inner} {{ .. }}`, locking just the \
                 part you change: `lock {part_text} as mut {name} {{ .. }}`"
            );
            return d.hint(self.with_frames(hint, readers).title);
        }
        let held_names: Vec<String> =
            self.b.held_locks.iter().flat_map(|b| &b.bindings).map(|h| self.b.local(h.local).name.clone()).collect();
        let reads_held = identifiers(&rest).any(|w| held_names.iter().any(|n| n == w));
        if let Some(a) = assignment.filter(|_| !reads_held) {
            let block = format!("lock {part_text} as mut {name} {{ {name}{} }}", rest.trim_end());
            let title = format!("lock just the part you change for writing: `{block}`");
            let mut fix = self.with_frames(title, readers);
            fix.edits.push(Edit { span: a, text: block });
            return d.fix(fix);
        }
        let hint = format!("lock just the part you change for writing: `lock {part_text} as mut {name} {{ .. }}`");
        d.hint(self.with_frames(hint, readers).title)
    }

    /// The part of the changed place `e` (reached through the binding used at `base_use`) to propose for an inner
    /// write lock: from `e` outwards, the nearest element or struct, tuple or array value, else the innermost lock
    /// target. Only places written as a prefix of `e` that do not lie in the inline payload of an optional are lock
    /// targets.
    fn inner_lock_part(&mut self, e: ExprId, base_use: ExprId) -> Option<ExprId> {
        let lo = self.ex(e).span.lo;
        let mut parts = Vec::new();
        let mut cur = e;
        loop {
            cur = match self.ex(cur).kind {
                ExprKind::Field { base, .. } | ExprKind::Index { base, .. } | ExprKind::Unwrap(base) => {
                    if self.ex(cur).span.lo == lo && !self.points_into_inline_payload(cur) {
                        parts.push(cur);
                    }
                    base
                }
                ExprKind::Deref(x) if x != base_use => x,
                _ => break,
            };
        }
        let nearest = parts.iter().copied().find(|&p| {
            let element = matches!(self.ex(p).kind, ExprKind::Index { .. });
            let t = self.ety(p);
            let aggregate = matches!(
                self.kind_of(t),
                TyKind::Struct { .. } | TyKind::Tuple(_) | TyKind::Array { .. } | TyKind::Buffer(_)
            );
            element || aggregate
        });
        nearest.or(parts.first().copied())
    }

    /// A name for the binding of an inner lock on `part` that no variable in scope has and that the code `rest`
    /// moved into the block does not use: the initial of the field (or of the type of the element), then the whole
    /// word, then numbered.
    fn fresh_binding_name(&mut self, part: ExprId, rest: &str) -> String {
        let word = match self.ex(part).kind {
            ExprKind::Field { field: Some(f), .. } => self.program.def(f).name.clone(),
            _ => match self.kind_of(self.ety(part)) {
                TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => self.program.def(def).name.to_lowercase(),
                _ => "v".to_string(),
            },
        };
        let initial: String = word.chars().take(1).flat_map(char::to_lowercase).collect();
        let used = |n: &str| self.b.lookup(n).is_some() || identifiers(rest).any(|w| w == n);
        [initial, word.clone()]
            .into_iter()
            .chain((2..).map(|i| format!("{word}{i}")))
            .find(|n| !n.is_empty() && !used(n))
            .expect("a fresh name")
    }

    /// The place locked by the held binding `root`.
    fn root_place(&self, root: LocalId) -> Option<ExprId> {
        self.held(root).map(|(_, h)| h.place)
    }

    /// A label at the declaration of the shared-mutable storage that the held binding `root` locks: a `sync`
    /// variable or global, or the variable of a link or owner to it.
    fn sync_root_label(&mut self, root: LocalId) -> Option<Label> {
        let place = self.root_place(root)?;
        match self.ex(place).kind {
            ExprKind::Static(d) => {
                let name = self.program.def(d).name.clone();
                Some(self.def_label(d, format!("`{name}` is declared `sync` here: tasks share it")))
            }
            ExprKind::Local(l) => {
                let decl = self.b.local(l);
                Some(self.here(decl.span, format!("`{}` is declared `sync` here: tasks share it", decl.name)))
            }
            ExprKind::Deref(x) => match self.ex(x).kind {
                ExprKind::Local(l) => {
                    let (name, span, ty) = (self.b.local(l).name.clone(), self.b.local(l).span, self.b.local(l).ty);
                    let ts = self.ty_str(ty);
                    Some(self.here(span, format!("`{name}` reaches storage that tasks share: it has the type `{ts}`")))
                }
                _ => None,
            },
            _ => None,
        }
    }
}

/// The identifiers (and other words) in the source text `t`.
fn identifiers(t: &str) -> impl Iterator<Item = &str> {
    t.split(|c: char| !(c.is_alphanumeric() || c == '_')).filter(|w| !w.is_empty())
}
