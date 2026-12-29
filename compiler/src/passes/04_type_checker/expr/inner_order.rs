//! The order of inner locks (D142, `docs/language-reference/src/concurrency.md#hierarchical-locks`): why tasks that lock
//! places inside shared-mutable storage never wait for each other in a circle.
//!
//! All places are ordered: a place comes before its parts, the fields of a value in the order of their declaration,
//! the elements of an array by index. A thread waits only for a place that comes after everything it holds. Inner locks are
//! nested along one path of the ownership tree (`inner_locks`), so what a thread holds beside that path are the *other
//! targets* of the blocks around it, and one comparison per block is enough:
//!
//! - **The last one is opened.** Of a block with several targets, only the last one in the order can be locked further.
//! - **One is opened at a time.** All targets of an inner block lie in one target of the block around it.
//!
//! A thread waits only inside of frames (`as frame`), also for an inner lock that only reads: another task may write there.
//! A target held for writing, and everything inside of it, belongs to the thread: it never waits there, and both rules
//! don't apply. Neither do they inside of a target held for reading, where no other task writes.
//!
//! Fields and constant indices are decided here. Two other indices are compared at run time where the compiler doesn't
//! prove their order (`mir::RtOpKind::CheckOpenedElement`), and the targets of a block on several roots with the lock order
//! of the program (`mir::RtOpKind::CheckOpenedRoot`, `hbc::concurrency::deadlocks`).

use super::inner_locks::{HeldBinding, HeldBlock, HeldKind, projection_base};
use crate::datastructures::ir::hir::{ExprId, ExprKind, HeldBeside, Intrinsic, Lit, LocalId};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::TyKind;
use crate::passes::type_checker::Checker;
use crate::utils::diag::{Diag, Fix};

/// The inner locks taken through a held binding: which one was taken first, and whether there are more.
#[derive(Debug, Clone)]
pub(in crate::passes::type_checker) struct Opened {
    pub place: ExprId,
    pub span: Span,
    /// the binding of the inner lock as its block writes it (`mut s`)
    pub binding: String,
    /// the locked place is the only target of the only block that opens the binding, and is not a frame itself
    pub alone: bool,
}

/// An error of the order of inner locks. It counts only if the lock of the root is a frame.
#[derive(Debug)]
pub(in crate::passes::type_checker) struct OrderError {
    root: LocalId,
    diag: Diag,
}

/// How two targets of one block are ordered.
enum SiblingOrder {
    Before,
    After,
    /// by the first index in which they may differ, the `n`-th one of both (`None`: it doesn't show where they part)
    ByIndex(Option<usize>),
}

impl Checker<'_> {
    /// Records the inner lock `opened`, taken through the binding `base`.
    pub(super) fn record_opened(&mut self, base: LocalId, opened: Opened) {
        let Some(h) = self.held_mut(base) else { return };
        match &mut h.opened {
            Some(first) => first.alone = false,
            none => *none = Some(opened),
        }
    }

    /// Whether the thread holds all of the place of `h`, or of one around it, for writing or for reading. No other task holds
    /// anything in it that conflicts with an inner lock there, so the thread never waits in it.
    fn is_held_whole(&self, h: &HeldBinding) -> bool {
        h.mutable
            || h.frame.is_none()
            || match h.kind {
                HeldKind::Inner { base, .. } => self.held(base).is_some_and(|(_, b)| self.is_held_whole(b)),
                _ => false,
            }
    }

    /// The other targets of the finished block `block` that the thread holds while it waits for a lock inside the target
    /// `i`, unless they certainly come before it. Records an error for one that certainly comes after it.
    pub(super) fn held_beside(&mut self, block: &HeldBlock, i: usize) -> Vec<HeldBeside> {
        let h = &block.bindings[i];
        let waits = h.frame.is_some() && !self.is_held_whole(h);
        if !waits || h.opened.is_none() || block.bindings.len() == 1 {
            return Vec::new();
        }
        let others = || block.bindings.iter().enumerate().filter(|(n, _)| *n != i);
        let HeldKind::Inner { root, .. } = h.kind else {
            // the lock order of the program decides about other roots; other storage is no lock
            let roots = others().filter(|(_, o)| matches!(o.kind, HeldKind::SyncRead | HeldKind::SyncWrite));
            return roots.map(|(target, _)| HeldBeside { target, index: None }).collect();
        };
        let places: Vec<ExprId> = block.bindings.iter().map(|b| b.place).collect();
        let stay = self.indices_stay(&places);
        let mut out = Vec::new();
        for (target, other) in others() {
            match self.sibling_order(other.place, h.place, stay) {
                SiblingOrder::Before => {}
                SiblingOrder::ByIndex(index) => out.push(HeldBeside { target, index }),
                SiblingOrder::After => {
                    let diag = self.opened_too_early(block, h, other);
                    self.b.inner_order_errors.push(OrderError { root, diag });
                    return Vec::new();
                }
            }
        }
        out
    }

    /// Checks that the targets of an inner block come through one binding of the block around it, unless the thread holds
    /// all of them for writing or for reading. Targets that come through no binding are reported elsewhere: other storage
    /// cannot be locked together with inner places, and an inner place outside of the innermost block cannot be locked at all.
    pub(super) fn check_opens_one(&mut self, targets: &[(ExprId, Span, Option<LocalId>)]) {
        let Some((_, first_span, Some(first))) = targets.first() else { return };
        let Some((_, span, _)) = targets.iter().find(|(.., t)| t.is_some_and(|base| base != *first)) else { return };
        let Some((block, held)) = self.held(*first) else { return };
        let HeldKind::Inner { root, .. } = held.kind else { return };
        let owned = |t: &Option<LocalId>| t.and_then(|b| self.held(b)).is_some_and(|(_, h)| self.is_held_whole(h));
        if targets.iter().all(|(.., t)| owned(t)) {
            return;
        }
        let header = self.b.held_locks[block].header;
        let (a, b) = (self.source_text(*first_span), self.source_text(*span));
        let diag = self
            .err(*span, format!("potential deadlock: `{a}` and `{b}` are inside two different targets of the block around them"))
            .local_label(header, "this `lock` block holds both targets until its end")
            .local_label(*first_span, format!("`{a}` is inside one of them"))
            .local_label(*span, format!("`{b}` is inside another one"))
            .note(ORDER_NOTE)
            .hint("lock both places in the outer block instead of what is around them");
        self.b.inner_order_errors.push(OrderError { root, diag });
    }

    /// Whether every variable keeps its value while the indices of the places `places` of one block are evaluated: they only
    /// read variables and compute with built-in numbers. A call, an assignment, an operator of another type or a destructor
    /// could change a variable that another index uses, so everything that is not listed here counts as a change.
    pub(super) fn indices_stay(&mut self, places: &[ExprId]) -> bool {
        let mut indices: Vec<ExprId> = places.iter().flat_map(|p| self.place_indices(*p)).collect();
        while let Some(e) = indices.pop() {
            let kind = self.ex(e).kind.clone();
            let reads = match &kind {
                ExprKind::Lit(_) | ExprKind::Local(_) | ExprKind::Const(_) | ExprKind::Field { .. } => true,
                ExprKind::Intrinsic { kind: Intrinsic::Len, .. } => true,
                ExprKind::Unary { .. } | ExprKind::Binary { .. } | ExprKind::Cast(_) => {
                    kind.children().0.into_iter().all(|x| self.is_built_in_value(x))
                }
                _ => false,
            };
            if !reads {
                return false;
            }
            indices.extend(kind.children().0);
        }
        true
    }

    /// Whether `e` has a built-in type without parts: a number, `u1` or `char`.
    fn is_built_in_value(&mut self, e: ExprId) -> bool {
        let ty = self.ety(e);
        matches!(self.kind_of(ty), TyKind::Bool | TyKind::Char | TyKind::Int(_) | TyKind::IntVar(_) | TyKind::Float(_))
    }

    /// The variable that the index `e` is, if it is the same index wherever a target of its block uses it (`stay`:
    /// [`Self::indices_stay`] of the block). The indices of other expressions are never taken for the same.
    pub(super) fn index_variable(&self, e: ExprId, stay: bool) -> Option<LocalId> {
        match self.ex(e).kind {
            ExprKind::Local(l) if stay || !self.b.local(l).mutable => Some(l),
            _ => None,
        }
    }

    /// The index expressions of the place `e`, from its base outwards.
    fn place_indices(&self, e: ExprId) -> Vec<ExprId> {
        let index = |s: ExprId| match self.ex(s).kind {
            ExprKind::Index { index, .. } => Some(index),
            _ => None,
        };
        self.place_steps(e).into_iter().filter_map(index).collect()
    }

    /// At the end of the block that locks the root `root`: reports the errors of the order of its inner locks if the root is
    /// held as a frame (`frame`), and forgets them otherwise.
    pub(super) fn finish_inner_order(&mut self, root: LocalId, frame: bool) {
        let all = std::mem::take(&mut self.b.inner_order_errors);
        let (mine, others): (Vec<OrderError>, Vec<OrderError>) = all.into_iter().partition(|e| e.root == root);
        self.b.inner_order_errors = others;
        if frame {
            mine.into_iter().for_each(|e| self.emit(e.diag));
        }
    }

    /// The order of the target `held` of a block relative to its target `opened`. They don't overlap and are found
    /// through the same arrays, owners and optionals (`check_inner_block`), so they part at a field or an index.
    /// `stay`: see [`Self::indices_stay`].
    fn sibling_order(&self, held: ExprId, opened: ExprId, stay: bool) -> SiblingOrder {
        let (a, b) = (self.place_steps(held), self.place_steps(opened));
        let mut same_indices = 0;
        for (x, y) in a.into_iter().zip(b) {
            match (&self.ex(x).kind, &self.ex(y).kind) {
                (ExprKind::Field { index: i, .. }, ExprKind::Field { index: j, .. }) => match i.cmp(j) {
                    std::cmp::Ordering::Equal => {}
                    std::cmp::Ordering::Less => return SiblingOrder::Before,
                    std::cmp::Ordering::Greater => return SiblingOrder::After,
                },
                (ExprKind::Index { index: i, .. }, ExprKind::Index { index: j, .. }) => {
                    let (i, j) = (*i, *j);
                    match (&self.ex(i).kind, &self.ex(j).kind) {
                        (ExprKind::Lit(Lit::Int(m)), ExprKind::Lit(Lit::Int(n))) if m == n => same_indices += 1,
                        (ExprKind::Lit(Lit::Int(m)), ExprKind::Lit(Lit::Int(n))) if m < n => return SiblingOrder::Before,
                        (ExprKind::Lit(Lit::Int(_)), ExprKind::Lit(Lit::Int(_))) => return SiblingOrder::After,
                        (ExprKind::Local(_), ExprKind::Local(n)) if self.index_variable(i, stay) == Some(*n) => {
                            same_indices += 1
                        }
                        _ => return SiblingOrder::ByIndex(Some(same_indices)),
                    }
                }
                (ExprKind::Unwrap(_), ExprKind::Unwrap(_)) | (ExprKind::Deref(_), ExprKind::Deref(_)) => {}
                _ => break,
            }
        }
        SiblingOrder::ByIndex(None)
    }

    /// The projections of the place `e`, from its base outwards.
    fn place_steps(&self, e: ExprId) -> Vec<ExprId> {
        let mut out = Vec::new();
        let mut cur = e;
        while let Some(base) = projection_base(&self.ex(cur).kind) {
            out.push(cur);
            cur = base;
        }
        out.reverse();
        out
    }

    /// The error for a lock inside the target `h` of `block`, whose target `later` comes after `h`.
    fn opened_too_early(&self, block: &HeldBlock, h: &HeldBinding, later: &HeldBinding) -> Diag {
        let opened = h.opened.as_ref().expect("a binding that inner locks are taken through");
        let part = self.source_text(opened.span);
        let msg = format!(
            "potential deadlock: `{part}` is locked while `{}` is held, which comes later in the lock order",
            later.text
        );
        let diag = self
            .err(opened.span, msg)
            .local_label(block.header, format!("this `lock` block holds `{}` until its end", later.text))
            .local_label(opened.span, format!("a part of `{}` is locked here", h.text))
            .note(ORDER_NOTE);
        self.order_remedies(diag, block, h, opened)
    }

    /// `diag` with the ways out that are possible for the frame `h`: lock only the part in the outer block, lock all of `h`
    /// for writing, or, if nothing in it is written, hold it for reading, which needs no inner lock.
    fn order_remedies(&self, diag: Diag, block: &HeldBlock, h: &HeldBinding, opened: &Opened) -> Diag {
        // the header of `block` with another target in the place of `h`
        let header = |instead: String| {
            let target = |b: &HeldBinding| match b.local == h.local {
                true => instead.clone(),
                false => format!("{} as {}{}", b.text, target_word(b.mutable, b.frame.is_some()), self.b.local(b.local).name),
            };
            format!("lock {}", block.bindings.iter().map(target).collect::<Vec<_>>().join(", "))
        };
        let binding = self.b.local(h.local);
        if h.frame != Some(true) {
            let reading = header(format!("{} as {}", h.text, binding.name));
            return diag.hint(format!(
                "nothing in `{}` is written here: lock it for reading, then its parts are read without locks of their own: \
                 `{reading}`",
                h.text
            ));
        }
        let diag = match self.part_in_outer_block(h, opened) {
            Some(part) => diag.hint(format!(
                "lock only the part, together with the others, and leave out the inner block: `{}`",
                header(format!("{part} as {}", opened.binding))
            )),
            None => diag,
        };
        let whole = header(format!("{} as mut {}", h.text, binding.name));
        let fix = format!("lock `{}` for writing, then its parts need no lock of their own: `{whole}`", h.text);
        let word = h.frame_word.expect("a frame has the word");
        diag.fix(Fix::replace(fix, word, "mut"))
    }

    /// The place that the only inner block of the target `h` locks for writing, written as the outer block can name it: it
    /// is reached from the binding by fields alone.
    fn part_in_outer_block(&self, h: &HeldBinding, opened: &Opened) -> Option<String> {
        let fields = self.place_steps(opened.place).iter().skip(1).all(|e| matches!(self.ex(*e).kind, ExprKind::Field { .. }));
        let text = self.source_text(opened.span);
        let rest = text.strip_prefix(self.b.local(h.local).name.as_str())?;
        (opened.alone && fields && rest.starts_with('.')).then(|| format!("{}{rest}", h.text))
    }
}

/// The word before the binding of a `lock` target, with a space.
pub(super) fn target_word(mutable: bool, frame: bool) -> &'static str {
    match (mutable, frame) {
        (true, _) => "mut ",
        (false, true) => "frame ",
        (false, false) => "",
    }
}

/// Why inner locks are ordered.
const ORDER_NOTE: &str = "another task may hold a part of the one place and wait for the other one, while this task holds \
     that and waits for the part: both would wait forever. So of the places that a `lock` block locks together, only the last \
     one can be locked further; fields count in the order of their declaration, elements by their index";
