//! Inner locks (D142, `docs/language-reference/src/concurrency.md#hierarchical-locks`): inside a `lock` block that
//! holds a shared-mutable root as a *frame*, places inside the root are locked further through the block's binding
//! (`lock w as frame f { lock f.players[i].stats as mut s { .. } }`), so that several tasks write different parts at
//! the same time.
//!
//! The rules checked here keep them free of data races and deadlocks:
//!
//! - **Tree order.** An inner lock is taken on a place reached through a binding of the *innermost* enclosing
//!   `lock` block, so a thread nests its locks along one path of the root's ownership tree and holds at most one
//!   lock per level. Places next to each other (siblings) are locked together in one block.
//! - **One block, one frame.** The targets of a block are all inner locks through the bindings of the innermost
//!   block, or none is. Two of them must not overlap, and they may differ only after the last growable array, owner
//!   or optional on their way: the places the block reads to find them are the same for all targets, which the
//!   runtime marks before reading them.
//! - **In order.** Of the targets of a block, only the last one is locked further ([`super::inner_order`]).
//! - **Parts, not the whole.** An inner lock through the binding of a block that holds its place for reading locks
//!   a part of that place (at least one projection), never the place itself: the frame keeps the structure of its
//!   place unchanged while it reads it without a mark of its own (`ps.len` of the root), and a thread waiting for the
//!   place it already marks would wait for other threads that mark it as well (a cycle).
//! - **Writes need frames.** A read lock keeps everything in its place unchanged, so no inner lock in it writes: all
//!   blocks around an inner write lock, up to the root or an inner write lock, are frames (D-2026-12-17f).
//! - **Frames are only navigated.** Other tasks write parts of a place held as a frame, so its binding is only used to
//!   name the places of inner locks, and for the length of a growable array it holds itself (`ps.len`), which no other
//!   task can change.
//!
//! Links taken through the binding of an inner lock cannot outlive its block (the rule for all `lock` bindings).

use std::collections::{HashMap, HashSet};

use super::inner_order::Opened;
use crate::datastructures::ir::ast;
use crate::datastructures::ir::hir::{ExprId, ExprKind, Intrinsic, LocalId};
use crate::datastructures::span::Span;
use crate::datastructures::types::ty::TyKind;
use crate::passes::type_checker::Checker;
use crate::utils::diag::{Edit, Fix};

/// A `lock` block whose body is being checked.
#[derive(Debug)]
pub(in crate::passes::type_checker) struct HeldBlock {
    /// the header `lock a as x, ..` (diagnostics about a block are located on it, D141)
    pub header: Span,
    pub bindings: Vec<HeldBinding>,
}

/// A binding of a [`HeldBlock`].
#[derive(Debug)]
pub(in crate::passes::type_checker) struct HeldBinding {
    pub local: LocalId,
    pub kind: HeldKind,
    /// the locked place
    pub place: ExprId,
    /// the place's source text (`r.players[i]`)
    pub text: String,
    /// the place is locked for writing
    pub mutable: bool,
    /// the place is held `as frame`: `Some(true)` if an inner lock in it, or one nested in them, writes
    pub frame: Option<bool>,
    /// the word `frame` of the header
    pub frame_word: Option<Span>,
    /// the inner locks taken through the binding (`inner_order`)
    pub opened: Option<Opened>,
}

/// What the binding of a held block holds.
#[derive(Debug, Clone, Copy, PartialEq)]
pub(in crate::passes::type_checker) enum HeldKind {
    /// the lock of a shared-mutable root, for reading
    SyncRead,
    /// the lock of a shared-mutable root, for writing (inner locks under it are held views as on other storage)
    SyncWrite,
    /// an inner lock under the root locked by the binding `root`, taken through the binding `base`
    Inner { root: LocalId, base: LocalId },
    /// a held view of ordinary storage
    View,
}

/// An inner lock target found by [`Checker::inner_target`].
pub(in crate::passes::type_checker) struct InnerTarget {
    /// the binding the place is reached through, and the use of it in the place
    pub base: LocalId,
    pub base_use: ExprId,
    /// the binding of the root lock
    pub root: LocalId,
}

impl Checker<'_> {
    /// The binding of a held block `e` is reached through, by projections that stay inside the storage (fields,
    /// elements, payloads, targets of owners), with the use of the binding.
    pub(super) fn place_base(&mut self, e: ExprId) -> Option<(LocalId, ExprId)> {
        match self.ex(e).kind.clone() {
            ExprKind::Field { base, .. } | ExprKind::Index { base, .. } | ExprKind::Unwrap(base) => {
                self.place_base(base)
            }
            ExprKind::Deref(x) => match self.ex(x).kind {
                ExprKind::Local(l) if self.b.info(l).lock_alias => Some((l, x)),
                _ => {
                    let t = self.ety(x);
                    match self.kind_of(t) {
                        TyKind::Owner { target, .. } if !matches!(self.kind_of(target), TyKind::Sync { .. }) => {
                            self.place_base(x)
                        }
                        _ => None,
                    }
                }
            },
            _ => None,
        }
    }

    /// The held binding `l`: the index of its block and the binding.
    pub(super) fn held(&self, l: LocalId) -> Option<(usize, &HeldBinding)> {
        let blocks = self.b.held_locks.iter().enumerate().rev();
        blocks.into_iter().find_map(|(i, b)| b.bindings.iter().find(|h| h.local == l).map(|h| (i, h)))
    }

    /// The held binding `l`, to change it.
    pub(super) fn held_mut(&mut self, l: LocalId) -> Option<&mut HeldBinding> {
        self.b.held_locks.iter_mut().rev().flat_map(|b| b.bindings.iter_mut()).find(|h| h.local == l)
    }

    /// If the lock target `place` (not shared-mutable storage itself) is an inner lock: the place is reached through
    /// a binding of a held block whose root lock reads.
    pub(super) fn inner_target(&mut self, place: ExprId) -> Option<InnerTarget> {
        let (base, base_use) = self.place_base(place)?;
        let (_, held) = self.held(base)?;
        let root = match held.kind {
            HeldKind::SyncRead => base,
            HeldKind::Inner { root, .. } => root,
            HeldKind::SyncWrite | HeldKind::View => return None,
        };
        Some(InnerTarget { base, base_use, root })
    }

    /// Whether the lock target `t` holds its place as a frame. Only `sync` storage locked for reading and its parts
    /// can be frames; `as frame` on other storage is reported.
    pub(super) fn check_frame_target(&mut self, t: &ast::LockTarget, kind: HeldKind) -> bool {
        let Some(word) = t.frame else { return false };
        if matches!(kind, HeldKind::SyncRead | HeldKind::Inner { .. }) {
            return true;
        }
        let text = self.source_text(t.place.span);
        let d = self
            .err(t.place.span, format!("cannot lock `{text}` as a frame: no other task can use it in this block"))
            .note(
                "a frame lets several tasks write different parts of one `sync` value at the same time; other storage, \
                 and the parts of a value locked for writing, belong to the block alone",
            )
            .hint(format!("lock it with `as {0}` or `as mut {0}` and use `{0}` directly", t.binding.name));
        self.emit(d.fix(Fix::replace(format!("lock it for writing: `as mut {}`", t.binding.name), word, "mut")));
        false
    }

    /// Checks the tree order of the inner lock target `place` (see the module documentation).
    pub(super) fn check_inner_target(&mut self, t: &InnerTarget, place: ExprId, span: Span) {
        self.b.navigations.insert(t.base_use);
        let innermost = self.b.held_locks.len().saturating_sub(1);
        let (block, _) = self.held(t.base).expect("held base");
        if block != innermost {
            let inner = &self.b.held_locks[innermost];
            let names: Vec<String> = inner.bindings.iter().map(|h| format!("`{}`", h.text)).collect();
            let header = inner.header;
            let siblings =
                inner.bindings.iter().all(|h| matches!(h.kind, HeldKind::Inner { base, .. } if base == t.base));
            let this = self.source_text(self.ex(place).span);
            let hint = match siblings {
                true => format!(
                    "lock the places together in one block: `lock {}, {this} as .. {{ .. }}`",
                    inner.bindings.iter().map(|h| format!("{} as ..", h.text)).collect::<Vec<_>>().join(", ")
                ),
                false => {
                    format!("lock `{this}` outside of the inner block, or through the binding of the innermost block")
                }
            };
            let d = self
                .err(span, format!("`{this}` is not inside the place the innermost `lock` block holds"))
                .local_label(header, format!("this block holds {} until its end", names.join(", ")))
                .note(
                    "locks inside `sync` storage are nested in tree order: each one inside the place of the \
                     innermost `lock` block, so that tasks never wait for each other in a cycle",
                )
                .hint(hint);
            self.emit(d);
        }
    }

    /// Checks that the blocks around an inner write lock at `span` hold their places as frames (or for writing), and
    /// records in the frames that a lock in them writes. All blocks that only read are reported together, with the fix
    /// that makes them frames.
    pub(super) fn check_writable_holders(&mut self, t: &InnerTarget, span: Span) {
        let mut readers = Vec::new();
        let mut next = Some(t.base);
        while let Some(local) = next {
            let Some((block, held)) = self.held(local) else { break };
            next = match held.kind {
                HeldKind::Inner { base, .. } => Some(base),
                _ => None,
            };
            let index = self.b.held_locks[block].bindings.iter().position(|h| h.local == local).expect("held binding");
            let held = &mut self.b.held_locks[block].bindings[index];
            match held.frame.as_mut() {
                Some(writes) => *writes = true,
                None if !held.mutable => readers.push((block, local)),
                None => {}
            }
        }
        if !readers.is_empty() {
            self.report_reading_holders(&readers, span);
        }
    }

    /// Reports the inner write lock at `span` in the blocks `readers` (with their bindings), which hold their places
    /// for reading.
    fn report_reading_holders(&mut self, readers: &[(usize, LocalId)], span: Span) {
        let this = self.source_text(span);
        let mut d = self.err(span, format!("cannot lock `{this}` for writing inside a read lock"));
        for (block, local) in readers {
            let holder = self.held(*local).map(|(_, h)| h.text.clone()).unwrap_or_default();
            let header = self.b.held_locks[*block].header;
            d = d.local_label(header, format!("this block holds `{holder}` for reading: nothing in it changes meanwhile"));
        }
        let fix = self.frame_fix(readers.iter().map(|(_, l)| *l), "lock what is around it as a frame");
        let d = d
            .note(
                "a read lock keeps a whole value unchanged for the tasks that read it; a frame keeps only its structure \
                 (the lengths of arrays, which object is where), so that tasks can write different parts at the same \
                 time",
            )
            .fix(fix);
        self.emit(d);
    }

    /// The fix, described by `what`, that holds the places of the lock bindings `readers` as frames.
    pub(super) fn frame_fix(&self, readers: impl Iterator<Item = LocalId>, what: &str) -> Fix {
        let mut edits = Vec::new();
        let mut headers = Vec::new();
        for l in readers {
            let binding = self.b.local(l);
            let holder = self.held(l).map(|(_, h)| h.text.clone()).unwrap_or_default();
            headers.push(format!("`lock {holder} as frame {}`", binding.name));
            edits.push(Edit { span: Span::new(binding.span.lo, binding.span.lo), text: "frame ".to_string() });
        }
        headers.reverse();
        Fix { title: format!("{what}: {}", headers.join(", ")), edits }
    }

    /// Checks that the inner lock target `place` (at `span`) is a part of what its base binding holds, not all of it,
    /// if the base does not hold its place for writing (see the module documentation): `lock ps as mut q` inside
    /// `lock players as frame ps { .. }` is an error. Returns whether it is a part.
    pub(super) fn check_inner_part(&mut self, t: &InnerTarget, place: ExprId, span: Span) -> bool {
        if !matches!(self.ex(place).kind, ExprKind::Deref(x) if x == t.base_use) {
            return true;
        }
        let Some((block, held)) = self.held(t.base) else { return true };
        if held.mutable {
            return true;
        }
        let how = if held.frame.is_some() { "as a frame" } else { "for reading" };
        let (holder, header) = (held.text.clone(), self.b.held_locks[block].header);
        let name = self.b.local(t.base).name.clone();
        let d = self
            .err(span, format!("cannot lock all of `{name}` inside the block that holds it {how}"))
            .local_label(
                header,
                format!("this block holds `{holder}` {how}: other tasks hold it at the same time"),
            )
            .note(
                "inner locks lock parts of what a block holds; the block keeps the structure of its place (the length \
                 of an array, which object is where) unchanged, because other tasks read it while they lock other \
                 parts, so the place itself cannot be locked again inside the block",
            );
        let fix = self.write_lock_fix(t.base, "lock all of");
        self.emit(d.fix(fix));
        false
    }

    /// The fix, described by `what`, that locks the place of the held binding `l` for writing instead of for reading or
    /// as a frame. The blocks around it that only read have to become frames.
    pub(super) fn write_lock_fix(&self, l: LocalId, what: &str) -> Fix {
        let binding = self.b.local(l);
        let at = binding.span.lo;
        let held = self.held(l).map(|(_, h)| h);
        let holder = held.map(|h| h.text.clone()).unwrap_or_default();
        let edit = match held.and_then(|h| h.frame_word) {
            Some(span) => Edit { span, text: "mut".to_string() },
            None => Edit { span: Span::new(at, at), text: "mut ".to_string() },
        };
        let outer = self.reading_holders(l).into_iter().filter(|r| *r != l);
        let mut fix = self.with_frames(format!("{what} `{holder}` for writing: `lock {holder} as mut {}`", binding.name), outer);
        fix.edits.push(edit);
        fix
    }

    /// The bindings of the held blocks from that of `base` outwards that hold their places only for reading.
    pub(super) fn reading_holders(&self, base: LocalId) -> Vec<LocalId> {
        let outwards = std::iter::successors(self.held(base), |(_, h)| match h.kind {
            HeldKind::Inner { base, .. } => self.held(base),
            _ => None,
        });
        outwards.filter(|(_, h)| h.frame.is_none() && !h.mutable).map(|(_, h)| h.local).collect()
    }

    /// The fix `title` with the edits that hold the places of the lock bindings `readers`, from the inside out, as
    /// frames; the title names them, if there are any.
    pub(super) fn with_frames(&self, title: String, readers: impl IntoIterator<Item = LocalId>) -> Fix {
        let frames = self.frame_fix(readers.into_iter(), "with a frame around it");
        let title = if frames.edits.is_empty() { title } else { format!("{title} ({})", frames.title) };
        Fix { title, edits: frames.edits }
    }

    /// Checks that the inner write lock on `place` (at `span`) has the right to write: the root is writable shared
    /// storage (not lent through `&sync T` or `*sync T`), and no read-only owner on the way from the root to the
    /// place, through the bindings of the enclosing inner locks, freezes it. Only the read-only bindings of the held
    /// blocks themselves are passed, which is what inner locks are for.
    pub(super) fn check_inner_write(&mut self, t: &InnerTarget, place: ExprId, span: Span) {
        let (mut place, mut base_use, mut base) = (place, t.base_use, t.base);
        loop {
            if let Some(at) = self.frozen(place).filter(|&at| at != base_use) {
                let ts = self.ty_str(self.ety(at));
                let (labels, hint) = self.frozen_source(at);
                let msg = format!("cannot lock this place for writing: it is reached through the read-only `{ts}`");
                let d = labels.into_iter().fold(self.err(span, msg), |d, l| d.with_label(l)).hint(hint);
                self.emit(d);
                return;
            }
            let Some((_, held)) = self.held(base) else { return };
            match held.kind {
                HeldKind::Inner { .. } => {
                    place = held.place;
                    let Some((b, u)) = self.place_base(place) else { return };
                    (base, base_use) = (b, u);
                }
                HeldKind::SyncRead => {
                    if let Some(via) = self.read_only_sync(held.place) {
                        self.report_read_only_sync(via, span, "cannot lock this place for writing");
                    }
                    return;
                }
                HeldKind::SyncWrite | HeldKind::View => return,
            }
        }
    }

    /// Checks the targets of one block together: inner locks are not mixed with other targets, come through the
    /// bindings of one block, do not overlap and share the places they are found through.
    pub(super) fn check_inner_block(&mut self, targets: &[(ExprId, Span, Option<LocalId>)]) {
        let inner: Vec<&(ExprId, Span, Option<LocalId>)> = targets.iter().filter(|t| t.2.is_some()).collect();
        if inner.is_empty() || targets.len() < 2 {
            return;
        }
        if inner.len() < targets.len() {
            let span = inner[0].1;
            self.error_because(
                span,
                "a `lock` block cannot lock places inside `sync` storage together with other storage",
                "a place inside `sync` storage is locked in the side table of its root, other storage by its own lock \
                 or view",
                "lock them in two nested blocks",
            );
            return;
        }
        let roots: HashSet<Option<LocalId>> =
            inner.iter().map(|t| self.held(t.2.unwrap()).map(|(_, h)| match h.kind {
                HeldKind::Inner { root, .. } => root,
                _ => h.local,
            })).collect();
        if roots.len() > 1 {
            self.error_because(
                inner[1].1,
                "a `lock` block cannot lock places inside different `sync` variables or objects",
                "the places of one block are locked together in the side table of one root",
                "lock them in two nested blocks",
            );
            return;
        }
        let stay = self.indices_stay(&inner.iter().map(|t| t.0).collect::<Vec<_>>());
        let keys: Vec<Vec<String>> = inner.iter().map(|t| self.place_key(t.0, stay)).collect();
        let texts: Vec<String> = inner.iter().map(|t| normalized(&self.source_text(t.1))).collect();
        for i in 0..keys.len() {
            for j in i + 1..keys.len() {
                let (o, n) = if keys[j].len() < keys[i].len() { (j, i) } else { (i, j) };
                if keys[n].starts_with(&keys[o]) {
                    let (outer, inner_text, span) = (&texts[o], &texts[n], inner[n].1);
                    let d = self
                        .err(span, format!("`{inner_text}` overlaps `{outer}`, which the block locks as well"))
                        .local_label(inner[i.min(j)].1, format!("`{outer}` is locked here"))
                        .note("a `lock` block holds each place once; the places of its targets must not overlap")
                        .hint(format!("lock only `{outer}` and reach `{inner_text}` through its binding"));
                    self.emit(d);
                    return;
                }
            }
        }
        let navigated: Vec<Vec<Vec<String>>> = inner.iter().map(|t| self.navigated_places(t.0, stay)).collect();
        if let Some(k) = navigated.iter().position(|n| *n != navigated[0]) {
            let d = self
                .err(inner[k].1, "the places of this `lock` block are found through different storage")
                .note(
                    "a block reads the growable arrays, owners and optionals on the way to its targets before it locks \
                     them; all targets of one block must be reached through the same ones, so that the block never \
                     waits while it holds a part of what it locks",
                )
                .hint("lock the common part first and lock the places inside it in a nested block");
            self.emit(d);
        }
    }

    /// The places (by [`Self::place_key`]) the lock target `e` is found through: the growable arrays and slices it
    /// indexes, and the owners and optionals it dereferences.
    fn navigated_places(&mut self, e: ExprId, stay: bool) -> Vec<Vec<String>> {
        let mut out = Vec::new();
        let mut cur = e;
        loop {
            let (next, navigates) = match self.ex(cur).kind.clone() {
                ExprKind::Field { base, .. } => (base, false),
                ExprKind::Index { base, .. } => {
                    let t = self.ety(base);
                    (base, !matches!(self.kind_of(t), TyKind::Array { .. }))
                }
                ExprKind::Unwrap(base) => (base, true),
                ExprKind::Deref(x) => {
                    let t = self.ety(x);
                    if !matches!(self.kind_of(t), TyKind::Owner { .. }) {
                        break;
                    }
                    (x, true)
                }
                _ => break,
            };
            if navigates {
                out.push(self.place_key(next, stay));
            }
            cur = next;
        }
        out.reverse();
        out
    }

    /// The place expression `e` as a path of steps from its base, compared to tell whether two places are the same
    /// or one lies inside the other: fields by index, elements by their index if it is a constant or a variable that
    /// keeps its value in the block (`stay`, [`Self::indices_stay`]); any other index expression is a step of its own.
    fn place_key(&self, e: ExprId, stay: bool) -> Vec<String> {
        let step = |k: &ExprKind| match k {
            ExprKind::Local(l) => Some(format!("l{}", l.0)),
            ExprKind::Lit(lit) => Some(format!("{lit:?}")),
            _ => None,
        };
        match &self.ex(e).kind {
            ExprKind::Field { base, index, .. } => [self.place_key(*base, stay), vec![format!(".{index}")]].concat(),
            ExprKind::Index { base, index } => {
                let i = match &self.ex(*index).kind {
                    ExprKind::Local(_) if self.index_variable(*index, stay).is_none() => None,
                    k => step(k),
                };
                let i = i.unwrap_or_else(|| format!("e{}", index.0));
                [self.place_key(*base, stay), vec![format!("[{i}]")]].concat()
            }
            ExprKind::Unwrap(x) => [self.place_key(*x, stay), vec!["!!".to_string()]].concat(),
            ExprKind::Deref(x) => [self.place_key(*x, stay), vec!["*".to_string()]].concat(),
            k => vec![step(k).unwrap_or_else(|| format!("e{}", e.0))],
        }
    }

    /// At the end of a `lock` block with the given `body`: the bindings `frames` of its frames may only be used to name
    /// the places of inner locks and to read the length of what they hold (see the module documentation).
    pub(super) fn check_frame_uses(&mut self, body: ExprId, frames: &[LocalId]) {
        let mut allowed = self.b.navigations.clone();
        let mut stack = vec![body];
        let mut uses = Vec::new();
        let mut place_parent = HashMap::new();
        while let Some(e) = stack.pop() {
            let kind = self.ex(e).kind.clone();
            if let Some(base) = projection_base(&kind) {
                place_parent.insert(base, e);
            }
            match &kind {
                ExprKind::Local(l) if frames.contains(l) => uses.push((e, *l)),
                ExprKind::Intrinsic { kind: Intrinsic::Len, args } => {
                    if let Some(x) = args.first().and_then(|a| self.frame_binding_use(*a, frames)) {
                        allowed.insert(x);
                    }
                }
                _ => {}
            }
            stack.extend(kind.children().0);
        }
        uses.sort_by_key(|(e, _)| self.ex(*e).span.lo);
        let mut reported = HashSet::new();
        for (e, l) in uses {
            if allowed.contains(&e) || !reported.insert(l) {
                continue;
            }
            let name = self.b.local(l).name.clone();
            let span = self.ex(e).span;
            let hint = self.inner_lock_hint(e, &name, &place_parent);
            let d = self
                .err(span, format!("`{name}` cannot be used here: other tasks may write parts of what it locks"))
                .note(
                    "the block holds its place as a frame, so other tasks may hold write locks on parts of it meanwhile; \
                     its binding only names the places of the inner `lock` blocks (and the length of a growable array \
                     it holds)",
                )
                .hint(hint);
            self.emit(d);
        }
    }

    /// The hint for a use `e` of the frame binding `name`: an inner lock on the whole place read there (the
    /// longest field, index or unwrap chain on top of `e`), e.g. `lock r.players as v { .. }` for `r.players.len`.
    fn inner_lock_hint(&self, e: ExprId, name: &str, place_parent: &HashMap<ExprId, ExprId>) -> String {
        let mut place = e;
        let mut projected = false;
        while let Some(&parent) = place_parent.get(&place) {
            projected |= !matches!(self.ex(parent).kind, ExprKind::Deref(_));
            place = parent;
        }
        if !projected {
            return format!(
                "lock the parts read here in inner blocks, e.g. `lock {name}.<field> as v {{ .. }}`, or lock the \
                 whole value for writing"
            );
        }
        let text = self.source_text(self.ex(place).span);
        format!("lock what is read here in an inner block: `lock {} as v {{ .. }}`", text.trim())
    }

    /// The use of a frame binding (`Local`) that `e` (`x` or `&x` for the binding `x`) is.
    fn frame_binding_use(&self, e: ExprId, frames: &[LocalId]) -> Option<ExprId> {
        match self.ex(e).kind {
            ExprKind::Link { place, .. } | ExprKind::Coerce { expr: place, .. } => {
                self.frame_binding_use(place, frames)
            }
            ExprKind::Deref(x) => match self.ex(x).kind {
                ExprKind::Local(l) if frames.contains(&l) => Some(x),
                _ => None,
            },
            _ => None,
        }
    }
}

/// The base of a place projection (`b.f`, `b[i]`, `b!!`, `*b`; uses of lock bindings are elaborated to `*v`).
pub(super) fn projection_base(kind: &ExprKind) -> Option<ExprId> {
    match kind {
        ExprKind::Field { base, .. } | ExprKind::Index { base, .. } => Some(*base),
        ExprKind::Unwrap(x) | ExprKind::Deref(x) => Some(*x),
        _ => None,
    }
}

/// `t` without blanks (places compared by their source text).
pub(super) fn normalized(t: &str) -> String {
    t.chars().filter(|c| !c.is_whitespace()).collect()
}
