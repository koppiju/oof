//! Global variables that all threads use without a lock (`docs/language-reference/src/items/globals.md`): neither `@tls`
//! nor `sync`. They freeze everything reached through them, since two threads could write there at once.

use super::Checker;
use crate::datastructures::ir::ast::DeclModifier;
use crate::datastructures::ir::hir::{ExprId, ExprKind};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::{Diag, Label};

impl<'p> Checker<'p> {
    /// The global that the place `at` names if that freezes what is reached through it: all threads use the variable
    /// without a lock, so none may write through the owners and mutable links in it. A `sync` variable is accessed in
    /// `lock` blocks, and a `@tls` variable belongs to one thread.
    pub(super) fn frozen_global(&self, at: ExprId) -> Option<DefId> {
        let ExprKind::Static(d) = self.ex(at).kind else { return None };
        let (_, item, s) = self.static_items.get(&d)?;
        (s.modifier == DeclModifier::None && !Self::has_attr(&item.attrs, "tls")).then_some(d)
    }

    /// Why storage reached through the shared global `d` is immutable.
    pub(super) fn shared_global_reason(&self, d: DefId) -> String {
        let name = &self.program.def(d).name;
        format!("it is reached through the global variable `{name}`, which is neither `@tls` nor `sync`")
    }

    /// The label at the shared global `d` that says why nothing is written through it, and how to change that.
    pub(super) fn shared_global_source(&mut self, d: DefId) -> (Vec<Label>, String) {
        let name = &self.program.def(d).name;
        let label = format!("`{name}` is shared by all threads, so everything reached through it is read-only");
        (vec![self.def_label(d, label)], self.change_global_hint(d))
    }

    /// How to make the shared global `d` changeable. `sync` storage holds no links to other storage, and what a global
    /// owns is locked, not the owner.
    pub(super) fn change_global_hint(&mut self, d: DefId) -> String {
        let ty = self.static_tys.get(&d).copied().unwrap_or(self.common.error);
        let name = self.program.def(d).name.clone();
        let own = format!("each thread its own copy with `@tls mut {} {name} = ..`", self.ty_str(ty));
        if self.stores_plain_link(ty) {
            return format!("give {own}");
        }
        let shared = match self.kind_of(ty) {
            TyKind::Owner { target, .. } => format!("*mut sync {}", self.ty_str(target)),
            _ => format!("sync {}", self.ty_str(ty)),
        };
        format!("share it with `{shared} {name} = ..` and change it in `lock` blocks, or give {own}")
    }

    /// Whether a value of type `ty` stores a link or slice to storage that is not shared-mutable.
    fn stores_plain_link(&mut self, ty: TyId) -> bool {
        let (mut seen, mut pending) = (Vec::new(), vec![ty]);
        while let Some(t) = pending.pop() {
            if seen.contains(&t) {
                continue;
            }
            seen.push(t);
            match self.kind_of(t) {
                TyKind::Slice { .. } => return true,
                TyKind::Link { target, .. } if !matches!(self.kind_of(target), TyKind::Sync { .. }) => return true,
                TyKind::Owner { target: x, .. }
                | TyKind::Buffer(x)
                | TyKind::Optional(x)
                | TyKind::Array { elem: x, .. }
                | TyKind::Future(x) => pending.push(x),
                TyKind::Tuple(elems) => pending.extend(elems),
                TyKind::Struct { def, args } | TyKind::Enum { def, args } => pending.extend(self.member_tys(def, &args)),
                TyKind::Ext { .. } => pending.extend(self.ext_repr(t)),
                _ => {}
            }
        }
        false
    }

    /// The shared global whose mutable link the variable `link` holds a copy of, if a pattern bound it that way.
    pub(super) fn binds_link_of_shared_global(&self, link: ExprId) -> Option<DefId> {
        let ExprKind::Local(l) = self.ex(link).kind else { return None };
        self.b.shared_global_links.iter().find(|(b, _)| *b == l).map(|(_, d)| *d)
    }

    /// `d`, the mismatch of the type of `e` and a mutable link or slice of type `to`, completed if `e` is only read-only
    /// because it is reached through a shared global.
    pub(super) fn shared_global_mismatch(&mut self, d: Diag, e: ExprId, to: TyId) -> Result<Diag, Diag> {
        if !matches!(self.kind_of(to), TyKind::Link { mutable: true, .. } | TyKind::Slice { mutable: true, .. }) {
            return Err(d);
        }
        let Some(global) = self.frozen(e).and_then(|at| self.frozen_global(at)) else { return Err(d) };
        let (labels, hint) = self.shared_global_source(global);
        Ok(labels.into_iter().fold(d, Diag::with_label).hint(hint))
    }
}
