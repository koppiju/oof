//! `replace` and `swap`: values (owners, optional owners, whole structs, arrays, links) change places without
//! being destroyed, so the links into them and the facts of the analysis about their old places have to follow.
//! Likewise a link variable that a callee changes through a link to it ([`Gen::relink`]).

use super::Gen;
use super::scope::{Place, Scope};
use super::types::{Ty, struct_name};

/// The place can be exchanged: assigned and read as a whole.
fn exchangeable(s: &Scope, p: &Place) -> bool {
    !matches!(p.ty, Ty::Sync | Ty::Bool) && s.assignable(p) && s.readable(p)
}

/// The helper of struct `s` that stores a link into a link variable through a link to that variable.
pub(super) fn relink_helper(s: usize) -> String {
    let name = struct_name(s);
    format!("u0 fz_relink{s}(&mut &{name} slot, &{name} to) {{ *slot = to }}")
}

impl Gen {
    /// `fz_relinkN(&mut h, link)`: a callee replaces the link in the variable `h`, which the function itself
    /// never assigns.
    pub(super) fn relink(&mut self) -> bool {
        let variable = |p: &Place| p.tracked && p.path.is_empty() && !p.is_target && p.mutable;
        let Some(h) =
            self.pick_place(|_, p| variable(p) && matches!(&p.ty, Ty::Link(false, t) if t.struct_behind().is_some()))
        else {
            return false;
        };
        let Some(link) = self.expr(&h.ty, 0) else { return false };
        let Some(s) = h.ty.struct_behind() else { return false };
        self.line(format!("fz_relink{s}(&mut {}, {link})", h.text));
        true
    }

    /// `x := replace(&mut place, value)`: the old value of the place lives on in a new local.
    pub(super) fn replace(&mut self) -> bool {
        let Some(p) = self.pick_place(|s, p| !p.ty.is_copy() && exchangeable(s, p)) else { return false };
        let Some(value) = self.expr(&p.ty, 0) else { return false };
        if !exchangeable(&self.scope, &p) {
            // the new value moved (a part of) the place
            return false;
        }
        let name = self.fresh("x");
        let mutable = self.rng.chance(50);
        let m = if mutable { "mut " } else { "" };
        self.line(format!("{m}{} {name} = replace(&mut {}, {value})", p.ty, p.text));
        self.scope.declare(name, p.ty, mutable);
        true
    }

    /// `swap(&mut a, &mut b)` of two places of one type, preferably one that owns or links something.
    pub(super) fn swap(&mut self) -> bool {
        let interesting = self.rng.chance(80);
        let Some(a) = self.pick_place(|s, p| exchangeable(s, p) && !(interesting && p.ty == Ty::Int)) else {
            return false;
        };
        let Some(b) = self.pick_place(|s, p| p.ty == a.ty && p.text != a.text && exchangeable(s, p)) else {
            return false;
        };
        self.line(format!("swap(&mut {}, &mut {})", a.text, b.text));
        true
    }
}
