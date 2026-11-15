//! Linear types (book: `ownership/lifecycle.md`, "Destructors"; `items/visibility.md`, "Visibility and
//! destruction"; D46): values that must not be destroyed implicitly where the code runs, but consumed explicitly by
//! moving them into a consuming function on every path.
//!
//! A value cannot be destroyed implicitly in a module if destroying it would run a destructor that is
//! - `@explicit` (only ever called explicitly, `T::drop(x)`), or
//! - private to another module (values of such a type must be moved back into their module to be destroyed);
//!
//! promises (`Promise[T]`) behave as if their destructor were private to the standard library: they are consumed
//! only by `Promise::join` or `Promise::cancel`.
//!
//! Drop elaboration knows every implicit destruction site — scope exits (also of temporaries, e.g. discarded call
//! results and `_` targets of unpacking), overwrites, and the destruction of the objects owned by a destroyed value
//! — as the actions of its drop plans. Each action whose value contains a linear value (inline, or in an object it
//! owns) is reported, once per variable; so is the destructor action of a partially moved value of a linear type.
//!
//! The exception are growable arrays of linear elements (`[Promise[T]]`): destroying an empty one destroys no
//! element, and whether it is empty is generally known only at run time (e.g. after spawning N contexts and joining
//! them one by one with `pop`). Their destruction is allowed and marked to be preceded by an emptiness check `E`
//! (book: `hbc/runtime-checks.md`), which hybrid borrow checking proves where the array is known to be empty.

use std::collections::HashSet;

use super::plan::{Action, Plan, Role, SiteKind};
use crate::datastructures::ir::mir::{Body, Local, Origin, Place, RETURN_PLACE};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::utils::diag::Diag;

/// Why values of a type cannot be destroyed implicitly in a module.
enum Rule {
    /// `Promise[T]`
    Promise,
    /// the destructor of the struct or enum is `@explicit`
    Explicit(DefId),
    /// the destructor of the struct or enum is private to another module
    Private(DefId),
}

/// The rule that makes a value of kind `k` linear in `module`, if any.
fn rule(tcx: &TyCx, k: &TyKind, module: ModuleId) -> Option<Rule> {
    match k {
        TyKind::Promise(_) => Some(Rule::Promise),
        TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
            let dtor = tcx.typed.destructor(*def)?;
            if dtor.explicit {
                Some(Rule::Explicit(*def))
            } else if !tcx.program.def(dtor.def).is_pub && tcx.def_module(*def) != module {
                Some(Rule::Private(*def))
            } else {
                None
            }
        }
        _ => None,
    }
}

/// A value of type `ty` that stores a value of the linear type `linear` (possibly `ty` itself).
struct Found {
    ty: TyId,
    linear: TyId,
}

/// Reports the implicit destruction of linear values in one body.
pub(super) struct LinearityChecker<'t, 'a> {
    tcx: &'t TyCx<'a>,
    module: ModuleId,
    /// the struct or enum whose `@explicit` destructor this body is: destroying its parameter `self` destroys only
    /// the fields or payload (the destructor's own job), so only those must not be linear
    explicit_destructor_of: Option<DefId>,
    /// variables reported already
    reported: HashSet<Local>,
    pub diags: Vec<Diag>,
}

/// The struct or enum whose `@explicit` destructor the body of `owner` is, if any: destroying the body's parameter
/// `self` destroys only its fields or payload.
pub(super) fn explicit_destructor_of(tcx: &TyCx, owner: DefId) -> Option<DefId> {
    tcx.typed.destructor_owner(owner).filter(|(_, d)| d.explicit).map(|(owner, _)| owner)
}

impl<'t, 'a> LinearityChecker<'t, 'a> {
    pub fn new(tcx: &'t TyCx<'a>, body: &Body, module: ModuleId) -> Self {
        let explicit_destructor_of = explicit_destructor_of(tcx, body.owner);
        LinearityChecker { tcx, module, explicit_destructor_of, reported: HashSet::new(), diags: Vec::new() }
    }

    /// Checks the actions of the drop plan of the site at `origin`; marks the destructions of growable arrays of
    /// linear elements as needing an emptiness check.
    pub fn site(&mut self, body: &Body, plan: &mut Plan, origin: Origin) {
        for action in &mut plan.actions {
            let Action { place, flag, role, .. } = &*action;
            let Some(ty) = self.tcx.place_ty_id(&body.locals, place) else { continue };
            let linear = match role {
                Role::Value => self.linear_part(place, ty),
                // the remaining parts of a partially moved value are actions of their own: a shell or the frame
                // storage of a local destroys no value, a destructor action runs only the destructor of the value's
                // own type
                Role::Shell | Role::Storage => None,
                Role::Destructor(_) => rule(self.tcx, self.tcx.kind(ty), self.module).map(|_| ty),
            };
            let Some(linear) = linear else { continue };
            if matches!(role, Role::Value) && matches!(self.tcx.kind(ty), TyKind::Buffer(_)) {
                action.check_empty = true;
                continue;
            }
            if self.reported.insert(place.local) {
                let mut d = self.report(body, place, Found { ty, linear }, &plan.kind, flag.is_some(), origin);
                if matches!(role, Role::Destructor(_)) {
                    let desc = self.tcx.place_desc(&body.locals, place);
                    d = d.note(format!(
                        "`{desc}` has been partially moved out, but destroying the rest still runs its destructor"
                    ));
                }
                self.diags.push(d);
            }
        }
    }

    /// The linear type stored in the value of type `ty` at `place` (possibly `ty` itself).
    fn linear_part(&self, place: &Place, ty: TyId) -> Option<TyId> {
        let (tcx, module) = (self.tcx, self.module);
        let find = |t: TyId| tcx.find_stored(t, true, &|k| rule(tcx, k, module).is_some());
        let is_self = place.local == Local(1) && place.projection.is_empty();
        match (self.explicit_destructor_of, tcx.kind(ty)) {
            (Some(s), TyKind::Struct { def, .. } | TyKind::Enum { def, .. }) if is_self && *def == s => {
                tcx.children(ty, false).into_iter().find_map(find)
            }
            _ => find(ty),
        }
    }

    /// The error for the implicit destruction of the value at `place` at the drop site `site` (at `origin`);
    /// `maybe`: the value is destroyed only if it is still there (consumed on some paths only).
    fn report(&self, body: &Body, place: &Place, found: Found, site: &SiteKind, maybe: bool, origin: Origin) -> Diag {
        let (tcx, Found { ty, linear }) = (self.tcx, found);
        let rule = rule(tcx, tcx.kind(linear), self.module).expect("a linear type");
        let lts = tcx.ty_str(linear);
        let msg = format!("value of linear type `{lts}` must be consumed: {}", self.how_to_consume(&rule));
        let decl = &body.locals[place.local.0 as usize];
        let desc = tcx.place_desc(&body.locals, place);
        let what = match &decl.name {
            Some(_) => format!("`{desc}`"),
            None if place.local == RETURN_PLACE => "the return value".to_string(),
            None => "this temporary value".to_string(),
        };
        let mut d = match site {
            SiteKind::Overwrite => Diag::error(self.module, origin.span, msg)
                .note(format!("the old value of {what} would be destroyed implicitly by this assignment")),
            SiteKind::Group => {
                let ends_here = origin.span.lo > decl.span.lo || origin.span.hi < decl.span.hi;
                let d = Diag::error(self.module, decl.span, msg);
                if ends_here && decl.name.is_some() {
                    d.label(self.module, origin.span, format!("{what} would be destroyed implicitly here"))
                } else if decl.name.is_some() {
                    d.note(format!("{what} would be destroyed implicitly at the end of its scope"))
                } else {
                    d.note(format!("{what} is not used and would be destroyed implicitly"))
                }
            }
        };
        if maybe {
            d = d.note("it is consumed on some paths only; consume it on every path");
        }
        if linear != ty {
            d = d.note(format!("{what} has type `{}`, which stores a value of type `{lts}`", tcx.ty_str(ty)));
        }
        d.note(self.why(&rule))
    }

    /// How a value of a linear type is consumed: by the consuming functions visible here, or else in the module of
    /// its type.
    fn how_to_consume(&self, rule: &Rule) -> String {
        let (fns, owner) = match rule {
            Rule::Promise => (vec!["Promise::join".to_string(), "Promise::cancel".to_string()], None),
            Rule::Explicit(s) | Rule::Private(s) => (self.consuming_fns(*s), Some(*s)),
        };
        let quoted: Vec<String> = fns.iter().map(|f| format!("`{f}`")).collect();
        match (quoted.split_last(), owner) {
            (Some((last, [])), _) => format!("call {last}"),
            (Some((last, rest)), _) => format!("call {} or {last}", rest.join(", ")),
            (None, Some(s)) => {
                let m = self.tcx.def_module(s);
                format!("move it into module `{}`, which can destroy it", self.tcx.program.module(m).name)
            }
            (None, None) => "consume it".to_string(),
        }
    }

    /// The associated functions of the struct or enum `s` visible here that take a value of it (not a link): its
    /// consuming functions. The destructor counts only if it is `@explicit` (other destructors cannot be called).
    fn consuming_fns(&self, s: DefId) -> Vec<String> {
        let tcx = self.tcx;
        let dtor = tcx.typed.destructor(s);
        let is_s = |t: TyId| matches!(tcx.kind(t), TyKind::Struct { def, .. } | TyKind::Enum { def, .. } if *def == s);
        let mut fns: Vec<(DefId, String)> = tcx
            .typed
            .fns
            .iter()
            .filter(|(f, fs)| {
                let d = tcx.program.def(**f);
                fs.receiver.is_none()
                    && fs.self_ty.is_some_and(is_s)
                    && fs.params.iter().any(|p| is_s(p.ty))
                    && (d.is_pub || d.module == self.module)
                    && dtor.is_none_or(|d| d.def != **f || d.explicit)
            })
            .map(|(f, _)| (*f, format!("{}::{}", tcx.program.def(s).name, tcx.program.def(*f).name)))
            .collect();
        fns.sort();
        fns.into_iter().map(|(_, n)| n).collect()
    }

    /// Why values of the type cannot be destroyed implicitly here.
    fn why(&self, rule: &Rule) -> String {
        let tcx = self.tcx;
        match rule {
            Rule::Promise => "promises are linear: a promise is consumed only by `Promise::join` (which waits for its \
                              context) or `Promise::cancel`"
                .to_string(),
            Rule::Explicit(s) => {
                let n = &tcx.program.def(*s).name;
                format!("the destructor of `{n}` is `@explicit`: values of `{n}` are destroyed only by calling `{n}::drop`")
            }
            Rule::Private(s) => {
                let n = &tcx.program.def(*s).name;
                let m = &tcx.program.module(tcx.def_module(*s)).name;
                format!("the destructor of `{n}` is private to module `{m}`: outside of it, values of `{n}` cannot be \
                         destroyed implicitly")
            }
        }
    }
}
