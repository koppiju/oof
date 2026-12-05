//! Linear types (book: `ownership/lifecycle.md`, "Destructors"; `items/visibility.md`, "Visibility and
//! destruction"; D46): values that must not be destroyed implicitly where the code runs, but consumed explicitly by
//! moving them into a consuming function on every path.
//!
//! A value cannot be destroyed implicitly in a module if destroying it would run a destructor that is
//! - explicit (not `@implicit`: only ever called explicitly, `T::drop(x)`; this includes the destructor the compiler
//!   provides for a struct or enum declared `@linear`), or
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
//! A struct or enum with a destructor is responsible for its fields (payloads): destroying it implicitly checks only
//! the type itself. The fields that remain at the end of the body of an `@implicit` destructor are destroyed
//! implicitly by the destruction protocol, so none of them may be linear (D82b, D137: an affine type with linear fields
//! consumes them in its destructor); the body of an explicit destructor destroys `self` field by field, which is
//! checked like any other drop site.
//!
//! Error exits (the failure edge of `f()!`, `oof`) are drop sites too. There, a linear value whose type has an
//! error-path destructor (the method marked `@implicit(on_error)`: the destructor or another consuming method like
//! `abort`, book: `errors.md`, "Error-path destructors", D226) visible here is not an error: it is given up by
//! calling that method (an [`Role::ErrorDrop`] action, which rewriting turns into a call). Plain structs and tuples
//! holding such values, and optionals of them, are given up part by part. The same holds for the fields of `self`
//! left at the end of the error-path destructor's own body (an empty body gives the fields up in error mode); like an
//! explicit destructor, that body destroys `self` field by field. Every release is recorded as an [`ErrorRelease`].
//!
//! The exception are growable arrays of linear elements (`[Promise[T]]`): destroying an empty one destroys no
//! element, and whether it is empty is generally known only at run time (e.g. after spawning N contexts and joining
//! them one by one with `pop`). Their destruction is allowed and marked to be preceded by an emptiness obligation
//! (D100, book: `ownership/lifecycle.md`), which hybrid borrow checking must prove: the array is known to be empty
//! there, or the program is rejected.

use std::collections::HashSet;

use super::dataflow::{Analysis, State};
use super::plan::{Action, Plan, Role, SiteKind};
use crate::datastructures::ir::mir::{Body, ErrorRelease, Local, Origin, Place, Projection, RETURN_PLACE};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::passes::mir_build::TyCx;
use crate::utils::diag::Diag;

/// Why values of a type cannot be destroyed implicitly in a module.
enum Rule {
    /// `Promise[T]`
    Promise,
    /// `#own T` (D128)
    OwnRaw,
    /// the destructor of the struct or enum is explicit
    Explicit(DefId),
    /// the destructor of the struct or enum is private to another module
    Private(DefId),
}

/// The rule that makes a value of kind `k` linear in `module`, if any.
fn rule(tcx: &TyCx, k: &TyKind, module: ModuleId) -> Option<Rule> {
    match k {
        TyKind::Promise(_) => Some(Rule::Promise),
        TyKind::Raw { own: true, .. } => Some(Rule::OwnRaw),
        TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => {
            let dtor = tcx.typed.destructor(*def)?;
            if !dtor.implicit {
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

/// A drop site at which a linear value would be destroyed implicitly.
struct Exit<'p> {
    site: &'p SiteKind,
    /// the value is destroyed only if it is still there (consumed on some paths only)
    maybe: bool,
    /// the site is a scope exit of the function failing with an error
    failing: bool,
    origin: Origin,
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
    /// the struct or enum whose explicit destructor this body is: destroying its parameter `self` destroys only
    /// the fields or payload (the destructor's own job), so only those must not be linear
    explicit_destructor_of: Option<DefId>,
    /// the struct or enum whose `@implicit` destructor this body is: the fields of `self` left at its end are
    /// destroyed implicitly
    implicit_destructor_of: Option<DefId>,
    /// variables reported already
    reported: HashSet<Local>,
    /// fields of `self` reported already at the end of an `@implicit` destructor
    reported_members: HashSet<usize>,
    /// the body is the error-path destructor (`@implicit(on_error)`) of its type: the fields of `self` left at its
    /// end are given up in error mode
    in_on_error_destructor: bool,
    pub diags: Vec<Diag>,
    /// the values given up by error-path destructors at the error exits of the body
    pub releases: Vec<ErrorRelease>,
}

/// The struct or enum whose explicit destructor or error-path destructor the body of `owner` is, if any: destroying
/// the body's parameter `self` destroys only its fields or payload.
pub(super) fn explicit_destructor_of(tcx: &TyCx, owner: DefId) -> Option<DefId> {
    let destructor = tcx.typed.destructor_owner(owner).filter(|(_, d)| !d.implicit).map(|(owner, _)| owner);
    destructor.or_else(|| tcx.typed.on_error_owner(owner))
}

impl<'t, 'a> LinearityChecker<'t, 'a> {
    pub fn new(tcx: &'t TyCx<'a>, body: &Body, module: ModuleId) -> Self {
        LinearityChecker {
            tcx,
            module,
            explicit_destructor_of: explicit_destructor_of(tcx, body.owner),
            implicit_destructor_of: tcx.typed.implicit_destructor_owner(body.owner),
            reported: HashSet::new(),
            reported_members: HashSet::new(),
            in_on_error_destructor: tcx.typed.on_error_owner(body.owner).is_some(),
            diags: Vec::new(),
            releases: Vec::new(),
        }
    }

    /// Checks the actions of the drop plan of the site at `origin`; marks the destructions of growable arrays of
    /// linear elements with their emptiness obligation. `failing`: the site is a scope exit of the function failing
    /// with an error (`!` passing one on, or `oof`), where values with a visible error-path destructor are given up
    /// by it.
    pub fn site(&mut self, body: &Body, plan: &mut Plan, origin: Origin, failing: bool) {
        let mut actions = Vec::with_capacity(plan.actions.len());
        for mut action in std::mem::take(&mut plan.actions) {
            let Some(ty) = self.tcx.place_ty_id(&body.locals, &action.place) else {
                actions.push(action);
                continue;
            };
            let linear = match &action.role {
                Role::Value => self.linear_part(&action.place, ty),
                // the remaining parts of a partially moved value are actions of their own: a shell or the frame
                // storage of a local destroys no value, a destructor action runs only the destructor of the value's
                // own type
                Role::Shell | Role::Storage | Role::ErrorDrop { .. } => None,
                Role::Destructor(_) => rule(self.tcx, self.tcx.kind(ty), self.module).map(|_| ty),
            };
            let Some(linear) = linear else {
                actions.push(action);
                continue;
            };
            let value = matches!(action.role, Role::Value);
            if value && matches!(self.tcx.kind(ty), TyKind::Buffer(_)) {
                action.must_be_empty = true;
                actions.push(action);
                continue;
            }
            if value && self.error_mode(failing, &action.place) {
                let mut parts = Vec::new();
                if self.error_parts(action.place.clone(), ty, action.flag, &mut parts) {
                    self.record_releases(body, &parts, origin);
                    actions.extend(parts);
                    continue;
                }
                if !failing && self.reported.insert(action.place.local) {
                    self.diags.push(self.unreleasable_fields(body, ty, linear, origin));
                    actions.push(action);
                    continue;
                }
            }
            if self.reported.insert(action.place.local) {
                let exit = Exit { site: &plan.kind, maybe: action.flag.is_some(), failing, origin };
                let mut d = self.report(body, &action.place, Found { ty, linear }, exit);
                if matches!(action.role, Role::Destructor(_)) {
                    let desc = self.tcx.place_desc(&body.locals, &action.place);
                    d = d.note(format!(
                        "`{desc}` has been partially moved out, but destroying the rest still runs its destructor"
                    ));
                }
                self.diags.push(d);
            }
            actions.push(action);
        }
        plan.actions = actions;
    }

    /// Whether a destruction of the value at `place` at a site is in error mode, where error-path destructors give
    /// values up: the site is an error exit (`failing`), or it destroys what is left of `self` in an error-path
    /// release's body.
    fn error_mode(&self, failing: bool, place: &Place) -> bool {
        failing || (self.in_on_error_destructor && place.local == Local(1) && place.global.is_none())
    }

    /// The error-path destructor of the struct or enum `def` if it is visible here: `pub`, or `def` is declared in
    /// this module.
    fn error_destructor(&self, def: DefId) -> Option<DefId> {
        let tcx = self.tcx;
        let release = tcx.typed.on_error_release(def)?;
        (tcx.program.def(release).is_pub || tcx.def_module(def) == self.module).then_some(release)
    }

    /// The actions destroying the value of type `ty` at `place` in error mode (under the drop flag of `flag`), pushed
    /// to `out`: a value with a visible error-path destructor is given up by it, the fields of a struct without a
    /// destructor (or of `self` in its own destructor) part by part, an optional by its payload; parts without
    /// linear values are destroyed as usual. `false` if some linear part has no visible error-path destructor.
    fn error_parts(&self, place: Place, ty: TyId, flag: Option<usize>, out: &mut Vec<Action>) -> bool {
        let tcx = self.tcx;
        let own = |def: DefId| place == Place::local(Local(1)) && self.explicit_destructor_of == Some(def);
        let error_drop = |k: &TyKind| match k {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } if !own(*def) => self.error_destructor(*def),
            _ => None,
        };
        let kind = tcx.kind(ty);
        let own_value = matches!(kind, TyKind::Struct { def, .. } | TyKind::Enum { def, .. } if own(*def));
        if !own_value && self.linear_in(ty).is_none() {
            out.push(Action::value(place, flag));
            return true;
        }
        if let Some(dtor) = error_drop(kind) {
            out.push(Action::new(place, flag, Role::ErrorDrop { dtor, payload: false }));
            return true;
        }
        match kind {
            TyKind::Optional(inner) => match error_drop(tcx.kind(*inner)) {
                Some(dtor) => {
                    out.push(Action::new(place, flag, Role::ErrorDrop { dtor, payload: true }));
                    true
                }
                None => false,
            },
            TyKind::Struct { def, .. } if own(*def) || tcx.typed.destructor(*def).is_none() => {
                tcx.struct_fields(ty).into_iter().enumerate().filter(|(_, f)| tcx.needs_destroy(*f)).all(|(i, f)| {
                    self.error_parts(place.project(Projection::Field(i as u32)), f, flag, out)
                })
            }
            _ => false,
        }
    }

    /// The error for the end of the body of the error-path destructor of `ty` (at `origin`), whose fields left there
    /// include a value of the linear type `linear` without a visible error-path destructor: an instance of a generic
    /// type (`BufWriter[W]`) whose type argument cannot be given up on error exits.
    fn unreleasable_fields(&self, body: &Body, ty: TyId, linear: TyId, origin: Origin) -> Diag {
        let tcx = self.tcx;
        let (ts, ls) = (tcx.ty_str(ty), tcx.ty_str(linear));
        let dtor = tcx.program.def(body.owner);
        let msg = format!("the error-path destructor of `{ts}` cannot give up its `{ls}`: `{ls}` has no error-path destructor");
        let mut d = Diag::error(dtor.module, dtor.span, msg)
            .label(self.module, origin.span, format!("the fields of `{ts}` are given up here, in error mode"))
            .note("an error-path destructor gives up the fields left at its end by their own error-path destructors");
        if let TyKind::Struct { def, .. } | TyKind::Enum { def, .. } = tcx.kind(linear) {
            let decl = tcx.program.def(*def);
            d = d.label(decl.module, decl.span, format!("`{}` is declared here", self.decl_name(*def)));
        }
        let outer = match tcx.kind(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } => self.decl_name(*def).to_string(),
            _ => ts.clone(),
        };
        d.note(format!(
            "hint: give `{ls}` an error-path destructor (`@implicit(on_error) u0 drop(Self self) {{ .. }}`, or another \
             consuming method of that form), or use `{outer}` only with types that have one"
        ))
    }

    /// Records the values that the error-drop actions among `parts` give up at the error exit at `origin`.
    fn record_releases(&mut self, body: &Body, parts: &[Action], origin: Origin) {
        let tcx = self.tcx;
        for a in parts {
            let Role::ErrorDrop { dtor, .. } = a.role else { continue };
            let method = tcx.program.def(dtor).name.clone();
            let ty = tcx.typed.on_error_owner(dtor).map_or_else(|| method.clone(), |o| self.decl_name(o).to_string());
            self.releases.push(ErrorRelease {
                item: body.owner,
                module: self.module,
                span: origin.span,
                value: tcx.place_ref(&body.locals, &a.place),
                destructor: format!("{ty}::{method}"),
                method,
            });
        }
    }

    /// The linear type stored in the value of type `ty` at `place` (possibly `ty` itself).
    fn linear_part(&self, place: &Place, ty: TyId) -> Option<TyId> {
        let tcx = self.tcx;
        let is_self = place.local == Local(1) && place.projection.is_empty();
        match (self.explicit_destructor_of, tcx.kind(ty)) {
            (Some(s), TyKind::Struct { def, .. } | TyKind::Enum { def, .. }) if is_self && *def == s => {
                tcx.children(ty, false).into_iter().find_map(|c| self.linear_in(c))
            }
            _ => self.linear_in(ty),
        }
    }

    /// The first linear type that destroying a value of type `ty` here destroys implicitly: the type itself or a
    /// type stored in it, except in the fields or payloads of a struct or enum with a destructor.
    fn linear_in(&self, ty: TyId) -> Option<TyId> {
        self.linear_from(ty, &mut HashSet::new())
    }

    fn linear_from(&self, ty: TyId, seen: &mut HashSet<TyId>) -> Option<TyId> {
        let tcx = self.tcx;
        if !seen.insert(ty) {
            return None;
        }
        match tcx.kind(ty) {
            k if rule(tcx, k, self.module).is_some() => Some(ty),
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } if tcx.typed.destructor(*def).is_some() => None,
            _ => tcx.children(ty, true).into_iter().find_map(|c| self.linear_from(c, seen)),
        }
    }

    /// At a return from an `@implicit` destructor in state `s`: reports the fields (payloads) of `self` of a linear
    /// type that may still be there, since the destruction protocol destroys them implicitly after the body.
    pub fn destructor_end(&mut self, cx: &Analysis, s: &State, origin: Origin) {
        let Some(def) = self.implicit_destructor_of else { return };
        let tcx = self.tcx;
        let root = cx.paths.root(Local(1));
        let members: Vec<(DefId, TyId, Option<usize>)> = match tcx.typed.structs.get(&def) {
            Some(sig) => sig
                .fields
                .iter()
                .enumerate()
                .map(|(i, f)| (f.def, f.ty, cx.paths.child(root, &Projection::Field(i as u32))))
                .collect(),
            None => tcx.typed.enums[&def]
                .variants
                .iter()
                .flat_map(|v| v.fields.iter().map(|t| (v.def, *t, None)))
                .collect(),
        };
        for (i, (member, ty, path)) in members.into_iter().enumerate() {
            // an optional field taken out by the destructor holds `none`
            let present = match path {
                Some(p) if matches!(tcx.kind(ty), TyKind::Optional(_)) => cx.maybe_any(p, s) && s.maybe_some(p),
                Some(p) => cx.maybe_any(p, s),
                None => s.maybe_init(root),
            };
            if let Some(linear) = self.linear_in(ty).filter(|_| present)
                && self.reported_members.insert(i)
            {
                let d = self.unconsumed_member(def, member, Found { ty, linear }, origin);
                self.diags.push(d);
            }
        }
    }

    /// The error for the field or variant `member` of `def` of a type that stores the linear type `found.linear`,
    /// left at the return from `def`'s `@implicit` destructor at `origin`.
    fn unconsumed_member(&self, def: DefId, member: DefId, found: Found, origin: Origin) -> Diag {
        let (tcx, Found { ty, linear }) = (self.tcx, found);
        let rule = rule(tcx, tcx.kind(linear), self.module).expect("a linear type");
        let (n, m) = (&tcx.program.def(def).name, tcx.program.def(member));
        let is_struct = tcx.typed.structs.contains_key(&def);
        let what = match is_struct {
            true => format!("field `{}`", m.name),
            false => format!("the payload of variant `{}`", m.name),
        };
        let (ts, ls) = (tcx.ty_str(ty), tcx.ty_str(linear));
        let msg = format!("the destructor of `{n}` must consume {what}, which has the linear type `{ts}`");
        let declared = match linear == ty {
            true => format!("{what} has the linear type `{ts}`"),
            false => format!("{what} has type `{ts}`, which stores a value of the linear type `{ls}`"),
        };
        let dtor = tcx.program.def(tcx.typed.destructor(def).expect("a destructor").def);
        let d = Diag::error(dtor.module, dtor.span, msg)
            .label(m.module, m.span, declared)
            .label(self.module, origin.span, format!("{what} would be destroyed implicitly after the destructor returns"))
            .note("the fields left at the end of an `@implicit` destructor are destroyed implicitly")
            .note(self.why(&rule));
        let hint = match is_struct {
            true => self.field_hint(def, &m.name, ty, linear == ty, &rule),
            false => format!(
                "hint: take `self` apart with `match self {{ .. }}`, binding the payload by value, and consume it: {}",
                self.how_to_consume(&rule)
            ),
        };
        d.note(hint)
    }

    /// How the `@implicit` destructor of the struct `def` consumes its field `field` of type `ty`, which is (`direct`)
    /// or stores a value of the linear type of `rule`: an optional field is taken out of `self`, any other field by
    /// unpacking `self` (the destructor runs on the destroyed value and cannot move a field out of it otherwise).
    fn field_hint(&self, def: DefId, field: &str, ty: TyId, direct: bool, rule: &Rule) -> String {
        let optional = matches!(self.tcx.kind(ty), TyKind::Optional(_));
        let x = if optional { "x" } else { field };
        let consume = match rule {
            Rule::OwnRaw if direct || optional => {
                let pointer = match self.tcx.kind(ty) {
                    TyKind::Optional(inner) => *inner,
                    _ => ty,
                };
                let free = match self.raw_freers().first() {
                    Some(f) => format!("free the memory with `{}`", f.call(self.tcx, x, pointer)),
                    None => format!("pass `{x}` to the function that frees the memory"),
                };
                format!("{free}, or pass `{x}` on to a function that takes it; `ignore({x})` leaks the memory deliberately")
            }
            _ => self.how_to_consume(rule),
        };
        match optional {
            true => format!("hint: take the value out of the field and consume it, `if some(x) = self.{field} {{ .. }}`: {consume}"),
            false => {
                // the other fields are destroyed implicitly where the unpacking leaves them unbound
                let names: Vec<&str> = self.tcx.typed.structs[&def]
                    .fields
                    .iter()
                    .map(|f| if f.name == field { field } else { "_" })
                    .collect();
                format!("hint: unpack `self` (`{} := self`) and consume `{field}`: {consume}", names.join(", "))
            }
        }
    }

    /// The error for the implicit destruction of the value at `place` at the drop site `exit`.
    fn report(&self, body: &Body, place: &Place, found: Found, exit: Exit) -> Diag {
        let (tcx, Found { ty, linear }) = (self.tcx, found);
        let Exit { site, maybe, failing, origin } = exit;
        let rule = rule(tcx, tcx.kind(linear), self.module).expect("a linear type");
        let lts = tcx.ty_str(linear);
        let msg = format!("value of linear type `{lts}` must be consumed: {}", self.how_to_consume(&rule));
        let decl = &body.locals[place.local.0 as usize];
        let desc = tcx.place_desc(&body.locals, place);
        let what = match &decl.name {
            _ if place.global.is_some() => format!("the global `{desc}`"),
            Some(_) => format!("`{desc}`"),
            None if place.local == RETURN_PLACE => "the return value".to_string(),
            None => "this temporary value".to_string(),
        };
        let mut d = match site {
            SiteKind::Overwrite => {
                let d = Diag::error(self.module, origin.span, msg)
                    .note(format!("the old value of {what} would be destroyed implicitly by this assignment"));
                match (place.global, &decl.name) {
                    (Some(g), _) => {
                        let g = tcx.program.def(g);
                        d.label(g.module, g.span, format!("{what} is declared here"))
                            .hint(format!("take the old value out first: `replace(&mut {desc}, ..)` returns it"))
                    }
                    (None, Some(_)) => d.local_label(decl.span, format!("{what} declared here")),
                    (None, None) => d,
                }
            }
            SiteKind::Group => {
                let ends_here = origin.span.lo > decl.span.lo || origin.span.hi < decl.span.hi;
                let d = Diag::error(self.module, decl.span, msg);
                if ends_here && decl.name.is_some() && failing {
                    let label = format!("{what} would be destroyed implicitly here if this fails");
                    d.label(self.module, origin.span, label)
                        .note(
                            "the function fails with an error here (passed on by `!`, or raised by `oof`): the error \
                             leaves the function, and the values still in scope are destroyed implicitly on the way",
                        )
                } else if ends_here && decl.name.is_some() {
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
        if let Some(s) = self.explicit_destructor_of.filter(|s| {
            place.local == Local(1) && tcx.typed.destructor(*s).is_some_and(|d| d.provided)
        }) {
            let n = tcx.ty_str(body.locals[1].ty);
            d = d.note(format!(
                "the destructor `{}::drop` is provided by the compiler: it destroys the fields of `{n}` implicitly; \
                 write a destructor that consumes them",
                tcx.program.def(s).name
            ));
        }
        let named = (place.global.is_some() || decl.name.is_some()).then_some(desc.as_str());
        let hint = match tcx.kind(ty) {
            // the linear value is an element of a tuple (D153): it is taken out by unpacking
            TyKind::Struct { def, .. } if linear != ty && tcx.typed.structs.get(def).is_some_and(|s| s.is_tuple) => {
                let unpacking = tcx.unpacking(*def, named.unwrap_or("value"));
                format!("hint: unpack the tuple (`{unpacking}`) and consume its linear elements")
            }
            // a struct or enum without a destructor of its own (`BufReader[File]`, `@linear(R)`): consume the whole
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. } if linear != ty => self.outer_hint(*def, linear, named),
            _ => self.hint(&rule, named),
        };
        let d = self.with_declarations(d, &rule).note(self.why(&rule)).note(hint);
        let d = match named.filter(|_| failing) {
            Some(x) => d.hint(self.error_path_hint(&rule, x)),
            None => d,
        };
        match self.error_destructor_hint(&rule).filter(|_| failing) {
            Some(h) => d.hint(h),
            None => d,
        }
    }

    /// How to consume a value of the struct or enum `outer` (named `named`) that stores a value of the linear type
    /// `linear` and has no destructor of its own: by a function that takes the value and gives the linear part back.
    fn outer_hint(&self, outer: DefId, linear: TyId, named: Option<&str>) -> String {
        let (n, l) = (self.decl_name(outer), self.tcx.ty_str(linear));
        let x = named.map_or("the value".to_string(), |x| format!("`{x}`"));
        match (self.consumers(outer).first(), named) {
            (Some(c), Some(v)) if c.method => format!("hint: consume {x} with `{}`, then the `{l}` it gives back", c.call(v)),
            (Some(c), _) => format!("hint: consume {x} by passing it to `{}`, then the `{l}` it gives back", c.name),
            (None, _) => format!(
                "hint: consume {x} with a function of `{n}` that takes it by value (like `into_inner`) and gives the \
                 `{l}` back, then consume that"
            ),
        }
    }

    /// For an error exit: how the program could let the type of `rule` be given up on error exits itself, by an
    /// error-path destructor (only for types of the program, which a fix can change).
    fn error_destructor_hint(&self, rule: &Rule) -> Option<String> {
        let (Rule::Explicit(s) | Rule::Private(s)) = rule else { return None };
        if !self.editable(*s) {
            return None;
        }
        let n = self.decl_name(*s);
        match self.tcx.typed.on_error_release(*s) {
            Some(m) => Some(format!(
                "or make the error-path destructor `{n}::{}` `pub`, so that it gives values of `{n}` up on error exits \
                 here too",
                self.tcx.program.def(m).name
            )),
            None => Some(format!(
                "or give `{n}` an error-path destructor, `@implicit(on_error) u0 drop(Self self) {{ .. }}` (or another \
                 method `u0 name(Self self)` marked so): it gives the values of `{n}` up wherever an error leaves a \
                 function, while every other path still consumes them explicitly"
            )),
        }
    }

    /// How to consume the linear value in the variable `x` (of the type of `rule`) on an error exit: by handling the
    /// error and passing it on only after `x` is consumed.
    fn error_path_hint(&self, rule: &Rule, x: &str) -> String {
        let consumer = match rule {
            Rule::Explicit(s) | Rule::Private(s) => self.consumers(*s).into_iter().next(),
            Rule::Promise | Rule::OwnRaw => None,
        };
        let fallible = |c: &Consumer| self.tcx.typed.fns.get(&c.def).is_some_and(|f| f.errset.is_some());
        let consume = match &consumer {
            Some(c) if c.method && fallible(c) => format!("{} catch {{}}", c.call(x)),
            Some(c) if c.method => c.call(x),
            Some(c) => format!("{}({x})", c.name),
            None if matches!(rule, Rule::Promise) => format!("{x}->join()"),
            None => {
                return format!(
                    "consume `{x}` on the error path as well: handle the error with `catch e {{ ..; oof e }}` and \
                     consume `{x}` before passing the error on"
                );
            }
        };
        format!(
            "consume `{x}` on the error path as well: handle the error and pass it on only afterwards, \
             `catch e {{ {consume}; oof e }}`"
        )
    }

    /// How a value of a linear type is consumed: by the consuming functions visible here, or else by passing it on
    /// to code that can consume it.
    fn how_to_consume(&self, rule: &Rule) -> String {
        let s = match rule {
            Rule::Promise => return "call `Promise::join` or `Promise::cancel`".to_string(),
            Rule::OwnRaw => {
                let names: Vec<String> = self.raw_freers().into_iter().map(|f| f.name).collect();
                let free = alternatives(&names).unwrap_or_else(|| "the function that frees it".into());
                return format!("pass it on (to {free}) or give it up with `ignore(p)`");
            }
            Rule::Explicit(s) | Rule::Private(s) => *s,
        };
        let names: Vec<String> = self.consumers(s).into_iter().map(|c| c.name).collect();
        match alternatives(&names) {
            Some(calls) => format!("call {calls}"),
            None => "pass it on, since no function that consumes it can be called here".to_string(),
        }
    }

    /// The functions visible here that free the memory of an owning raw pointer, sorted by name: the free functions
    /// (`sal.heap`'s `free`, an `extern "C"` `free`, ..) that take one `#own T` and return `u0`, are public or declared
    /// in this module. Those of another module are named as they are called after importing it (`heap::free`).
    fn raw_freers(&self) -> Vec<Freer> {
        let tcx = self.tcx;
        let mut freers: Vec<Freer> = tcx
            .typed
            .fns
            .iter()
            .filter(|(f, sig)| {
                let d = tcx.program.def(**f);
                sig.self_ty.is_none()
                    && sig.receiver.is_none()
                    && sig.errset.is_none()
                    && matches!(tcx.kind(sig.ret), TyKind::Unit)
                    && matches!(sig.params.as_slice(), [p] if matches!(tcx.kind(p.ty), TyKind::Raw { own: true, .. }))
                    && (d.is_pub || d.module == self.module)
            })
            .map(|(f, sig)| {
                let d = tcx.program.def(*f);
                let short = d.name.rsplit("::").next().unwrap_or(&d.name);
                let name = match d.module == self.module {
                    true => short.to_string(),
                    false => {
                        let module = tcx.program.module(d.module).display_name();
                        format!("{}::{short}", module.rsplit('.').next().unwrap_or(module))
                    }
                };
                Freer { name, param: sig.params[0].ty, is_unsafe: sig.is_unsafe }
            })
            .collect();
        freers.sort_by(|a, b| a.name.cmp(&b.name));
        freers.dedup_by(|a, b| a.name == b.name);
        freers
    }

    /// The functions visible here that consume a value of the struct or enum `s` (take it by value): its associated
    /// functions and the free functions of its module that are public or declared in this module, sorted by name.
    /// The destructor counts only if it is explicit (`@implicit` ones cannot be called) and visible here; a private
    /// destructor of another module is never suggested, since it cannot be called.
    fn consumers(&self, s: DefId) -> Vec<Consumer> {
        let tcx = self.tcx;
        let dtor = tcx.typed.destructor(s);
        let home = tcx.def_module(s);
        let is_s = |t: TyId| matches!(tcx.kind(t), TyKind::Struct { def, .. } | TyKind::Enum { def, .. } if *def == s);
        let mut consumers: Vec<Consumer> = tcx
            .typed
            .fns
            .iter()
            .filter(|(f, sig)| {
                let d = tcx.program.def(**f);
                let owned = match sig.self_ty {
                    Some(t) => is_s(t),
                    None => d.module == home,
                };
                sig.receiver.is_none()
                    && owned
                    && sig.params.iter().any(|p| is_s(p.ty))
                    && (d.is_pub || d.module == self.module)
                    && dtor.is_none_or(|d| d.def != **f || !d.implicit)
            })
            .map(|(f, sig)| {
                // the functions of an instance are named after it (`Option[Point]::drop`)
                let name = &tcx.program.def(*f).name;
                let short = name.rsplit("::").next().unwrap_or(name);
                let name = match sig.self_ty {
                    Some(_) => format!("{}::{short}", self.decl_name(s)),
                    None if home == self.module => short.to_string(),
                    None => format!("{}::{short}", tcx.program.module(home).display_name()),
                };
                Consumer { def: *f, name, method: sig.takes_self(), args: sig.params.len() > 1 }
            })
            .collect();
        consumers.sort_by(|a, b| a.name.cmp(&b.name));
        consumers.dedup_by(|a, b| a.name == b.name);
        // the destructor of an instance of a generic type exists only once it is called
        if consumers.is_empty()
            && let Some(d) = dtor.filter(|_| self.destructor_callable(s))
        {
            let name = format!("{}::drop", self.decl_name(s));
            consumers.push(Consumer { def: d.def, name, method: true, args: false });
        }
        consumers
    }

    /// `d` with labels at the declaration of the linear type of `rule` (a struct or enum) and at the declarations of
    /// the functions that consume it here; those in the library are shown as well (a language server opens them). A
    /// destructor provided by the compiler has no declaration of its own.
    fn with_declarations(&self, d: Diag, rule: &Rule) -> Diag {
        let (Rule::Explicit(s) | Rule::Private(s)) = rule else { return d };
        let tcx = self.tcx;
        let decl = tcx.program.def(*s);
        let n = self.decl_name(*s);
        let d = d.label(decl.module, decl.span, format!("`{n}` is declared here"));
        let provided = tcx.typed.destructor(*s).filter(|d| d.provided).map(|d| d.def);
        let declared = self.consumers(*s).into_iter().filter(|c| Some(c.def) != provided);
        declared.fold(d, |d, c| {
            let f = tcx.program.def(c.def);
            d.label(f.module, f.span, format!("`{}` consumes values of `{n}`", c.name))
        })
    }

    /// Whether the destructor of the struct or enum `s` can be called here: it is public or `s` is declared in this
    /// module.
    fn destructor_callable(&self, s: DefId) -> bool {
        let tcx = self.tcx;
        tcx.typed.destructor(s).is_some_and(|d| tcx.program.def(d.def).is_pub || tcx.def_module(s) == self.module)
    }

    /// Whether the declaration of the struct or enum `s` is part of the program, not of the library: only then can a
    /// fix change it.
    fn editable(&self, s: DefId) -> bool {
        !self.tcx.program.module(self.tcx.def_module(s)).is_library()
    }

    /// The name of the declaration of the struct or enum `s`: for an instance of a generic one (`Option[Point]`) the
    /// generic declaration (`Option`), which is what a fix changes.
    fn decl_name(&self, s: DefId) -> &str {
        let tcx = self.tcx;
        &tcx.program.def(tcx.typed.generic_of.get(&s).copied().unwrap_or(s)).name
    }

    /// How to fix the implicit destruction of a value of the linear type of `rule`; `named`: the variable or place
    /// holding the value, if it has a name.
    fn hint(&self, rule: &Rule, named: Option<&str>) -> String {
        let s = match rule {
            Rule::Promise => {
                return "hint: join the promise with `p->join()` or cancel it with `p->cancel()`".into();
            }
            Rule::OwnRaw => {
                let p = named.unwrap_or("p");
                let calls: Vec<String> = self.raw_freers().iter().map(|f| format!("{}({p})", f.name)).collect();
                let free = alternatives(&calls)
                    .unwrap_or_else(|| format!("the function that frees the memory (e.g. `free({p})`)"));
                return format!(
                    "hint: free the memory with {free}, return or store `{p}`, or leak the memory deliberately with \
                     `ignore({p})`"
                );
            }
            Rule::Explicit(s) | Rule::Private(s) => *s,
        };
        let n = self.decl_name(s);
        let x = named.map_or("the value".to_string(), |x| format!("`{x}`"));
        let consume = match (self.consumers(s).first(), named) {
            (Some(c), Some(v)) if c.method => format!("consume {x} with `{}`", c.call(v)),
            (Some(c), _) => format!("consume {x} by passing it to `{}`", c.name),
            (None, _) => format!(
                "let {x} leave this scope: return it, move it into a field of a value that leaves the scope, or pass \
                 it to a function that takes it"
            ),
        };
        let dtor = self.tcx.typed.destructor(s).expect("a linear type has a destructor");
        let change = match rule {
            _ if !self.editable(s) => None,
            Rule::Explicit(_) if dtor.provided => {
                Some(format!("remove `@linear` from the declaration of `{n}` to destroy its values implicitly"))
            }
            Rule::Explicit(_) if self.destructor_callable(s) => {
                Some(format!("mark the destructor of `{n}` `@implicit`"))
            }
            _ => Some(format!("make the destructor of `{n}` `pub`")),
        };
        match change {
            Some(change) => format!("hint: {consume}; or {change}"),
            None => format!("hint: {consume}"),
        }
    }

    /// Why values of the type cannot be destroyed implicitly here.
    fn why(&self, rule: &Rule) -> String {
        let tcx = self.tcx;
        let s = match rule {
            Rule::Promise => {
                return "promises are linear: a promise is consumed only by `Promise::join` (which waits for its \
                        context) or `Promise::cancel`"
                    .to_string();
            }
            Rule::OwnRaw => {
                return "an owning raw pointer `#own T` is linear: it is responsible for its memory, which nothing \
                        frees implicitly"
                    .to_string();
            }
            Rule::Explicit(s) | Rule::Private(s) => *s,
        };
        let n = self.decl_name(s);
        let m = tcx.program.module(tcx.def_module(s)).display_name();
        let consumed =
            "its values are never destroyed implicitly, only by passing them to a function that consumes them";
        let private = match self.destructor_callable(s) {
            true => String::new(),
            false => format!("; the destructor `{n}::drop` is private to module `{m}` and cannot be called here"),
        };
        match rule {
            Rule::Explicit(_) if let Some(m) = tcx.typed.on_error_release(s) => format!(
                "`{n}::{}` is `@implicit(on_error)`: it runs implicitly only where an error leaves a function; \
                 elsewhere {consumed}{private}",
                tcx.program.def(m).name
            ),
            Rule::Explicit(_) if tcx.typed.destructor(s).is_some_and(|d| d.provided) => {
                format!("`{n}` is declared `@linear`: {consumed}{private}")
            }
            Rule::Explicit(_) => format!("the destructor of `{n}` is explicit (not `@implicit`): {consumed}{private}"),
            _ => format!(
                "the destructor of `{n}` is private to module `{m}`: outside of it, values of `{n}` cannot be \
                 destroyed implicitly"
            ),
        }
    }
}

/// A function visible at an error that frees the memory of an owning raw pointer (takes one `#own T`).
struct Freer {
    /// the name in messages: `free`, or `heap::free` for a function of another module
    name: String,
    /// the type of its parameter
    param: TyId,
    is_unsafe: bool,
}

impl Freer {
    /// The call freeing the owning raw pointer `x` of type `pointer`, converted to the parameter's type if needed
    /// (the conversion `as #own K` consumes the pointer).
    fn call(&self, tcx: &TyCx, x: &str, pointer: TyId) -> String {
        let unsafe_ = if self.is_unsafe { "unsafe " } else { "" };
        let arg = match pointer == self.param {
            true => x.to_string(),
            false => format!("{x} as {}", tcx.ty_str(self.param)),
        };
        format!("{unsafe_}{}({arg})", self.name)
    }
}

/// A function visible at an error that consumes a value of a linear struct or enum (takes it by value).
struct Consumer {
    def: DefId,
    /// the name in messages: `File::close`, or `std.net::finish` for a free function of another module
    name: String,
    /// the function takes the value as its first parameter, so `x->f(..)` calls it (D101)
    method: bool,
    /// the function takes further arguments
    args: bool,
}

impl Consumer {
    /// The call consuming the variable `v` with this function, which takes it as its first parameter (`v->f(..)`).
    fn call(&self, v: &str) -> String {
        let short = self.name.rsplit("::").next().unwrap_or(&self.name);
        format!("{v}->{short}({})", if self.args { ".." } else { "" })
    }
}

/// The quoted `items` as alternatives (`` `a` ``, `` `a` or `b` ``, `` `a`, `b` or `c` ``); `None` if there are none.
fn alternatives(items: &[String]) -> Option<String> {
    let quoted: Vec<String> = items.iter().map(|i| format!("`{i}`")).collect();
    let (last, rest) = quoted.split_last()?;
    Some(match rest {
        [] => last.clone(),
        _ => format!("{} or {last}", rest.join(", ")),
    })
}
