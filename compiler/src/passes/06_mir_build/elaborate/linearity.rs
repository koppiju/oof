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
//! The exception are growable arrays of linear elements (`[Promise[T]]`): destroying an empty one destroys no
//! element, and whether it is empty is generally known only at run time (e.g. after spawning N contexts and joining
//! them one by one with `pop`). Their destruction is allowed and marked to be preceded by an emptiness obligation
//! (D100, book: `ownership/lifecycle.md`), which hybrid borrow checking must prove: the array is known to be empty
//! there, or the program is rejected.

use std::collections::HashSet;

use super::dataflow::{Analysis, State};
use super::plan::{Action, Plan, Role, SiteKind};
use crate::datastructures::ir::mir::{Body, Local, Origin, Place, Projection, RETURN_PLACE};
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
    pub diags: Vec<Diag>,
}

/// The struct or enum whose explicit destructor the body of `owner` is, if any: destroying the body's parameter
/// `self` destroys only its fields or payload.
pub(super) fn explicit_destructor_of(tcx: &TyCx, owner: DefId) -> Option<DefId> {
    tcx.typed.destructor_owner(owner).filter(|(_, d)| !d.implicit).map(|(owner, _)| owner)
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
            diags: Vec::new(),
        }
    }

    /// Checks the actions of the drop plan of the site at `origin`; marks the destructions of growable arrays of
    /// linear elements with their emptiness obligation. `failing`: the site is a scope exit of the function failing
    /// with an error (`!` passing one on, or `oof`).
    pub fn site(&mut self, body: &Body, plan: &mut Plan, origin: Origin, failing: bool) {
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
                action.must_be_empty = true;
                continue;
            }
            if self.reported.insert(place.local) {
                let exit = Exit { site: &plan.kind, maybe: flag.is_some(), failing, origin };
                let mut d = self.report(body, place, Found { ty, linear }, exit);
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
        let what = match tcx.typed.structs.contains_key(&def) {
            true => format!("field `{}`", m.name),
            false => format!("the payload of variant `{}`", m.name),
        };
        let msg = format!("the destructor of `{n}` must consume {what}, which has the linear type `{}`", tcx.ty_str(ty));
        let dtor = tcx.program.def(tcx.typed.destructor(def).expect("a destructor").def);
        let mut d = Diag::error(dtor.module, dtor.span, msg)
            .label(m.module, m.span, format!("{what} is declared here"))
            .label(self.module, origin.span, format!("{what} would be destroyed implicitly after the destructor returns"))
            .note("the fields left at the end of an `@implicit` destructor are destroyed implicitly");
        if linear != ty {
            d = d.note(format!("`{}` stores a value of type `{}`", tcx.ty_str(ty), tcx.ty_str(linear)));
        }
        d.note(self.why(&rule)).note(format!("hint: consume it in the destructor: {}", self.how_to_consume(&rule)))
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
            _ => self.hint(&rule, named),
        };
        let d = self.with_declarations(d, &rule).note(self.why(&rule)).note(hint);
        match named.filter(|_| failing) {
            Some(x) => d.hint(self.error_path_hint(&rule, x)),
            None => d,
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
            Rule::OwnRaw => return "pass it on (to the function that frees it) or give it up with `ignore(p)`".into(),
            Rule::Explicit(s) | Rule::Private(s) => *s,
        };
        let quoted: Vec<String> = self.consumers(s).iter().map(|c| format!("`{}`", c.name)).collect();
        match quoted.split_last() {
            Some((last, [])) => format!("call {last}"),
            Some((last, rest)) => format!("call {} or {last}", rest.join(", ")),
            None => "pass it on, since no function that consumes it can be called here".to_string(),
        }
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
                return format!(
                    "hint: pass `{p}` to the function that frees the memory (e.g. `free({p})`), return or store it, or \
                     leak the memory deliberately with `ignore({p})`"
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
