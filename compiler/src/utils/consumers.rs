//! The functions that consume values of a struct or enum (take them by value), as the diagnostics about linear
//! types suggest them: the error for a linear value that would be destroyed implicitly (drop elaboration) and the
//! error for a call of a destructor that is private to another module (type checker).

use std::collections::HashMap;

use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::sigs::{Destructor, FnSig};
use crate::datastructures::types::ty::{TyId, TyKind, Types};
use crate::passes::resolver::Program;
use crate::utils::items::def_module;

/// A function visible in some module that consumes a value of a struct or enum (takes it by value).
pub struct Consumer {
    pub def: DefId,
    /// the name in messages: `File::close`, `std.net::finish` for a free function of another module, or `refund`
    /// for a free function of the module itself
    pub name: String,
    /// the function takes the value as its first parameter, so `x->f(..)` calls it (D101)
    pub method: bool,
    /// the function takes further arguments
    pub args: bool,
    /// the function can fail with an error
    pub fallible: bool,
}

impl Consumer {
    /// The call consuming the value written `v` with this function: `v->f(..)` for a method, `f(v)` otherwise.
    pub fn call(&self, v: &str) -> String {
        let rest = if self.args { ", .." } else { "" };
        match self.method {
            true => {
                let short = self.name.rsplit("::").next().unwrap_or(&self.name);
                format!("{v}->{short}({})", if self.args { ".." } else { "" })
            }
            false => format!("{}({v}{rest})", self.name),
        }
    }
}

/// The code a consuming function is looked for: where it is and what it can see.
pub struct ConsumerScope<'a> {
    pub program: &'a Program,
    pub types: &'a Types,
    pub fns: &'a HashMap<DefId, FnSig>,
    /// the module of the code
    pub module: ModuleId,
    /// the function the code is in: it is never suggested to consume a value inside itself
    pub within: Option<DefId>,
}

impl ConsumerScope<'_> {
    /// The functions visible here that consume a value of the struct or enum `s` (take it by value): its associated
    /// functions, the free functions of its module, and the free functions of this module, each if it is public or
    /// declared in this module. Functions of third modules are left out: whether one is visible here depends on the
    /// imports, and a type's consuming functions belong to its own module (`name` is the type in messages: for an
    /// instance of a generic type, the generic declaration).
    ///
    /// The functions of the type itself come first (its interface), then those of this module. In each group, the
    /// functions that cannot fail come first, since their call needs no error handling, but not the destructor, which
    /// often gives the value up without doing what the others do (`close`). Otherwise the order is by name. The
    /// destructor `dtor` counts only if it is explicit (`@implicit` ones cannot be called) and visible here; a private
    /// destructor of another module is never suggested, since it cannot be called.
    pub fn consumers(&self, s: DefId, name: &str, dtor: Option<Destructor>) -> Vec<Consumer> {
        let program = self.program;
        let home = def_module(program, s);
        let is_s = |t: TyId| {
            matches!(self.types.kind(t), TyKind::Struct { def, .. } | TyKind::Enum { def, .. } if *def == s)
        };
        // (belongs to the type's own interface, consumer)
        let mut consumers: Vec<(bool, Consumer)> = self
            .fns
            .iter()
            .filter(|(f, _)| Some(**f) != self.within)
            .filter_map(|(f, sig)| {
                let d = program.def(*f);
                // (`#`: a function the compiler made of a lambda, or a copy of one for a closure)
                if d.name.contains('#') {
                    return None;
                }
                let own = match sig.self_ty {
                    Some(t) => is_s(t),
                    None => d.module == home,
                };
                let considered = own || (sig.self_ty.is_none() && d.module == self.module);
                let visible = d.is_pub || d.module == self.module;
                let callable = dtor.is_none_or(|d| d.def != *f || !d.implicit);
                if !(sig.receiver.is_none() && considered && visible && callable && sig.params.iter().any(|p| is_s(p.ty)))
                {
                    return None;
                }
                // the functions of an instance are named after it (`Option[Point]::drop`)
                let short = d.name.rsplit("::").next().unwrap_or(&d.name);
                let full = match sig.self_ty {
                    Some(_) => format!("{name}::{short}"),
                    None if d.module == self.module => short.to_string(),
                    None => format!("{}::{short}", program.module(home).display_name()),
                };
                let consumer = Consumer {
                    def: *f,
                    name: full,
                    method: sig.takes_self(),
                    args: sig.params.len() > 1,
                    fallible: sig.error_ty.is_some(),
                };
                Some((own, consumer))
            })
            .collect();
        let is_dtor = |f: DefId| dtor.is_some_and(|d| d.def == f);
        let order = |(own, c): &(bool, Consumer)| (!*own, c.fallible || is_dtor(c.def));
        consumers.sort_by(|a, b| order(a).cmp(&order(b)).then_with(|| a.1.name.cmp(&b.1.name)));
        consumers.dedup_by(|(_, a), (_, b)| a.name == b.name);
        let mut consumers: Vec<Consumer> = consumers.into_iter().map(|(_, c)| c).collect();
        // the destructor of an instance of a generic type exists only once it is called
        if consumers.is_empty()
            && let Some(d) = dtor.filter(|d| program.def(d.def).is_pub || home == self.module)
        {
            let fallible = self.fns.get(&d.def).is_some_and(|f| f.error_ty.is_some());
            consumers.push(Consumer { def: d.def, name: format!("{name}::drop"), method: true, args: false, fallible });
        }
        consumers
    }
}

/// The quoted `items` as alternatives (`` `a` ``, `` `a` or `b` ``, `` `a`, `b` or `c` ``); `None` if there are none.
pub fn alternatives(items: &[String]) -> Option<String> {
    let quoted: Vec<String> = items.iter().map(|i| format!("`{i}`")).collect();
    let (last, rest) = quoted.split_last()?;
    Some(match rest {
        [] => last.clone(),
        _ => format!("{} or {last}", rest.join(", ")),
    })
}
