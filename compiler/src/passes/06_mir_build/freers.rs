//! The functions that free the memory of an owning raw pointer `#own T` (D128): what the linearity hints suggest for
//! a forgotten pointer, and what the language server offers after `p->` (`unsafe heap::dealloc(p)`).

use crate::datastructures::types::def::{DefId, ModuleId};
use crate::datastructures::types::ty::{TyId, TyKind};

use super::TyCx;

/// A function visible in a module that frees the memory of an owning raw pointer (takes one `#own T`).
pub(crate) struct Freer {
    pub def: DefId,
    /// the name it is called by: `free`, or `heap::dealloc` for a function of another module (a generic one by its
    /// declaration)
    pub name: String,
    /// the type of its parameter
    pub param: TyId,
    pub is_unsafe: bool,
}

impl Freer {
    /// The call freeing the owning raw pointer `x` of type `pointer`, converted to the parameter's type if needed
    /// (the conversion `as #own K` consumes the pointer), in an `unsafe` expression if the function is unsafe. A
    /// generic parameter `#own T` takes every owning raw pointer as it is.
    pub fn call(&self, tcx: &TyCx, x: &str, pointer: TyId) -> String {
        let unsafe_ = if self.is_unsafe { "unsafe " } else { "" };
        let generic = |t: &TyId| matches!(tcx.kind(*t), TyKind::Param { .. });
        let takes_any = matches!(tcx.kind(self.param), TyKind::Raw { target, .. } if generic(target));
        let arg = match pointer == self.param || takes_any {
            true => x.to_string(),
            false => format!("{x} as {}", tcx.ty_str(self.param)),
        };
        format!("{unsafe_}{}({arg})", self.name)
    }
}

impl TyCx<'_> {
    /// The functions visible in `module` that free the memory of an owning raw pointer, sorted by name: the free
    /// functions (`sal.heap`'s generic `dealloc[T]`, an `extern "C"` `free`, ..) that take one `#own T` and return
    /// `u0`, are public or declared in `module`. Those of another module are named as they are called after importing
    /// it (`heap::dealloc`); a generic one is named by its declaration, not by an instance (`dealloc`, not
    /// `dealloc[u8]`).
    pub fn raw_freers(&self, module: ModuleId) -> Vec<Freer> {
        let concrete = self.typed.fns.iter().filter(|(f, _)| !self.typed.generic_of.contains_key(f));
        // the generic functions are in `generic.fns` before monomorphization, in `generic_fns` after it
        let generic = self.typed.generic.fns.iter().chain(&self.typed.generic_fns);
        let mut freers: Vec<Freer> = concrete
            .chain(generic)
            .filter(|(f, sig)| {
                let d = self.program.def(**f);
                sig.self_ty.is_none()
                    && sig.receiver.is_none()
                    && sig.error_ty.is_none()
                    && matches!(self.kind(sig.ret), TyKind::Unit)
                    && matches!(sig.params.as_slice(), [p] if matches!(self.kind(p.ty), TyKind::Raw { own: true, .. }))
                    && (d.is_pub || d.module == module)
            })
            .map(|(f, sig)| {
                let d = self.program.def(*f);
                let short = d.name.rsplit("::").next().unwrap_or(&d.name);
                let name = match d.module == module {
                    true => short.to_string(),
                    false => {
                        let home = self.program.module(d.module).display_name();
                        format!("{}::{short}", home.rsplit('.').next().unwrap_or(home))
                    }
                };
                Freer { def: *f, name, param: sig.params[0].ty, is_unsafe: sig.is_unsafe }
            })
            .collect();
        freers.sort_by(|a, b| a.name.cmp(&b.name));
        freers.dedup_by(|a, b| a.name == b.name);
        freers
    }
}
