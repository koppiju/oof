//! The error for an affine struct or enum without a written destructor whose members cannot all be destroyed
//! implicitly (`docs/language-reference/src/ownership/lifecycle.md#destructors`, D137): it names what the members
//! need (owning raw pointers must be freed, linear values consumed), shows a destructor that does it, and offers
//! `@linear` as the alternative.

use super::Checker;
use super::affinity::Member;
use super::structs::TypeDecl;
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{TyId, TyKind};
use crate::utils::diag::Diag;

/// What a member that cannot be destroyed implicitly needs from code the programmer writes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Need {
    /// an owning raw pointer `#own T`: freed
    Free,
    /// a value of a type declared `@linear` (`def`): consumed
    LinearType(DefId),
    /// any other linear value (a future, a type affine only in its module, ..): consumed
    Consume,
}

impl<'p> Checker<'p> {
    /// Reports the members `linear` of the affine struct or enum `def` (without a written destructor), which cannot
    /// be destroyed implicitly.
    pub(super) fn report_implicit_destruction(&mut self, def: DefId, linear: &[&Member]) {
        let (n, name_span) = (self.program.def(def).name.clone(), self.program.def(def).span);
        let needs: Vec<Need> = linear.iter().map(|m| self.need(m.ty)).collect();
        let verb = match (needs.iter().all(|k| *k == Need::Free), needs.contains(&Need::Free)) {
            (true, _) => "freed",
            (false, true) => "freed or consumed",
            (false, false) => "consumed",
        };
        let members = match (linear, needs.as_slice()) {
            ([m], [Need::LinearType(l)]) => format!("{} (a `@linear` `{}`)", m.desc, self.program.def(*l).name),
            _ => members_phrase(linear),
        };
        let msg = format!("`{n}` cannot be destroyed implicitly: its {members} must be {verb} by code you write");
        let is_enum = self.enums.contains_key(&def);
        let destroyed = if is_enum { "with its payload" } else { "field by field" };
        let d = Diag::error(self.module, name_span, msg)
            .label(self.module, name_span, format!("{} `{n}` that goes out of scope is destroyed {destroyed}", article(&n)));
        let action = verb.replace("freed", "frees").replace("consumed", "consumes");
        let destructor = format!(
            "give `{n}` a destructor that {action} {}: `{}`",
            subjects(linear),
            self.destructor_skeleton(def, &n, linear, &needs)
        );
        let linear_fix = format!(
            "or declare `{n}` `@linear`: then every `{n}` must be consumed explicitly and is never destroyed implicitly"
        );
        let parts = if is_enum { "payload" } else { "field" };
        let d = self
            .with_member_labels(d, linear)
            .hint(destructor)
            .fix(self.linear_attribute_fix(def, linear_fix))
            .note(format!(
                "types without `@linear` are destroyed implicitly when their values go out of scope; that only works if \
                 every {parts} can be destroyed implicitly too"
            ));
        self.diags.push(d);
    }

    /// What a member of type `ty` (not affine) needs.
    fn need(&mut self, ty: TyId) -> Need {
        if self.is_owning_raw(ty) {
            return Need::Free;
        }
        match self.kind_of(ty) {
            TyKind::Struct { def, .. } | TyKind::Enum { def, .. }
                if matches!(self.type_decl(def), Some(TypeDecl::Linear(_))) =>
            {
                Need::LinearType(def)
            }
            _ => Need::Consume,
        }
    }

    /// `impl V[T] { @implicit pub u0 drop(Self self) { .. } }` for the struct or enum `def` named `n`: for a struct,
    /// the body takes the `members` out of `self` by unpacking it (a field cannot be moved out of `self` otherwise)
    /// and frees or consumes each where it knows how; `..` stands for the rest.
    fn destructor_skeleton(&mut self, def: DefId, n: &str, members: &[&Member], needs: &[Need]) -> String {
        let generics = match (self.struct_items.get(&def), self.enum_items.get(&def)) {
            (Some((_, _, s)), _) => &s.generics,
            (None, Some((_, _, e))) => &e.generics,
            (None, None) => return format!("impl {n} {{ @implicit pub u0 drop(Self self) {{ .. }} }}"),
        };
        let params: Vec<&str> = generics.iter().map(|g| g.name.name.as_str()).collect();
        let header = match params.is_empty() {
            true => n.to_string(),
            false => format!("{n}[{}]", params.join(", ")),
        };
        let body = self.destructor_body(def, members, needs).unwrap_or_else(|| "..".to_string());
        format!("impl {header} {{ @implicit pub u0 drop(Self self) {{ {body} }} }}")
    }

    /// The body of [`Self::destructor_skeleton`] for a struct `def`; `None` for an enum (it matches on `self`).
    fn destructor_body(&mut self, def: DefId, members: &[&Member], needs: &[Need]) -> Option<String> {
        let names: Vec<&str> = members.iter().filter_map(|m| field_name(&m.desc)).collect();
        let fields = self.structs.get(&def)?.fields.iter().map(|f| f.name.as_str());
        let mut stmts = vec![format!("{} := self", unpacking_pattern(fields, &names))];
        let mut complete = true;
        for ((m, need), name) in members.iter().zip(needs).zip(&names) {
            match self.consuming_call(*need, name, m.ty) {
                Some(call) => stmts.push(call),
                None => complete = false,
            }
        }
        if !complete {
            stmts.push("..".to_string());
        }
        Some(stmts.join("; "))
    }

    /// The call that frees or consumes the member `x` of type `ty`, if one is visible: a function that frees a
    /// direct owning raw pointer, the destructor of a `@linear` type.
    fn consuming_call(&mut self, need: Need, x: &str, ty: TyId) -> Option<String> {
        match need {
            Need::Free if matches!(self.kind_of(ty), TyKind::Raw { .. }) => self.raw_free_call(x, ty),
            Need::LinearType(l) => {
                let dtor = self.program.def(self.destructor_of(l)?.def);
                let callable = dtor.is_pub || self.sees_privates_of(dtor.module);
                callable.then(|| format!("{}::drop({x})", self.program.def(l).name))
            }
            _ => None,
        }
    }

    /// The call freeing the owning raw pointer `x` of type `pointer` with the first (by name) function visible here
    /// that frees one, as MIR building's linearity hints name it (`unsafe heap::dealloc(x)`): a free function taking
    /// one `#own T` and returning `u0`, public or declared in this module, named as it is called after importing its
    /// module.
    fn raw_free_call(&mut self, x: &str, pointer: TyId) -> Option<String> {
        // (name, parameter, return type, unsafe) of the visible free functions with one parameter
        let mut candidates: Vec<(String, TyId, TyId, bool)> = Vec::new();
        for (f, sig) in &self.fns {
            let d = self.program.def(*f);
            let [param] = sig.params.as_slice() else { continue };
            let plain = sig.self_ty.is_none() && sig.receiver.is_none() && sig.error_ty.is_none();
            if !plain || !(d.is_pub || self.sees_privates_of(d.module)) {
                continue;
            }
            let short = d.name.rsplit("::").next().unwrap_or(&d.name);
            let name = match d.module == self.module {
                true => short.to_string(),
                false => {
                    let home = self.program.module(d.module).display_name();
                    format!("{}::{short}", home.rsplit('.').next().unwrap_or(home))
                }
            };
            candidates.push((name, param.ty, sig.ret, sig.is_unsafe));
        }
        let mut found: Vec<(String, TyId, bool)> = Vec::new();
        for (name, param, ret, is_unsafe) in candidates {
            let owning = matches!(self.kind_of(param), TyKind::Raw { own: true, .. });
            if owning && matches!(self.kind_of(ret), TyKind::Unit) {
                found.push((name, param, is_unsafe));
            }
        }
        let (name, param, is_unsafe) = found.into_iter().min_by(|a, b| a.0.cmp(&b.0))?;
        let takes_any = match self.kind_of(param) {
            TyKind::Raw { target, .. } => matches!(self.kind_of(target), TyKind::Param { .. }),
            _ => false,
        };
        let arg = match param == pointer || takes_any {
            true => x.to_string(),
            false => format!("{x} as {}", self.ty_str(param)),
        };
        Some(format!("{}{name}({arg})", if is_unsafe { "unsafe " } else { "" }))
    }
}

/// The name of a plain struct field from its member description (`x` from "field `x`").
pub(super) fn field_name(desc: &str) -> Option<&str> {
    desc.strip_prefix("field `")?.strip_suffix('`').filter(|f| !f.contains('`'))
}

/// The pattern that unpacks the fields `wanted` (by position): `_` for the other fields, `..` for those after the
/// last wanted one (`_, l, ..`); a single name gets `..` all the same (`x := self` would bind `self` itself).
pub(super) fn unpacking_pattern<'a>(fields: impl Iterator<Item = &'a str>, wanted: &[&str]) -> String {
    let mut parts: Vec<&str> = fields.map(|f| if wanted.contains(&f) { f } else { "_" }).collect();
    let used = parts.iter().rposition(|p| *p != "_").map_or(0, |i| i + 1);
    if used < parts.len() || used == 1 {
        parts.truncate(used);
        parts.push("..");
    }
    parts.join(", ")
}

/// The members after "its": "field `buf`", "fields `buf` and `l`", "payload 1 of variant `A` and field `x` of
/// variant `B`".
fn members_phrase(members: &[&Member]) -> String {
    let fields: Option<Vec<String>> = members.iter().map(|m| field_name(&m.desc).map(|f| format!("`{f}`"))).collect();
    match fields {
        Some(fields) if fields.len() > 1 => format!("fields {}", and_list(&fields)),
        _ => and_list(&members.iter().map(|m| m.desc.clone()).collect::<Vec<_>>()),
    }
}

/// The members as subjects of a sentence: "`buf`" for a plain field, the description otherwise.
fn subjects(members: &[&Member]) -> String {
    and_list(&members.iter().map(|m| subject(m)).collect::<Vec<_>>())
}

/// A member as the subject of a sentence: "`buf`" for a plain field, its description otherwise.
pub(super) fn subject(m: &Member) -> String {
    match field_name(&m.desc) {
        Some(f) => format!("`{f}`"),
        None => m.desc.clone(),
    }
}

/// "a", "a and b", "a, b and c".
fn and_list(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [one] => one.clone(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    }
}

/// The indefinite article for the name `n`.
fn article(n: &str) -> &'static str {
    if n.starts_with(['A', 'E', 'I', 'O', 'U', 'a', 'e', 'i', 'o', 'u']) { "an" } else { "a" }
}
