//! The source form of types in diagnostics (`docs/language-reference/src/types/index.md`), shared by the type checker (which
//! resolves inference variables on the way) and the later passes.

use super::conditions::TermBase;
use super::consts::ArrayLen;
use super::def::DefId;
use super::ty::{EnumSetTy, FloatTy, TyId, TyKind};

/// Renders `ty` in source syntax. `kind_of` yields the kind of a type (after resolving inference variables, if
/// any); `name_of` the name of a struct or enum as it should appear (plain or module-qualified).
pub fn render_ty(ty: TyId, kind_of: &mut dyn FnMut(TyId) -> TyKind, name_of: &dyn Fn(DefId) -> String) -> String {
    render_ty_aliased(ty, kind_of, name_of, &|_| None)
}

/// [`render_ty`] that shows a type (or a component of it) under the name of a type alias (D150) where `alias_of`
/// yields one: the alias's name and its type arguments (`List[u32]` for `[u32]`).
pub fn render_ty_aliased(
    ty: TyId,
    kind_of: &mut dyn FnMut(TyId) -> TyKind,
    name_of: &dyn Fn(DefId) -> String,
    alias_of: &dyn Fn(TyId) -> Option<(String, Vec<TyId>)>,
) -> String {
    if let Some((name, args)) = alias_of(ty) {
        if args.is_empty() {
            return name;
        }
        let args: Vec<String> = args.into_iter().map(|t| render_ty_aliased(t, kind_of, name_of, alias_of)).collect();
        return format!("{name}[{}]", args.join(", "));
    }
    let kind = kind_of(ty);
    let mut r = |t: TyId| render_ty_aliased(t, &mut *kind_of, name_of, alias_of);
    let mutability = |mutable: bool| if mutable { "mut " } else { "" };
    match kind {
        TyKind::Unit => "u0".into(),
        TyKind::Bool => "u1".into(),
        TyKind::Char => "char".into(),
        TyKind::Int(it) => it.name().into(),
        TyKind::Float(FloatTy::F32) => "f32".into(),
        TyKind::Float(FloatTy::F64) => "f64".into(),
        TyKind::Struct { def, args } | TyKind::Enum { def, args } | TyKind::Ext { def, args } if args.is_empty() => {
            name_of(def)
        }
        TyKind::Struct { def, args } | TyKind::Enum { def, args } | TyKind::Ext { def, args } => {
            let args: Vec<String> = args.iter().map(|a| r(*a)).collect();
            format!("{}[{}]", name_of(def), args.join(", "))
        }
        TyKind::EnumSet(EnumSetTy { nominal: Some(def), .. }) => name_of(def),
        TyKind::EnumSet(EnumSetTy { atoms, values, .. }) if atoms.is_empty() && values.is_empty() => "empty".into(),
        TyKind::EnumSet(EnumSetTy { atoms, values, .. }) => {
            let members = atoms.iter().map(|d| name_of(*d)).chain(values.iter().map(|v| r(*v)));
            members.collect::<Vec<_>>().join(" | ")
        }
        TyKind::Result { ok, err } => format!("Result[{}, {}]", r(ok), r(err)),
        TyKind::Array { elem, len: ArrayLen::Known(len) } => format!("[{}; {}]", r(elem), len),
        TyKind::Array { elem, len: ArrayLen::Generic(len) } => format!("[{}; {}]", r(elem), r(len)),
        TyKind::ConstValue(v) => v.render(),
        TyKind::ConstExpr { op, lhs, rhs } => {
            // operands that are expressions themselves are parenthesized
            let mut operand = |t: TyId| match kind_of(t) {
                TyKind::ConstExpr { .. } => format!("({})", render_ty_aliased(t, kind_of, name_of, alias_of)),
                _ => render_ty_aliased(t, kind_of, name_of, alias_of),
            };
            let (l, r) = (operand(lhs), operand(rhs));
            format!("{l} {} {r}", op.binop().symbol())
        }
        TyKind::Tuple(elems) => format!("({})", elems.iter().map(|e| r(*e)).collect::<Vec<_>>().join(", ")),
        TyKind::Optional(t) => match r(t) {
            // `??` is an operator
            inner if inner.starts_with('?') => format!("?({inner})"),
            inner => format!("?{inner}"),
        },
        TyKind::Owner { mutable, target } => format!("*{}{}", mutability(mutable), r(target)),
        TyKind::Buffer(t) => format!("[{}]", r(t)),
        TyKind::Link { mutable, target } => format!("&{}{}", mutability(mutable), r(target)),
        TyKind::Slice { mutable, elem } => format!("[]{}{}", mutability(mutable), r(elem)),
        TyKind::Raw { own: true, target, .. } => format!("#own {}", r(target)),
        TyKind::Raw { mutable, target, .. } => format!("#{}{}", mutability(mutable), r(target)),
        TyKind::Fn(f) => {
            let mut params: Vec<String> = f.params.iter().map(|p| r(*p)).collect();
            if !f.conds.is_empty() {
                let name = |b: &TermBase| match *b {
                    TermBase::Arg(i) => f.names.0.get(i as usize).cloned().flatten().unwrap_or_else(|| format!("_{i}")),
                    TermBase::Global(d) => name_of(d),
                    TermBase::Var | TermBase::Result => "_".into(),
                };
                for (i, p) in params.iter_mut().enumerate() {
                    if let Some(n) = f.names.0.get(i).cloned().flatten() {
                        *p = format!("{p} {n}");
                    }
                    if let Some(Some(c)) = f.conds.get(i) {
                        *p = format!("{p}: {}", c.render(&name));
                    }
                }
            }
            let error_ty = f.error_ty.map(|e| format!(" !{}", r(e))).unwrap_or_default();
            let caps = if f.caps.is_empty() { String::new() } else { format!("{} ", f.caps) };
            let unsafe_ = if f.is_unsafe { "unsafe " } else { "" };
            format!("{caps}{unsafe_}fn {} ({}){}", r(f.ret), params.join(", "), error_ty)
        }
        TyKind::Future(t) => format!("Future[{}]", r(t)),
        TyKind::Sync { writable, inner } => format!("{}sync {}", mutability(writable), r(inner)),
        TyKind::Param { name, .. } => name,
        TyKind::Never => "never".into(),
        TyKind::IntVar(_) => "{integer}".into(),
        TyKind::FloatVar(_) => "{float}".into(),
        TyKind::Error => "{error}".into(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Renders type `0` of `kinds` (`TyId(i)` has the kind `kinds[i]`; `DefId(0)` is named `Map`).
    fn render(kinds: &[TyKind]) -> String {
        render_ty(TyId(0), &mut |t| kinds[t.0 as usize].clone(), &|_| "Map".into())
    }

    /// Types render as users write them: `[char]` for a growable array, sigils before their target, type arguments
    /// in brackets.
    #[test]
    fn types_render_in_source_syntax() {
        let param = |name: &str| TyKind::Param { index: 0, name: name.into() };
        let link = |target| TyKind::Link { mutable: false, target: TyId(target) };
        assert_eq!(render(&[TyKind::Buffer(TyId(1)), TyKind::Char]), "[char]");
        assert_eq!(render(&[TyKind::Optional(TyId(1)), link(2), param("T")]), "?&T");
        let map = TyKind::Struct { def: DefId(0), args: vec![TyId(1), TyId(2)] };
        assert_eq!(render(&[map, param("K"), param("V")]), "Map[K, V]");
        let slice = TyKind::Slice { mutable: true, elem: TyId(1) };
        let owner = TyKind::Owner { mutable: true, target: TyId(3) };
        assert_eq!(render(&[slice, TyKind::Tuple(vec![TyId(2), TyId(3)]), owner, TyKind::Bool]), "[]mut (*mut u1, u1)");
    }
}
