//! Matching a type with type parameters (the self type of an impl, `Pair[T, u8]`) against a type (D131): which arguments
//! of the parameters, if any, make it that type. The type checker decides by this which impl covers a type, and
//! monomorphization which impl a call runs. Both have to give the same answer, so there is one algorithm, and each pass
//! says through [`TypeMatcher`] how its types are read.

use super::conditions::CondExpr;
use super::consts::ArrayLen;
use super::ty::{EnumSetTy, FnTy, TyId, TyKind, Types};

/// The arguments found for the parameters of a pattern, by index; `None` for a parameter that was not met.
pub type Found = Vec<Option<TyId>>;

/// How the types matched against a pattern are read.
pub trait TypeMatcher {
    fn types(&self) -> &Types;

    /// The kind of `ty`, a (part of a) type that is matched, as patterns are written.
    fn kind_of(&mut self, ty: TyId) -> TyKind {
        self.types().kind(ty).clone()
    }

    /// Whether `a`, an argument found before or a part of the pattern, is the same type as `b`, a part of the type.
    fn same(&mut self, a: TyId, b: TyId) -> bool {
        a == b
    }

    /// The const type of the array length `len`, `None` if there is none.
    fn len_type(&mut self, len: ArrayLen) -> Option<TyId> {
        self.types().len_type(len)
    }

    /// Whether `ty`, a part of the type, is not known: it determines no parameter.
    fn is_unknown(&mut self, _ty: TyId) -> bool {
        false
    }

    /// Whether a part of the kind `kind` matches every part of a pattern.
    fn matches_all(&self, _kind: &TyKind) -> bool {
        false
    }
}

/// Matches the type parameters of `pattern` against `actual` and binds them in `found`, which holds the arguments known
/// before. A parameter that occurs twice has to match the same type both times.
pub fn match_type<M: TypeMatcher>(m: &mut M, pattern: TyId, actual: TyId, found: &mut Found) -> bool {
    let mut later = Vec::new();
    let mut matching = Matching { m, found, later: &mut later };
    if !matching.ty(pattern, actual) {
        return false;
    }
    // what determines no parameter by itself is compared once the arguments are known
    later.into_iter().all(|l| match l {
        Later::Const(p, a) => is_const(m, p, a, found),
        Later::Set(p, a) => is_set(m, &p, &a, found),
    })
}

/// A part of a pattern that is compared after the parameters are bound.
enum Later {
    /// arithmetic of const parameters, `N + 1`
    Const(TyId, TyId),
    /// a set, whose members have no order
    Set(EnumSetTy, EnumSetTy),
}

struct Matching<'a, M> {
    m: &'a mut M,
    found: &'a mut Found,
    later: &'a mut Vec<Later>,
}

impl<M: TypeMatcher> Matching<'_, M> {
    fn ty(&mut self, pattern: TyId, actual: TyId) -> bool {
        let pk = self.m.types().kind(pattern).clone();
        if let TyKind::Param { index, .. } = pk {
            return self.bind(index as usize, actual);
        }
        let ak = self.m.kind_of(actual);
        if self.m.matches_all(&ak) {
            return true;
        }
        match (pk, ak) {
            (TyKind::Struct { def: d1, args: a1 }, TyKind::Struct { def: d2, args: a2 })
            | (TyKind::Enum { def: d1, args: a1 }, TyKind::Enum { def: d2, args: a2 })
            | (TyKind::Ext { def: d1, args: a1 }, TyKind::Ext { def: d2, args: a2 }) => d1 == d2 && self.all(&a1, &a2),
            (TyKind::Tuple(ps), TyKind::Tuple(az)) => ps.same_shape(&az) && self.all(&ps, &az),
            (TyKind::Result { ok: p, err: q }, TyKind::Result { ok: a, err: b }) => self.ty(p, a) && self.ty(q, b),
            (TyKind::Array { elem: p, len: lp }, TyKind::Array { elem: a, len: la }) => self.len(lp, la) && self.ty(p, a),
            (TyKind::Optional(p), TyKind::Optional(a))
            | (TyKind::Buffer(p), TyKind::Buffer(a))
            | (TyKind::Future(p), TyKind::Future(a)) => self.ty(p, a),
            (TyKind::Sync { writable: wp, inner: p }, TyKind::Sync { writable: wa, inner: a }) => wp == wa && self.ty(p, a),
            (TyKind::Owner { mutable: mp, target: p }, TyKind::Owner { mutable: ma, target: a })
            | (TyKind::Link { mutable: mp, target: p }, TyKind::Link { mutable: ma, target: a })
            | (TyKind::Slice { mutable: mp, elem: p }, TyKind::Slice { mutable: ma, elem: a }) => mp == ma && self.ty(p, a),
            (TyKind::Raw { mutable: mp, own: op, target: p }, TyKind::Raw { mutable: ma, own: oa, target: a }) => {
                mp == ma && op == oa && self.ty(p, a)
            }
            (TyKind::Fn(p), TyKind::Fn(a)) => self.function(&p, &a),
            (TyKind::EnumSet(p), TyKind::EnumSet(a)) => {
                self.later.push(Later::Set(p, a));
                true
            }
            (TyKind::ConstExpr { .. }, _) => {
                self.later.push(Later::Const(pattern, actual));
                true
            }
            _ => self.m.same(pattern, actual),
        }
    }

    /// Binds the parameter `index` to `actual`, or compares it with the argument found before.
    fn bind(&mut self, index: usize, actual: TyId) -> bool {
        if self.found.len() <= index {
            self.found.resize(index + 1, None);
        }
        if let Some(bound) = self.found[index] {
            return self.m.same(bound, actual);
        }
        if !self.m.is_unknown(actual) {
            self.found[index] = Some(actual);
        }
        true
    }

    fn all(&mut self, patterns: &[TyId], actual: &[TyId]) -> bool {
        patterns.len() == actual.len() && patterns.iter().zip(actual).all(|(p, a)| self.ty(*p, *a))
    }

    fn len(&mut self, pattern: ArrayLen, actual: ArrayLen) -> bool {
        match pattern {
            ArrayLen::Known(_) => pattern == actual,
            ArrayLen::Generic(p) => self.m.len_type(actual).is_some_and(|a| self.ty(p, a)),
        }
    }

    fn function(&mut self, p: &FnTy, a: &FnTy) -> bool {
        let errors = match (p.error_ty, a.error_ty) {
            (Some(p), Some(a)) => self.ty(p, a),
            (p, a) => p == a,
        };
        errors
            && p.is_unsafe == a.is_unsafe
            && p.caps == a.caps
            && self.all(&p.params, &a.params)
            && self.ty(p.ret, a.ret)
            && self.conditions(&p.conds, &a.conds)
    }

    /// Whether the preconditions of two function types are the same ones, for the arguments of the parameters.
    fn conditions(&mut self, p: &[Option<CondExpr>], a: &[Option<CondExpr>]) -> bool {
        p.len() == a.len()
            && p.iter().zip(a).all(|(p, a)| match (p, a) {
                (Some(p), Some(a)) => {
                    let ((p, of_p), (a, of_a)) = (p.split_types(), a.split_types());
                    p == a && self.all(&of_p, &of_a)
                }
                (p, a) => p.is_none() && a.is_none(),
            })
    }
}

/// Whether the arithmetic `pattern` of const parameters, with the arguments `found`, is the const type `actual`.
fn is_const<M: TypeMatcher>(m: &mut M, pattern: TyId, actual: TyId, found: &Found) -> bool {
    let types = m.types();
    if let Some(value) = types.const_with(pattern, found) {
        return types.const_of(actual) == Some(value);
    }
    match (types.kind(pattern).clone(), types.kind(actual).clone()) {
        (TyKind::ConstExpr { op: p, lhs: pl, rhs: pr }, TyKind::ConstExpr { op: a, lhs: al, rhs: ar }) => {
            p == a && is_const(m, pl, al, found) && is_const(m, pr, ar, found)
        }
        (TyKind::Param { index, .. }, _) => found.get(index as usize).copied().flatten() == Some(actual),
        _ => pattern == actual,
    }
}

/// Whether the set `pattern`, with the arguments `found`, is the set `actual`. A set determines no parameter: its members
/// have no order that would say which one a parameter stands for.
fn is_set<M: TypeMatcher>(m: &mut M, pattern: &EnumSetTy, actual: &EnumSetTy, found: &Found) -> bool {
    let is_member = |m: &mut M, p: TyId| {
        actual.values.iter().any(|a| {
            let mut with = found.clone();
            match_type(m, p, *a, &mut with) && with == *found
        })
    };
    pattern.nominal == actual.nominal
        && pattern.atoms == actual.atoms
        && pattern.values.len() == actual.values.len()
        && pattern.values.iter().all(|p| is_member(m, *p))
}
