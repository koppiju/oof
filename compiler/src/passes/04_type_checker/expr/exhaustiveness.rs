//! Exhaustiveness and reachability of `match` arms (`docs/language-reference/src/expr/match.md#exhaustiveness`).
//!
//! The classic *usefulness* algorithm on pattern matrices (Maranget, "Warnings for pattern matching", JFP 2007):
//! a pattern vector `q` is *useful* with respect to a matrix `P` (one row per earlier arm) if some value matches
//! `q` but no row of `P`. An arm is unreachable if its pattern is not useful with respect to the earlier unguarded
//! arms; a `match` is exhaustive if the wildcard is not useful with respect to all unguarded arms. The algorithm
//! also produces a *witness*, a value that no arm matches, for the diagnostic.
//!
//! Values are classified by *constructors* ([`Ctor`]): `true`/`false`, the variants of an enum or enum set, `none`/`some`, the single constructor of a tuple type, intervals of integers and characters, and the members of an error union that are no enums (D249). The intervals of a column are split at the
//! bounds of all literal and range patterns in it, so that every piece is either inside or outside of each
//! pattern. Types whose values patterns cannot distinguish (structs, floating point numbers, links, ...) have no
//! finite set of constructors: only wildcards and bindings cover them.
//!
//! **Constants.** A constant in a pattern counts as its value. But two constants may have the same value by chance, on
//! one system and not on another (`AGAIN` and `WOULD_BLOCK`), and an arm for each of them is right. So an arm is
//! reported as unreachable only if it is one whatever the values of the constants are: a second look treats the
//! patterns of different constants as different, and a constant as a value that only itself, a wildcard or arms that
//! cover the whole type match ([`Checker::is_reachable_in_principle`]).

use crate::datastructures::ir::hir::{PatId, PatKind};
use crate::datastructures::types::def::{DefId, DefKind};
use crate::datastructures::types::ty::{TyId, TyKind};
use super::ConstantKey;
use crate::passes::type_checker::Checker;

/// A constructor of values, as far as patterns can distinguish them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Ctor {
    Bool(bool),
    /// an enum variant
    Def(DefId),
    None,
    Some,
    /// the tuple of the elements (D153), the only constructor of a tuple type
    Tuple,
    /// the integers (or characters) `lo..=hi`
    Range(i128, i128),
    /// the values of a member of an error union that is no enum (D249)
    Member(TyId),
    /// a type pattern on an enum member of an error union (D249): covers the variants of the enum; only a head of a
    /// pattern, never a constructor of [`Checker::all_ctors`]
    Atom(DefId),
}

impl Ctor {
    /// Whether every value built by `other` is built by `self` (pattern constructor `self` covers `other`).
    fn covers(self, other: Ctor) -> bool {
        match (self, other) {
            (Ctor::Range(a, b), Ctor::Range(x, y)) => a <= x && y <= b,
            _ => self == other,
        }
    }
}

/// A cell of a pattern matrix: a pattern, or `None` for a wildcard introduced by specialization.
type Cell = Option<PatId>;
type Row = Vec<Cell>;

/// `lo..=hi` split at the bounds of the `ranges` (each piece is inside or outside of every range).
fn split_range(ranges: &[(i128, i128)], lo: i128, hi: i128) -> Vec<Ctor> {
    let mut cuts: Vec<i128> = vec![lo];
    for &(a, b) in ranges {
        if a > lo && a <= hi {
            cuts.push(a);
        }
        if b >= lo && b < hi {
            cuts.push(b + 1);
        }
    }
    cuts.sort_unstable();
    cuts.dedup();
    cuts.iter().enumerate().map(|(i, &a)| Ctor::Range(a, cuts.get(i + 1).map_or(hi, |n| n - 1))).collect()
}

/// A character value in pattern syntax (for diagnostics).
fn char_str(c: i128) -> String {
    let b = c as u8;
    if b.is_ascii_graphic() || b == b' ' { format!("'{}'", b as char) } else { format!("'\\x{:02x}'", b) }
}

impl<'p> Checker<'p> {
    /// Whether the pattern `p` matches some value of type `ty` that none of the patterns `earlier` matches.
    pub(super) fn is_useful(&mut self, earlier: &[PatId], p: PatId, ty: TyId) -> bool {
        let rows = earlier.iter().map(|q| vec![Some(*q)]).collect();
        self.useful(rows, vec![Some(p)], &[ty]).is_some()
    }

    /// Whether the pattern `p`, all of whose values the patterns `earlier` match, would match one that they do not if the
    /// constants in them had other values.
    pub(super) fn is_reachable_in_principle(&mut self, earlier: &[PatId], p: PatId, ty: TyId) -> bool {
        if self.b.constant_keys.is_empty() {
            return false;
        }
        self.b.constants_open = true;
        let reachable = self.is_useful(earlier, p, ty);
        self.b.constants_open = false;
        reachable
    }

    /// The matrix `rows` for a vector whose first pattern is written with the constants `key` (if any), whatever their
    /// values are: of the rows written with constants, those with the same ones match (all its values), and the others
    /// are dropped, since they may match other values.
    fn open_rows(&self, rows: Vec<Row>, key: Option<ConstantKey>) -> Vec<Row> {
        let of_row = |r: &Row| r[0].and_then(|p| self.b.constant_keys.get(&p)).copied();
        rows.into_iter()
            .filter_map(|mut r| match of_row(&r) {
                None => Some(r),
                own if own == key => {
                    r[0] = None;
                    Some(r)
                }
                _ => None,
            })
            .collect()
    }

    /// A value of type `ty` (in pattern syntax) that none of the patterns `arms` matches, if there is one.
    pub(super) fn missing_value(&mut self, arms: &[PatId], ty: TyId) -> Option<String> {
        let rows = arms.iter().map(|q| vec![Some(*q)]).collect();
        self.useful(rows, vec![None], &[ty]).map(|mut w| w.remove(0))
    }

    /// Whether the vector `q` (of types `tys`) is useful with respect to `rows`; if so, a witness: one value per
    /// column that `q` matches but no row does.
    fn useful(&mut self, rows: Vec<Row>, q: Row, tys: &[TyId]) -> Option<Vec<String>> {
        let Some((&head, rest)) = q.split_first() else {
            return rows.is_empty().then(Vec::new);
        };
        let rows = self.expand_or(rows);
        let ty = self.matched_ty(tys[0]);
        if let Some(PatKind::Or(alts)) = head.map(|p| self.b.pat(p).kind.clone()) {
            return alts.iter().find_map(|a| {
                let q = std::iter::once(Some(*a)).chain(rest.iter().copied()).collect();
                self.useful(rows.clone(), q, tys)
            });
        }
        let (head, rows) = match self.b.constants_open {
            true => {
                let key = head.and_then(|p| self.b.constant_keys.get(&p)).copied();
                (head.filter(|_| key.is_none()), self.open_rows(rows, key))
            }
            false => (head, rows),
        };
        let heads: Vec<Ctor> = rows.iter().filter_map(|r| self.head_ctor(r[0])).collect();
        match head.and_then(|p| self.head_ctor(Some(p))) {
            Some(Ctor::Range(lo, hi)) => {
                let ranges: Vec<(i128, i128)> = heads.iter().filter_map(range_of).collect();
                split_range(&ranges, lo, hi).into_iter().find_map(|c| self.useful_ctor(&rows, c, &[], rest, ty, tys))
            }
            // a type pattern on an enum member: useful if it is for one of the enum's variants
            Some(atom @ Ctor::Atom(_)) => {
                let all = self.all_ctors(ty, &heads).unwrap_or_default();
                let covered: Vec<Ctor> = all.into_iter().filter(|c| self.ctor_covers(atom, *c)).collect();
                covered.into_iter().find_map(|c| {
                    let wild = vec![None; self.ctor_tys(c, ty).len()];
                    self.useful_ctor(&rows, c, &wild, rest, ty, tys)
                })
            }
            Some(c) => {
                let subs = self.sub_cells(head);
                self.useful_ctor(&rows, c, &subs, rest, ty, tys)
            }
            None => match self.all_ctors(ty, &heads) {
                Some(all) if all.iter().all(|c| heads.iter().any(|h| self.ctor_covers(*h, *c))) => {
                    all.into_iter().find_map(|c| {
                        let wild = vec![None; self.ctor_tys(c, ty).len()];
                        self.useful_ctor(&rows, c, &wild, rest, ty, tys)
                    })
                }
                all => {
                    let default: Vec<Row> =
                        rows.iter().filter(|r| self.head_ctor(r[0]).is_none()).map(|r| r[1..].to_vec()).collect();
                    let mut w = self.useful(default, rest.to_vec(), &tys[1..])?;
                    let missing =
                        all.and_then(|all| all.into_iter().find(|c| !heads.iter().any(|h| self.ctor_covers(*h, *c))));
                    let first = match missing {
                        Some(c) => {
                            let wild = vec!["_".to_string(); self.ctor_tys(c, ty).len()];
                            self.render(c, wild, ty)
                        }
                        None => "_".to_string(),
                    };
                    w.insert(0, first);
                    Some(w)
                }
            },
        }
    }

    /// The type whose values the patterns of a column distinguish: the enum or tuple an owner or link points to
    /// (variant and tuple patterns look through them), otherwise the type itself.
    fn matched_ty(&mut self, ty: TyId) -> TyId {
        let ty = self.resolve(ty);
        match self.kind_of(ty) {
            TyKind::Owner { target: t, .. } | TyKind::Link { target: t, .. }
                if matches!(self.kind_of(t), TyKind::Enum { .. } | TyKind::Tuple(_)) =>
            {
                t
            }
            _ => ty,
        }
    }

    /// [`Self::useful`] for a `q` whose head is the constructor `c` with the sub-patterns `subs`.
    fn useful_ctor(
        &mut self,
        rows: &[Row],
        c: Ctor,
        subs: &[Cell],
        rest: &[Cell],
        ty: TyId,
        tys: &[TyId],
    ) -> Option<Vec<String>> {
        let sub_tys = self.ctor_tys(c, ty);
        let specialized: Vec<Row> = rows.iter().filter_map(|r| self.specialize(r, c, sub_tys.len())).collect();
        let q: Row = subs.iter().copied().chain(rest.iter().copied()).collect();
        let all_tys: Vec<TyId> = sub_tys.iter().copied().chain(tys[1..].iter().copied()).collect();
        let mut w = self.useful(specialized, q, &all_tys)?;
        let fields = w.drain(..sub_tys.len()).collect();
        w.insert(0, self.render(c, fields, ty));
        Some(w)
    }

    /// The row for the values built by `c` (with `arity` fields) if its head matches them: the head replaced by its
    /// sub-patterns (wildcards for a wildcard head); `None` if the head does not match them.
    fn specialize(&self, row: &Row, c: Ctor, arity: usize) -> Option<Row> {
        let mut out = match self.head_ctor(row[0]) {
            None => vec![None; arity],
            // a type pattern binds the whole value: its fields are not matched
            Some(h @ (Ctor::Atom(_) | Ctor::Member(_))) if self.ctor_covers(h, c) => vec![None; arity],
            Some(h) if h.covers(c) => self.sub_cells(row[0]),
            Some(_) => return None,
        };
        out.extend_from_slice(&row[1..]);
        Some(out)
    }

    /// The rows with or-patterns at their heads replaced by one row per alternative.
    fn expand_or(&self, rows: Vec<Row>) -> Vec<Row> {
        let mut out = Vec::new();
        for r in rows {
            match r[0].map(|p| &self.b.pat(p).kind) {
                Some(PatKind::Or(alts)) => {
                    let alts = alts.iter().map(|a| std::iter::once(Some(*a)).chain(r[1..].iter().copied()).collect());
                    out.extend(self.expand_or(alts.collect()));
                }
                _ => out.push(r),
            }
        }
        out
    }

    /// The constructor of a pattern cell; `None` for wildcards and bindings.
    fn head_ctor(&self, cell: Cell) -> Option<Ctor> {
        match &self.b.pat(cell?).kind {
            PatKind::Wild | PatKind::Binding { .. } | PatKind::Or(_) => None,
            PatKind::Lit { value } => Some(Ctor::Range(*value, *value)),
            PatKind::Range { lo, hi, inclusive } => Some(Ctor::Range(*lo, if *inclusive { *hi } else { *hi - 1 })),
            PatKind::Bool(b) => Some(Ctor::Bool(*b)),
            PatKind::None => Some(Ctor::None),
            PatKind::Some(_) => Some(Ctor::Some),
            PatKind::Tuple(_) => Some(Ctor::Tuple),
            PatKind::Const(d) | PatKind::Variant { def: d, .. } => Some(Ctor::Def(*d)),
            PatKind::Member { member, .. } => match self.types.kind(*member) {
                TyKind::Enum { def, args } if args.is_empty() => Some(Ctor::Atom(*def)),
                _ => Some(Ctor::Member(*member)),
            },
        }
    }

    /// Whether the pattern constructor `h` covers the constructor `c`: a type pattern on an enum member covers its
    /// variants, and the member itself where the enum is a member that is no atom of the union (D249).
    fn ctor_covers(&self, h: Ctor, c: Ctor) -> bool {
        match (h, c) {
            (Ctor::Atom(a), Ctor::Def(v)) => self.program.def(v).parent == Some(a),
            (Ctor::Atom(a), Ctor::Member(t)) => {
                matches!(self.types.kind(t), TyKind::Enum { def, args } if *def == a && args.is_empty())
            }
            _ => h.covers(c),
        }
    }

    /// The sub-patterns of a pattern cell (the payload patterns of `some(p)` and of variant patterns, the element
    /// patterns of tuple patterns).
    fn sub_cells(&self, cell: Cell) -> Row {
        match cell.map(|p| &self.b.pat(p).kind) {
            Some(PatKind::Some(q)) => vec![Some(*q)],
            Some(PatKind::Variant { fields, .. } | PatKind::Tuple(fields)) => fields.iter().map(|f| Some(*f)).collect(),
            _ => vec![],
        }
    }

    /// All constructors of `ty` (integer and character intervals split at the bounds of `heads`); `None` if patterns
    /// cannot enumerate its values.
    fn all_ctors(&mut self, ty: TyId, heads: &[Ctor]) -> Option<Vec<Ctor>> {
        let ranges: Vec<(i128, i128)> = heads.iter().filter_map(range_of).collect();
        match self.kind_of(ty) {
            TyKind::Bool => Some(vec![Ctor::Bool(false), Ctor::Bool(true)]),
            TyKind::Enum { def, .. } => {
                Some(self.enums.get(&def)?.variants.iter().map(|v| Ctor::Def(v.def)).collect())
            }
            TyKind::EnumSet(_) => {
                let variants = self.set_variants(ty)?.into_iter().map(Ctor::Def);
                Some(variants.chain(self.set_values(ty).into_iter().map(Ctor::Member)).collect())
            }
            TyKind::Optional(_) => Some(vec![Ctor::None, Ctor::Some]),
            TyKind::Tuple(_) => Some(vec![Ctor::Tuple]),
            TyKind::Int(it) => {
                let (lo, hi) = it.range();
                Some(split_range(&ranges, lo, hi))
            }
            TyKind::Char => Some(split_range(&ranges, 0, 255)),
            TyKind::Error | TyKind::Never => Some(vec![]),
            _ => None,
        }
    }

    /// The types of the fields of the values built by `c` (of type `ty`).
    fn ctor_tys(&mut self, c: Ctor, ty: TyId) -> Vec<TyId> {
        match (c, self.kind_of(ty)) {
            (Ctor::Some, TyKind::Optional(inner)) => vec![inner],
            (Ctor::Some, _) => vec![self.common.error],
            (Ctor::Tuple, TyKind::Tuple(elems)) => elems.to_vec(),
            (Ctor::Def(d), TyKind::Enum { args, .. }) => {
                let fields = self.variant_sig(d).map(|(_, v)| v.fields).unwrap_or_default();
                fields.into_iter().map(|f| self.types.subst(f, &args)).collect()
            }
            // the enums of a set are not generic
            (Ctor::Def(d), TyKind::EnumSet(_)) => self.variant_sig(d).map(|(_, v)| v.fields).unwrap_or_default(),
            _ => vec![],
        }
    }

    /// The value built by `c` with the given field values, in pattern syntax.
    fn render(&mut self, c: Ctor, fields: Vec<String>, ty: TyId) -> String {
        match c {
            Ctor::Bool(b) => b.to_string(),
            Ctor::None => "none".into(),
            Ctor::Some => format!("some({})", fields.join(", ")),
            Ctor::Tuple => format!("({})", fields.join(", ")),
            Ctor::Range(lo, _) if self.kind_of(ty) == TyKind::Char => char_str(lo),
            Ctor::Range(lo, _) => lo.to_string(),
            Ctor::Def(d) if self.program.def(d).kind == DefKind::Variant => {
                let parent = self.program.def(d).parent.map(|p| self.program.def(p).name.clone()).unwrap_or_default();
                let name = format!("{}::{}", parent, self.program.def(d).name);
                if fields.is_empty() { name } else { format!("{}({})", name, fields.join(", ")) }
            }
            Ctor::Def(d) => self.variant_str(d),
            Ctor::Member(t) => format!("{} _", self.ty_str(t)),
            Ctor::Atom(a) => format!("{} _", self.program.def(a).name),
        }
    }
}

/// The interval of a range constructor.
fn range_of(c: &Ctor) -> Option<(i128, i128)> {
    match c {
        Ctor::Range(a, b) => Some((*a, *b)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::{Ctor, split_range};

    #[test]
    fn ranges_are_split_at_pattern_bounds() {
        let pieces = split_range(&[(1, 9), (5, 5)], 0, 255);
        let expected = [(0, 0), (1, 4), (5, 5), (6, 9), (10, 255)].map(|(a, b)| Ctor::Range(a, b));
        assert_eq!(pieces, expected);
        assert_eq!(split_range(&[(0, 255)], 0, 255), vec![Ctor::Range(0, 255)]);
    }
}
