//! The missing precondition of a residual bounds check (D242; the search is described in
//! [`crate::passes::hbc::preconditions`]).
//!
//! The candidates, each tried only if its parameters are never assigned in the body, in this order:
//!
//! 1. the index is a parameter `i`: `i < a.len` (`i < N` for an array of the constant length `N`, `i < this.n` for an
//!    integer field reached from a parameter that the facts know, as where the array was built with `this.n`
//!    elements);
//! 2. the index is below (or at most) a parameter `n`: `n <= a.len` (`n < a.len`), or the same with `N`, `this.n`;
//!    an array in a local that was built with as many elements as a parameter `m` (`for _ in 0..m { v.push(0) }`) is
//!    indexed with `i < m`;
//! 3. a row-major index (`row * n + col` below `n * n`, [`super::computed`]): `n * n <= a.len` on the array;
//! 4. the array is reached from a parameter: `a.len > k`, for `k` = 0 and the small constants of the body, from the
//!    smallest (`players.len > 0` where the index starts at 0 and only a loop over the length moves it up). The
//!    largest is tried first: where it does not prove the check, the weaker ones are not tried (the analysis proves
//!    more with a larger minimum length). They are tried only where the index is a constant or already known to be
//!    at most the length, which is where a minimum length can close the gap; so most residual checks cost no run.
//!
//! The first candidate under which the analysis proves the check is suggested. The report then says which case fails
//! without it: for a length, the definition of the index that is not below the length on its own (`top = 0`), if
//! there is exactly one and it is a constant ("`top` is smaller than `players.len` on every path except when
//! `players` is empty: then `top` is 0").

use std::cell::{OnceCell, RefCell};
use std::collections::{HashMap, HashSet};

use super::order::Order;
use super::{Bounds, Fact, State, Val, value_places};
use crate::datastructures::ir::ast::BinOp;
use crate::datastructures::ir::mir::{Const, InstrId, Local, Operand, Place, Projection, Rvalue, StatementKind};
use crate::datastructures::types::ty::TyKind;
use crate::passes::hbc::preconditions::{
    Advice, Candidate, Term, alternative, assumed, is_unsigned, place_text, searched, suggestion, unchanged_parameters,
};
use crate::utils::items::item_path;

/// At most this many lengths `a.len > k` are tried for one check.
const MAX_LENGTHS: usize = 8;

/// The search for the missing preconditions of the residual bounds checks of one body.
pub(super) struct Search<'b, 'r> {
    bounds: &'b Bounds<'r>,
    /// the parameters the body never assigns
    params: Vec<Local>,
    /// the checks each tried candidate proves (one analysis run per candidate, shared by the checks of the body)
    proven: RefCell<HashMap<Candidate, HashSet<InstrId>>>,
    /// the states at the starts of the blocks of the body itself (for the definitions of the index)
    states: OnceCell<Vec<Option<State>>>,
}

impl<'b, 'r> Search<'b, 'r> {
    /// The search in the body of `bounds`; `None` if it does not run there (a library function, no parameters).
    pub(super) fn new(bounds: &'b Bounds<'r>) -> Option<Search<'b, 'r>> {
        let params = unchanged_parameters(bounds.body);
        (searched(bounds.rel, bounds.body) && !params.is_empty()).then(|| Search {
            bounds,
            params,
            proven: RefCell::new(HashMap::new()),
            states: OnceCell::new(),
        })
    }

    /// The missing precondition of the check `id` of `index < len`, which the facts `s` do not prove.
    pub(super) fn missing(&self, s: &State, id: InstrId, index: &Val, len: &Val) -> Option<Advice> {
        let order = self.bounds.order(s);
        let seq = order.sequence_of(len).cloned();
        // what a precondition may compare the index with: the length of an array reached from a parameter, a
        // constant length, or an integer field reached from a parameter that the facts relate to the index
        let mut limits: Vec<Term> = Vec::new();
        limits.extend(seq.clone().filter(|q| self.root_parameter(q).is_some()).map(Term::Len));
        limits.extend(order.constant_of(len).map(Term::Int));
        limits.extend(self.fields(s).into_iter().map(Term::Field));
        let unsigned: Vec<Local> =
            self.params.iter().copied().filter(|p| is_unsigned(self.bounds.rel, self.bounds.body, *p)).collect();
        let is_index = |p: &Local| order.equal(&Val::L(*p), index);
        // another parameter the array was built from (`n` in `for _ in 0..n { dist.push(0) }`)
        let lengths = |p: &&Local| seq.as_ref().is_some_and(|q| order.below_length(&Val::L(**p), q, false));
        limits.extend(unsigned.iter().filter(|p| !is_index(p)).filter(lengths).map(|p| Term::Param(*p)));
        // 1. the index is a parameter
        let indexed = unsigned.iter().filter(|p| is_index(p)).flat_map(|p| {
            limits.iter().map(|t| Candidate::new(Term::Param(*p), BinOp::Lt, t.clone(), *p))
        });
        if let Some(c) = indexed.into_iter().find(|c| self.proves(c, id)) {
            return self.found(&c, Form::Index);
        }
        // 2. the index is below a parameter
        let bounded = unsigned.iter().filter(|p| !is_index(p)).find_map(|p| {
            let strict = order.holds(index, &Val::L(*p), true);
            let op = if strict { BinOp::Le } else { BinOp::Lt };
            (strict || order.holds(index, &Val::L(*p), false)).then_some(())?;
            limits.iter().map(|t| Candidate::new(Term::Param(*p), op, t.clone(), *p)).find(|c| self.proves(c, id))
        });
        if let Some(c) = bounded {
            return self.found(&c, Form::Bound);
        }
        // 3. a row-major index below the product of two parameters (`row * n + col` with `row, col < n`)
        let row_major = s.iter().any(|f| matches!(f, Fact::Computed(_, BinOp::Mul, ..)));
        if row_major && let Some(Term::Len(q)) = limits.first() {
            let root = self.root_parameter(q)?;
            let pairs = unsigned.iter().enumerate().flat_map(|(i, a)| unsigned[i..].iter().map(move |b| (*a, *b)));
            let product = pairs
                .map(|(a, b)| Candidate::new(Term::Product(a, b), BinOp::Le, Term::Len(q.clone()), root))
                .find(|c| self.proves(c, id));
            if let Some(c) = product {
                return self.found(&c, Form::Product);
            }
        }
        // 4. the length of an array reached from a parameter
        let seq = seq?;
        let root = self.root_parameter(&seq)?;
        let length = Term::Len(seq.clone());
        // a minimum length helps where the index is a constant or known to be at most the length (`index < len`
        // fails only where they are equal): the search skips the other checks without running the analysis
        (order.constant_of(index).is_some() || order.below_length(index, &seq, false)).then_some(())?;
        let candidates: Vec<Candidate> = self
            .small_constants(order.constant_of(index))
            .into_iter()
            .map(|k| Candidate::new(length.clone(), BinOp::Gt, Term::Int(k), root))
            .collect();
        // the strongest first: where it does not prove the check, no weaker one does (one run for most checks)
        self.proves(candidates.last()?, id).then_some(())?;
        let c = candidates.into_iter().find(|c| self.proves(c, id))?;
        let k = match c.rhs {
            Term::Int(k) => k,
            _ => 0,
        };
        let name = self.index_name(&order, index);
        let value = name.and_then(|l| self.failing_constant(l, &seq, k));
        self.found(&c, Form::Length { index: name, constant: order.constant_of(index), value })
    }

    /// Whether the analysis proves the check `id` with the candidate assumed.
    fn proves(&self, c: &Candidate, id: InstrId) -> bool {
        if let Some(proven) = self.proven.borrow().get(c) {
            return proven.contains(&id);
        }
        let body = assumed(self.bounds.rel, self.bounds.body, std::slice::from_ref(c));
        let proven = Bounds::new(self.bounds.rel, &body).proven_checks();
        let holds = proven.contains(&id);
        self.proven.borrow_mut().insert(c.clone(), proven);
        holds
    }

    /// The parameter the sequence is reached from, if the precondition can name the sequence (a path of fields and
    /// links from the parameter).
    fn root_parameter(&self, seq: &Place) -> Option<Local> {
        let from_param = seq.global.is_none() && self.params.contains(&seq.local);
        let path = seq.projection.iter().all(|p| matches!(p, Projection::Field(_) | Projection::Deref));
        (from_param && path && place_text(self.bounds.rel, self.bounds.body, seq).is_some()).then_some(seq.local)
    }

    /// The integer fields reached from a parameter whose values the facts `s` know (loaded into a local, or compared
    /// where they are read): what the index may be compared with besides the length (`src < this.n` where the
    /// array was built with `this.n` elements).
    fn fields(&self, s: &State) -> Vec<Place> {
        let mut out: Vec<Place> = s
            .iter()
            .flat_map(|f| match f {
                Fact::Loaded(_, q) => vec![q],
                _ => value_places(f),
            })
            .filter(|q| q.global.is_none() && self.params.contains(&q.local))
            .filter(|q| place_text(self.bounds.rel, self.bounds.body, q).is_some())
            .filter(|q| {
                let ty = self.bounds.rel.place_ty(&self.bounds.body.locals, q);
                matches!(ty.map(|t| self.bounds.rel.kind(t)), Some(TyKind::Int(i)) if !i.is_signed())
            })
            .cloned()
            .collect();
        out.sort();
        out.dedup();
        out
    }

    /// The lengths `k` tried in `a.len > k`, from the smallest: 0, the constant index, and the small integer
    /// constants of the body.
    fn small_constants(&self, index: Option<u128>) -> Vec<u128> {
        let mut out: Vec<u128> = vec![0];
        out.extend(index);
        for st in self.bounds.body.blocks.iter().flat_map(|bb| &bb.statements) {
            if let StatementKind::Assign(_, rv) = &st.kind {
                out.extend(rv.operands().iter().filter_map(|o| match o {
                    Operand::Const(Const::Int { value, .. }) if *value <= 64 => Some(*value),
                    _ => None,
                }));
            }
        }
        out.sort_unstable();
        out.dedup();
        out.truncate(MAX_LENGTHS);
        // a constant index is always tried, however many smaller constants the body has
        out.extend(index.filter(|i| !out.contains(i)));
        out
    }

    /// A local with a name that holds the index.
    fn index_name(&self, order: &Order, index: &Val) -> Option<Local> {
        let body = self.bounds.body;
        (1..body.locals.len())
            .map(|l| Local(l as u32))
            .find(|l| body.local(*l).name.is_some() && order.equal(&Val::L(*l), index))
    }

    /// The value of the index local `l` on the paths that fail without the precondition `len(seq) > k`: the one
    /// definition of `l` after which it is not known to be below the length, if that is a constant of at most `k`
    /// (with at most `k` elements, the constant is out of bounds then).
    fn failing_constant(&self, l: Local, seq: &Place, k: u128) -> Option<u128> {
        let bounds = self.bounds;
        let states = self.states.get_or_init(|| bounds.block_states());
        let mut failing = Vec::new();
        for (b, s) in states.iter().enumerate() {
            let Some(mut s) = s.clone() else { continue };
            for st in &bounds.body.blocks[b].statements {
                let defines = matches!(&st.kind, StatementKind::Assign(d, _) if d.whole_local() == Some(l));
                bounds.statement(&mut s, &st.kind);
                if defines && !bounds.order(&s).below_length(&Val::L(l), seq, true) {
                    let StatementKind::Assign(_, rv) = &st.kind else { continue };
                    failing.push(match rv {
                        Rvalue::Use(o) => bounds.constant(o),
                        _ => None,
                    });
                }
            }
        }
        match failing.as_slice() {
            [Some(c)] if *c <= k => Some(*c),
            _ => None,
        }
    }

    /// The report of the precondition `c` of the form `form`.
    fn found(&self, c: &Candidate, form: Form) -> Option<Advice> {
        let (rel, body) = (self.bounds.rel, self.bounds.body);
        let cond = c.text(rel, body)?;
        let failing = c.negated_text(rel, body)?;
        let function = item_path(rel.tcx.program, body.owner);
        let name = |l: Local| body.local(l).name.clone().unwrap_or_default();
        let length = match &c.rhs {
            Term::Len(p) => format!("`{}.len`", place_text(rel, body, p)?),
            Term::Field(p) => format!("`{}`", place_text(rel, body, p)?),
            Term::Param(n) => format!("`{}`", name(*n)),
            Term::Int(n) => format!("the length {n}"),
            Term::Product(..) => return None,
        };
        let (why, case) = match (form, &c.lhs) {
            (Form::Index, Term::Param(i)) => {
                let i = name(*i);
                (
                    format!(
                        "`{i}` is a parameter, and nothing in `{function}` compares it with {length}: the check fails \
                         for calls with `{failing}`"
                    ),
                    format!("`{failing}`"),
                )
            }
            (Form::Bound, Term::Param(n)) => {
                let n = name(*n);
                let relation = if c.op == BinOp::Le { "below" } else { "at most" };
                (
                    format!(
                        "the index is {relation} the parameter `{n}`, and nothing in `{function}` compares `{n}` with \
                         {length}: the check fails for calls with `{failing}`"
                    ),
                    format!("`{failing}`"),
                )
            }
            (Form::Length { index, constant, value }, Term::Len(seq)) => {
                let a = place_text(rel, body, seq)?;
                let k = match c.rhs {
                    Term::Int(k) => k,
                    _ => 0,
                };
                let few = match k {
                    0 => "is empty".to_string(),
                    1 => "has at most 1 element".to_string(),
                    _ => format!("has at most {k} elements"),
                };
                let case = match k {
                    0 => format!("an empty `{a}`"),
                    _ => format!("an `{a}` with at most {k} element{}", if k == 1 { "" } else { "s" }),
                };
                let why = match (index.map(name), constant) {
                    (_, Some(i)) => format!(
                        "the index is {i}, and nothing in `{function}` shows that `{a}` {}: the check fails when \
                         `{a}` {few}",
                        more_than(i)
                    ),
                    (Some(i), None) => {
                        let then = value.map(|v| format!(": then `{i}` is {v}")).unwrap_or_default();
                        format!("`{i}` is smaller than `{a}.len` on every path except when `{a}` {few}{then}")
                    }
                    (None, None) => {
                        format!("the index is smaller than `{a}.len` on every path except when `{a}` {few}")
                    }
                };
                (why, case)
            }
            (Form::Product, Term::Product(..)) => {
                let product = c.text(rel, body)?.split(" <= ").next()?.to_string();
                (
                    format!(
                        "the index is below `{product}`, and nothing in `{function}` relates `{product}` to {length}: \
                         the check fails for calls with `{failing}`"
                    ),
                    format!("`{failing}`"),
                )
            }
            _ => return None,
        };
        let remedy = suggestion(rel, body, c, &cond, &alternative(rel, body, &cond, &case));
        Some(Advice { why, remedy, alternative: None, condition: c.condition(rel, body, false) })
    }
}

/// "is not empty", "has more than 2 elements": what a sequence with more than `k` elements is.
pub(super) fn more_than(k: u128) -> String {
    match k {
        0 => "is not empty".to_string(),
        1 => "has more than 1 element".to_string(),
        _ => format!("has more than {k} elements"),
    }
}

/// The form of a found precondition, with what the report says about the failing case.
enum Form {
    /// the index is the parameter
    Index,
    /// the index is below the parameter
    Bound,
    /// the index is below the product of two parameters
    Product,
    /// a minimum length: the local with a name that holds the index (or its constant), and the value it has on the
    /// failing paths
    Length { index: Option<Local>, constant: Option<u128>, value: Option<u128> },
}
