//! The translation of an obligation and the facts at its point into an SMT-LIB query ([`query`]).
//!
//! *Values.* An integer value (a place, a length, the result of a `@pure` call) is an integer constant in the range
//! of its type ([`smt::Repr`]); constants are numbers. Any other value that a fact or a call names (a struct, a
//! float, a link argument as the value it links to) is a constant of the uninterpreted sort `Obj`: only its identity
//! is known.
//!
//! *Calls.* A call of a `@pure` function is the application of an uninterpreted function, one per function and
//! sorts of arguments: calls with the same arguments give the same result, whatever the solver assumes about it.
//!
//! *Facts.* `Same`, `Le` and `Ne` compare values; `Op` states the exact result of a checked operation (and that it
//! is defined); a `u1` local that holds a comparison is equal to it; an implied fact holds when its local has the
//! value. What is not translated (facts about floats, `Points`) is left out, which only weakens the assumptions.
//!
//! *The obligation.* Its comparisons become formulas over the values of its terms and its arithmetic is computed as
//! the checked operations compute it; the obligation is the condition together with the definedness of all of its
//! arithmetic. A comparison that cannot be translated (floats, a term without a value) becomes a fresh proposition:
//! nothing is known about it, in either direction.
//!
//! Only the facts connected to the values of the obligation (through shared values, transitively) are sent: the
//! others cannot matter, and leaving them out keeps the query small and its text, the key of the cache, stable.
//!
//! *Floats in counterexamples.* The query of a counterexample ([`query_showing`]) also translates floats, with their
//! IEEE 754 semantics ([`float`]): a float is then the bit-vector constant of its bits, and its comparisons, the facts
//! about it and the results of float operations ([`Fact::FloatOp`]) are translated too. The queries of proofs never
//! do, so that no obligation and no check is proven from floats.

use std::fmt::Write as _;

use super::super::facts::{Fact, Facts, State, Val};
use super::super::query_val;
use super::{ModelConst, float};
use super::smt::{self, Int, Repr};
use crate::datastructures::ir::mir::{Local, Place};
use crate::datastructures::types::conditions::{CmpOp, CondExpr, Term};
use crate::datastructures::types::def::DefId;
use crate::datastructures::types::ty::{FloatTy, IntTy, TyId, TyKind};
use crate::utils::fx_hash::{FxHashMap, FxHashSet};

/// The name of the proposition that is the obligation in a query.
pub(super) const GOAL: &str = "goal";

/// The query of the obligation `cond` with the facts `facts` at the point with the state `s`: the declarations
/// (with the ranges of the integers), the assertions of the facts and the definition of the proposition [`GOAL`].
/// `None` if the solver could not decide more than the fact engine: no comparison of the obligation is translated,
/// or nothing is known about its values (no fact and no arithmetic, whose definedness alone may need the types'
/// ranges). With `needs_facts` also if no fact relates to its values (the fact engine knows the types' ranges).
pub(super) fn query(cx: &Facts, s: &State, facts: &[Fact], cond: &CondExpr<Place>, needs_facts: bool) -> Option<String> {
    let mut t = Translation::new(cx, s, false);
    let goal = t.cond(cond);
    if t.translated == 0 {
        return None;
    }
    t.assemble(facts, goal, needs_facts)
}

/// A value of a query that a counterexample shows: a constant, or the constant of the query that holds it (the bits
/// of a float).
pub(super) enum Shown {
    Const(i128),
    Name(ModelConst),
}

/// The query of the obligation `cond` (as [`query`], also without facts: the types' ranges may refute it, and with
/// floats) together with the values of the terms `shown` in it, which the facts relate to the obligation like its
/// own values (`None` for a term without an integer or float value of its own).
pub(super) fn query_showing(
    cx: &Facts,
    s: &State,
    facts: &[Fact],
    cond: &CondExpr<Place>,
    shown: &[Term<Place>],
) -> Option<(String, Vec<Option<Shown>>)> {
    let mut t = Translation::new(cx, s, true);
    let goal = t.cond(cond);
    if t.translated == 0 {
        return None;
    }
    let values = shown.iter().map(|term| t.shown(term)).collect();
    let relevant = relevant_facts(facts, &t.mentioned, true);
    Some((t.assemble_with(&relevant, goal), values))
}

/// The query whether the arithmetic of the term `term` is defined (none of its checked operations panics) under the
/// facts `facts` at the point with the state `s`; `None` if it cannot be translated or no fact relates to its values.
pub(super) fn definedness_query(cx: &Facts, s: &State, facts: &[Fact], term: &Term<Place>) -> Option<String> {
    let mut t = Translation::new(cx, s, false);
    t.term(term)?;
    t.assemble(facts, "true".to_string(), true)
}

/// The facts that share a value with the obligation (whose values are `mentioned`), directly or through other such
/// facts, in their order; the results of float operations only with `floats`.
fn relevant_facts<'f>(facts: &'f [Fact], mentioned: &FxHashSet<Val>, floats: bool) -> Vec<&'f Fact> {
    let keys: Vec<Vec<Val>> = facts
        .iter()
        .map(|f| match f {
            Fact::FloatOp { .. } if !floats => Vec::new(),
            f => fact_keys(f),
        })
        .collect();
    let mut reached = mentioned.clone();
    let mut taken = vec![false; facts.len()];
    loop {
        let mut changed = false;
        for (i, k) in keys.iter().enumerate() {
            if !taken[i] && k.iter().any(|v| reached.contains(v)) {
                taken[i] = true;
                reached.extend(k.iter().cloned());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    facts.iter().zip(taken).filter(|(_, t)| *t).map(|(f, _)| f).collect()
}

/// The values a fact connects: those it mentions (the arguments of calls too), and its `u1` locals.
fn fact_keys(f: &Fact) -> Vec<Val> {
    let mut out = Vec::new();
    let mut f = f;
    loop {
        match f {
            Fact::Implied { c, fact, .. } => {
                out.push(Val::At(Place::local(*c)));
                f = fact;
            }
            Fact::Cmp { c, .. } => {
                out.push(Val::At(Place::local(*c)));
                break;
            }
            _ => break,
        }
    }
    for v in f.vals() {
        keys_of(v, &mut out);
    }
    out
}

/// The values that `v` is made of, without constants: itself, and the arguments of a call.
fn keys_of(v: &Val, out: &mut Vec<Val>) {
    match v {
        Val::Int(_) | Val::Float(_) => {}
        Val::Ref(p) => out.push(Val::At(p.clone())),
        Val::Call(_, args) => {
            out.push(v.clone());
            for a in args {
                keys_of(a, out);
            }
        }
        v => out.push(v.clone()),
    }
}

/// A translated value: an integer, the bit-vector constant of the bits of a float, or a constant of the
/// uninterpreted sort `Obj`.
#[derive(Debug, Clone)]
enum Expr {
    Int(Int),
    Float(String, FloatTy),
    Obj(String),
}

/// The sort of a value: an integer of a type, the bits of a float (only in the queries of counterexamples), or `Obj`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum Sort {
    Int(Repr),
    Float(FloatTy),
    Obj,
}

impl Sort {
    fn smt(self) -> &'static str {
        match self {
            Sort::Int(_) => "Int",
            Sort::Float(f) => float::sort(f),
            Sort::Obj => "Obj",
        }
    }
}

/// The translation of one query: the declarations it needs, in the order of first use.
struct Translation<'a, 'r> {
    cx: &'a Facts<'r>,
    s: &'a State,
    /// the constants of the values, by value
    vars: FxHashMap<Val, (String, Sort)>,
    /// the uninterpreted functions, by function and sorts of the arguments
    funcs: FxHashMap<(DefId, Vec<Sort>), String>,
    /// the declarations, and the ranges of the integers they declare
    decls: Vec<String>,
    /// the applications of uninterpreted functions whose ranges are asserted
    ranged: FxHashSet<String>,
    uses_obj: bool,
    /// the fresh propositions of the comparisons of the obligation that are not translated
    atoms: u32,
    /// the comparisons of the obligation that are translated
    translated: u32,
    /// whether the obligation has arithmetic
    arithmetic: bool,
    /// the definedness of the arithmetic of the obligation
    defined: Vec<String>,
    /// the values the obligation reads
    mentioned: FxHashSet<Val>,
    /// whether floats are translated (a counterexample's query)
    floats: bool,
}

impl<'a, 'r> Translation<'a, 'r> {
    fn new(cx: &'a Facts<'r>, s: &'a State, floats: bool) -> Translation<'a, 'r> {
        Translation {
            cx,
            s,
            vars: FxHashMap::default(),
            funcs: FxHashMap::default(),
            decls: Vec::new(),
            ranged: FxHashSet::default(),
            uses_obj: false,
            atoms: 0,
            translated: 0,
            arithmetic: false,
            defined: Vec::new(),
            mentioned: FxHashSet::default(),
            floats,
        }
    }

    /// The query of the goal `goal` (with the definedness of the arithmetic translated so far) under the facts among
    /// `facts` that relate to the values translated; `None` if there are none and the goal has no arithmetic, or
    /// `needs_facts`.
    fn assemble(self, facts: &[Fact], goal: String, needs_facts: bool) -> Option<String> {
        let relevant = relevant_facts(facts, &self.mentioned, self.floats);
        if relevant.is_empty() && (needs_facts || !self.arithmetic) {
            return None;
        }
        Some(self.assemble_with(&relevant, goal))
    }

    /// The query of the goal `goal` (with the definedness of the arithmetic translated so far) under the facts
    /// `relevant`.
    fn assemble_with(mut self, relevant: &[&Fact], goal: String) -> String {
        let defined = std::mem::take(&mut self.defined);
        let goal = if defined.is_empty() { goal } else { format!("(and {} {goal})", defined.join(" ")) };
        let assertions: Vec<String> = relevant.iter().filter_map(|f| self.fact(f)).collect();
        self.finish(&assertions, &goal)
    }

    /// The text of the query: declarations, facts and the definition of the goal.
    fn finish(self, assertions: &[String], goal: &str) -> String {
        let mut text = String::new();
        if self.uses_obj {
            text.push_str("(declare-sort Obj 0)\n");
        }
        for d in &self.decls {
            let _ = writeln!(text, "{d}");
        }
        for a in assertions {
            let _ = writeln!(text, "(assert {a})");
        }
        let _ = writeln!(text, "(declare-const {GOAL} Bool)\n(assert (= {GOAL} {goal}))");
        text
    }

    /// The formula of the obligation `c` (its arithmetic's definedness is collected in `defined`).
    fn cond(&mut self, c: &CondExpr<Place>) -> String {
        match c {
            CondExpr::Lit(b) => b.to_string(),
            CondExpr::Not(x) => format!("(not {})", self.cond(x)),
            CondExpr::And(a, b) => format!("(and {} {})", self.cond(a), self.cond(b)),
            CondExpr::Or(a, b) => format!("(or {} {})", self.cond(a), self.cond(b)),
            CondExpr::Cmp(op, a, b) => self.comparison(*op, a, b),
            CondExpr::Test(t) => self.comparison(CmpOp::Eq, t, &Term::Bool(true)),
        }
    }

    /// `a op b`, or a fresh proposition if it cannot be translated.
    fn comparison(&mut self, op: CmpOp, a: &Term<Place>, b: &Term<Place>) -> String {
        match self.term_format(a).or(self.term_format(b)) {
            None => {
                if let (Some(x), Some(y)) = (self.term(a), self.term(b)) {
                    self.translated += 1;
                    return smt::compare(op, &x, &y, 0);
                }
            }
            Some(f) if self.floats => {
                if let (Some(x), Some(y)) = (self.float_term(a, f), self.float_term(b, f)) {
                    self.translated += 1;
                    return float::compare(op, &x, &y);
                }
            }
            Some(_) => {}
        }
        let atom = format!("atom{}", self.atoms);
        self.atoms += 1;
        self.decls.push(format!("(declare-const {atom} Bool)"));
        atom
    }

    /// The float format of the term `t`, if it is a float.
    fn term_format(&self, t: &Term<Place>) -> Option<FloatTy> {
        match t {
            Term::Float { ty, .. } | Term::Place { ty, .. } | Term::Call { ty, .. } | Term::Arith { ty, .. } => {
                match self.cx.rel.kind(*ty) {
                    TyKind::Float(f) => Some(*f),
                    // (a float literal whose type is not decided: an `f64`)
                    _ if matches!(t, Term::Float { .. }) => Some(FloatTy::F64),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    /// The float of the format `f` that the term `t` of the obligation computes (a counterexample's query).
    fn float_term(&mut self, t: &Term<Place>, f: FloatTy) -> Option<String> {
        match t {
            Term::Float { bits, .. } => Some(float::constant(*bits, f)),
            Term::Int { value, .. } => Some(float::integer(*value, f)),
            Term::Arith { op, lhs, rhs, .. } => {
                self.arithmetic = true;
                let (a, b) = (self.float_term(lhs, f)?, self.float_term(rhs, f)?);
                float::arith(*op, &a, &b)
            }
            _ => {
                let v = self.mention(t)?;
                self.float_val(&v, f)
            }
        }
    }

    /// The value of a term that a counterexample shows: an integer, or the bits of a float variable.
    fn shown(&mut self, t: &Term<Place>) -> Option<Shown> {
        if self.term_format(t).is_some() {
            let v = self.mention(t)?;
            return match self.val(&v)? {
                Expr::Float(name, f) => Some(Shown::Name(ModelConst { name, width: Some(float::width(f)) })),
                _ => None,
            };
        }
        match self.term(t)? {
            Int::Const(c) => Some(Shown::Const(c)),
            // (only a constant of its own: an application of a function has no value of its own in a model)
            Int::Term(name, _) => name.starts_with('v').then_some(Shown::Name(ModelConst { name, width: None })),
        }
    }

    /// The value of the term `t`, which the obligation reads.
    fn mention(&mut self, t: &Term<Place>) -> Option<Val> {
        let v = query_val(self.cx, self.s, t)?;
        let mut keys = Vec::new();
        keys_of(&v, &mut keys);
        self.mentioned.extend(keys);
        Some(v)
    }

    /// The integer value of a term of the obligation.
    fn term(&mut self, t: &Term<Place>) -> Option<Int> {
        if let Term::Arith { op, lhs, rhs, ty } = t {
            self.arithmetic = true;
            let (a, b) = (self.term(lhs)?, self.term(rhs)?);
            let Sort::Int(r) = self.sort(*ty) else { return None };
            let (value, defined) = smt::arith(*op, &a, &b, r)?;
            self.defined.push(defined);
            return Some(Int::Term(value, r));
        }
        let v = self.mention(t)?;
        self.int(&v)
    }

    /// The assertion of a fact, if it can be translated.
    fn fact(&mut self, f: &Fact) -> Option<String> {
        if self.floats
            && let Some(assertion) = self.float_fact(f)
        {
            return Some(assertion);
        }
        match f {
            Fact::Same(a, b) => match (self.val(a)?, self.val(b)?) {
                (Expr::Int(x), Expr::Int(y)) => Some(smt::compare(CmpOp::Eq, &x, &y, 0)),
                (Expr::Obj(x), Expr::Obj(y)) => Some(format!("(= {x} {y})")),
                _ => None,
            },
            // (integer facts are never strict; a strict one is about floats)
            Fact::Le { a, b, k, strict: false } => Some(smt::compare(CmpOp::Le, &self.int(a)?, &self.int(b)?, *k)),
            Fact::Ne(a, b) => Some(smt::compare(CmpOp::Ne, &self.int(a)?, &self.int(b)?, 0)),
            // a checked operation is defined where it was reached; an unchecked one may have wrapped, and then
            // its result says nothing about the exact one
            Fact::Op { d, op, a, b, checked } => {
                let Some(Int::Term(d, r)) = self.int(d) else { return None };
                let (value, defined) = smt::arith(*op, &self.int(a)?, &self.int(b)?, r)?;
                let connective = if *checked { "and" } else { "=>" };
                Some(format!("({connective} {defined} (= {d} {value}))"))
            }
            // (an equation with an unchecked operation in it is exact only where that one was defined, which the
            // equation no longer shows)
            Fact::Lin { terms, k, checked: true } => {
                let terms = terms.iter().map(|(v, c)| Some((self.int(v)?.term(), *c))).collect::<Option<Vec<_>>>()?;
                Some(smt::linear(&terms, *k))
            }
            Fact::Cmp { c, op, a, b, float: false } => {
                let holds = smt::compare(*op, &self.int(a)?, &self.int(b)?, 0);
                Some(format!("(= {} {holds})", self.flag(*c, true)?))
            }
            Fact::Implied { c, value, fact } => {
                let fact = self.fact(fact)?;
                Some(format!("(=> {} {fact})", self.flag(*c, *value)?))
            }
            _ => None,
        }
    }

    /// The assertion of a fact about floats (a counterexample's query); `None` for other facts.
    fn float_fact(&mut self, f: &Fact) -> Option<String> {
        match f {
            Fact::Same(a, b) => {
                let (x, y) = self.float_pair(a, b)?;
                Some(format!("(= {x} {y})"))
            }
            // (float facts have no offsets)
            Fact::Le { a, b, k: 0, strict } => {
                let (x, y) = self.float_pair(a, b)?;
                Some(float::compare(if *strict { CmpOp::Lt } else { CmpOp::Le }, &x, &y))
            }
            Fact::Ne(a, b) => {
                let (x, y) = self.float_pair(a, b)?;
                Some(float::compare(CmpOp::Ne, &x, &y))
            }
            Fact::Cmp { c, op, a, b, float: true } => {
                let (x, y) = self.float_pair(a, b)?;
                Some(format!("(= {} {})", self.flag(*c, true)?, float::compare(*op, &x, &y)))
            }
            Fact::FloatOp { d, op, a, b } => {
                let f = self.float_format(d)?;
                let (d, a, b) = (self.float_val(d, f)?, self.float_val(a, f)?, self.float_val(b, f)?);
                Some(format!("(= {d} {})", float::arith(*op, &a, &b)?))
            }
            _ => None,
        }
    }

    /// The floats `a` and `b`, in the format of whichever is a variable (the other may be a constant).
    fn float_pair(&mut self, a: &Val, b: &Val) -> Option<(String, String)> {
        let f = self.float_format(a).or_else(|| self.float_format(b))?;
        Some((self.float_val(a, f)?, self.float_val(b, f)?))
    }

    /// The format of the value `v`, if it is a float variable.
    fn float_format(&mut self, v: &Val) -> Option<FloatTy> {
        match v {
            Val::Int(_) | Val::Float(_) => None,
            v => match self.val(v)? {
                Expr::Float(_, f) => Some(f),
                _ => None,
            },
        }
    }

    /// The value `v` as a float of the format `f`: a constant rounded to it, or a float variable of that format.
    fn float_val(&mut self, v: &Val, f: FloatTy) -> Option<String> {
        match v {
            Val::Float(bits) => Some(float::constant(*bits, f)),
            Val::Int(c) => Some(float::integer(*c, f)),
            v => match self.val(v)? {
                Expr::Float(name, g) if g == f => Some(float::of_bits(&name, f)),
                _ => None,
            },
        }
    }

    /// The proposition that the `u1` local `c` has the value `value`.
    fn flag(&mut self, c: Local, value: bool) -> Option<String> {
        let Int::Term(name, Repr::BOOL) = self.int(&Val::At(Place::local(c)))? else { return None };
        Some(format!("(= {name} {})", u8::from(value)))
    }

    /// The integer value `v`, if it is one.
    fn int(&mut self, v: &Val) -> Option<Int> {
        match self.val(v)? {
            Expr::Int(i) => Some(i),
            Expr::Float(..) | Expr::Obj(_) => None,
        }
    }

    /// The translation of a value (`None`: a float constant).
    fn val(&mut self, v: &Val) -> Option<Expr> {
        let sort = match v {
            Val::Int(c) => return Some(Expr::Int(Int::Const(*c))),
            Val::Float(_) => return None,
            Val::Ref(p) => return self.val(&Val::At(p.clone())),
            Val::Call(f, args) => return self.call(*f, args),
            Val::Len(_) => Sort::Int(Repr::of(IntTy::Usize)),
            Val::At(p) => self.cx.rel.place_ty(&self.cx.body.locals, p).map_or(Sort::Obj, |ty| self.sort(ty)),
        };
        let (name, sort) = match self.vars.get(v) {
            Some(known) => known.clone(),
            None => {
                let name = format!("v{}", self.vars.len());
                self.declare(format!("(declare-const {name} {})", sort.smt()), sort);
                self.assert_range(&name, sort);
                self.vars.insert(v.clone(), (name.clone(), sort));
                (name, sort)
            }
        };
        Some(expr(name, sort))
    }

    /// The application of the uninterpreted function of `f` to the arguments.
    fn call(&mut self, f: DefId, args: &[Val]) -> Option<Expr> {
        let sig = self.cx.rel.tcx.typed.fns.get(&f)?;
        let ret = self.sort(sig.ret);
        // (a method's receiver `this` is a link, passed first)
        let receiver = sig.receiver.map(|_| Sort::Obj);
        let param_sorts: Vec<Sort> = receiver.into_iter().chain(sig.params.iter().map(|p| self.sort(p.ty))).collect();
        let mut terms = Vec::new();
        let mut sorts = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let (term, sort) = match (self.val(a)?, param_sorts.get(i)) {
                // a constant argument has the type of its parameter
                (Expr::Int(c @ Int::Const(_)), Some(Sort::Int(r))) => (c.argument(*r)?, Sort::Int(*r)),
                (Expr::Int(Int::Const(_)), _) => return None,
                (Expr::Int(Int::Term(t, r)), _) => (t, Sort::Int(r)),
                (Expr::Obj(o), _) => (o, Sort::Obj),
                (Expr::Float(name, f), _) => (name, Sort::Float(f)),
            };
            terms.push(term);
            sorts.push(sort);
        }
        let key = (f, sorts);
        let name = match self.funcs.get(&key) {
            Some(name) => name.clone(),
            None => {
                let name = format!("f{}", self.funcs.len());
                let domain: Vec<&str> = key.1.iter().map(|s| s.smt()).collect();
                self.declare(format!("(declare-fun {name} ({}) {})", domain.join(" "), ret.smt()), ret);
                for s in &key.1 {
                    self.uses_obj |= *s == Sort::Obj;
                }
                self.funcs.insert(key, name.clone());
                name
            }
        };
        let app = if terms.is_empty() { name } else { format!("({name} {})", terms.join(" ")) };
        if self.ranged.insert(app.clone()) {
            self.assert_range(&app, ret);
        }
        Some(expr(app, ret))
    }

    fn declare(&mut self, decl: String, sort: Sort) {
        self.uses_obj |= sort == Sort::Obj;
        self.decls.push(decl);
    }

    /// Asserts that the integer term `t` of the sort lies in the range of its type (nothing for another sort).
    fn assert_range(&mut self, t: &str, sort: Sort) {
        if let Sort::Int(r) = sort {
            self.decls.push(format!("(assert {})", r.range_of(t)));
        }
    }

    /// The sort of the values of type `ty`.
    fn sort(&self, ty: TyId) -> Sort {
        match self.cx.rel.kind(ty) {
            TyKind::Int(it) => Sort::Int(Repr::of(*it)),
            TyKind::Bool => Sort::Int(Repr::BOOL),
            TyKind::Char => Sort::Int(Repr::CHAR),
            TyKind::Float(f) if self.floats => Sort::Float(*f),
            _ => Sort::Obj,
        }
    }
}

/// The value named `name` of the sort.
fn expr(name: String, sort: Sort) -> Expr {
    match sort {
        Sort::Int(r) => Expr::Int(Int::Term(name, r)),
        Sort::Float(f) => Expr::Float(name, f),
        Sort::Obj => Expr::Obj(name),
    }
}
