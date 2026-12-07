//! Expressions of a required type.
//!
//! Every generator returns `None` when it cannot produce a value of the type in the current scope; the caller then
//! tries another strategy. Moves performed by an expression are recorded in the scope right away, so a value is
//! never used after it was moved within the same expression either.

use super::Gen;
use super::scope::{Place, Scope};
use super::types::{Receiver, Ty, struct_name};

/// The maximum nesting depth of generated expressions.
const MAX_DEPTH: usize = 3;

/// How an expression of a type can be produced.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Strategy {
    Literal,
    /// copy (or, for move types, move) the value of a place
    Read,
    /// the length of a buffer or slice
    Len,
    Arith,
    Compare,
    /// `none` / `some(..)`
    Wrap,
    /// `new S(..)`, `S(..)`, `new [T]`, enum variants
    Construct,
    /// `&place` / `&mut place`
    Borrow,
    /// `place?!` (panics on `none`)
    Unwrap,
    Call,
}

impl Gen {
    /// All places in scope satisfying `pred`.
    pub(super) fn places_where(&self, pred: impl Fn(&Scope, &Place) -> bool) -> Vec<Place> {
        self.scope.places(&self.structs).into_iter().filter(|p| pred(&self.scope, p)).collect()
    }

    pub(super) fn pick_place(&mut self, pred: impl Fn(&Scope, &Place) -> bool) -> Option<Place> {
        let places = self.places_where(pred);
        (!places.is_empty()).then(|| self.rng.pick(&places).clone())
    }

    /// An expression of type `ty`.
    pub(super) fn expr(&mut self, ty: &Ty, depth: usize) -> Option<String> {
        use Strategy::*;
        let deep = depth >= MAX_DEPTH;
        // calls nest expressions (arguments) without shrinking the type: none at the depth limit
        let call = if deep { 0 } else { 10 };
        let candidates: Vec<(Strategy, usize)> = match ty {
            Ty::Int => vec![(Literal, 30), (Read, 45), (Len, 10), (Arith, if deep { 0 } else { 15 }), (Call, call)],
            Ty::Bool => vec![(Literal, 10), (Compare, 60), (Read, 10), (Call, call / 2)],
            Ty::Owner(_) | Ty::Struct(_) | Ty::Enum(_) | Ty::Buf(_) => {
                vec![(Construct, 50), (Read, 30), (Unwrap, 2), (Call, call * 3 / 2)]
            }
            Ty::Opt(_) => vec![(Wrap, 50), (Read, 35), (Call, call)],
            Ty::Link(..) | Ty::Slice(..) => vec![(Borrow, 55), (Read, 30), (Unwrap, 2), (Call, call)],
            // shared-mutable integers are only declared and locked
            Ty::Sync => Vec::new(),
        };
        let mut weights: Vec<usize> = candidates.iter().map(|c| c.1).collect();
        while let Some(i) = self.rng.weighted(&weights) {
            weights[i] = 0;
            let produced = match candidates[i].0 {
                Literal => Some(self.literal(ty)),
                Read => self.read(ty),
                Len => self.len_expr(),
                Arith => self.arith(depth),
                Compare => self.compare(depth),
                Wrap => self.wrap(ty, depth),
                Construct => self.construct(ty, depth),
                Borrow => self.borrow(ty),
                Unwrap => self.unwrap(ty),
                Call => self.call_returning(ty, depth),
            };
            if produced.is_some() {
                return produced;
            }
        }
        None
    }

    /// An argument for a parameter of type `ty`: like [`Gen::expr`], but an owner place may also be passed where a
    /// link to its target is expected (implicit conversion).
    pub(super) fn arg(&mut self, ty: &Ty, depth: usize) -> Option<String> {
        if let Ty::Link(m, target) = ty
            && matches!(**target, Ty::Struct(_))
            && self.rng.chance(30)
        {
            let want = Ty::Owner(target.clone());
            let m = *m;
            if let Some(p) = self.pick_place(|s, p| p.ty == want && s.readable(p) && (p.mutable || !m)) {
                return Some(p.text);
            }
        }
        self.expr(ty, depth)
    }

    fn literal(&mut self, ty: &Ty) -> String {
        match ty {
            Ty::Bool => if self.rng.chance(50) { "true" } else { "false" }.to_string(),
            _ => self.rng.below(20).to_string(),
        }
    }

    /// Copies a value of a copy type, or moves one of a move type, out of a place.
    fn read(&mut self, ty: &Ty) -> Option<String> {
        if ty.is_copy() {
            let p = self.pick_place(|s, p| link_compatible(&p.ty, ty) && s.readable(p))?;
            return Some(p.text);
        }
        let p = self.pick_place(|s, p| p.ty == *ty && s.movable(p))?;
        self.scope.moved(&p);
        Some(p.text)
    }

    fn len_expr(&mut self) -> Option<String> {
        let p = self.pick_place(|s, p| matches!(p.ty, Ty::Buf(_) | Ty::Slice(..)) && s.readable(p))?;
        // parenthesized: a following line starting with `[` would continue the type of the conversion
        Some(format!("({}.len as i32)", p.access))
    }

    fn arith(&mut self, depth: usize) -> Option<String> {
        let a = self.expr(&Ty::Int, depth + 1)?;
        let b = self.expr(&Ty::Int, depth + 1)?;
        let op = *self.rng.pick(&["+", "+", "*", "-"]);
        Some(match op {
            // keep values non-negative and small: no overflow, deterministic output
            "-" => format!("({a} + 1000 - ({b}) % 1000) % 1000"),
            _ => format!("(({a}) % 1000 {op} ({b}) % 1000) % 1000"),
        })
    }

    fn compare(&mut self, depth: usize) -> Option<String> {
        if self.rng.chance(25)
            && let Some(p) = self.pick_place(|s, p| matches!(p.ty, Ty::Opt(_)) && s.readable(p))
        {
            let op = if self.rng.chance(50) { "==" } else { "!=" };
            return Some(format!("{} {op} none", p.text));
        }
        let a = self.expr(&Ty::Int, depth + 1)?;
        let b = self.expr(&Ty::Int, depth + 1)?;
        let op = *self.rng.pick(&["<", ">", "==", "!=", "<=", ">="]);
        Some(format!("{a} {op} {b}"))
    }

    fn wrap(&mut self, ty: &Ty, depth: usize) -> Option<String> {
        let Ty::Opt(inner) = ty else { return None };
        if self.rng.chance(35) || depth >= MAX_DEPTH {
            return Some("none".to_string());
        }
        let v = self.expr(inner, depth + 1)?;
        Some(format!("some({v})"))
    }

    fn construct(&mut self, ty: &Ty, depth: usize) -> Option<String> {
        match ty {
            Ty::Owner(t) => Some(format!("new {}", self.struct_literal(t.struct_behind()?, depth)?)),
            Ty::Struct(s) => self.struct_literal(*s, depth),
            Ty::Buf(t) => Some(format!("new [{t}]")),
            Ty::Enum(e) => {
                let name = super::types::enum_name(*e);
                let linked = self.enums[*e].linked;
                match self.rng.below(if linked.is_some() { 4 } else { 3 }) {
                    3 => {
                        let target = Ty::link(false, Ty::Struct(linked?));
                        Some(format!("{name}::D({})", self.expr(&target, depth + 1)?))
                    }
                    0 => Some(format!("{name}::A({})", self.expr(&Ty::Int, depth + 1)?)),
                    1 => {
                        let owned = Ty::owner(Ty::Struct(self.enums[*e].owned));
                        Some(format!("{name}::B({})", self.expr(&owned, depth + 1)?))
                    }
                    _ => Some(format!("{name}::C")),
                }
            }
            _ => None,
        }
    }

    /// `S(..)` with a value for every field. Owner and inline fields only refer to later structs, so this
    /// terminates; at the depth limit, optional fields are `none`.
    fn struct_literal(&mut self, s: usize, depth: usize) -> Option<String> {
        let fields: Vec<Ty> = self.structs[s].fields.iter().map(|f| f.1.clone()).collect();
        let mut args = Vec::new();
        for (i, t) in fields.iter().enumerate() {
            let v = if i == 0 {
                self.rng.below(50).to_string()
            } else if matches!(t, Ty::Opt(_)) && (depth >= MAX_DEPTH || self.rng.chance(40)) {
                "none".to_string()
            } else if matches!(t, Ty::Buf(_)) {
                format!("new [{}]", buf_elem(t))
            } else {
                match self.expr(t, depth + 1) {
                    Some(v) => v,
                    // the constructor must succeed (it is the fallback of other strategies)
                    None => self.construct(t, depth + 1)?,
                }
            };
            args.push(v);
        }
        Some(format!("{}({})", struct_name(s), args.join(", ")))
    }

    fn borrow(&mut self, ty: &Ty) -> Option<String> {
        let (m, target) = match ty {
            Ty::Link(m, t) => (*m, (**t).clone()),
            Ty::Slice(m, t) => (*m, Ty::buf((**t).clone())),
            _ => return None,
        };
        // half of the links go into heap storage owned by a variable, if there is any
        let into_heap = self.rng.chance(50);
        let fits = |s: &Scope, p: &Place| p.ty == target && s.readable(p) && (p.mutable || !m);
        let p = match self.pick_place(|s, p| into_heap && p.in_heap && fits(s, p)) {
            Some(p) => p,
            None => self.pick_place(fits)?,
        };
        let amp = if m { "&mut " } else { "&" };
        if let Ty::Slice(..) = ty
            && self.rng.chance(40)
        {
            // a sub-slice (mutable where `[]mut T` is expected): the bounds check may fail (legitimately)
            let lo = self.rng.below(2);
            let hi = lo + self.rng.below(3);
            return Some(format!("{}[{lo}..{hi}]", p.access));
        }
        if let Ty::Link(..) = ty
            && self.rng.chance(10)
        {
            // a round trip through a raw pointer: the link created from it counts like the link itself
            let raw = if m { "#mut " } else { "#" };
            return Some(format!("(unsafe {amp}*({amp}{} as {raw}{target}))", p.text));
        }
        Some(format!("{amp}{}", p.text))
    }

    /// `place?!` for an optional place: the value of a link optional, the owner of an owner optional (taken), or a
    /// link to the target of an owner optional.
    fn unwrap(&mut self, ty: &Ty) -> Option<String> {
        match ty {
            Ty::Link(m, t) => {
                let m = *m;
                let link = Ty::opt(ty.clone());
                let owner = Ty::opt(Ty::Owner(t.clone()));
                let p =
                    self.pick_place(|s, p| s.readable(p) && (p.ty == link || (p.ty == owner && (p.mutable || !m))))?;
                let opt = operand(&p.text);
                if p.ty == link {
                    Some(format!("{opt}?!"))
                } else {
                    Some(format!("{}*{opt}?!", if m { "&mut " } else { "&" }))
                }
            }
            Ty::Owner(_) => {
                let want = Ty::opt(ty.clone());
                let p = self.pick_place(|s, p| p.ty == want && s.movable(p))?;
                Some(format!("{}?!", operand(&p.text)))
            }
            _ => None,
        }
    }

    /// A call of a function (or method) returning `ty`.
    fn call_returning(&mut self, ty: &Ty, depth: usize) -> Option<String> {
        let candidates: Vec<usize> = (0..self.cur.callable)
            .filter(|&f| self.fns[f].ret.as_ref().is_some_and(|r| link_compatible(r, ty)))
            .collect();
        if candidates.is_empty() {
            return None;
        }
        let f = *self.rng.pick(&candidates);
        Some(self.call(f, depth)?.expr())
    }

    /// A call of `fns[f]`, with error handling if it is fallible: forwarded with `!` in fallible functions, else
    /// caught (falling back to a default value) or, rarely, asserted with `!!`. A `catch` is not parenthesized:
    /// see [`Call::expr`].
    pub(super) fn call(&mut self, f: usize, depth: usize) -> Option<Call> {
        let sig = self.fns[f].clone();
        let mut args = Vec::new();
        for (_, t, _) in &sig.params {
            args.push(self.arg(t, depth + 1)?);
        }
        // the receiver is used after the arguments (which may move parts of it)
        let callee = match sig.receiver {
            Some(r) => format!("{}.{}", self.receiver(r)?, sig.name),
            None => sig.name.clone(),
        };
        let call = format!("{callee}({})", args.join(", "));
        if !sig.fallible {
            return Some(Call { text: call, caught: false });
        }
        if self.cur.fallible && self.rng.chance(70) {
            return Some(Call { text: format!("{call}!"), caught: false });
        }
        if self.rng.chance(5) {
            return Some(Call { text: format!("{call}!!"), caught: false });
        }
        let fallback = match &sig.ret {
            Some(t) => self.expr(t, depth + 1)?,
            None => {
                let tag = self.fresh("c");
                format!("io::println(\"caught {tag}\")")
            }
        };
        Some(Call { text: format!("{call} catch {{ {fallback} }}"), caught: true })
    }

    /// The access text of a place a method with receiver `r` can be called on.
    fn receiver(&mut self, r: Receiver) -> Option<String> {
        let p =
            self.pick_place(|s, p| p.ty == Ty::Struct(r.of_struct) && s.readable(p) && (p.mutable || !r.mutable))?;
        Some(p.access)
    }
}

/// A generated call.
pub(super) struct Call {
    pub text: String,
    /// the call is followed by `catch { .. }`
    pub caught: bool,
}

impl Call {
    /// The call as an operand: a `catch` is parenthesized.
    pub fn expr(self) -> String {
        if self.caught { format!("({})", self.text) } else { self.text }
    }
}

/// A value of type `have` can be used where `want` is expected (`&mut T` converts to `&T`).
pub(super) fn link_compatible(have: &Ty, want: &Ty) -> bool {
    match (have, want) {
        (Ty::Link(hm, ht), Ty::Link(wm, wt)) | (Ty::Slice(hm, ht), Ty::Slice(wm, wt)) => (*hm || !*wm) && ht == wt,
        _ => have == want,
    }
}

/// A place as the operand of a postfix operator: `*p?!` would apply `?!` to `p`.
fn operand(place: &str) -> String {
    if place.starts_with('*') { format!("({place})") } else { place.to_string() }
}

fn buf_elem(t: &Ty) -> String {
    match t {
        Ty::Buf(e) => e.to_string(),
        _ => unreachable!("not a buffer type"),
    }
}
