//! Claims about values near the limits of the integer types: the analyses that remove checks compute with the
//! constants of a program (bounds of exact sums and products, distances between constants), and those computations
//! must not leave the range the compiler computes in. A product of two `u64` values has bounds near 2^127, the
//! difference of two such bounds no longer fits `i128`.
//!
//! Each scenario is a function `i32 ex_f<n>(T a, T b, T c)` of one integer type `T` (all ten are drawn, the 64-bit
//! ones half of the time), with a function `i32 ex_run<n>()` that calls it, called from `main`. The function computes
//! one to three values with checked `+`, `-` and `*` from its parameters and constants at the limits of `T` (the
//! smallest and the largest value, their halves and neighbours, powers of two), tests comparisons of them, and
//! inside the test observes an operation with a check: a division or a remainder (the divisor may be 0), another
//! sum, difference or product (it may overflow), or an index into an array of five elements. A comparison the
//! compiler wrongly counts as proof removes the check, and the operation then shows as a sanitizer report or as a
//! run that differs between the configurations. Four in ten functions compare a product by a constant around half
//! of the largest value with a sum or difference of parameters ([`Scenario::far_apart`]): the bounds of the two
//! lie as far apart as bounds of exact results do.
//!
//! The generator evaluates the function for the arguments it passes ([`Claim::eval`]): the first calls are ones in
//! which nothing fails, so that every test is reached with several argument values. In the first one the observed
//! operation succeeds, since the compiler rejects an operation that fails in every call. Most scenarios end with a call
//! in which the observed operation fails, if the generator finds arguments for it, or else with a call drawn
//! without a filter (a panic, the same one in every configuration: only a check that is wrongly removed makes a
//! difference).
//!
//! In three of ten scenarios, the first parameter is a const parameter (`i32 ex_f<n>[T a](T b, T c)`) with a value at
//! a limit of `T` or a small one, which the calls give directly or through a generic function `ex_via<n>` that
//! computes it (`ex_f<n>[m + 1]`). Its value is a fact for the analyses, so it must be the one the program computes
//! with.
//!
//! The scenarios draw from a random stream of their own, so that the rest of a program does not depend on them.

use super::script::{Script, Writes};
use crate::rng::Rng;

/// The number of elements of the array an index is observed on.
const ELEMENTS: i128 = 5;

/// How often the first parameter of a function is a const parameter, in percent.
const CONST_PARAM_PERCENT: usize = 30;

/// The number of argument triples drawn for the calls of a scenario.
const TRIES: usize = 200;

/// An integer type of the language.
#[derive(Clone, Copy)]
struct Int {
    name: &'static str,
    bits: u32,
    signed: bool,
}

const fn int(name: &'static str, bits: u32, signed: bool) -> Int {
    Int { name, bits, signed }
}

const INTS: [Int; 10] = [
    int("u8", 8, false),
    int("u16", 16, false),
    int("u32", 32, false),
    int("u64", 64, false),
    int("usize", 64, false),
    int("i8", 8, true),
    int("i16", 16, true),
    int("i32", 32, true),
    int("i64", 64, true),
    int("isize", 64, true),
];

impl Int {
    /// The smallest and the largest value.
    fn range(self) -> (i128, i128) {
        if self.signed { (-(1 << (self.bits - 1)), (1 << (self.bits - 1)) - 1) } else { (0, (1 << self.bits) - 1) }
    }

    fn holds(self, v: i128) -> bool {
        let (lo, hi) = self.range();
        (lo..=hi).contains(&v)
    }

    /// The values at the limits of the type and a few small ones.
    fn landmarks(self) -> Vec<i128> {
        let (lo, hi) = self.range();
        let half = 1i128 << (self.bits / 2);
        let near = [lo, lo + 1, lo / 2, hi, hi - 1, hi / 2, hi / 2 + 1, half, half - 1, hi / 3];
        let small = [-2, -1, 0, 1, 2, 3, 4, 7, 100];
        near.into_iter().chain(small).filter(|v| self.holds(*v)).collect()
    }
}

/// An operand: a parameter (`a`, `b`, `c`), a value computed before (`x1`, ..) or a constant.
#[derive(Clone, Copy, PartialEq)]
enum Term {
    Param(usize),
    Computed(usize),
    Const(i128),
}

impl Term {
    fn text(self) -> String {
        match self {
            Term::Param(p) => ["a", "b", "c"][p].to_string(),
            Term::Computed(x) => format!("x{}", x + 1),
            Term::Const(c) if c < 0 => format!("({c})"),
            Term::Const(c) => c.to_string(),
        }
    }
}

/// `lhs op rhs` with an arithmetic (`+ - * / %`) or a comparison operator.
#[derive(Clone, Copy)]
struct Binary {
    op: &'static str,
    lhs: Term,
    rhs: Term,
}

impl Binary {
    fn text(self) -> String {
        format!("{} {} {}", self.lhs.text(), self.op, self.rhs.text())
    }
}

/// What is observed inside the test.
#[derive(Clone, Copy)]
enum Observed {
    /// an arithmetic operation with a check
    Arith(Binary),
    /// an element of the array `xs` at this index
    Element(Term),
}

/// One function `ex_f<n>`.
struct Claim {
    ty: Int,
    /// `x1 := ..`, `x2 := ..`
    computed: Vec<Binary>,
    tests: Vec<Binary>,
    /// whether both tests must hold (`&&`) or one of them (`||`)
    all: bool,
    observed: Observed,
    /// the first parameter, if it is a const parameter
    given: Option<Given>,
}

/// The value given for a const parameter: `value` itself, or `offset` added to `value - offset` by a generic function.
#[derive(Clone, Copy)]
struct Given {
    value: i128,
    offset: i128,
}

/// What a call does.
#[derive(Debug, PartialEq)]
enum Outcome {
    /// the test fails
    Skips,
    /// the observed operation succeeds
    Succeeds,
    /// the arithmetic in front of the test panics
    FailsBefore,
    /// the observed operation panics (if its check is not wrongly removed)
    FailsObserved,
}

impl Claim {
    /// The value of `t` with the arguments `args` and the values `xs` computed so far.
    fn value(args: [i128; 3], xs: &[i128], t: Term) -> i128 {
        match t {
            Term::Param(p) => args[p],
            Term::Computed(x) => xs[x],
            Term::Const(c) => c,
        }
    }

    /// The result of the checked operation `b`, `None` if it panics. (A remainder with the divisor -1 counts as a
    /// panic too: the filtered calls then stay away from it.)
    fn arith(&self, args: [i128; 3], xs: &[i128], b: Binary) -> Option<i128> {
        let (x, y) = (Claim::value(args, xs, b.lhs), Claim::value(args, xs, b.rhs));
        let result = match b.op {
            "+" => x.checked_add(y),
            "-" => x.checked_sub(y),
            "*" => x.checked_mul(y),
            "/" => x.checked_div(y),
            _ => x.checked_rem(y).filter(|_| y != -1),
        };
        result.filter(|v| self.ty.holds(*v))
    }

    fn eval(&self, args: [i128; 3]) -> Outcome {
        let mut xs = Vec::new();
        for b in &self.computed {
            let Some(v) = self.arith(args, &xs, *b) else { return Outcome::FailsBefore };
            xs.push(v);
        }
        let holds = |t: &Binary| {
            let (x, y) = (Claim::value(args, &xs, t.lhs), Claim::value(args, &xs, t.rhs));
            match t.op {
                "<" => x < y,
                "<=" => x <= y,
                ">" => x > y,
                ">=" => x >= y,
                "==" => x == y,
                _ => x != y,
            }
        };
        let reached = if self.all { self.tests.iter().all(holds) } else { self.tests.iter().any(holds) };
        if !reached {
            return Outcome::Skips;
        }
        let succeeds = match self.observed {
            Observed::Arith(b) => self.arith(args, &xs, b).is_some(),
            Observed::Element(i) => (0..ELEMENTS).contains(&Claim::value(args, &xs, i)),
        };
        if succeeds { Outcome::Succeeds } else { Outcome::FailsObserved }
    }

    /// Whether a call with `args` panics nowhere.
    fn returns(&self, args: [i128; 3]) -> bool {
        matches!(self.eval(args), Outcome::Skips | Outcome::Succeeds)
    }

    /// The lines of the function `ex_f<n>`, and of `ex_via<n>` if there is one.
    fn function(&self, n: usize) -> Vec<String> {
        let mut s = Script::body();
        for (k, b) in self.computed.iter().enumerate() {
            s.line(format!("x{} := {}", k + 1, b.text()));
        }
        let tests: Vec<String> = self.tests.iter().map(|t| t.text()).collect();
        s.open(format!("if {}", tests.join(if self.all { " && " } else { " || " })));
        match self.observed {
            Observed::Arith(b) => s.line(format!("return (({}) % 100) as i32", b.text())),
            Observed::Element(i) => {
                s.line("xs := [3i32, 1, 4, 1, 5]");
                s.line(format!("return xs[{} as usize]", i.text()));
            }
        }
        s.close();
        s.line("0");
        let t = self.ty.name;
        match self.given {
            None => s.function(&format!("i32 ex_f{n}({t} a, {t} b, {t} c)")),
            Some(Given { offset, .. }) => {
                let mut lines = s.function(&format!("i32 ex_f{n}[{t} a]({t} b, {t} c)"));
                if offset != 0 {
                    let mut via = Script::body();
                    let sign = if offset < 0 { '-' } else { '+' };
                    via.line(format!("ex_f{n}[m {sign} {}](b, c)", offset.abs()));
                    lines.extend(via.function(&format!("i32 ex_via{n}[{t} m]({t} b, {t} c)")));
                }
                lines
            }
        }
    }

    /// The call of the function with `args`.
    fn call(&self, n: usize, args: [i128; 3]) -> String {
        let [a, b, c] = args.map(|v| Term::Const(v).text());
        match self.given {
            None => format!("ex_f{n}({a}, {b}, {c})"),
            Some(Given { offset: 0, value }) => format!("ex_f{n}[{value}]({b}, {c})"),
            Some(Given { offset, value }) => format!("ex_via{n}[{}]({b}, {c})", value - offset),
        }
    }
}

/// One scenario being generated.
struct Scenario {
    rng: Rng,
    ty: Int,
    script: Script,
}

impl Writes for Scenario {
    fn script(&mut self) -> &mut Script {
        &mut self.script
    }
}

impl Scenario {
    fn constant(&mut self) -> Term {
        Term::Const(*self.rng.pick(&self.ty.landmarks()))
    }

    /// A parameter or one of the first `computed` computed values.
    fn variable(&mut self, computed: usize) -> Term {
        match self.rng.below(3 + 2 * computed) {
            p @ 0..3 => Term::Param(p),
            x => Term::Computed((x - 3) / 2),
        }
    }

    /// `v op w` of a variable and a variable or constant, in either order.
    fn binary(&mut self, ops: &[&'static str], computed: usize) -> Binary {
        let lhs = self.variable(computed);
        let other = if self.rng.chance(60) { self.constant() } else { self.variable(computed) };
        let rhs = if other == lhs { self.constant() } else { other };
        let op = *self.rng.pick(ops);
        if self.rng.chance(25) { Binary { op, lhs: rhs, rhs: lhs } } else { Binary { op, lhs, rhs } }
    }

    /// A comparison of two variables or of a variable and a constant.
    fn test(&mut self, computed: usize) -> Binary {
        self.binary(&["<", "<=", ">", ">=", "==", "!="], computed)
    }

    /// One to three computed values and one or two tests of them and the parameters.
    fn free(&mut self) -> (Vec<Binary>, Vec<Binary>) {
        let count = self.rng.range(1, 3);
        let computed = (0..count).map(|k| self.binary(&["+", "-", "*", "*"], k)).collect();
        let tests = (0..self.rng.range(1, 2)).map(|_| self.test(count)).collect();
        (computed, tests)
    }

    /// Two exact results whose bounds lie far apart, and their comparison: a product of a parameter and a constant
    /// around half of the largest value of the type (for a 64-bit type its bound is close to 2^127), and a sum or
    /// difference of the two other parameters.
    fn far_apart(&mut self) -> (Vec<Binary>, Vec<Binary>) {
        let (lo, hi) = self.ty.range();
        let around_half = [hi / 2 + 1, hi / 2 + 1, hi / 2, hi / 2 + 2, hi / 4 + 1, lo / 2];
        let factor = *self.rng.pick(&around_half.into_iter().filter(|v| *v != 0).collect::<Vec<_>>());
        let p = self.rng.below(3);
        let (q, r) = if self.rng.chance(50) { ((p + 1) % 3, (p + 2) % 3) } else { ((p + 2) % 3, (p + 1) % 3) };
        let product = Binary { op: "*", lhs: Term::Param(p), rhs: Term::Const(factor) };
        let other = Binary { op: self.rng.pick(&["-", "-", "+"]), lhs: Term::Param(q), rhs: Term::Param(r) };
        let op = *self.rng.pick(&["<=", "<=", "<", "==", ">=", ">"]);
        let mut tests = vec![Binary { op, lhs: Term::Computed(0), rhs: Term::Computed(1) }];
        if self.rng.chance(30) {
            tests.push(self.test(2));
        }
        (vec![product, other], tests)
    }

    fn claim(&mut self) -> Claim {
        let (computed, mut tests) = if self.rng.chance(40) { self.far_apart() } else { self.free() };
        let count = computed.len();
        let observed = match self.rng.below(5) {
            0 if !self.ty.signed => Observed::Element(self.variable(count)),
            0 | 1 => Observed::Arith(self.binary(&["+", "-", "*"], count)),
            _ => {
                let lhs = if self.rng.chance(50) { self.constant() } else { self.variable(count) };
                Observed::Arith(Binary { op: self.rng.pick(&["/", "/", "%"]), lhs, rhs: self.variable(count) })
            }
        };
        // every computed value is read (the compiler warns about a variable that is not): one more test otherwise
        let mut read: Vec<Term> = computed.iter().chain(&tests).flat_map(|b| [b.lhs, b.rhs]).collect();
        read.extend(match observed {
            Observed::Arith(b) => vec![b.lhs, b.rhs],
            Observed::Element(i) => vec![i],
        });
        for x in (0..count).map(Term::Computed).filter(|x| !read.contains(x)) {
            let op = *self.rng.pick(&["<", "<=", ">", ">=", "!="]);
            tests.push(Binary { op, lhs: x, rhs: self.constant() });
        }
        Claim { ty: self.ty, computed, tests, all: self.rng.chance(70), observed, given: None }
    }

    /// Arguments at the limits of the type or small ones (divisors, indices).
    fn arguments(&mut self) -> [i128; 3] {
        let landmarks = self.ty.landmarks();
        [(); 3].map(|()| if self.rng.chance(40) { self.rng.below(ELEMENTS as usize + 2) as i128 } else { *self.rng.pick(&landmarks) })
    }

    /// A value for the first parameter as a const parameter.
    fn given(&mut self) -> Given {
        let value = self.arguments()[0];
        let offset = *self.rng.pick(&[0, 1, -1, 2]);
        Given { value, offset: if self.ty.holds(value - offset) { offset } else { 0 } }
    }

    /// A claim with arguments for its calls, the first of which reach the observed operation without a panic: the
    /// compiler rejects an operation that fails in every call.
    fn claim_with_arguments(&mut self) -> (Claim, Vec<[i128; 3]>) {
        loop {
            let mut claim = self.claim();
            claim.given = self.rng.chance(CONST_PARAM_PERCENT).then(|| self.given());
            let mut tried: Vec<[i128; 3]> = (0..TRIES).map(|_| self.arguments()).collect();
            if let Some(Given { value, .. }) = claim.given {
                tried.iter_mut().for_each(|args| args[0] = value);
            }
            if let Some(first) = tried.iter().position(|args| claim.eval(*args) == Outcome::Succeeds) {
                tried.swap(0, first);
                return (claim, tried);
            }
        }
    }
}

/// The functions of the scenarios of the program with the given seed, `ex_f<n>` with `ex_run<n>` each: one to three
/// in `percent` of the programs, none in the others.
pub(super) fn scenarios(seed: u64, percent: usize) -> Vec<Vec<String>> {
    let mut rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xE7);
    let count = if rng.chance(percent) { rng.range(1, 3) } else { 0 };
    (1..=count).map(|n| scenario(Rng::new(rng.next_u64()), n)).collect()
}

/// One of the integer types, a 64-bit one half of the time: their bounds reach furthest.
fn drawn_type(rng: &mut Rng) -> Int {
    let wide: Vec<Int> = INTS.into_iter().filter(|t| t.bits == 64).collect();
    if rng.chance(50) { *rng.pick(&wide) } else { *rng.pick(&INTS) }
}

/// The functions `ex_f<n>` and `i32 ex_run<n>()` of one scenario.
fn scenario(mut rng: Rng, n: usize) -> Vec<String> {
    let ty = drawn_type(&mut rng);
    let mut s = Scenario { rng, ty, script: Script::body() };
    let (claim, tried) = s.claim_with_arguments();
    s.line("mut seen := 0i32");
    let mut calls: Vec<[i128; 3]> = tried.iter().filter(|args| claim.returns(**args)).take(4).copied().collect();
    // last, a call that needs the check of the observed operation, or any call
    let failing = tried.iter().find(|args| claim.eval(**args) == Outcome::FailsObserved);
    match failing {
        Some(args) if s.rng.chance(70) => calls.push(*args),
        _ if s.rng.chance(30) => calls.extend(tried.last()),
        _ => {}
    }
    for args in calls {
        s.line(format!("seen = (seen + {}) % 1000", claim.call(n, args)));
    }
    s.line("seen");
    let mut out = claim.function(n);
    out.extend(s.script.function(&format!("i32 ex_run{n}()")));
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn claim(ty: Int, computed: Vec<Binary>, tests: Vec<Binary>, observed: Observed) -> Claim {
        Claim { ty, computed, tests, all: true, observed, given: None }
    }

    /// The shape that found a wrapped distance between two constants: a product with a bound near 2^127 compared
    /// with a difference.
    #[test]
    fn evaluates_a_claim() {
        let (a, b, c) = (Term::Param(0), Term::Param(1), Term::Param(2));
        let product = Binary { op: "*", lhs: c, rhs: Term::Const(1 << 63) };
        let difference = Binary { op: "-", lhs: b, rhs: a };
        let test = Binary { op: "<=", lhs: Term::Computed(0), rhs: Term::Computed(1) };
        let quotient = Observed::Arith(Binary { op: "/", lhs: Term::Const(100), rhs: c });
        let f = claim(INTS[3], vec![product, difference], vec![test], quotient);
        assert_eq!(f.eval([4, 5, 0]), Outcome::FailsObserved, "division by zero");
        assert_eq!(f.eval([5, 4, 0]), Outcome::FailsBefore, "the difference overflows");
        assert_eq!(f.eval([0, 0, 1]), Outcome::Skips, "the test fails");
        assert_eq!(f.eval([0, u64::MAX.into(), 1]), Outcome::Succeeds);
        assert_eq!(f.function(1)[..4], [
            "i32 ex_f1(u64 a, u64 b, u64 c) {",
            "    x1 := c * 9223372036854775808",
            "    x2 := b - a",
            "    if x1 <= x2 {",
        ]);
    }

    #[test]
    fn an_index_is_observed_within_the_test() {
        let f = claim(INTS[0], Vec::new(), vec![Binary { op: "<", lhs: Term::Param(0), rhs: Term::Const(9) }], Observed::Element(Term::Param(0)));
        assert_eq!(f.eval([4, 0, 0]), Outcome::Succeeds);
        assert_eq!(f.eval([5, 0, 0]), Outcome::FailsObserved);
        assert_eq!(f.eval([200, 0, 0]), Outcome::Skips, "the test fails");
    }

    #[test]
    fn a_const_parameter_gets_its_value_through_a_generic_function() {
        let test = Binary { op: "<", lhs: Term::Param(1), rhs: Term::Const(9) };
        let mut f = claim(INTS[5], Vec::new(), vec![test], Observed::Element(Term::Param(0)));
        f.given = Some(Given { value: -128, offset: -1 });
        let lines = f.function(1);
        assert_eq!(lines[0], "i32 ex_f1[i8 a](i8 b, i8 c) {");
        assert_eq!(lines[lines.len() - 3..], ["i32 ex_via1[i8 m](i8 b, i8 c) {", "    ex_f1[m - 1](b, c)", "}"]);
        assert_eq!(f.call(1, [-128, 3, -4]), "ex_via1[-127](3, (-4))");
    }

    #[test]
    fn landmarks_lie_within_the_type() {
        for ty in INTS {
            let (lo, hi) = ty.range();
            let marks = ty.landmarks();
            assert!(marks.contains(&lo) && marks.contains(&hi));
            assert!(marks.iter().all(|v| ty.holds(*v)), "{}", ty.name);
        }
    }

    #[test]
    fn scenarios_are_a_function_of_the_seed() {
        assert_eq!(scenarios(7, 100), scenarios(7, 100));
        assert!(scenarios(7, 0).is_empty());
        let some = (0..50).flat_map(|seed| scenarios(seed, 100)).flatten().collect::<Vec<_>>().join("\n");
        for part in ["ex_run3()", " / ", " * ", "xs[", "isize a", "u8 a", "ex_via1["] {
            assert!(some.contains(part), "no `{part}` in 50 programs");
        }
    }
}
