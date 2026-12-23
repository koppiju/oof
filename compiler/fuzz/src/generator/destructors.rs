//! Destructor scenarios: linear handles with explicit destructors, error-path destructors (`@implicit(on_error)`)
//! that error exits run, generic wrappers over linear and affine values (`DtWrap[T]`, like `BufWriter`; `DtRd[R]`,
//! declared `@linear(R)` like `BufReader`), destructors that read through links or store links, and an implicit
//! destructor that unpacks its receiver (`DtU`), whose values are used through method receivers and local links.
//!
//! Each scenario is a chain of fallible workers `u0 dt_wN_J(&mut DtKeep k, i32 x) !DtE` and a function
//! `i32 dt_runN()`, called from `main`, that runs the last worker for several values of `x` and reads the link the
//! workers may have left in `k`. A worker creates handles, wrapped and bare, stores links into the objects they own
//! (in `k`, in link-holding values, in the thread-local `dt_seen` from a destructor), fails at random points
//! (`dt_fail(..)!`, `oof`, a rethrow from a `catch` block, a failing `finish`, a failing call of the previous
//! worker), and consumes the handles explicitly on the success path: by `close`, by calling their destructor by
//! name, through a function pointer, or by unpacking. The calls of destructors are thus spread over named calls,
//! calls the compiler inserts at error exits and calls through function pointers; a link that outlives the object
//! it points into must be caught by a lifetime check, identically in all configurations.
//!
//! The scenarios draw from a random stream of their own, so that the rest of a program does not depend on them.

use super::script::{Script, Writes};
use crate::rng::Rng;

/// The items every program with destructor scenarios declares.
pub(super) const DESTRUCTOR_HELPERS: &[&str] = &[
    "@copy enum DtE(BAD)",
    "struct DtN(i32 v)",
    "struct DtKeep(?&DtN l)",
    "@tls mut ?&DtN dt_seen = none",
    "u0 dt_fail(u1 b) !DtE { if b { oof::BAD } }",
    "@linear",
    "struct DtRes(i32 id, *mut DtN p)",
    "impl DtRes {",
    "    @implicit(on_error) pub u0 drop(Self self) {",
    "        dt_seen = some(&*self.p)",
    "        if self.id % 100 != 13 { dt_seen = none }",
    "        io::println(f\"dt drop {self.id} {self.p.v}\")",
    "    }",
    "    i32 close(Self self) {",
    "        id, p := self",
    "        (id + p.v) % 1000",
    "    }",
    "}",
    "@linear",
    "struct DtPlain(i32 id, *mut DtN p)",
    "impl DtPlain {",
    "    u0 drop(Self self) { io::println(f\"dt plain {self.id} {self.p.v}\") }",
    "}",
    "@linear",
    "struct DtLnk(i32 id, ?&DtN l)",
    "impl DtLnk {",
    "    @implicit(on_error) pub u0 drop(Self self) {",
    "        if some(l) = self.l { io::println(f\"dt lnk {self.id} {l.v}\") }",
    "    }",
    "}",
    "struct DtU(i32 id, *mut DtN p)",
    "impl DtU {",
    "    i32 .peek() { (this.id + this.p.v) % 1000 }",
    "    @implicit pub u0 drop(Self self) {",
    "        id, p := self",
    "        io::println(f\"dt u {id} {p.v}\")",
    "    }",
    "}",
    "struct DtA(i32 id, ?&DtN l)",
    "impl DtA {",
    "    @implicit pub u0 drop(Self self) {",
    "        if some(l) = self.l { io::println(f\"dt a {self.id} {l.v}\") }",
    "    }",
    "}",
    "@linear",
    "struct DtWrap[T](T inner, [i32] buf, i32 n)",
    "impl DtWrap[T] {",
    "    @implicit(on_error) pub u0 drop(Self self) {}",
    "    T finish(Self self) !DtE {",
    "        mut w := self",
    "        w.buf.push(w.n)",
    "        dt_fail(w.n % 5 == 4)!",
    "        inner, _, _ := w",
    "        inner",
    "    }",
    "}",
    "@linear(R)",
    "struct DtRd[R](R src, i32 n)",
    "@linear",
    "struct DtPair(DtRes a, i32 n)",
    "impl DtPair {",
    "    @implicit(on_error) u0 drop(Self self) {}",
    "}",
    "u0 dt_alt(DtRes r) { io::println(f\"dt alt {r->close()}\") }",
    "fn u0 (DtRes) dt_pick(i32 x) {",
    "    if x % 2 == 0 { return DtRes::drop }",
    "    dt_alt",
    "}",
];

/// The shape of a live linear (or link-holding) value of a worker.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `DtRes`
    Res,
    /// `?DtRes`, holding a handle
    Opt,
    /// `(DtRes, i32)`
    Tuple,
    /// `DtWrap[DtRes]`
    Wrap,
    /// `DtWrap[DtA]`: a linear wrapper over an affine value
    WrapA,
    /// `DtRd[DtRes]`: linear because its argument is
    Rd,
    /// `DtRd[DtA]`: affine because its argument is
    RdA,
    /// `DtPair`
    Pair,
    /// `DtLnk`: a linear value holding a link
    Lnk,
    /// `DtA`: an affine value holding a link, destroyed implicitly
    A,
    /// `DtU`: an affine value whose implicit destructor unpacks it, used through receiver and local links
    Unp,
}

impl Kind {
    /// The place of the owner of the `DtN` the value owns, as seen from the variable `v` (`None`: owns none).
    fn node(self, v: &str) -> Option<String> {
        match self {
            Kind::Res => Some(format!("{v}.p")),
            Kind::Tuple => Some(format!("{v}.0.p")),
            Kind::Wrap => Some(format!("{v}.inner.p")),
            Kind::Rd => Some(format!("{v}.src.p")),
            Kind::Pair => Some(format!("{v}.a.p")),
            Kind::Unp => Some(format!("{v}.p")),
            Kind::Opt | Kind::WrapA | Kind::RdA | Kind::Lnk | Kind::A => None,
        }
    }

    /// Whether the value holds a link into another value's object.
    fn holds_link(self) -> bool {
        matches!(self, Kind::Lnk | Kind::A | Kind::WrapA | Kind::RdA)
    }
}

/// A live value of a worker: its variable, shape, and the variables whose objects it may link into.
#[derive(Debug, Clone)]
struct Live {
    var: String,
    kind: Kind,
    links_into: Option<String>,
}

/// One scenario being generated.
struct Scenario {
    rng: Rng,
    script: Script,
    /// the scenario number (`dt_runN`)
    n: usize,
    /// the values alive in the worker being generated
    live: Vec<Live>,
    /// handle ids
    ids: usize,
    /// the worker being generated may call `dt_wN_<J-1>`
    callee: Option<String>,
}

impl Writes for Scenario {
    fn script(&mut self) -> &mut Script {
        &mut self.script
    }
}

impl Scenario {
    fn id(&mut self) -> usize {
        self.ids += 1;
        self.ids
    }

    /// A new handle expression `DtRes(id, new DtN(v))`.
    fn res(&mut self) -> String {
        let id = self.id();
        let v = self.rng.below(50);
        format!("DtRes({id}, new DtN({v}))")
    }

    /// A link into the object of a live owner (`some(&*..)`, with the variable it links into), or `none`.
    fn link(&mut self) -> (String, Option<String>) {
        let owners: Vec<(String, String)> =
            self.live.iter().filter_map(|l| Some((l.var.clone(), l.kind.node(&l.var)?))).collect();
        if owners.is_empty() || self.rng.chance(25) {
            return ("none".to_string(), None);
        }
        let (var, node) = owners[self.rng.below(owners.len())].clone();
        (format!("some(&*{node})"), Some(var))
    }

    /// Declares a new value.
    fn create(&mut self) {
        let kinds = [
            Kind::Res,
            Kind::Res,
            Kind::Opt,
            Kind::Tuple,
            Kind::Wrap,
            Kind::Wrap,
            Kind::WrapA,
            Kind::Rd,
            Kind::RdA,
            Kind::Pair,
            Kind::Lnk,
            Kind::A,
            Kind::Unp,
        ];
        let kind = kinds[self.rng.below(kinds.len())];
        let var = self.fresh("v");
        let (expr, links_into) = match kind {
            Kind::Res => (self.res(), None),
            Kind::Opt => (format!("some({})", self.res()), None),
            Kind::Tuple => (format!("({}, 7)", self.res()), None),
            Kind::Wrap => (format!("DtWrap({}, new [0], x)", self.res()), None),
            Kind::Rd => (format!("DtRd({}, 1)", self.res()), None),
            Kind::Pair => (format!("DtPair({}, 2)", self.res()), None),
            Kind::Unp => {
                let id = self.id();
                let v = self.rng.below(50);
                (format!("DtU({id}, new DtN({v}))"), None)
            }
            Kind::WrapA | Kind::RdA | Kind::Lnk | Kind::A => {
                let id = self.id();
                let (link, into) = self.link();
                let inner = match kind {
                    Kind::Lnk => format!("DtLnk({id}, {link})"),
                    _ => format!("DtA({id}, {link})"),
                };
                match kind {
                    Kind::WrapA => (format!("DtWrap({inner}, new [0], x)"), into),
                    Kind::RdA => (format!("DtRd({inner}, 1)"), into),
                    _ => (inner, into),
                }
            }
        };
        match kind {
            Kind::Opt => self.line(format!("?DtRes {var} = {expr}")),
            Kind::Wrap | Kind::WrapA => self.line(format!("mut {var} := {expr}")),
            _ => self.line(format!("{var} := {expr}")),
        }
        if kind == Kind::Unp && self.rng.chance(50) {
            self.line(format!("cs = (cs + {var}.peek()) % 1000"));
        }
        self.live.push(Live { var, kind, links_into });
    }

    /// An error exit, or a failure that is handled.
    fn exit(&mut self) {
        let k = self.rng.below(8);
        match self.rng.below(6) {
            0 | 1 => self.line(format!("dt_fail(x == {k})!")),
            2 => self.line(format!("if x == {k} {{ oof::BAD }}")),
            3 => self.line(format!("dt_fail(x == {k}) catch e {{ oof e }}")),
            4 => self.line(format!("dt_fail(x == {k}) catch {{ io::println(\"dt handled\") }}")),
            _ => match self.callee.clone() {
                Some(c) => self.line(format!("{c}(k, (x + {k}) % 8)!")),
                None => self.line(format!("dt_fail(x % 3 == {})!", k % 3)),
            },
        }
    }

    /// Stores a link into the object of a live value in `k` (under a condition on `x`), or clears it.
    fn store(&mut self) {
        let k = self.rng.below(24);
        if self.rng.chance(35) {
            self.line("k.l = none");
            return;
        }
        let opts: Vec<String> = self.live.iter().filter(|l| l.kind == Kind::Opt).map(|l| l.var.clone()).collect();
        if !opts.is_empty() && self.rng.chance(25) {
            let o = &opts[self.rng.below(opts.len())];
            self.line(format!("if x == {k} {{ if some(h) = &{o} {{ k.l = some(&*h.p) }} }}"));
            return;
        }
        match self.link() {
            (l, Some(_)) => self.line(format!("if x == {k} {{ k.l = {l} }}")),
            _ => self.line("k.l = none"),
        }
    }

    /// Creates a plain handle (explicit destructor, no error-path one) and consumes it before the next exit.
    fn plain(&mut self) {
        let id = self.id();
        let q = self.fresh("q");
        let k = self.rng.below(24);
        self.line(format!("{q} := DtPlain({id}, new DtN({k}))"));
        if self.rng.chance(40) {
            self.line(format!("if x == {k} {{ k.l = some(&*{q}.p) }}"));
            if self.rng.chance(70) {
                self.line("k.l = none");
            }
        }
        match self.rng.below(2) {
            0 => self.line(format!("DtPlain::drop({q})")),
            _ => self.line(format!("{q}->drop()")),
        }
    }

    /// Consumes the handle `r` (an expression of type `DtRes`).
    fn consume_res(&mut self, r: &str) {
        match self.rng.below(6) {
            0 | 1 => self.line(format!("cs = (cs + {r}->close()) % 1000")),
            2 => self.line(format!("{r}->drop()")),
            3 => self.line(format!("DtRes::drop({r})")),
            4 => self.line(format!("dt_alt({r})")),
            _ => {
                let g = self.fresh("g");
                let d = self.rng.below(2);
                self.line(format!("{g} := dt_pick(x + {d})"));
                self.line(format!("{g}({r})"));
            }
        }
    }

    /// Consumes the live value at index `i` (an explicit consumption, or for affine values a `discard`).
    fn consume(&mut self, i: usize) {
        let Live { var, kind, .. } = self.live.remove(i);
        let h = self.fresh("h");
        match kind {
            Kind::Res => self.consume_res(&var),
            Kind::Opt => {
                self.open(format!("if some({h}) = {var}"));
                self.consume_res(&h);
                self.close();
            }
            Kind::Tuple => {
                self.line(format!("{h}, _ := {var}"));
                self.consume_res(&h);
            }
            Kind::Wrap => {
                if self.rng.chance(50) {
                    self.line(format!("{h} := {var}->finish()!"));
                    self.consume_res(&h);
                } else {
                    self.line(format!("{var}->drop()"));
                }
            }
            Kind::WrapA => {
                if self.rng.chance(60) {
                    self.line(format!("{h} := {var}->finish()!"));
                    self.line(format!("discard {h}"));
                } else {
                    self.line(format!("DtWrap::drop({var})"));
                }
            }
            Kind::Rd => {
                self.line(format!("{h}, _ := {var}"));
                self.consume_res(&h);
            }
            Kind::Pair => {
                if self.rng.chance(50) {
                    self.line(format!("{h}, _ := {var}"));
                    self.consume_res(&h);
                } else {
                    self.line(format!("{var}->drop()"));
                }
            }
            Kind::Lnk => match self.rng.below(6) {
                0 => self.line(format!("DtLnk::drop({var})")),
                1 | 2 => self.line(format!("{var}->drop()")),
                _ => self.unpack_link_holder(&var, &h),
            },
            Kind::A if self.rng.chance(40) => self.unpack_link_holder(&var, &h),
            Kind::RdA | Kind::A => self.line(format!("discard {var}")),
            Kind::Unp => self.use_unpacking(&var, &h),
        }
    }

    /// Uses the `DtU` in `var` through links that are not stored (a method receiver, a local link `h`) and leaves it
    /// to its implicit destructor, which unpacks it: at once (`discard`) or at the end of the worker.
    fn use_unpacking(&mut self, var: &str, h: &str) {
        match self.rng.below(3) {
            0 => self.line(format!("cs = (cs + {var}.peek()) % 1000")),
            1 => {
                self.line(format!("{h} := &{var}"));
                self.line(format!("cs = (cs + {h}.p.v + {h}.peek()) % 1000"));
            }
            _ => {}
        }
        if self.rng.chance(50) {
            self.line(format!("discard {var}"));
        }
    }

    /// Consumes the value in `var` holding an id and a link (`DtLnk`, `DtA`) by unpacking it, which skips its
    /// destructor: the link is bound (`h`) and read, ignored, or skipped by `..`.
    fn unpack_link_holder(&mut self, var: &str, h: &str) {
        match self.rng.below(3) {
            0 => {
                let id = self.fresh("i");
                self.line(format!("{id}, {h} := {var}"));
                self.line(format!("cs = (cs + {id}) % 1000"));
                self.line(format!("if some(z) = {h} {{ cs = (cs + z.v) % 1000 }}"));
            }
            1 => {
                self.line(format!("{h}, _ := {var}"));
                self.line(format!("cs = (cs + {h}) % 1000"));
            }
            _ => self.line(format!("_, .. := {var}")),
        }
    }

    /// Consumes a live value. The holders of links into a value are consumed before it, except rarely (then the
    /// lifetime check of its destruction fails at run time when a link exists).
    fn consume_some(&mut self) {
        if self.live.is_empty() {
            return;
        }
        let i = self.rng.below(self.live.len());
        let linked = |s: &Scenario, i: usize| s.live.iter().any(|l| l.links_into.as_deref() == Some(&s.live[i].var));
        if linked(self, i) && !self.rng.chance(5) {
            return;
        }
        if self.rng.chance(85) {
            self.line("k.l = none");
        }
        self.consume(i);
    }

    /// A write to a wrapper's counter (which decides whether its `finish` fails).
    fn bump(&mut self) {
        let wraps: Vec<String> =
            self.live.iter().filter(|l| matches!(l.kind, Kind::Wrap | Kind::WrapA)).map(|l| l.var.clone()).collect();
        if let Some(w) = wraps.get(self.rng.below(wraps.len().max(1))) {
            let d = self.rng.below(4);
            self.line(format!("{w}.n = ({w}.n + {d}) % 10"));
        }
    }

    /// The body of one worker.
    fn worker(&mut self) {
        self.line("mut i32 cs = 0");
        for _ in 0..self.rng.range(4, 12) {
            match self.rng.below(10) {
                0..=2 => self.create(),
                3 | 4 => self.exit(),
                5 => self.store(),
                6 => self.plain(),
                7 => self.consume_some(),
                8 => self.bump(),
                _ => {
                    let d = self.rng.below(9);
                    self.line(format!("cs = (cs + x + {d}) % 1000"))
                }
            }
        }
        self.line("k.l = none");
        // the holders of links first, then the rest in a random order
        while let Some(i) = self.live.iter().position(|l| l.kind.holds_link()) {
            self.consume(i);
        }
        while !self.live.is_empty() {
            let i = self.rng.below(self.live.len());
            self.consume(i);
        }
        self.line("io::println(f\"dt cs {cs}\")");
    }
}

/// The functions of the destructor scenarios of the program with the given seed: one or two in `percent` of the
/// programs, none in the others. Each scenario is a list of lines (its workers and `dt_runN`).
pub(super) fn scenarios(seed: u64, percent: usize) -> Vec<Vec<String>> {
    let mut rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xD7);
    let count = if rng.chance(percent) { rng.range(1, 2) } else { 0 };
    (1..=count).map(|n| scenario(Rng::new(rng.next_u64()), n)).collect()
}

/// The workers `dt_w<n>_1`, .. and the function `i32 dt_run<n>()` of one scenario.
fn scenario(rng: Rng, n: usize) -> Vec<String> {
    let mut s = Scenario { rng, script: Script::body(), n, live: Vec::new(), ids: 0, callee: None };
    let mut out = Vec::new();
    let workers = s.rng.range(1, 3);
    for j in 1..=workers {
        s.script = Script::body();
        s.ids = j * 100;
        s.worker();
        let script = std::mem::replace(&mut s.script, Script::body());
        out.extend(script.function(&format!("u0 dt_w{}_{j}(&mut DtKeep k, i32 x) !DtE", s.n)));
        s.callee = Some(format!("dt_w{}_{j}", s.n));
    }
    let last = s.callee.clone().expect("at least one worker");
    s.line("k := new DtKeep(none)");
    s.line("mut i32 cs = 0");
    s.open("for x in 0..8");
    s.line(format!("{last}(&mut *k, x as i32) catch {{ cs = (cs + 1) % 1000 }}"));
    s.line("if some(l) = k.l { cs = (cs + l.v) % 1000 }");
    s.close();
    s.line("cs");
    out.extend(s.script.function(&format!("i32 dt_run{n}()")));
    out
}
