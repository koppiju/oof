//! Error scenarios (D228: `Result[T, E]` as the single error mechanism, any type as error type): chains of fallible
//! workers `i32 er_wN_J(&mut ErKeep k, i32 x) !E` whose error types are text (`[char]`), a struct with an owned field
//! (`ErMsg`), an enum with payloads that owns heap objects (`ErP`), a C-like enum (`ErA`), union enums (`ErU`, `ErW`
//! with a member with payloads, `ErX` whose members clash in a variant name), an enum with `@implicit` constructors
//! as the target of conversions (`ErC`), a linear handle (`ErH`) and an owner (`*mut ErN`).
//!
//! A worker raises errors at random points (`oof value`, `oof::V(args)`, member variants of union enums), calls the
//! previous worker of the chain and handles its outcome: forwarded with `!` (converted into a union enum or by an
//! `@implicit` constructor), caught (`catch e { .. }` that uses, moves, drops or rethrows the error, or raises a new
//! one), or stored (`r := ..`) and then matched, moved, widened, put into an array, returned (`return r`), handled
//! later or dropped. Further failure points: the generic `er_gen[E]`, lambdas with an expected fallible type, and
//! `Fallible` / `FromError` values. Live locals (values with printing destructors, heap objects, links into them
//! stored in `k`) are destroyed on every error path; a link left in `k` (or one into the object owned by an error
//! value, which leaves the worker like a returned value) must be caught by a lifetime check, identically in all
//! configurations, and the payloads of errors must never leak.
//!
//! A few scenarios (breakers) lose a linear value (a handle not consumed before a failure point, a linear error
//! caught without a binding, a linear stored result dropped): the compiler must reject them.
//!
//! The scenarios draw from a random stream of their own, so that the rest of a program does not depend on them.

use super::script::{Script, Writes};
use crate::rng::Rng;

/// The items every program with error scenarios declares.
pub(super) const ERROR_HELPERS: &[&str] = &[
    "struct ErN(i32 v)",
    "@impl(Fmt)",
    "struct ErMsg([char] text, i32 code)",
    "impl ErMsg {",
    "    @implicit pub Self init([char] t) { Self(t, 7) }",
    "}",
    "enum ErP(Text([char] t), Node(*mut ErN n), Code(i32 c))",
    "impl ErP {",
    "    @implicit pub Self init([char] t) { Self::Text(t) }",
    "}",
    "@copy",
    "enum ErA(Lo, Hi)",
    "@copy",
    "enum ErB(Far(i32 d), Code(i32 c))",
    "enum ErU = ErA | ErB",
    "enum ErW = ErA | ErP",
    "enum ErX = ErB | ErP",
    "enum ErC(Msg(ErMsg m), Raw(ErA a), Node(*mut ErN n))",
    "impl ErC {",
    "    @implicit pub Self init(ErMsg m) { Self::Msg(m) }",
    "    @implicit pub Self init(ErA a) { Self::Raw(a) }",
    "}",
    "@linear",
    "struct ErH(i32 id, *mut ErN p)",
    "impl ErH {",
    "    i32 close(Self self) {",
    "        id, p := self",
    "        (id + p.v) % 1000",
    "    }",
    "}",
    "struct ErD(i32 id)",
    "impl ErD {",
    "    @implicit pub u0 drop(Self self) { io::println(f\"er d {self.id}\") }",
    "}",
    "struct ErKeep(?&ErN l, ?&ErMsg m)",
    "i32 er_use_t(&[char] e) { e.len as i32 }",
    "i32 er_use_m(&ErMsg e) { (e.code + e.text.len as i32) % 1000 }",
    "i32 er_use_p(&ErP e) {",
    "    match *e {",
    "        Text(t) => t.len as i32,",
    "        Node(n) => n.v,",
    "        Code(c) => c,",
    "    }",
    "}",
    "i32 er_use_a(ErA e) { if e == ErA::Lo { 1 } else { 2 } }",
    "i32 er_use_u(ErU e) {",
    "    match e {",
    "        Lo => 1,",
    "        Hi => 2,",
    "        Far(d) => d,",
    "        Code(c) => c + 1,",
    "    }",
    "}",
    "i32 er_use_w(&ErW e) {",
    "    match *e {",
    "        Lo => 1,",
    "        Hi => 2,",
    "        Text(t) => t.len as i32,",
    "        Node(n) => n.v,",
    "        Code(c) => c + 5,",
    "    }",
    "}",
    "i32 er_use_x(&ErX e) {",
    "    match *e {",
    "        Far(d) => d,",
    "        ErB::Code(c) => c + 3,",
    "        Text(t) => t.len as i32,",
    "        Node(n) => n.v,",
    "        ErP::Code(c) => c,",
    "    }",
    "}",
    "i32 er_use_c(&ErC e) {",
    "    match *e {",
    "        Msg(m) => er_use_m(&m),",
    "        Raw(a) => er_use_a(a) + 4,",
    "        Node(n) => n.v,",
    "    }",
    "}",
    "i32 er_use_h(&ErH e) { (e.id + e.p.v) % 1000 }",
    "i32 er_use_o(&ErN e) { e.v }",
    "i32 er_eat_t([char] e) { e.len as i32 }",
    "i32 er_eat_m(ErMsg e) { er_use_m(&e) }",
    "i32 er_eat_p(ErP e) {",
    "    match e {",
    "        Text(t) => t.len as i32,",
    "        Node(n) => n.v + 1,",
    "        Code(c) => c,",
    "    }",
    "}",
    "i32 er_eat_a(ErA e) { er_use_a(e) }",
    "i32 er_eat_u(ErU e) { er_use_u(e) }",
    "i32 er_eat_w(ErW e) { er_use_w(&e) }",
    "i32 er_eat_x(ErX e) { er_use_x(&e) }",
    "i32 er_eat_c(ErC e) { er_use_c(&e) }",
    "i32 er_eat_h(ErH e) { e->close() }",
    "i32 er_eat_o(*mut ErN e) { e.v }",
    "i32 er_gen[E](E e, u1 fail, i32 v) !E {",
    "    if fail { oof e }",
    "    v",
    "}",
    "struct ErOut(i32 v)",
    "impl FromError[ErMsg] for ErOut {",
    "    Self from_error(ErMsg error) { ErOut(error.code % 1000) }",
    "}",
    "struct ErOutC(i32 v)",
    "impl FromError[ErC] for ErOutC {",
    "    Self from_error(ErC error) { ErOutC(er_eat_c(error)) }",
    "}",
    "struct ErTry(i32 v, [char] t)",
    "impl Fallible[i32, ErP] for ErTry {",
    "    Result[i32, ErP] into_result(Self self) {",
    "        v, t := self",
    "        if v % 3 == 0 { oof ErP::Text(t) }",
    "        v",
    "    }",
    "}",
];

/// The error type of a worker.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// `[char]`
    Text,
    /// `ErMsg`: a struct with an owned field
    Msg,
    /// `ErP`: an enum with payloads, one of them an owner
    Pay,
    /// `ErA`: a C-like enum, carried in the error word
    Word,
    /// `ErU = ErA | ErB`: a union enum of copy enums
    Union,
    /// `ErW = ErA | ErP`: a union enum with a member that holds values
    Wide,
    /// `ErX = ErB | ErP`: a union enum whose members both declare `Code`
    Clash,
    /// `ErC`: an enum with `@implicit` constructors from `ErMsg` and `ErA`
    Conv,
    /// `ErH`: a linear handle
    Handle,
    /// `*mut ErN`: an owner
    Owner,
}

const KINDS: [Kind; 10] = [
    Kind::Text,
    Kind::Msg,
    Kind::Pay,
    Kind::Word,
    Kind::Union,
    Kind::Wide,
    Kind::Clash,
    Kind::Conv,
    Kind::Handle,
    Kind::Owner,
];

impl Kind {
    fn ty(self) -> &'static str {
        match self {
            Kind::Text => "[char]",
            Kind::Msg => "ErMsg",
            Kind::Pay => "ErP",
            Kind::Word => "ErA",
            Kind::Union => "ErU",
            Kind::Wide => "ErW",
            Kind::Clash => "ErX",
            Kind::Conv => "ErC",
            Kind::Handle => "ErH",
            Kind::Owner => "*mut ErN",
        }
    }

    /// The suffix of the helpers `er_use_*` and `er_eat_*`.
    fn suffix(self) -> &'static str {
        match self {
            Kind::Text => "t",
            Kind::Msg => "m",
            Kind::Pay => "p",
            Kind::Word => "a",
            Kind::Union => "u",
            Kind::Wide => "w",
            Kind::Clash => "x",
            Kind::Conv => "c",
            Kind::Handle => "h",
            Kind::Owner => "o",
        }
    }

    fn linear(self) -> bool {
        self == Kind::Handle
    }

    /// An `i32` computed from the error in the variable `e`, which stays where it is.
    fn use_expr(self, e: &str) -> String {
        match self {
            Kind::Word | Kind::Union => format!("er_use_{}({e})", self.suffix()),
            Kind::Owner => format!("er_use_o(&*{e})"),
            _ => format!("er_use_{}(&{e})", self.suffix()),
        }
    }

    /// An `i32` computed from the error in the variable `e`, which is moved (consumed).
    fn eat_expr(self, e: &str, rng: &mut Rng) -> String {
        match (self, rng.below(2)) {
            (Kind::Handle, 0) => format!("{e}->close()"),
            _ => format!("er_eat_{}({e})", self.suffix()),
        }
    }

    /// Whether the error can be printed (`Fmt`).
    fn printable(self) -> bool {
        matches!(self, Kind::Text | Kind::Msg | Kind::Word)
    }

    /// A statement that fails the current function (whose error type is `self`), using the `i32` variable `x`.
    fn raise(self, x: &str, rng: &mut Rng) -> String {
        let options: Vec<String> = match self {
            Kind::Text => vec![format!("oof f\"t{{{x}}}\".to_str()"), "oof \"lit\"".to_string()],
            Kind::Msg => vec![format!("oof ErMsg(f\"m{{{x}}}\".to_str(), {x})"), format!("oof f\"s{{{x}}}\".to_str()")],
            Kind::Pay => vec![
                format!("oof::Text(f\"p{{{x}}}\".to_str())"),
                format!("oof::Node(new ErN({x}))"),
                format!("oof::Code({x})"),
                "oof \"q\".to_str()".to_string(),
                format!("oof ErP::Node(new ErN({x} + 1))"),
            ],
            Kind::Word => vec!["oof::Lo".to_string(), "oof::Hi".to_string(), "oof ErA::Hi".to_string()],
            Kind::Union => vec![
                "oof::Lo".to_string(),
                "oof::Hi".to_string(),
                format!("oof::Far({x})"),
                format!("oof::Code({x})"),
                "oof ErA::Hi".to_string(),
                format!("oof ErB::Far({x} + 2)"),
            ],
            Kind::Wide => vec![
                "oof::Hi".to_string(),
                format!("oof::Node(new ErN({x}))"),
                format!("oof::Text(f\"w{{{x}}}\".to_str())"),
                format!("oof::Code({x})"),
                format!("oof ErP::Code({x})"),
                "oof ErA::Lo".to_string(),
            ],
            Kind::Clash => vec![
                format!("oof::Far({x})"),
                format!("oof::ErB::Code({x})"),
                format!("oof::ErP::Code({x})"),
                format!("oof::Node(new ErN({x}))"),
                "oof ErP::Text(\"x\".to_str())".to_string(),
                format!("oof ErB::Code({x} + 1)"),
            ],
            Kind::Conv => vec![
                format!("oof ErMsg(f\"c{{{x}}}\".to_str(), {x})"),
                "oof ErA::Lo".to_string(),
                format!("oof::Node(new ErN({x}))"),
                "oof::Raw(ErA::Hi)".to_string(),
            ],
            Kind::Handle => vec![format!("oof ErH({x}, new ErN({x}))")],
            Kind::Owner => vec![format!("oof new ErN({x})")],
        };
        options[rng.below(options.len())].clone()
    }

    /// A value of the error type (for `er_gen`), using the `i32` variable `x`; `None` for the linear handle.
    fn value(self, x: &str) -> Option<String> {
        Some(match self {
            Kind::Text => format!("f\"g{{{x}}}\".to_str()"),
            Kind::Msg => format!("ErMsg(\"g\".to_str(), {x})"),
            Kind::Pay => format!("ErP::Code({x})"),
            Kind::Word => "ErA::Lo".to_string(),
            Kind::Union => format!("ErU::Far({x})"),
            Kind::Wide => "ErW::Hi".to_string(),
            Kind::Clash => format!("ErX::Far({x})"),
            Kind::Conv => "ErC::Raw(ErA::Lo)".to_string(),
            Kind::Owner => format!("new ErN({x})"),
            Kind::Handle => return None,
        })
    }

    /// Whether an error of kind `from` is forwarded into this error type by `!` (the same type, a member of a union
    /// enum, or an `@implicit` constructor).
    fn forwards_from(self, from: Kind) -> bool {
        self == from || self.widens_from(from) || matches!((from, self), (Kind::Msg | Kind::Word, Kind::Conv) | (Kind::Text, Kind::Msg | Kind::Pay))
    }

    /// Whether a stored result with errors of kind `from` converts into one with this error type (and may be
    /// returned by a function failing with it): a member of a union enum.
    fn widens_from(self, from: Kind) -> bool {
        matches!((from, self), (Kind::Word, Kind::Union | Kind::Wide) | (Kind::Pay, Kind::Wide | Kind::Clash))
    }
}

/// One scenario being generated.
struct Scenario {
    rng: Rng,
    script: Script,
    /// whether this scenario loses a linear value on purpose (the program must be rejected)
    breaker: bool,
}

impl Writes for Scenario {
    fn script(&mut self) -> &mut Script {
        &mut self.script
    }
}

/// A worker being generated.
struct Worker<'a> {
    /// its error type
    kind: Kind,
    /// the error type and the name of the worker it calls
    callee: Option<(Kind, &'a str)>,
    /// the heap local whose object `k.l` links to while it is not cleared
    linked: Option<String>,
}

impl Scenario {
    /// A condition on `x` that holds for some of the values the runner passes.
    fn cond(&mut self, x: &str) -> String {
        let m = self.rng.range(2, 5);
        let r = self.rng.below(m);
        format!("{x} % {m} == {r}")
    }

    /// Clears the link that `k.l` may hold into a local of the worker before a failure point; rarely leaves it
    /// there, so that a lifetime check must stop the program when the error path destroys the local.
    fn before_failure(&mut self, w: &mut Worker) {
        if w.linked.is_some() && !self.rng.chance(4) {
            self.line("k.l = none");
            w.linked = None;
        }
    }

    /// A failure point of the worker that raises an error of its own kind.
    fn raise(&mut self, w: &mut Worker) {
        self.before_failure(w);
        let cond = self.cond("x");
        let raise = w.kind.raise("x", &mut self.rng);
        self.line(format!("if {cond} {{ {raise} }}"));
    }

    /// An error kept by a live local while the worker fails: the object of a heap local (an owner error or a handle)
    /// or a value (`ErMsg`), linked from `k` while it is raised, which must be caught by a lifetime check.
    fn raise_linked(&mut self, w: &mut Worker) {
        self.before_failure(w);
        let cond = self.cond("x");
        match w.kind {
            Kind::Owner => {
                let n = self.fresh("on");
                self.line(format!("{n} := new ErN(x + 3)"));
                self.line(format!("k.l = some(&*{n})"));
                self.line(format!("if {cond} {{ oof {n} }}"));
                self.line("k.l = none");
            }
            Kind::Handle => {
                let h = self.fresh("oh");
                self.line(format!("{h} := ErH(x, new ErN(x + 4))"));
                self.line(format!("k.l = some(&*{h}.p)"));
                self.line(format!("if {cond} {{ oof {h} }}"));
                self.line("k.l = none");
                self.line(format!("v = (v + {h}->close()) % 1000"));
            }
            Kind::Msg => {
                let m = self.fresh("om");
                self.line(format!("{m} := ErMsg(\"om\".to_str(), x)"));
                self.line(format!("k.m = some(&{m})"));
                self.line(format!("if {cond} {{ oof {m} }}"));
                self.line("k.m = none");
            }
            _ => self.raise(w),
        }
    }

    /// The handling of an error of kind `from` bound to `e` inside a `catch` block of a worker failing with `own`
    /// (`None`: the runner): the value of the block, an `i32`, or a failure.
    fn catch_body(&mut self, from: Kind, own: Option<Kind>) -> String {
        let eat = from.eat_expr("e", &mut self.rng);
        match (self.rng.below(10), own) {
            (0, Some(own)) if own.forwards_from(from) => {
                if from.linear() {
                    return "catch e { oof e }".to_string();
                }
                let use_ = from.use_expr("e");
                format!("catch e {{ if {use_} % 2 == 0 {{ oof e }}; 0 }}")
            }
            (1, Some(own)) => {
                let raise = own.raise("x", &mut self.rng);
                format!("catch e {{ v = (v + {eat}) % 1000; {raise} }}")
            }
            (2, _) if from.printable() => format!("catch e {{ io::println(f\"er caught {{e}}\"); {} }}", self.keep(from, &eat)),
            (3, _) if !from.linear() => format!("catch e {{ {} }}", from.use_expr("e")),
            (4, _) if !from.linear() => "catch { 7 }".to_string(),
            // error traces are kept for errors carried as variant ids only
            (5, _) if from == Kind::Word && self.rng.chance(50) => {
                "catch e { io::println(f\"er trace {e:trace}\"); 3 }".to_string()
            }
            _ => format!("catch e {{ {eat} }}"),
        }
    }

    /// `value` (an expression consuming the error) or, for a copy error, a use of it.
    fn keep(&mut self, from: Kind, eat: &str) -> String {
        if self.rng.chance(50) && !from.linear() { from.use_expr("e") } else { eat.to_string() }
    }

    /// A call of the previous worker (`call`, of kind `from`) whose outcome is handled immediately, as an `i32`
    /// operand (a `catch` is parenthesized); `own`: the error type of the calling worker (`None`: the runner).
    fn handled_call(&mut self, call: &str, from: Kind, own: Option<Kind>) -> String {
        if own.is_some_and(|own| own.forwards_from(from)) && self.rng.chance(45) {
            return format!("{call}!");
        }
        let lose = self.rng.chance(50);
        if self.breaker && from.linear() && lose {
            // breaker: a linear error destroyed by a `catch` without binding
            return format!("({call} catch {{ 0 }})");
        }
        let body = self.catch_body(from, own);
        format!("({call} {body})")
    }

    /// A call of the previous worker whose outcome is stored as a result and handled later; adds the value to `acc`.
    fn stored_call(&mut self, call: &str, from: Kind, own: Option<Kind>, acc: &str) {
        let r = self.fresh("r");
        let eat = from.eat_expr("e", &mut self.rng);
        let linear = from.linear();
        self.line(format!("{r} := {call}"));
        match self.rng.below(10) {
            0 => {
                self.open(format!("match {r}"));
                self.line(format!("Ok(q) => {acc} = ({acc} + q) % 1000,"));
                self.line(format!("Err(e) => {acc} = ({acc} + {eat}) % 1000,"));
                self.close();
            }
            1 => {
                let r2 = self.fresh("r");
                self.line(format!("{r2} := {r}"));
                self.line(format!("{acc} = ({acc} + ({r2} catch e {{ {eat} }})) % 1000"));
            }
            2 => self.line(format!("{acc} = ({acc} + er_res_{}({r})) % 1000", from.suffix())),
            3 if own.is_some_and(|own| own == from || own.widens_from(from)) => {
                let cond = self.cond("x");
                self.line(format!("if {cond} {{ return {r} }}"));
                self.line(format!("{acc} = ({acc} + ({r} catch e {{ {eat} }})) % 1000"));
            }
            4 if !linear => {
                // dropped unhandled: the error (and the payload it owns) is destroyed with the variable
                self.line(format!("{acc} = ({acc} + 1) % 1000"));
            }
            5 if !linear => {
                let rs = self.fresh("rs");
                let t = from.ty();
                self.line(format!("[Result[i32, {t}]] {rs} = [{r}, {}]", call.replacen("x)", "x + 1)", 1)));
                self.line(format!("for q in {rs} {{ {acc} = ({acc} + (q catch e {{ {eat} }})) % 1000 }}"));
            }
            6 => {
                let wider = KINDS.into_iter().filter(|k| k.widens_from(from)).collect::<Vec<_>>();
                if wider.is_empty() {
                    self.line(format!("{acc} = ({acc} + ({r} catch e {{ {eat} }})) % 1000"));
                } else {
                    let to = wider[self.rng.below(wider.len())];
                    let w = self.fresh("wr");
                    let eat_to = to.eat_expr("e", &mut self.rng);
                    self.line(format!("Result[i32, {}] {w} = {r}", to.ty()));
                    self.line(format!("{acc} = ({acc} + ({w} catch e {{ {eat_to} }})) % 1000"));
                }
            }
            7 if own.is_some_and(|own| own.forwards_from(from)) => {
                self.line(format!("{acc} = ({acc} + {r}!) % 1000"));
            }
            8 if self.breaker && linear => {
                // breaker: a linear result dropped unhandled
                self.line(format!("{acc} = ({acc} + 1) % 1000"));
            }
            _ => {
                self.line(format!("{acc} = ({acc} + ({r} catch e {{ {eat} }})) % 1000"));
            }
        }
    }

    /// One step of a worker.
    fn step(&mut self, w: &mut Worker) {
        match self.rng.below(12) {
            0..=2 => self.raise(w),
            // rarely: most runs of such a worker stop at a lifetime check
            3 if self.rng.chance(30) => self.raise_linked(w),
            4..=7 if w.callee.is_some() => {
                let (from, name) = w.callee.unwrap();
                self.before_failure(w);
                let call = format!("{name}(k, x)");
                if self.rng.chance(60) {
                    let h = self.handled_call(&call, from, Some(w.kind));
                    self.line(format!("v = (v + {h}) % 1000"));
                } else {
                    self.stored_call(&call, from, Some(w.kind), "v");
                }
            }
            8 => {
                if let Some(value) = w.kind.value("x") {
                    self.before_failure(w);
                    let cond = self.cond("v");
                    self.line(format!("v = (v + er_gen({value}, {cond}, x)!) % 1000"));
                }
            }
            9 => {
                self.before_failure(w);
                let f = self.fresh("erf");
                let cond = self.cond("y");
                let raise = w.kind.raise("y", &mut self.rng);
                self.line(format!("fn i32 (i32) !{} {f} = (y) => {{ if {cond} {{ {raise} }}; y }}", w.kind.ty()));
                self.line(format!("v = (v + {f}(x)!) % 1000"));
            }
            10 => {
                // a linear handle that lives across nothing that can fail
                let h = self.fresh("h");
                self.line(format!("{h} := ErH(v, new ErN(x))"));
                self.line(format!("v = (v + er_use_h(&{h})) % 1000"));
                if self.breaker {
                    // breaker: the handle is still alive at the next failure point
                    self.raise(w);
                }
                self.line(format!("v = (v + {h}->close()) % 1000"));
            }
            _ if w.kind == Kind::Pay => {
                self.before_failure(w);
                self.line("v = (v + ErTry(x, \"try\".to_str())!) % 1000");
            }
            _ => {
                let v = self.rng.below(9);
                self.line(format!("v = (v + (ErTry(x + {v}, \"t\".to_str()) catch e {{ er_eat_p(e) }})) % 1000"));
            }
        }
    }

    /// The worker `name` failing with `kind` that calls `callee`.
    fn worker(&mut self, name: &str, kind: Kind, callee: Option<(Kind, &str)>) -> Vec<String> {
        let mut w = Worker { kind, callee, linked: None };
        self.script = Script::body();
        if self.rng.chance(50) {
            let d = self.fresh("d");
            let id = self.rng.below(100);
            self.line(format!("_{d} := ErD({id} + x)"));
        }
        self.line("mut i32 v = x");
        if self.rng.chance(50) {
            let n = self.fresh("n");
            self.line(format!("{n} := new ErN(x)"));
            self.line(format!("k.l = some(&*{n})"));
            w.linked = Some(n);
        }
        for _ in 0..self.rng.range(2, 5) {
            self.step(&mut w);
        }
        if w.linked.take().is_some() {
            self.line("k.l = none");
        }
        self.line("v");
        let script = std::mem::replace(&mut self.script, Script::body());
        script.function(&format!("i32 {name}(&mut ErKeep k, i32 x) !{}", kind.ty()))
    }

    /// The runner `i32 er_run<n>()`: calls the last worker for several `x` and handles its errors.
    fn runner(&mut self, n: usize, last: Kind, name: &str) -> Vec<String> {
        self.script = Script::body();
        self.line("mut i32 cs = 0");
        self.line("mut k := ErKeep(none, none)");
        self.open("for x in 0..8");
        for _ in 0..self.rng.range(1, 3) {
            let call = format!("{name}(&mut k, x)");
            match self.rng.below(5) {
                0 | 1 => {
                    let h = self.handled_call(&call, last, None);
                    self.line(format!("cs = (cs + {h}) % 1000"));
                }
                2 if matches!(last, Kind::Msg | Kind::Conv) => {
                    self.line(format!("cs = (cs + er_serve{n}(&mut k, x).v) % 1000"));
                }
                _ => self.stored_call(&call, last, None, "cs"),
            }
        }
        self.close();
        if self.rng.chance(10) {
            self.line(format!("cs = (cs + {name}(&mut k, 1)!!) % 1000"));
        }
        self.line("if some(l) = k.l { cs = (cs + l.v) % 1000 }");
        self.line("if some(m) = k.m { cs = (cs + m.code) % 1000 }");
        self.line("cs");
        let script = std::mem::replace(&mut self.script, Script::body());
        script.function(&format!("i32 er_run{n}()"))
    }
}

/// The items of the programs with error scenarios: [`ERROR_HELPERS`] and, for every error type, a function
/// `er_res_*` that takes a stored result apart by a `match`.
pub(super) fn items() -> Vec<String> {
    let mut out: Vec<String> = ERROR_HELPERS.iter().map(|s| s.to_string()).collect();
    for kind in KINDS {
        let (sfx, ty) = (kind.suffix(), kind.ty());
        out.push(format!("i32 er_res_{sfx}(Result[i32, {ty}] r) {{"));
        out.push("    match r {".to_string());
        out.push("        Ok(v) => v,".to_string());
        out.push(format!("        Err(e) => er_eat_{sfx}(e),"));
        out.push("    }".to_string());
        out.push("}".to_string());
    }
    out
}

/// The scenarios of the program with the given seed: one or two in `percent` of the programs, none in the others;
/// `break_percent` of them lose a linear value. Each is the list of its functions' lines, the runner `i32 er_run<n>()` last.
pub(super) fn scenarios(seed: u64, percent: usize, break_percent: usize) -> Vec<Vec<String>> {
    let mut rng = Rng::new(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xE7);
    let count = if rng.chance(percent) { rng.range(1, 2) } else { 0 };
    (1..=count)
        .map(|n| {
            let mut stream = Rng::new(rng.next_u64());
            let breaker = stream.chance(break_percent);
            scenario(stream, n, breaker)
        })
        .collect()
}

/// The functions of scenario `n`: the workers, the `FromError` wrapper `er_serve<n>` of the last one (for the error
/// types that implement it) and the runner.
fn scenario(rng: Rng, n: usize, breaker: bool) -> Vec<String> {
    let mut s = Scenario { rng, script: Script::body(), breaker };
    let len = s.rng.range(2, 4);
    let kinds: Vec<Kind> = (0..len).map(|_| KINDS[s.rng.below(KINDS.len())]).collect();
    let mut out = Vec::new();
    let mut callee: Option<(Kind, String)> = None;
    for (j, kind) in kinds.iter().enumerate() {
        let name = format!("er_w{n}_{}", j + 1);
        out.extend(s.worker(&name, *kind, callee.as_ref().map(|(k, c)| (*k, c.as_str()))));
        callee = Some((*kind, name));
    }
    let (last, name) = callee.expect("a chain has workers");
    if matches!(last, Kind::Msg | Kind::Conv) {
        let out_ty = if last == Kind::Msg { "ErOut" } else { "ErOutC" };
        out.push(format!("{out_ty} er_serve{n}(&mut ErKeep k, i32 x) {{"));
        out.push(format!("    v := {name}(k, x)!"));
        out.push(format!("    {out_ty}(v)"));
        out.push("}".to_string());
    }
    out.extend(s.runner(n, last, &name));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use oof::datastructures::instrumentation::HbcMode;
    use oof::driver::{Options, compile};

    /// A program with only the error scenario of `rng` (and the helpers).
    fn program(rng: Rng, breaker: bool) -> String {
        let mut out = vec!["use std.io".to_string()];
        out.extend(items());
        out.extend(scenario(rng, 1, breaker));
        out.push("u8 main() {".to_string());
        out.push("    io::println(f\"cs {er_run1()}\")".to_string());
        out.push("    0".to_string());
        out.push("}".to_string());
        out.join("\n") + "\n"
    }

    /// The first diagnostic of compiling `source` with full instrumentation, if it is rejected.
    fn rejection(source: &str, tag: &str) -> Option<String> {
        let dir = std::env::temp_dir().join(format!("oof-fuzz-errors-{tag}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("program.oof");
        std::fs::write(&file, source).unwrap();
        let result = compile(&file, None, Options { hbc: HbcMode::Full, ..Options::default() });
        std::fs::remove_dir_all(&dir).unwrap();
        result.err().map(|errs| errs[0].clone())
    }

    #[test]
    fn scenarios_are_deterministic_and_follow_the_percentage() {
        assert_eq!(scenarios(3, 100, 4), scenarios(3, 100, 4));
        assert!((0..20).all(|seed| scenarios(seed, 0, 4).is_empty()));
        assert!((0..20).all(|seed| !scenarios(seed, 100, 4).is_empty()));
    }

    /// Every error type, conversion and handler shows up in a small sample.
    #[test]
    fn constructs_are_generated() {
        let sample: String = (0..120).map(|seed| program(Rng::new(seed), false)).collect();
        for construct in [
            "!ErMsg {",
            "!ErX {",
            "!*mut ErN {",
            "!ErH {",
            "oof::ErP::Code(",
            "oof::Far(",
            "{ oof e }",
            "return r",
            "Err(e) => ",
            "er_gen(",
            "fn i32 (i32) !",
            "[Result[i32, ",
            "Result[i32, ErW] wr",
            "er_serve1(&mut k, x)",
            "ErTry(x",
            "k.m = some(&om",
            "->close()",
        ] {
            assert!(sample.contains(construct), "no `{construct}` in the sample");
        }
    }

    /// The scenarios are valid programs (unless they break on purpose).
    #[test]
    fn scenarios_type_check() {
        let total = 40;
        let rejected: Vec<String> = (0..total)
            .filter_map(|seed| rejection(&program(Rng::new(seed), false), "ok").map(|e| format!("seed {seed}: {e}")))
            .collect();
        assert!(rejected.len() * 20 <= total as usize, "{} of {total} rejected:\n{}", rejected.len(), rejected.join("\n"));
    }

    /// A breaker loses a linear value: the compiler rejects it.
    #[test]
    fn breakers_are_rejected() {
        let mut broken = 0;
        for seed in 0..40 {
            let (good, bad) = (program(Rng::new(seed), false), program(Rng::new(seed), true));
            if good == bad {
                continue;
            }
            broken += 1;
            let error = rejection(&bad, "bad").unwrap_or_else(|| panic!("seed {seed}: breaker accepted:\n{bad}"));
            assert!(error.contains("linear") || error.contains("consumed"), "seed {seed}: {error}");
        }
        assert!(broken >= 5, "only {broken} breakers");
    }
}
