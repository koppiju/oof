//! End-to-end tests of code generation: MIR bodies are built by hand, translated by the LLVM backend (the IR of the
//! bodies, the C parts and the bridge), compiled together with the runtime and executed.

mod common;

use std::collections::HashMap;
use std::path::PathBuf;
use std::process::Output;

use oof::datastructures::stack::StackPlan;
use oof::passes::c_parts::Diagnostics;
use oof::driver::runtime_library_program;
use oof::passes::llvm::build::build_executable;
use oof::passes::llvm::{self, LlvmProgram};
use oof::datastructures::instrumentation::OwnershipRepr;
use oof::datastructures::layout::{HeaderLayout, MirrorPlan, OwnershipPlan, RootHeaders};
use oof::datastructures::ir::hir::Intrinsic;
use oof::datastructures::ir::mir::*;
use oof::datastructures::types::consts::ArrayLen;
use oof::datastructures::types::def::{Def, DefId, DefKind, ModuleId};
use oof::passes::resolver::{ModuleData, Program};
use oof::passes::report::failures::Failures;
use oof::datastructures::types::copying::{Copying, WhyMoved};
use oof::datastructures::types::sigs::{Destructor, FieldSig, StructSig, Typed};
use oof::datastructures::types::ty::{TyId, TyKind, Types};
use oof::datastructures::ir::ast::{self, BinOp, NodeId};
use oof::datastructures::span::Span;
use oof::utils::fx_hash::FxHashMap;

// ------------------------------------------------------------------------------------------------
// PROGRAM / TYPED SCAFFOLDING
// ------------------------------------------------------------------------------------------------

struct World {
    program: Program,
    typed: Typed,
    bodies: FxHashMap<DefId, Body>,
    repr: OwnershipRepr,
}

impl World {
    fn new(source: &str) -> World {
        let mut program = Program::default();
        program.modules.push(ModuleData {
            id: ModuleId(0),
            name: "src".into(),
            file: PathBuf::from("test.oof"),
            source: source.to_string(),
            ast: Default::default(),
            names: Default::default(),
            globs: vec![],
            uses: vec![],
            exports: Default::default(),
            line_starts: Default::default(),
        });
        program.root = ModuleId(0);
        let (types, common) = Types::new();
        let typed = Typed {
            aliases: Default::default(),
            defaults: Default::default(),
            types,
            common,
            structs: FxHashMap::default(),
            enums: HashMap::new(),
            exts: HashMap::new(),
            fns: HashMap::new(),
            variant_ids: Default::default(),
            statics: HashMap::new(),
            unknown_statics: HashMap::new(),
            static_conds: HashMap::new(),
            sync_statics: Default::default(),
            tls_statics: Default::default(),
            mut_statics: Default::default(),
            expected_names: Default::default(),
            pure_uses: Vec::new(),
            pure_fns: Default::default(),
            contexts: HashMap::new(),
            joined_params: Default::default(),
            static_consts: HashMap::new(),
            linear_globals: Default::default(),
            init_order: Vec::new(),
            runtime_inits: Default::default(),
            generic_of: Default::default(),
            type_arguments: Default::default(),
            closure_copy_of: Default::default(),
            generic_fns: HashMap::new(),
            cix: Default::default(),
            builtin_methods: Vec::new(),
            bodies: HashMap::new(),
            taken_out: HashMap::new(),
            tests: Vec::new(),
            test_plans: HashMap::new(),
            test_suts: HashMap::new(),
            test_any: None,
            main: None,
            generic: Default::default(),
            annotations: Default::default(),
        };
        World { program, typed, bodies: FxHashMap::default(), repr: OwnershipRepr::Parent }
    }

    fn def(&mut self, kind: DefKind, name: &str, parent: Option<DefId>) -> DefId {
        self.program.defs.add(Def {
            kind,
            name: name.into(),
            module: ModuleId(0),
            parent,
            is_pub: true,
            span: Span::default(),
        })
    }

    fn ty(&mut self, kind: TyKind) -> TyId {
        self.typed.types.intern(kind)
    }

    /// a struct with the given fields; returns (def, type)
    fn struct_(&mut self, name: &str, fields: &[(&str, TyId)]) -> (DefId, TyId) {
        let def = self.def(DefKind::Struct, name, None);
        self.define_fields(def, fields);
        let ty = self.ty(TyKind::Struct { def, args: vec![] });
        (def, ty)
    }

    /// Declares the fields of the struct `def` (an `@affine` struct without destructor).
    fn define_fields(&mut self, def: DefId, fields: &[(&str, TyId)]) {
        let fields = fields
            .iter()
            .map(|(n, t)| FieldSig { def: self.def(DefKind::Field, n, Some(def)), name: n.to_string(), ty: *t, is_pub: true, cond: None })
            .collect();
        self.typed.structs.insert(def, StructSig { fields, copying: Copying::Never(WhyMoved::Affine), destructor: None, is_tuple: false });
    }

    /// The struct `Node(i32 val, ?*Node next)` of a singly linked list.
    fn list_node(&mut self) -> List {
        let def = self.def(DefKind::Struct, "Node", None);
        let node = self.ty(TyKind::Struct { def, args: vec![] });
        let own = self.typed.types.owner(true, node);
        let opt_own = self.typed.types.optional(own);
        self.define_fields(def, &[("val", self.typed.common.i32), ("next", opt_own)]);
        List { node_def: def, node, own, opt_own }
    }

    /// The struct `std.fmt::Formatter(#mut u8 sink, u1 alt)` that the formatting intrinsics write to (defined on first
    /// use).
    fn formatter(&mut self) -> (DefId, TyId) {
        let existing = self.program.defs.iter().find(|(_, d)| d.name == "Formatter").map(|(d, _)| d);
        if let Some(d) = existing {
            return (d, self.ty(TyKind::Struct { def: d, args: vec![] }));
        }
        let sink = self.ty(TyKind::Raw { mutable: true, own: false, target: self.typed.common.u8 });
        self.struct_("Formatter", &[("sink", sink), ("alt", self.typed.common.bool)])
    }

    fn add(&mut self, b: B) {
        self.bodies.insert(b.body.owner, b.body);
    }

    fn generated(&self) -> LlvmProgram {
        let plan = oof::passes::hbc::ownership_plan(&self.program, &self.typed, &self.bodies, self.repr);
        generate(&self.program, &self.typed, &self.bodies, (&plan, &RootHeaders::default(), &MirrorPlan::default()))
    }

    /// The generated code as text: the C parts, the bridge and the IR.
    fn c(&self) -> String {
        self.generated().text()
    }
}

/// Builder of a MIR body.
/// The types of the list node of [`World::list_node`]: the struct, its owner and an optional owner of it.
struct List {
    node_def: DefId,
    node: TyId,
    own: TyId,
    opt_own: TyId,
}

struct B {
    body: Body,
    cur: BlockId,
    span: Span,
}

fn origin(span: Span) -> Origin {
    Origin::new(span, NodeId(0))
}

impl B {
    fn new(owner: DefId, ret: TyId, params: &[TyId]) -> B {
        let mut locals = vec![LocalDecl::temporary(ret, Span::default())];
        for p in params {
            locals.push(LocalDecl { mutable: false, ..LocalDecl::temporary(*p, Span::default()) });
        }
        let terminator = Terminator { kind: TerminatorKind::Unreachable, origin: origin(Span::default()) };
        let entry = BasicBlock { statements: vec![], terminator };
        let body = Body::new(owner, locals, params.len(), vec![entry], Span::default());
        B { body, cur: BlockId(0), span: Span::default() }
    }

    fn local(&mut self, ty: TyId) -> Local {
        self.body.locals.push(LocalDecl::temporary(ty, Span::default()));
        Local(self.body.locals.len() as u32 - 1)
    }

    fn block(&mut self) -> BlockId {
        self.body.blocks.push(BasicBlock {
            statements: vec![],
            terminator: Terminator { kind: TerminatorKind::Unreachable, origin: origin(Span::default()) },
        });
        BlockId(self.body.blocks.len() as u32 - 1)
    }

    fn at(&mut self, b: BlockId) {
        self.cur = b;
    }

    fn stmt(&mut self, kind: StatementKind) {
        let o = origin(self.span);
        self.body.blocks[self.cur.0 as usize].statements.push(Statement { kind, origin: o });
    }

    fn assign(&mut self, place: Place, rv: Rvalue) {
        self.stmt(StatementKind::Assign(place, rv));
    }

    fn set(&mut self, l: Local, rv: Rvalue) {
        self.assign(Place::local(l), rv);
    }

    fn term(&mut self, kind: TerminatorKind) {
        let o = origin(self.span);
        self.body.blocks[self.cur.0 as usize].terminator = Terminator { kind, origin: o };
    }

    fn ret(&mut self) {
        self.term(TerminatorKind::Return);
    }

    fn call(&mut self, callee: Callee, args: Vec<Operand>, dest: Place) {
        let next = self.block();
        self.term(TerminatorKind::Call { callee, args, destination: dest, target: next, lent: Vec::new() });
        self.at(next);
    }

    fn rt(&mut self, item: DefId, kind: RtKind, ordinal: u32, op: RtOpKind) {
        self.stmt(StatementKind::Rt(RtOp { id: InstrId { item, kind, ordinal }, kind: op, test: None }));
    }
}

fn int(value: i128, ty: TyId) -> Operand {
    Operand::Const(Const::Int { value: value as u128, ty })
}

fn copy(l: Local) -> Operand {
    Operand::Copy(Place::local(l))
}

fn mv(l: Local) -> Operand {
    Operand::Move(Place::local(l))
}

/// A string constant as the slice `[]char`.
fn str_(w: &World, s: &str) -> Operand {
    Operand::Const(Const::Str { bytes: s.as_bytes().to_vec(), ty: w.typed.common.str })
}

/// A local holding the formatter writing to standard output: a `Formatter(#mut u8 sink, u1 alt)` with a null sink.
fn stdout_formatter(w: &mut World, b: &mut B) -> Local {
    let (formatter, formatter_ty) = w.formatter();
    let f = b.local(formatter_ty);
    let sink_ty = w.ty(TyKind::Raw { mutable: true, own: false, target: w.typed.common.u8 });
    let fields = vec![int(0, sink_ty), Operand::Const(Const::Bool(false))];
    b.set(f, Rvalue::Aggregate(AggregateKind::Struct(formatter), fields));
    f
}

/// `Println(stdout, template, values..)` for a template with a `%` per value, to [`stdout_formatter`].
fn println(w: &mut World, b: &mut B, template: &str, values: Vec<Operand>) {
    let f = stdout_formatter(w, b);
    let mut args = vec![copy(f), str_(w, &template.replace('%', "{}"))];
    args.extend(values);
    let tmp = b.local(w.typed.common.unit);
    b.call(Callee::Intrinsic { kind: Intrinsic::Println, site: None }, args, Place::local(tmp));
}

// ------------------------------------------------------------------------------------------------
// COMPILING AND RUNNING
// ------------------------------------------------------------------------------------------------

/// The program for the bodies `bodies` with the plans `plans` (ownership checks, header layouts, mirrors), without
/// stack checks or error traces.
fn generate(
    program: &Program,
    typed: &Typed,
    bodies: &FxHashMap<DefId, Body>,
    (ownership, headers, mirrors): (&OwnershipPlan, &RootHeaders, &MirrorPlan),
) -> LlvmProgram {
    let diagnostics = Diagnostics { stack: &StackPlan::default(), error_traces: false, failures: &Failures::default() };
    llvm::emit_program(program, typed, bodies, ownership, headers, mirrors, diagnostics, false).expect("the LLVM backend translates the bodies")
}

fn have_cc() -> bool {
    let cc = std::env::var("CC").ok().filter(|s| !s.is_empty()).unwrap_or_else(|| "cc".into());
    common::command(cc).arg("--version").output().map(|o| o.status.success()).unwrap_or(false)
}

fn out_path(name: &str) -> PathBuf {
    let dir = common::target_tmp().join("codegen");
    std::fs::create_dir_all(&dir).unwrap();
    dir.join(name)
}

/// Compiles and runs the program; `None` if no C compiler is available.
fn run(world: &World, name: &str) -> Option<Output> {
    if !have_cc() {
        eprintln!("skipping {name}: no C compiler");
        return None;
    }
    let generated = world.generated();
    let exe = out_path(name);
    if let Err(e) = build_executable(&generated, &exe, &[], &runtime_library_program) {
        panic!("{e}\n--- generated code ---\n{}", generated.text());
    }
    Some(common::command(&exe).output().unwrap())
}

/// Options of AddressSanitizer: leak detection, except on macOS, which has no LeakSanitizer (the option is a fatal
/// error there).
const ASAN_OPTIONS: &str = if cfg!(target_os = "macos") { "" } else { "detect_leaks=1" };

/// Like `run`, but with AddressSanitizer (leak detection where available) if the compiler supports it.
fn run_asan(world: &World, name: &str) -> Option<Output> {
    if !have_cc() {
        eprintln!("skipping {name}: no C compiler");
        return None;
    }
    let generated = world.generated();
    let exe = out_path(name);
    let sanitized = build_executable(&generated, &exe, &["-fsanitize=address", "-g"], &runtime_library_program).is_ok();
    if !sanitized {
        eprintln!("{name}: -fsanitize=address unavailable, running without");
        if let Err(e) = build_executable(&generated, &exe, &[], &runtime_library_program) {
            panic!("{e}\n--- generated code ---\n{}", generated.text());
        }
    }
    let output = common::command(&exe).env("ASAN_OPTIONS", ASAN_OPTIONS).output().unwrap();
    Some(output)
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

fn main_def(w: &mut World) -> DefId {
    let m = w.def(DefKind::Fn, "main", None);
    w.typed.main = Some(m);
    m
}

// ------------------------------------------------------------------------------------------------
// TESTS
// ------------------------------------------------------------------------------------------------

#[test]
fn main_returns_exit_code() {
    let mut w = World::new("u8 main() { return 42; }\n");
    let main = main_def(&mut w);
    let u8_ = w.typed.common.u8;
    let mut b = B::new(main, u8_, &[]);
    b.set(RETURN_PLACE, Rvalue::Use(int(42, u8_)));
    b.ret();
    w.add(b);
    let c = w.c();
    assert!(c.contains("int main(void)"), "{c}");
    let Some(o) = run(&w, "exit42") else { return };
    assert_eq!(o.status.code(), Some(42), "{}", stderr(&o));
}

/// `u64 fact(u64 n)` with a loop, `If` and `Switch`, called from main, result printed.
#[test]
fn factorial_loop_with_switch() {
    let mut w = World::new("");
    let main = main_def(&mut w);
    let fact = w.def(DefKind::Fn, "fact", None);
    let c = w.typed.common;

    // fact
    let mut b = B::new(fact, c.u64, &[c.u64]);
    let n = Local(1);
    let i = b.local(c.u64);
    let cond = b.local(c.bool);
    b.set(RETURN_PLACE, Rvalue::Use(int(1, c.u64)));
    b.set(i, Rvalue::Use(int(1, c.u64)));
    let head = b.block();
    let body = b.block();
    let exit = b.block();
    b.term(TerminatorKind::Goto(head));
    b.at(head);
    b.set(cond, Rvalue::Binary(BinOp::Le, copy(i), copy(n)));
    b.term(TerminatorKind::If { cond: copy(cond), then: body, else_: exit });
    b.at(body);
    b.set(RETURN_PLACE, Rvalue::Binary(BinOp::Mul, copy(RETURN_PLACE), copy(i)));
    b.set(i, Rvalue::Binary(BinOp::Add, copy(i), int(1, c.u64)));
    b.term(TerminatorKind::Goto(head));
    b.at(exit);
    b.ret();
    w.add(b);

    // main
    let mut b = B::new(main, c.u8, &[]);
    let x = b.local(c.u64);
    b.call(Callee::Fn(fact), vec![int(5, c.u64)], Place::local(x));
    println(&mut w, &mut b, "fact(5) = %", vec![copy(x)]);
    let yes = b.block();
    let no = b.block();
    b.term(TerminatorKind::Switch { value: copy(x), targets: vec![(24, no), (120, yes)], otherwise: no });
    b.at(yes);
    b.set(RETURN_PLACE, Rvalue::Use(int(7, c.u8)));
    b.ret();
    b.at(no);
    b.set(RETURN_PLACE, Rvalue::Use(int(1, c.u8)));
    b.ret();
    w.add(b);

    let Some(o) = run(&w, "fact") else { return };
    assert_eq!(stdout(&o), "fact(5) = 120\n");
    assert_eq!(o.status.code(), Some(7));
}

#[test]
fn println_formats_arguments_by_type() {
    let mut w = World::new("");
    let main = main_def(&mut w);
    let c = w.typed.common;
    let mut b = B::new(main, c.u8, &[]);
    let s = b.local(c.str);
    b.set(s, Rvalue::Use(str_(&w, "text")));
    let neg = b.local(c.i32);
    b.set(neg, Rvalue::Unary(ast::UnOp::Neg, int(5, c.i32)));
    println(
        &mut w,
        &mut b,
        "int % str % u1 % char % u64 % f64 %!",
        vec![
            copy(neg),
            copy(s),
            Operand::Const(Const::Bool(true)),
            Operand::Const(Const::Char(b'x')),
            int(18446744073709551615, c.u64),
            Operand::Const(Const::Float { value: 2.5, ty: c.f64 }),
        ],
    );
    let tmp = b.local(c.unit);
    let f = stdout_formatter(&mut w, &mut b);
    b.call(Callee::Intrinsic { kind: Intrinsic::Print, site: None }, vec![copy(f), str_(&w, "no newline")], Place::local(tmp));
    b.set(RETURN_PLACE, Rvalue::Use(int(0, c.u8)));
    b.ret();
    w.add(b);
    let Some(o) = run(&w, "println") else { return };
    assert_eq!(stdout(&o), "int -5 str text u1 true char x u64 18446744073709551615 f64 2.5!\nno newline");
    assert_eq!(o.status.code(), Some(0));
}

/// struct construction, field access, links and derefs, and a call with a struct argument
#[test]
fn structs_fields_and_links() {
    let mut w = World::new("");
    let main = main_def(&mut w);
    let area = w.def(DefKind::Fn, "area", None);
    let c = w.typed.common;
    let (pdef, point) = w.struct_("Point", &[("x", c.i32), ("unit", c.unit), ("y", c.i32)]);
    let link = w.typed.types.link(false, point);

    // i32 area(&Point p) { return p.x * p.y; }
    let mut b = B::new(area, c.i32, &[link]);
    let p = Place::local(Local(1)).project(Projection::Deref);
    b.set(
        RETURN_PLACE,
        Rvalue::Binary(
            BinOp::Mul,
            Operand::Copy(p.project(Projection::Field(0))),
            Operand::Copy(p.project(Projection::Field(2))),
        ),
    );
    b.ret();
    w.add(b);

    let mut b = B::new(main, c.u8, &[]);
    let pt = b.local(point);
    b.set(
        pt,
        Rvalue::Aggregate(AggregateKind::Struct(pdef), vec![int(3, c.i32), Operand::Const(Const::Unit), int(4, c.i32)]),
    );
    // pt.y = pt.y + 1
    let y = Place::local(pt).project(Projection::Field(2));
    b.assign(y.clone(), Rvalue::Binary(BinOp::Add, Operand::Copy(y.clone()), int(1, c.i32)));
    let l = b.local(link);
    b.set(l, Rvalue::Link { mutable: false, place: Place::local(pt) });
    let a = b.local(c.i32);
    b.call(Callee::Fn(area), vec![copy(l)], Place::local(a));
    let x = b.local(c.i32);
    b.set(x, Rvalue::Use(Operand::Copy(Place::local(l).project(Projection::Deref).project(Projection::Field(0)))));
    let sum = b.local(c.i32);
    b.set(sum, Rvalue::Binary(BinOp::Add, copy(a), copy(x)));
    println(&mut w, &mut b, "% %", vec![copy(a), copy(x)]);
    b.set(RETURN_PLACE, Rvalue::Cast(copy(sum), c.u8));
    b.ret();
    w.add(b);

    let Some(o) = run(&w, "structs") else { return };
    assert_eq!(o.status.code(), Some(18), "{}", stderr(&o)); // 3*5 + 3
    assert_eq!(stdout(&o), "15 3\n");
}

/// Owners, optionals of owners, buffers of owners, and destroy glue; checked for leaks with ASan.
#[test]
fn owners_buffers_and_drop() {
    let mut w = World::new("");
    let main = main_def(&mut w);
    let c = w.typed.common;
    let List { node_def, node, own, opt_own } = w.list_node();
    let own_i32 = w.typed.types.owner(true, c.i32);
    let buf = w.ty(TyKind::Buffer(own_i32));
    let buf_link = w.typed.types.link(true, buf);
    let opt_own_i32 = w.typed.types.optional(own_i32);

    let mut b = B::new(main, c.u8, &[]);
    // a = new Node(1, none); b = new Node(2, some(a))
    let tmp = b.local(node);
    b.set(
        tmp,
        Rvalue::Aggregate(AggregateKind::Struct(node_def), vec![int(1, c.i32), Operand::Const(Const::None { ty: opt_own })]),
    );
    let a = b.local(own);
    b.set(a, Rvalue::New(mv(tmp)));
    let sa = b.local(opt_own);
    b.set(sa, Rvalue::Some(mv(a)));
    let tmp2 = b.local(node);
    b.set(tmp2, Rvalue::Aggregate(AggregateKind::Struct(node_def), vec![int(2, c.i32), mv(sa)]));
    let n = b.local(own);
    b.set(n, Rvalue::New(mv(tmp2)));
    // v = n.val + n.next!!.val
    let v1 = b.local(c.i32);
    b.set(v1, Rvalue::Use(Operand::Copy(Place::local(n).project(Projection::Deref).project(Projection::Field(0)))));
    let has_next = b.local(c.bool);
    let next = Place::local(n).project(Projection::Deref).project(Projection::Field(1));
    b.set(has_next, Rvalue::IsSome(next.clone()));
    let v2 = b.local(c.i32);
    b.set(
        v2,
        Rvalue::Use(Operand::Copy(next.project(Projection::Payload).project(Projection::Deref).project(Projection::Field(0)))),
    );
    let v = b.local(c.i32);
    b.set(v, Rvalue::Binary(BinOp::Add, copy(v1), copy(v2)));
    println(&mut w, &mut b, "% %", vec![copy(v), copy(has_next)]);

    // buffer of owners: push 5 owners, pop one, drop the popped one and the buffer
    let bf = b.local(buf);
    b.set(bf, Rvalue::NewBuffer);
    let bl = b.local(buf_link);
    b.set(bl, Rvalue::Link { mutable: true, place: Place::local(bf) });
    for k in 0..5 {
        let o = b.local(own_i32);
        b.set(o, Rvalue::New(int(10 + k, c.i32)));
        let u = b.local(c.unit);
        b.call(Callee::Intrinsic { kind: Intrinsic::Push, site: None }, vec![copy(bl), mv(o)], Place::local(u));
    }
    let popped = b.local(opt_own_i32);
    b.call(Callee::Intrinsic { kind: Intrinsic::Pop, site: None }, vec![copy(bl)], Place::local(popped));
    let len = b.local(c.usize);
    b.set(len, Rvalue::Len(Place::local(bf)));
    let last = b.local(c.i32);
    b.set(
        last,
        Rvalue::Use(Operand::Copy(Place::local(popped).project(Projection::Payload).project(Projection::Deref))),
    );
    let idx = b.local(c.usize);
    b.set(idx, Rvalue::Use(int(1, c.usize)));
    let second = b.local(c.i32);
    b.set(
        second,
        Rvalue::Use(Operand::Copy(Place::local(bf).project(Projection::Index(idx)).project(Projection::Deref))),
    );
    println(&mut w, &mut b, "len % last % second %", vec![copy(len), copy(last), copy(second)]);
    b.stmt(StatementKind::Drop(Place::local(popped)));
    b.stmt(StatementKind::Drop(Place::local(bf)));
    b.stmt(StatementKind::Drop(Place::local(n)));
    b.set(RETURN_PLACE, Rvalue::Cast(copy(v), c.u8));
    b.ret();
    w.add(b);

    let c_src = w.c();
    assert!(c_src.contains("oof_destroy_"), "{c_src}");
    let Some(o) = run_asan(&w, "owners") else { return };
    assert_eq!(stdout(&o), "3 true\nlen 4 last 14 second 11\n", "{}", stderr(&o));
    assert_eq!(o.status.code(), Some(3), "{}", stderr(&o));
}

/// Without the drops, ASan must report the leak (only when ASan is available).
#[test]
fn missing_drop_is_detected_by_asan() {
    let mut w = World::new("");
    let main = main_def(&mut w);
    let c = w.typed.common;
    let own = w.typed.types.owner(true, c.i64);
    let mut b = B::new(main, c.u8, &[]);
    // two objects: LeakSanitizer may take a copy of the last allocated address that the allocation left on the stack
    // for a reference to the object
    for value in [1, 2] {
        let o = b.local(own);
        b.set(o, Rvalue::New(int(value, c.i64)));
    }
    b.set(RETURN_PLACE, Rvalue::Use(int(0, c.u8)));
    b.ret();
    w.add(b);
    if !have_cc() || cfg!(target_os = "macos") {
        return;
    }
    let exe = out_path("leak");
    if build_executable(&w.generated(), &exe, &["-fsanitize=address"], &runtime_library_program).is_err() {
        return;
    }
    let o = common::command(&exe).env("ASAN_OPTIONS", ASAN_OPTIONS).output().unwrap();
    if stderr(&o).contains("LeakSanitizer does not work") {
        return;
    }
    assert!(!o.status.success(), "leak not detected");
    assert!(stderr(&o).contains("LeakSanitizer"), "{}", stderr(&o));
}

#[test]
fn integer_overflow_panics_with_location() {
    let src = "u8 main() {\n    i8 x = 100;\n    return x + x;\n}\n";
    let mut w = World::new(src);
    let main = main_def(&mut w);
    let c = w.typed.common;
    let mut b = B::new(main, c.u8, &[]);
    let x = b.local(c.i8);
    b.set(x, Rvalue::Use(int(100, c.i8)));
    let y = b.local(c.i8);
    let lo = src.find("x + x").unwrap();
    b.span = Span::new(lo, lo + 5);
    b.set(y, Rvalue::Binary(BinOp::Add, copy(x), copy(x)));
    b.span = Span::default();
    b.set(RETURN_PLACE, Rvalue::Cast(copy(y), c.u8));
    b.ret();
    w.add(b);
    let Some(o) = run(&w, "overflow") else { return };
    assert!(!o.status.success());
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        assert_eq!(o.status.signal(), Some(6), "expected SIGABRT");
    }
    let err = stderr(&o);
    assert!(err.contains("integer overflow"), "{err}");
    assert!(err.contains("test.oof:3:12"), "{err}");
}

#[test]
fn division_by_zero_and_shift_panic() {
    for (name, op, rhs, msg) in [
        ("divzero", BinOp::Div, 0, "division by zero"),
        ("remzero", BinOp::Rem, 0, "division by zero"),
        ("shift", BinOp::Shl, 32, "shift amount out of range"),
    ] {
        let mut w = World::new("");
        let main = main_def(&mut w);
        let c = w.typed.common;
        let mut b = B::new(main, c.u8, &[]);
        let x = b.local(c.u32);
        let r = b.local(c.u32);
        b.set(r, Rvalue::Use(int(rhs, c.u32)));
        b.set(x, Rvalue::Binary(op, int(7, c.u32), copy(r)));
        b.set(RETURN_PLACE, Rvalue::Cast(copy(x), c.u8));
        b.ret();
        w.add(b);
        let Some(o) = run(&w, name) else { return };
        assert!(!o.status.success(), "{name}");
        assert!(stderr(&o).contains(msg), "{name}: {}", stderr(&o));
    }
}

/// `L` check on a local that is still linked: fails with the site id in the message; after releasing the
/// link it passes.
#[test]
fn lifetime_check_reports_site_id() {
    for release in [false, true] {
        let src = "u8 main() {\n    i32 x = 1;\n    &i32 r = &x;\n}\n";
        let mut w = World::new(src);
        let main = main_def(&mut w);
        let c = w.typed.common;
        let link = w.typed.types.link(false, c.i32);
        let mut b = B::new(main, c.u8, &[]);
        let x = b.local(c.i32);
        let r = b.local(link);
        b.stmt(StatementKind::StorageLive(x));
        b.set(x, Rvalue::Use(int(1, c.i32)));
        b.set(r, Rvalue::Link { mutable: false, place: Place::local(x) });
        b.rt(main, RtKind::LinkCount, 1, RtOpKind::Retain { link: Place::local(r) });
        if release {
            b.rt(main, RtKind::LinkCount, 2, RtOpKind::Release { link: Place::local(r) });
        }
        let lo = src.rfind('}').unwrap();
        b.span = Span::new(lo, lo + 1);
        b.rt(main, RtKind::LifetimeCheck, 3, RtOpKind::CheckUnlinked { place: Place::local(x) });
        b.stmt(StatementKind::StorageDead(x));
        b.set(RETURN_PLACE, Rvalue::Use(int(0, c.u8)));
        b.ret();
        w.add(b);
        let Some(o) = run(&w, if release { "lifetime_ok" } else { "lifetime_fail" }) else { return };
        if release {
            assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
        } else {
            assert!(!o.status.success());
            let err = stderr(&o);
            assert!(err.contains("runtime check L0004 in main failed"), "{err}");
            assert!(err.contains("test.oof:4:1"), "{err}");
        }
    }
}

/// links into heap objects are counted in the object's header; destroying it while linked fails
#[test]
fn lifetime_check_on_heap_object() {
    let mut w = World::new("");
    let main = main_def(&mut w);
    let helper = w.def(DefKind::Fn, "drop_it", None);
    let c = w.typed.common;
    let own = w.typed.types.owner(true, c.i32);
    let link = w.typed.types.link(false, c.i32);
    let opt_link = w.typed.types.optional(link);

    // u0 drop_it(*i32 o) { L check; drop o }
    let mut b = B::new(helper, c.unit, &[own]);
    b.rt(helper, RtKind::LifetimeCheck, 0, RtOpKind::CheckUnlinked { place: Place::local(Local(1)).project(Projection::Deref) });
    b.stmt(StatementKind::Drop(Place::local(Local(1))));
    b.ret();
    w.add(b);

    let mut b = B::new(main, c.u8, &[]);
    let o = b.local(own);
    b.set(o, Rvalue::New(int(5, c.i32)));
    let r = b.local(opt_link);
    b.set(r, Rvalue::Link { mutable: false, place: Place::local(o).project(Projection::Deref) });
    b.rt(main, RtKind::LinkCount, 0, RtOpKind::Retain { link: Place::local(r) });
    println(&mut w, &mut b, "%", vec![Operand::Copy(Place::local(o).project(Projection::Deref))]);
    let u = b.local(c.unit);
    b.call(Callee::Fn(helper), vec![mv(o)], Place::local(u));
    b.set(RETURN_PLACE, Rvalue::Use(int(0, c.u8)));
    b.ret();
    w.add(b);
    let Some(o) = run(&w, "heap_lifetime") else { return };
    assert_eq!(stdout(&o), "5\n");
    let err = stderr(&o);
    assert!(err.contains("runtime check L0001 in drop_it failed"), "{err}");
}

#[test]
fn arrays_bounds_check_and_unit_functions() {
    let mut w = World::new("");
    let main = main_def(&mut w);
    let noop = w.def(DefKind::Fn, "noop", None);
    let c = w.typed.common;
    let arr = w.ty(TyKind::Array { elem: c.i64, len: ArrayLen::Known(3) });

    let mut b = B::new(noop, c.unit, &[c.unit, c.i64]);
    println(&mut w, &mut b, "noop %", vec![copy(Local(2))]);
    b.ret();
    w.add(b);

    let mut b = B::new(main, c.u8, &[]);
    let a = b.local(arr);
    b.set(a, Rvalue::Repeat(int(4, c.i64), 3));
    b.assign(Place::local(a).project(Projection::ConstIndex(2)), Rvalue::Use(int(9, c.i64)));
    let u = b.local(c.unit);
    b.call(Callee::Fn(noop), vec![Operand::Const(Const::Unit), Operand::Copy(Place::local(a).project(Projection::ConstIndex(2)))], Place::local(u));
    let len = b.local(c.usize);
    b.set(len, Rvalue::Len(Place::local(a)));
    let i = b.local(c.usize);
    b.set(i, Rvalue::Use(int(3, c.usize)));
    let element = Operand::Copy(Place::local(a).project(Projection::ConstIndex(1)));
    println(&mut w, &mut b, "% %", vec![element, copy(len)]);
    b.rt(main, RtKind::BoundsCheck, 0, RtOpKind::CheckBounds { index: copy(i), len: copy(len) });
    b.set(RETURN_PLACE, Rvalue::Use(int(0, c.u8)));
    b.ret();
    w.add(b);
    let Some(o) = run(&w, "arrays") else { return };
    assert_eq!(stdout(&o), "noop 9\n4 3\n");
    assert!(stderr(&o).contains("runtime check B0001 in main failed: index 3 out of range for length 3"), "{}", stderr(&o));
}

// ------------------------------------------------------------------------------------------------
// GLOBALS, ENUMS, SLICES, DESTRUCTION GROUPS, PUSH SITES
// ------------------------------------------------------------------------------------------------

#[test]
fn globals_are_initialized_before_main() {
    let mut w = World::new("");
    let main = main_def(&mut w);
    let g = w.def(DefKind::Static, "counter", None);
    let c = w.typed.common;
    let hir_body = oof::datastructures::ir::hir::Body {
        owner: g,
        params: vec![],
        locals: vec![],
        exprs: vec![],
        pats: vec![],
        value: oof::datastructures::ir::hir::ExprId(0),
        unresolved_names: vec![],
        folded_constants: vec![],
        pattern_constants: vec![],
        post_check: None,
    };
    w.typed.statics.insert(g, (c.u32, hir_body));
    w.typed.init_order.push(g);
    // initializer: 5
    let mut b = B::new(g, c.u32, &[]);
    b.set(RETURN_PLACE, Rvalue::Use(int(5, c.u32)));
    b.ret();
    w.add(b);
    // main: counter = counter + 1; return counter
    let mut b = B::new(main, c.u8, &[]);
    b.assign(Place::global(g), Rvalue::Binary(BinOp::Add, Operand::Copy(Place::global(g)), int(1, c.u32)));
    b.set(RETURN_PLACE, Rvalue::Cast(Operand::Copy(Place::global(g)), c.u8));
    b.ret();
    w.add(b);
    let Some(o) = run(&w, "globals") else { return };
    assert_eq!(o.status.code(), Some(6), "{}", stderr(&o));
}

#[test]
fn enum_payloads_via_downcast() {
    let mut w = World::new("");
    let main = main_def(&mut w);
    let c = w.typed.common;
    let e = w.def(DefKind::Enum, "Shape", None);
    let circle = w.def(DefKind::Variant, "Circle", Some(e));
    let rect = w.def(DefKind::Variant, "Rect", Some(e));
    let empty = w.def(DefKind::Variant, "Empty", Some(e));
    w.typed.enums.insert(
        e,
        oof::datastructures::types::sigs::EnumSig {
            variants: vec![
                oof::datastructures::types::sigs::VariantSig { def: circle, name: "Circle".into(), fields: vec![c.i32], field_names: vec![], discriminant: 0 },
                oof::datastructures::types::sigs::VariantSig { def: rect, name: "Rect".into(), fields: vec![c.i32, c.i32], field_names: vec![], discriminant: 1 },
                oof::datastructures::types::sigs::VariantSig { def: empty, name: "Empty".into(), fields: vec![], field_names: vec![], discriminant: 2 },
            ],
            repr: c.u8,
            copying: Copying::ALWAYS,
            destructor: None,
        },
    );
    let shape = w.ty(TyKind::Enum { def: e, args: vec![] });
    let mut b = B::new(main, c.u8, &[]);
    let s = b.local(shape);
    b.set(s, Rvalue::Aggregate(AggregateKind::Variant(rect), vec![int(3, c.i32), int(4, c.i32)]));
    let s2 = b.local(shape);
    b.set(s2, Rvalue::Use(Operand::Const(Const::Def(empty))));
    let d = b.local(c.u8);
    b.set(d, Rvalue::Discriminant(Place::local(s)));
    let d2 = b.local(c.u8);
    b.set(d2, Rvalue::Discriminant(Place::local(s2)));
    println(&mut w, &mut b, "% %", vec![copy(d), copy(d2)]);
    let is_rect = b.block();
    let other = b.block();
    b.term(TerminatorKind::Switch { value: copy(d), targets: vec![(1, is_rect)], otherwise: other });
    b.at(is_rect);
    let rp = Place::local(s).project(Projection::Downcast(1));
    let sum = b.local(c.i32);
    b.set(
        sum,
        Rvalue::Binary(BinOp::Add, Operand::Copy(rp.project(Projection::Field(0))), Operand::Copy(rp.project(Projection::Field(1)))),
    );
    b.set(RETURN_PLACE, Rvalue::Cast(copy(sum), c.u8));
    b.ret();
    b.at(other);
    b.set(RETURN_PLACE, Rvalue::Use(int(1, c.u8)));
    b.ret();
    w.add(b);
    let Some(o) = run(&w, "enums") else { return };
    assert_eq!(stdout(&o), "1 2\n");
    assert_eq!(o.status.code(), Some(7), "{}", stderr(&o));
}

#[test]
fn slices_of_arrays_with_bounds() {
    for (name, hi, ok) in [("slice_ok", 4, true), ("slice_oob", 9, false)] {
        let src = "u8 main() {\n    []i32 s = a[1..hi];\n}\n";
        let mut w = World::new(src);
        let main = main_def(&mut w);
        let c = w.typed.common;
        let arr = w.ty(TyKind::Array { elem: c.i32, len: ArrayLen::Known(5) });
        let slice = w.ty(TyKind::Slice { mutable: false, elem: c.i32 });
        let mut b = B::new(main, c.u8, &[]);
        let a = b.local(arr);
        b.set(a, Rvalue::Aggregate(AggregateKind::Array(arr), (1..=5).map(|k| int(k, c.i32)).collect()));
        let s = b.local(slice);
        let lo = src.find("a[").unwrap();
        b.span = Span::new(lo, lo + 8);
        b.set(s, Rvalue::SliceOf { mutable: false, place: Place::local(a), lo: int(1, c.usize), hi: Some(int(hi, c.usize)), checked: true });
        b.span = Span::default();
        let len = b.local(c.usize);
        b.set(len, Rvalue::Len(Place::local(s)));
        let tail = b.local(slice);
        b.set(tail, Rvalue::SliceOf { mutable: false, place: Place::local(s).project(Projection::Deref), lo: int(2, c.usize), hi: None, checked: true });
        let first = |sl: Local| Operand::Copy(Place::local(sl).project(Projection::Deref).project(Projection::ConstIndex(0)));
        println(&mut w, &mut b, "% % %", vec![first(s), copy(len), first(tail)]);
        b.set(RETURN_PLACE, Rvalue::Use(int(0, c.u8)));
        b.ret();
        w.add(b);
        let Some(o) = run(&w, name) else { return };
        if ok {
            assert_eq!(stdout(&o), "2 3 4\n", "{}", stderr(&o));
            assert_eq!(o.status.code(), Some(0));
        } else {
            assert!(!o.status.success());
            assert!(stderr(&o).contains("slice out of bounds"), "{}", stderr(&o));
            assert!(stderr(&o).contains("test.oof:2:15"), "{}", stderr(&o));
        }
    }
}

/// Two heap nodes linking each other (counted links stored in the nodes) form one destruction group:
/// destroying the group runs the destructors, releases the inner links, passes the `L` check and frees
/// everything. An extra external counted link into one node makes the `L` check fail with its site id.
#[test]
fn destroy_group_with_mutual_links() {
    for external in [false, true] {
        let mut w = World::new("");
        let main = main_def(&mut w);
        let dtor = w.def(DefKind::AssocFn, "drop", None);
        let c = w.typed.common;
        let node_def = w.def(DefKind::Struct, "Node", None);
        let node = w.ty(TyKind::Struct { def: node_def, args: vec![] });
        let link = w.typed.types.link(true, node);
        let opt_link = w.typed.types.optional(link);
        let own = w.typed.types.owner(true, node);
        let f0 = w.def(DefKind::Field, "val", Some(node_def));
        let f1 = w.def(DefKind::Field, "other", Some(node_def));
        w.typed.structs.insert(
            node_def,
            StructSig {
                fields: vec![
                    FieldSig { def: f0, name: "val".into(), ty: c.i32, is_pub: true, cond: None },
                    FieldSig { def: f1, name: "other".into(), ty: opt_link, is_pub: true, cond: None },
                ],
                copying: Copying::Never(WhyMoved::Destructor),
                destructor: Some(Destructor { def: dtor, implicit: true, on_error: None, provided: false }),
                is_tuple: false,
            },
        );

        // u0 drop(Self self) { println("drop %", self.val); }
        let mut b = B::new(dtor, c.unit, &[node]);
        let v = b.local(c.i32);
        b.set(v, Rvalue::Use(Operand::Copy(Place::local(Local(1)).project(Projection::Field(0)))));
        println(&mut w, &mut b, "drop %", vec![copy(v)]);
        b.ret();
        w.add(b);

        let mut b = B::new(main, c.u8, &[]);
        let mk = |b: &mut B, val: i128| {
            let t = b.local(node);
            b.set(t, Rvalue::Aggregate(AggregateKind::Struct(node_def), vec![int(val, c.i32), Operand::Const(Const::None { ty: opt_link })]));
            let o = b.local(own);
            b.set(o, Rvalue::New(mv(t)));
            o
        };
        let a = mk(&mut b, 1);
        let n2 = mk(&mut b, 2);
        let a_other = Place::local(a).project(Projection::Deref).project(Projection::Field(1));
        let b_other = Place::local(n2).project(Projection::Deref).project(Projection::Field(1));
        b.assign(a_other.clone(), Rvalue::Link { mutable: true, place: Place::local(n2).project(Projection::Deref) });
        b.rt(main, RtKind::LinkCount, 0, RtOpKind::Retain { link: a_other });
        b.assign(b_other.clone(), Rvalue::Link { mutable: true, place: Place::local(a).project(Projection::Deref) });
        b.rt(main, RtKind::LinkCount, 1, RtOpKind::Retain { link: b_other });
        if external {
            let r = b.local(link);
            b.set(r, Rvalue::Link { mutable: true, place: Place::local(n2).project(Projection::Deref) });
            b.rt(main, RtKind::LinkCount, 2, RtOpKind::Retain { link: Place::local(r) });
        }
        b.stmt(StatementKind::DestroyGroup {
            places: vec![Place::local(a), Place::local(n2)],
            partial: vec![],
            check: Some(InstrId { item: main, kind: RtKind::LifetimeCheck, ordinal: 7 }),
        });
        b.set(RETURN_PLACE, Rvalue::Use(int(0, c.u8)));
        b.ret();
        w.add(b);
        let c_src = w.c();
        assert!(c_src.contains("oof_hooks_") && c_src.contains("oof_release_") && c_src.contains("oof_free_"), "{c_src}");
        if external {
            let Some(o) = run(&w, "group_fail") else { return };
            assert!(!o.status.success());
            assert_eq!(stdout(&o), "drop 1\ndrop 2\n");
            assert!(stderr(&o).contains("runtime check L0008 in main failed"), "{}", stderr(&o));
        } else {
            let Some(o) = run_asan(&w, "group_ok") else { return };
            assert_eq!(stdout(&o), "drop 1\ndrop 2\n");
            assert_eq!(o.status.code(), Some(0), "{}", stderr(&o));
        }
    }
}

/// `push` reports a failed relocation check with the site of the intrinsic call.
#[test]
fn push_relocation_check_uses_call_site() {
    let mut w = World::new("");
    let main = main_def(&mut w);
    let c = w.typed.common;
    let buf = w.ty(TyKind::Buffer(c.i32));
    let buf_link = w.typed.types.link(true, buf);
    let elem_link = w.typed.types.link(false, c.i32);
    let mut b = B::new(main, c.u8, &[]);
    let bf = b.local(buf);
    b.set(bf, Rvalue::NewBuffer);
    let bl = b.local(buf_link);
    b.set(bl, Rvalue::Link { mutable: true, place: Place::local(bf) });
    let site = InstrId { item: main, kind: RtKind::RelocationCheck, ordinal: 2 };
    let push = |b: &mut B, v: i128| {
        let u = b.local(c.unit);
        b.call(Callee::Intrinsic { kind: Intrinsic::Push, site: Some(site) }, vec![copy(bl), int(v, c.i32)], Place::local(u));
    };
    push(&mut b, 1);
    let zero = b.local(c.usize);
    b.set(zero, Rvalue::Use(int(0, c.usize)));
    let r = b.local(elem_link);
    b.set(r, Rvalue::Link { mutable: false, place: Place::local(bf).project(Projection::Index(zero)) });
    b.rt(main, RtKind::LinkCount, 0, RtOpKind::Retain { link: Place::local(r) });
    for k in 2..=5 {
        push(&mut b, k);
    }
    b.set(RETURN_PLACE, Rvalue::Use(int(0, c.u8)));
    b.ret();
    w.add(b);
    let Some(o) = run(&w, "push_reloc") else { return };
    assert!(!o.status.success());
    assert!(stderr(&o).contains("runtime check R0003 in main failed"), "{}", stderr(&o));
}

/// Immutable integer globals with constant initializers become C constants (folded into their uses by the C
/// compiler) without run-time initialization; other globals are initialized before `main`.
#[test]
fn constant_globals_are_c_constants() {
    use oof::passes::{mir_build, resolver::load_source, type_checker::check_program};
    use oof::utils::diag::Diags;
    let src = "i64 N = 1000 * 3\n?i32 O = some(1)\nu8 main() { i64 n = N\n 0 }\n";
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors());
    let mir = mir_build::build(&program, &typed);
    let c = generate(&program, &typed, &mir.bodies, (&OwnershipPlan::default(), &RootHeaders::default(), &MirrorPlan::default())).text();
    let own = |d: &DefId| program.def(*d).module == program.root;
    let n = typed.statics.keys().copied().filter(own).find(|d| typed.static_consts.contains_key(d)).expect("folded global");
    let o = typed.statics.keys().copied().filter(own).find(|d| *d != n).expect("other global");
    assert!(c.contains(&format!("const int64_t oof_g_{} = ((int64_t)UINT64_C(3000));", n.0)), "{c}");
    assert!(!c.contains(&format!("oof_g_{} = oof_f_", n.0)), "{c}");
    assert!(c.contains(&format!("oof_g_{} = oof_f_", o.0)), "{c}");
}

/// Slices of a growable array whose element storage has no header carry no root: the generated code never
/// computes a header address for such storage (only the prelude mentions the header functions).
#[test]
fn slices_of_headerless_storage_have_no_root() {
    use oof::datastructures::instrumentation::HbcMode;
    use oof::passes::{hbc, mir_build, resolver::load_source, type_checker::check_program};
    use oof::utils::diag::Diags;
    let src = "i64 total([]i64 s) { mut i64 n = 0\n for i in 0..s.len { n += s[i] }\n n }\n\
               u8 main() { mut b := new [i64]\n b.push(1)\n i64 t = total(b[..]) + total(b[0..1])\n 0 }\n";
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors());
    let mut mir = mir_build::build(&program, &typed);
    let checked = hbc::run(&program, &typed, &mut mir, HbcMode::Optimized.into());
    let layouts: Vec<HeaderLayout> =
        checked.headers.buffer_elems().filter(|(t, _)| *t == typed.common.i64).map(|(_, l)| l).collect();
    assert_eq!(layouts, [HeaderLayout::None], "the storage of `[i64]` has no header");
    let c = generate(&program, &typed, &mir.bodies, (&checked.ownership, &checked.headers, &checked.mirrors)).text();
    assert_eq!(c.matches("oof_hdr(").count(), 1, "{c}");
    assert_eq!(c.matches("oofrt_header_at(").count(), 1, "{c}");
}

/// Links are plain C pointers: a struct that stores links has the layout of the C struct with pointers in their
/// place, also with full instrumentation, where the links are counted. With headers (`--metadata=header`) only the
/// links that hybrid borrow checking proves uncounted are (D135). Where no link is counted there is no release glue
/// either: the owner's list (`append_after_last_node.oof`) keeps no link counts at all.
#[test]
fn links_are_c_pointers() {
    use oof::datastructures::instrumentation::HbcMode;
    use oof::datastructures::layout::Metadata;
    use oof::passes::{hbc, mir_build, resolver::load_source, type_checker::check_program};
    use oof::utils::diag::Diags;
    let src = include_str!("programs/append_after_last_node.oof");
    for (mode, metadata) in [HbcMode::Optimized, HbcMode::Full].into_iter().flat_map(|m| [(m, Metadata::Table), (m, Metadata::Header)]) {
        let mut diags = Diags::default();
        let program = load_source(src, &mut diags);
        let typed = check_program(&program, &mut diags);
        assert!(!diags.has_errors());
        let mut mir = mir_build::build(&program, &typed);
        let checked = hbc::run(&program, &typed, &mut mir, hbc::Settings { mode, metadata, ..hbc::Settings::default() });
        let c = generate(&program, &typed, &mir.bodies, (&checked.ownership, &checked.headers, &checked.mirrors)).text();
        let node = c.find("    uint32_t f0; /* value */\n").map(|i| &c[i..]).expect("the struct `Node`");
        let node = &node[..node.find("};").unwrap()];
        if mode == HbcMode::Optimized {
            for counting in ["oof_mklink", "oof_release_", "oofrt_release", "oofrt_link"] {
                assert!(!c.contains(counting), "`{counting}` in\n{c}");
            }
        }
        // a program with remaining frozen checks (all of them, with full instrumentation) keeps its metadata in the
        // table whatever was asked for
        if mode == HbcMode::Optimized || checked.headers.metadata() == Metadata::Table {
            let node_ptr = node.lines().find(|l| l.ends_with(" f1; /* next */")).expect("`next`").replace(" f1; /* next */", "");
            assert!(node.ends_with(&format!("{node_ptr} f2; /* prev */\n")), "`prev` is a `Node*`: {node}");
            assert!(!c.contains("oofrt_link"), "a link with a root word in\n{c}");
        } else {
            assert!(node.contains("oofrt_link f2; /* prev */"), "{node}");
        }
        if mode == HbcMode::Full {
            assert!(c.contains("oofrt_retain"), "full instrumentation counts links:\n{c}");
        }
    }
}

/// A writable link to shared-mutable storage converts to a read-only one, so with headers both link types have
/// the same representation: the program makes only `&mut sync Box` links, and the converted `&sync Box` links
/// carry their root as well (they were plain pointers, and the generated C did not compile).
#[test]
fn converted_links_to_shared_storage_keep_their_root() {
    use oof::datastructures::layout::Metadata;
    use oof::passes::{hbc, mir_build, resolver::load_source, type_checker::check_program};
    use oof::utils::diag::Diags;
    let src = include_str!("programs/sync_link_made_read_only.oof");
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    assert!(!diags.has_errors());
    let mut mir = mir_build::build(&program, &typed);
    let settings = hbc::Settings { metadata: Metadata::Header, ..hbc::Settings::default() };
    let checked = hbc::run(&program, &typed, &mut mir, settings);
    let c = generate(&program, &typed, &mir.bodies, (&checked.ownership, &checked.headers, &checked.mirrors)).text();
    for field in ["oofrt_link f0; /* w */", "oofrt_link f0; /* r */"] {
        assert!(c.contains(field), "`{field}` in\n{c}");
    }
}

/// Where no operation reads the link count of any `Node` and no link to one is retained, the links to a `Node` are
/// not released either (`hbc::lifetime`, "Unread counts"): the nodes of `book_overview_push_front.oof` keep their
/// metadata for the destructor, so a release of `prev` would look the node up to lower a count that nothing reads.
/// `--no-unread-counts` keeps the release.
#[test]
fn unread_link_counts_are_not_released() {
    use oof::passes::{hbc, mir_build, resolver::load_source, type_checker::check_program};
    use oof::utils::diag::Diags;
    let src = include_str!("programs/book_overview_push_front.oof");
    for unread_counts in [true, false] {
        let mut diags = Diags::default();
        let program = load_source(src, &mut diags);
        let typed = check_program(&program, &mut diags);
        assert!(!diags.has_errors());
        let mut mir = mir_build::build(&program, &typed);
        let checked = hbc::run(&program, &typed, &mut mir, hbc::Settings { unread_counts, ..hbc::Settings::default() });
        let c = generate(&program, &typed, &mir.bodies, (&checked.ownership, &checked.headers, &checked.mirrors)).text();
        assert!(!c.contains("oofrt_retain"), "no link is retained:\n{c}");
        assert_eq!(c.contains("oofrt_release"), !unread_counts, "{c}");
    }
}

/// The ownership check of an owner that is still attached to its tree (as `swap` and `replace` install them, without a
/// temporary in between) sees the subtree below it, in both representations of the ownership forest: the label
/// representation detaches the owner before comparing roots.
#[test]
fn ownership_check_of_attached_owner() {
    for repr in [OwnershipRepr::Parent, OwnershipRepr::Label, OwnershipRepr::Descent, OwnershipRepr::Interleaved] {
        for cycle in [false, true] {
            let mut w = World::new("");
            w.repr = repr;
            let main = main_def(&mut w);
            let c = w.typed.common;
            let List { node_def, node, own, opt_own } = w.list_node();

            // a = new Node(1, some(new Node(2, some(new Node(3, none))))), with the parent / root bookkeeping
            let mut b = B::new(main, c.u8, &[]);
            let mut next = Operand::Const(Const::None { ty: opt_own });
            for (k, v) in [3, 2, 1].into_iter().enumerate() {
                let tmp = b.local(node);
                b.set(tmp, Rvalue::Aggregate(AggregateKind::Struct(node_def), vec![int(v, c.i32), next]));
                let n = b.local(own);
                b.set(n, Rvalue::New(mv(tmp)));
                let target = Place::local(n).project(Projection::Deref);
                let op = RtOpKind::SetParent { owner: target.clone(), parent_place: Some(target) };
                b.rt(main, RtKind::ParentUpdate, k as u32, op);
                let s = b.local(opt_own);
                b.set(s, Rvalue::Some(mv(n)));
                next = mv(s);
            }
            let Operand::Move(s) = next else { unreachable!() };
            let a = b.local(own);
            b.set(a, Rvalue::Use(Operand::Move(Place::local(s.local).project(Projection::Payload))));
            // installing node 2 (still owned by node 1) into node 3 (its child) would create a cycle; into node 1 not
            let second = Place::local(a).project(Projection::Deref).project(Projection::Field(1));
            let second_node = second.project(Projection::Payload).project(Projection::Deref);
            let third_node =
                second_node.project(Projection::Field(1)).project(Projection::Payload).project(Projection::Deref);
            let destination = if cycle { third_node } else { Place::local(a).project(Projection::Deref) };
            b.rt(main, RtKind::OwnershipCheck, 0, RtOpKind::CheckNotAncestor { owner: second, destination });
            println(&mut w, &mut b, "ok", vec![]);
            b.stmt(StatementKind::Drop(Place::local(a)));
            b.set(RETURN_PLACE, Rvalue::Use(int(0, c.u8)));
            b.ret();
            w.add(b);

            let Some(o) = run(&w, &format!("attached_owner_{repr:?}_{cycle}")) else { return };
            if cycle {
                assert!(stderr(&o).contains("runtime check O0001 in main failed"), "{repr:?}: {}", stderr(&o));
            } else {
                assert_eq!(stdout(&o), "ok\n", "{repr:?}: {}", stderr(&o));
            }
        }
    }
}
