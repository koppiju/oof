//! Items: struct and enum declarations (all affine), function and method signatures, bodies, and the assembled program.

use super::FnCtx;
use super::Gen;
use super::types::{CONSTANT, EnumDef, FnSig, Globals, Receiver, SHARED, SLOT, StructDef, Ty, enum_name, struct_name};

impl Gen {
    /// The whole program as source text.
    pub(super) fn program(mut self) -> String {
        self.declare_structs();
        if self.rng.chance(50) {
            let owned = self.rng.below(self.structs.len());
            let linked = self.rng.chance(70).then(|| self.rng.below(self.structs.len()));
            let has_drop = self.rng.chance(30);
            self.enums.push(EnumDef { owned, linked, has_drop });
        }
        self.globals = Globals {
            constant: self.rng.chance(50),
            shared: self.rng.chance(40),
            slot: self.rng.chance(40).then(|| self.rng.below(self.structs.len())),
            world: !self.limits.sequential && self.rng.chance(30),
        };
        self.declare_fns();

        let mut bodies = Vec::new();
        for f in 0..self.fns.len() {
            let indent = if self.fns[f].receiver.is_some() { 1 } else { 0 };
            bodies.push(self.body(f, indent));
        }
        let scenarios = if self.rng.chance(self.limits.graph_percent) { self.rng.range(1, 2) } else { 0 };
        let graph_fns: Vec<Vec<String>> = (1..=scenarios).map(|n| self.graph_scenario(n)).collect();
        let inserts = super::inserts::scenarios(self.seed, self.limits.insert_percent);
        let lendings = super::lending::scenarios(self.seed, self.limits.lend_percent);
        let mirrors = self.mirror_scenarios(self.limits.mirror_percent);
        let payloads = super::payloads::scenarios(self.seed, self.limits.payload_percent);
        let destructors = super::destructors::scenarios(self.seed, self.limits.destructor_percent);
        let errors = super::errors::scenarios(self.seed, self.limits.error_percent, self.limits.error_break_percent);
        let (thread_locals, thread_local_runs) =
            super::thread_locals::scenarios(self.seed, self.limits.thread_local_percent);
        let (frozen, frozen_runs) = super::frozen::scenarios(self.seed, self.limits.frozen_percent);
        let (enclosing, enclosing_runs) = super::enclosing::scenarios(self.seed, self.limits.enclosing_percent);
        let structures = super::structures::scenarios(self.seed, super::structures::Mix::of(&self.limits));
        let decoys = super::structures::decoys(self.seed, self.limits.structure_pub_percent, &structures);
        let (counting_items, countings) = super::counting::scenarios(self.seed, self.limits.count_percent);
        let extremes = super::extremes::scenarios(self.seed, self.limits.extreme_percent);
        // the destructor and error scenarios first: they rarely fail a check, the others often do; the counting
        // scenarios next, so that a failed check elsewhere does not cut them off
        let runs = [
            ("dt_run", destructors.len()),
            ("er_run", errors.len()),
            ("tl_run", thread_local_runs),
            ("ct_run", countings.len()),
            ("fg_run", scenarios),
            ("fl_run", inserts.len()),
            ("ld_run", lendings.len()),
            ("fm_run", mirrors.len()),
            ("pl_run", payloads.len()),
            ("st_run", structures.len()),
            ("ex_run", extremes.len()),
            // last: a frozen check fails in many of them
            ("en_run", enclosing_runs),
            ("fr_run", frozen_runs),
        ];
        let main = self.main_body(&runs);

        let mut out = vec!["use std.io".to_string()];
        if thread_local_runs > 0 {
            out.push(super::thread_locals::THREAD_LOCAL_IMPORT.to_string());
        }
        // the hand-over flags belong to spawned blocks; thread-local and structure scenarios spawn threads of their own
        let structure_items = if structures.is_empty() { Vec::new() } else { super::structures::items(&structures, &decoys) };
        let spawns = |lines: &[String]| lines.iter().any(|l| l.contains("thread::spawn"));
        if self.flags > 0 || spawns(&thread_locals) || spawns(&structure_items) || structures.iter().any(|s| spawns(s)) {
            out.push(super::concurrency::THREAD_IMPORT.to_string());
        }
        out.push("@copy enum Err( BAD, WORSE )".to_string());
        out.extend(super::indexing::INDEX_HELPERS.iter().map(|s| s.to_string()));
        out.extend(super::conditions::CONDITION_HELPERS.iter().map(|s| s.to_string()));
        out.extend(super::tuples::TUPLE_HELPERS.iter().map(|s| s.to_string()));
        out.extend(self.global_declarations());
        out.extend((0..self.structs.len()).map(super::exchange::relink_helper));
        if scenarios > 0 {
            out.extend(self.graph_items());
            out.extend(graph_fns.into_iter().flatten());
        }
        if !inserts.is_empty() {
            out.extend(super::inserts::INSERT_HELPERS.iter().map(|s| s.to_string()));
            out.extend(inserts.into_iter().flatten());
        }
        if !lendings.is_empty() {
            out.extend(super::lending::LENDING_HELPERS.iter().map(|s| s.to_string()));
            out.extend(lendings.into_iter().flatten());
        }
        if !mirrors.is_empty() {
            out.extend(self.mirror_items());
            out.extend(mirrors.into_iter().flatten());
        }
        if !payloads.is_empty() {
            out.extend(super::payloads::PAYLOAD_HELPERS.iter().map(|s| s.to_string()));
            out.extend(payloads.into_iter().flatten());
        }
        out.extend(extremes.into_iter().flatten());
        if !destructors.is_empty() {
            out.extend(super::destructors::DESTRUCTOR_HELPERS.iter().map(|s| s.to_string()));
            out.extend(destructors.into_iter().flatten());
        }
        if !errors.is_empty() {
            out.extend(super::errors::items());
            out.extend(errors.into_iter().flatten());
        }
        out.extend(thread_locals);
        out.extend(frozen);
        out.extend(enclosing);
        out.extend(structure_items);
        out.extend(structures.into_iter().flatten());
        out.extend(counting_items);
        out.extend(countings.into_iter().flatten());
        for (i, s) in self.structs.iter().enumerate() {
            let fields: Vec<String> = s.fields.iter().map(|(n, t)| format!("{t} {n}")).collect();
            out.push(format!("struct {}({})", struct_name(i), fields.join(", ")));
        }
        for (i, e) in self.enums.iter().enumerate() {
            let linked = e.linked.map_or(String::new(), |s| format!(", D(&{})", struct_name(s)));
            out.push(format!("enum {}(A(i32), B(*mut {}), C{linked})", enum_name(i), struct_name(e.owned)));
        }
        for (i, s) in self.structs.iter().enumerate() {
            let methods: Vec<usize> =
                (0..self.fns.len()).filter(|&f| self.fns[f].receiver.is_some_and(|r| r.of_struct == i)).collect();
            if !s.has_drop && methods.is_empty() {
                continue;
            }
            let name = struct_name(i);
            out.push(format!("impl {name} {{"));
            if s.has_drop {
                out.push(format!("    @implicit pub u0 drop(Self self) {{ io::println(f\"drop {name} {{self.v}}\") }}"));
            }
            for f in methods {
                out.append(&mut bodies[f]);
            }
            out.push("}".to_string());
        }
        for (i, e) in self.enums.iter().enumerate() {
            if e.has_drop {
                let name = enum_name(i);
                out.push(format!(
                    "impl {name} {{ @implicit pub u0 drop(Self self) {{ io::println(\"drop {name}\") }} }}"
                ));
            }
        }
        for (f, body) in bodies.iter_mut().enumerate() {
            if self.fns[f].receiver.is_none() {
                out.append(body);
            }
        }
        // the last global that is initialized, so that it is destroyed first: the destructors of its value may follow
        // links into the others (a global with a constant value would be initialized before those with other ones)
        if let Some(s) = self.globals.slot {
            let name = struct_name(s);
            out.push(format!("?*mut {name} fz_empty() {{ none }}"));
            out.push(format!("@tls mut ?*mut {name} {SLOT} = fz_empty()"));
        }
        out.extend(main);
        out.push(String::new());
        out.join("\n")
    }

    /// The global variables of the program and, if it has contexts, their hand-over flags and helpers.
    fn global_declarations(&self) -> Vec<String> {
        let mut out = Vec::new();
        if self.globals.constant {
            out.push(format!("i32 {CONSTANT} = 7"));
        }
        if self.globals.shared {
            out.push(format!("sync i64 {SHARED} = 0"));
        }
        if self.globals.world {
            out.extend(super::concurrency::WORLD_ITEMS.iter().map(|s| s.to_string()));
        }
        if self.flags > 0 {
            out.extend((1..=self.flags).map(|f| format!("sync u1 fz_f{f} = false")));
            out.extend(super::concurrency::SYNC_HELPERS.iter().map(|s| s.to_string()));
        }
        out
    }

    /// Puts the global variables into the (empty) scope of a function.
    fn declare_globals(&mut self) {
        if self.globals.constant {
            self.scope.declare_shared(CONSTANT.to_string(), Ty::Int, false);
        }
        if self.globals.shared {
            self.scope.declare_shared(SHARED.to_string(), Ty::Sync, true);
        }
        if let Some(s) = self.globals.slot {
            self.scope.declare_shared(SLOT.to_string(), Ty::opt(Ty::owner(Ty::Struct(s))), true);
        }
    }

    /// Two or three structs. Field 0 is `i32 v`; owner and inline fields only refer to later structs (so every
    /// struct can be constructed), optional owners and links refer to any struct (cycles of links and of optional
    /// owners are possible).
    fn declare_structs(&mut self) {
        let n = self.rng.range(2, 3);
        for i in 0..n {
            let mut fields = vec![("v".to_string(), Ty::Int)];
            let count = self.rng.range(1, 4);
            for k in 1..=count {
                let any = Ty::Struct(self.rng.below(n));
                let later = (i + 1 < n).then(|| Ty::Struct(self.rng.range(i + 1, n - 1)));
                let m = self.rng.chance(50);
                let mut choices = vec![
                    (Ty::Int, 12),
                    (Ty::opt(Ty::owner(any.clone())), 20),
                    (Ty::opt(Ty::link(m, any.clone())), 20),
                    (Ty::buf(Ty::Int), 8),
                    (Ty::buf(Ty::owner(any.clone())), 8),
                    (Ty::buf(Ty::link(false, any.clone())), 5),
                    (Ty::opt(Ty::link(m, Ty::Int)), 6),
                ];
                if let Some(later) = later {
                    choices.push((Ty::owner(later.clone()), 10));
                    choices.push((later, 6));
                }
                let weights: Vec<usize> = choices.iter().map(|c| c.1).collect();
                let i = self.rng.weighted(&weights).expect("non-empty");
                fields.push((format!("f{k}"), choices[i].0.clone()));
            }
            let has_drop = self.rng.chance(40);
            self.structs.push(StructDef { fields, has_drop });
        }
    }

    fn declare_fns(&mut self) {
        let n = self.rng.range(1, 5);
        for _ in 0..n {
            let receiver = self
                .rng
                .chance(25)
                .then(|| Receiver { of_struct: self.rng.below(self.structs.len()), mutable: self.rng.chance(60) });
            let mut params: Vec<(String, Ty, bool)> = (0..self.rng.range(0, 3)).map(|_| self.param()).collect();
            let ret = self.ret_type();
            // a returned link comes from a parameter: one into a local is a compile error (D151)
            if let Some(link) = ret.as_ref().and_then(returned_link)
                && !params.iter().any(|(_, t, _)| *t == link)
            {
                params.push((self.fresh("p"), link, false));
            }
            let fallible = self.rng.chance(25);
            let name = if receiver.is_some() { self.fresh("m") } else { self.fresh("f") };
            self.fns.push(FnSig { name, params, ret, fallible, receiver });
        }
    }

    fn some_struct(&mut self) -> Ty {
        Ty::Struct(self.rng.below(self.structs.len()))
    }

    fn param(&mut self) -> (String, Ty, bool) {
        let s = self.some_struct();
        let m = self.rng.chance(50);
        let elem = self.rng.pick(&[Ty::Int, Ty::owner(s.clone()), Ty::link(false, s.clone())]).clone();
        let choices = [
            (Ty::Int, 12),
            (Ty::link(m, s.clone()), 30),
            (Ty::owner(s.clone()), 15),
            (Ty::opt(Ty::owner(s.clone())), 7),
            (Ty::link(true, Ty::opt(Ty::owner(s.clone()))), 8),
            (Ty::link(m, Ty::buf(elem)), 10),
            (Ty::opt(Ty::link(m, s.clone())), 8),
            (Ty::link(m, Ty::Int), 6),
            (s, 4),
        ];
        let weights: Vec<usize> = choices.iter().map(|c| c.1).collect();
        let ty = choices[self.rng.weighted(&weights).expect("non-empty")].0.clone();
        let mutable = !ty.is_copy() && self.rng.chance(50);
        (self.fresh("p"), ty, mutable)
    }

    fn ret_type(&mut self) -> Option<Ty> {
        let s = self.some_struct();
        let m = self.rng.chance(50);
        let choices = [
            (None, 25),
            (Some(Ty::Int), 25),
            (Some(Ty::link(m, s.clone())), 15),
            (Some(Ty::opt(Ty::link(m, s.clone()))), 5),
            (Some(Ty::owner(s.clone())), 12),
            (Some(Ty::opt(Ty::owner(s.clone()))), 8),
            (Some(s), 3),
            (Some(Ty::link(m, Ty::Int)), 4),
        ];
        let weights: Vec<usize> = choices.iter().map(|c| c.1).collect();
        choices[self.rng.weighted(&weights).expect("non-empty")].0.clone()
    }

    /// The lines of the definition of `fns[f]`, indented by `indent` levels.
    fn body(&mut self, f: usize, indent: usize) -> Vec<String> {
        let sig = self.fns[f].clone();
        self.begin_fn(FnCtx { callable: f, ret: sig.ret.clone(), fallible: sig.fallible, ..FnCtx::default() }, indent);
        if let Some(r) = sig.receiver {
            self.scope.declare("this".to_string(), Ty::link(r.mutable, Ty::Struct(r.of_struct)), false);
        }
        for (name, ty, mutable) in &sig.params {
            self.scope.declare(name.clone(), ty.clone(), *mutable);
        }
        self.cur.params_end = self.scope.vars.len();
        let n = self.rng.range(2, 6);
        self.stmts(n);
        if let Some(ret) = &sig.ret {
            let value = self.return_value(ret);
            // a line starting with `(` would continue the previous line as a call
            if value.starts_with('(') {
                self.line(format!("return {value}"));
            } else {
                self.line(value);
            }
        }
        self.end_fn(&sig.header())
    }

    /// The value returned at the end of a function body, made of the parameters the function was given by link
    /// and globals where possible (every function returning a link has a parameter of that link type): a link into
    /// a local of the function that reaches the result is a compile error (D151).
    pub(super) fn return_value(&mut self, ret: &Ty) -> String {
        let sig = self.fns[self.cur.callable].clone();
        let params = self.cur.params_end;
        // only links the function was given (and globals) may be returned: hide the locals and the value parameters
        let locals = self.scope.vars.split_off(params);
        let hidden: Vec<usize> = (0..params)
            .filter(|i| sig.params.iter().any(|(n, t, _)| *n == self.scope.vars[*i].name && returned_link(t).is_none()))
            .collect();
        let values: Vec<_> = hidden.iter().rev().map(|i| (*i, self.scope.vars.remove(*i))).collect();
        let mut value = self.expr(ret, 0);
        if value.is_none() && returned_link(ret).is_none() {
            value = Some(self.ensure_expr(ret));
        }
        for (i, v) in values.into_iter().rev() {
            self.scope.vars.insert(i, v);
        }
        self.scope.vars.extend(locals);
        if let Some(v) = value {
            return v;
        }
        let link = returned_link(ret).expect("other values are constructed above");
        // the parameter of the returned link type (one that is never assigned)
        let unassigned = sig.params.iter().find(|(_, t, m)| *t == link && !m);
        let param = unassigned.or_else(|| sig.params.iter().find(|p| p.1 == link));
        match param {
            Some((name, ..)) if matches!(ret, Ty::Opt(_)) => format!("some({name})"),
            Some((name, ..)) => name.clone(),
            None => self.ensure_expr(ret),
        }
    }

    /// The body of `main`; it first runs the scenario functions: for each `(prefix, count)` of `runs`, the
    /// functions `<prefix>1..=<prefix><count>` (graphs `fg_run`, inserts `fl_run`, lendings `ld_run`, mirrors
    /// `fm_run`, payloads `pl_run`, structures `st_run`, counting `ct_run`, errors `er_run`, extremes `ex_run`).
    fn main_body(&mut self, runs: &[(&str, usize)]) -> Vec<String> {
        let callable = self.fns.len();
        self.begin_fn(FnCtx { callable, is_main: true, ..FnCtx::default() }, 0);
        self.line("mut i32 cs = 0");
        self.scope.declare("cs".to_string(), Ty::Int, true);
        for (prefix, count) in runs {
            for n in 1..=*count {
                self.line(format!("cs = (cs + {prefix}{n}()) % 1000"));
            }
        }
        let n = self.limits.statements.saturating_sub(self.emitted).max(6);
        self.limits.statements = self.emitted + n;
        self.stmts(n);
        self.line("io::println(f\"cs {cs}\")");
        self.line("0");
        self.end_fn("u8 main()")
    }

    fn begin_fn(&mut self, ctx: FnCtx, indent: usize) {
        self.cur = ctx;
        self.scope = Default::default();
        self.scope.push_scope();
        self.declare_globals();
        self.out.clear();
        self.indent = indent + 1;
    }

    fn end_fn(&mut self, header: &str) -> Vec<String> {
        let pad = "    ".repeat(self.indent - 1);
        let mut lines = vec![format!("{pad}{header} {{")];
        lines.append(&mut self.out);
        lines.push(format!("{pad}}}"));
        lines
    }

    /// An expression of type `ty` that always succeeds: if the scope has nothing suitable, a fresh local is
    /// declared to link to (whose frame may then end while the link lives on — a dynamic violation).
    pub(super) fn ensure_expr(&mut self, ty: &Ty) -> String {
        if let Some(v) = self.expr(ty, 0) {
            return v;
        }
        match ty {
            Ty::Opt(_) => "none".to_string(),
            Ty::Link(m, target) => {
                let name = self.fresh("x");
                let value = self.ensure_expr(target);
                self.line(format!("mut {target} {name} = {value}"));
                self.scope.declare(name.clone(), (**target).clone(), true);
                format!("{}{name}", if *m { "&mut " } else { "&" })
            }
            Ty::Int => "0".to_string(),
            _ => self.construct_any(ty),
        }
    }

    fn construct_any(&mut self, ty: &Ty) -> String {
        match ty {
            Ty::Owner(t) => format!("new {}", self.construct_any(t)),
            Ty::Buf(t) => format!("new [{t}]"),
            Ty::Struct(s) => {
                let fields: Vec<Ty> = self.structs[*s].fields.iter().map(|f| f.1.clone()).collect();
                let args: Vec<String> = fields.iter().map(|t| self.ensure_expr(t)).collect();
                format!("{}({})", struct_name(*s), args.join(", "))
            }
            Ty::Enum(e) => format!("{}::C", enum_name(*e)),
            _ => self.ensure_expr(ty),
        }
    }
}

/// The link type a function returning `ret` returns: `ret` itself or the link in an optional.
fn returned_link(ret: &Ty) -> Option<Ty> {
    match ret {
        Ty::Link(..) => Some(ret.clone()),
        Ty::Opt(t) if matches!(**t, Ty::Link(..)) => Some((**t).clone()),
        _ => None,
    }
}
