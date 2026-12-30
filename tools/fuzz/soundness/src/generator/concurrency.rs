//! Concurrency: spawned blocks (`thread::spawn`, called contexts here), shared-mutable integers and the inner locks
//! of a shared value (D142).
//!
//! **Deterministic contexts.** The oracle compares outputs and failing checks between configurations, so a program
//! must behave the same on every run. A generated context therefore never runs at the same time as the code that
//! started it: the two sides hand over through a shared-mutable flag ([`SYNC_HELPERS`]). Either the context runs
//! first and the enclosing code waits for it before it goes on (the context is finished but not joined: its views
//! are still held), or the context waits until the enclosing code has run up to the join. Both orders are
//! generated. In the second one a relocation or destruction that the enclosing code wrongly got away with is used
//! by the context afterwards.
//!
//! What a context may use of the enclosing function is restricted by [`Scope::enter_context`]. A *quiet* context
//! only computes an integer from what it reads — the case in which the analysis keeps the regions of the variables
//! it uses closed.
//!
//! [`Scope::enter_context`]: super::scope::Scope::enter_context

use super::Gen;
use super::scope::Place;
use super::types::{SHARED, SLOT, Ty};

/// The import of programs with spawned blocks (`thread::spawn`, D232).
pub(super) const THREAD_IMPORT: &str = "use std.thread";

/// Helper items of programs with contexts: `fz_signal(&mut f)` sets a flag, `fz_wait(&mut f)` spins until it is set and
/// clears it; `fz_join(p)` joins a future passed to it (D149: the join of the caller's context is visible there).
pub const SYNC_HELPERS: &[&str] = &[
    "i32 fz_join(Future[i32] p) { p->join() }",
    "u0 fz_signal(&mut sync u1 f) { lock *f as mut s { s = true } }",
    "u0 fz_wait(&mut sync u1 f) {",
    "    mut waiting := true",
    "    while waiting {",
    "        lock *f as mut s {",
    "            waiting = !s",
    "            s = false",
    "        }",
    "    }",
    "}",
];

/// The items of programs with the shared value `fz_world`, whose parts are locked by inner locks (D142).
pub const WORLD_ITEMS: &[&str] = &[
    "struct FzCell(i32 n, [i32] xs)",
    "struct FzWorld([FzCell] cells, i32 epoch)",
    "sync FzWorld fz_world = FzWorld([FzCell(1, [1])], 0)",
];

/// The nesting limit of context blocks.
const MAX_CONTEXT_DEPTH: usize = 2;

impl Gen {
    /// `p := thread::spawn { .. }`, a few statements of the enclosing code while the context is not joined, and the join.
    pub(super) fn context_stmt(&mut self) -> bool {
        if self.cur.context_depth >= MAX_CONTEXT_DEPTH {
            return false;
        }
        let future = self.fresh("p");
        self.flags += 1;
        let flag = format!("fz_f{}", self.flags);
        let context_first = self.rng.chance(50);
        let result = self.context_result_type();

        let body_start = self.out.len();
        self.line(format!("{future} := thread::spawn {{"));
        self.context_body(&flag, context_first, &result);
        self.line("}");
        let used = self.names_used_since(body_start);

        if context_first {
            self.line(format!("fz_wait(&mut {flag})"));
        }
        // mostly keep away from what the context uses: a definite conflict is a compile error
        let careful = self.rng.chance(75);
        let visibility = self.scope.hide(if careful { &used } else { &[] });
        let outer = self.cur.clone();
        self.cur.no_exit = true;
        self.cur.break_floor = self.cur.loops;
        self.cur.fallible = false;
        let n = self.rng.below(4);
        self.stmts(n);
        self.shared_lock();
        self.cur = outer;
        self.scope.restore_visibility(&visibility);
        if !context_first {
            self.line(format!("fz_signal(&mut {flag})"));
        }
        self.join(&future, result);
        true
    }

    /// The type of a context's value: mostly an integer, sometimes an owner (which the join moves out).
    fn context_result_type(&mut self) -> Ty {
        if self.rng.chance(20) { Ty::owner(Ty::Struct(self.rng.below(self.structs.len()))) } else { Ty::Int }
    }

    /// The lines between `thread::spawn {` and its `}`.
    fn context_body(&mut self, flag: &str, context_first: bool, result: &Ty) {
        let quiet = self.rng.chance(35);
        let moved_in = if !quiet && self.rng.chance(25) { self.whole_value_to_move() } else { None };
        if let Some(p) = &moved_in {
            self.scope.moved(p);
        }
        let outer = self.cur.clone();
        let visibility = self.scope.enter_context();
        self.cur.context_depth += 1;
        self.cur.no_exit = true;
        self.cur.break_floor = self.cur.loops;
        self.cur.fallible = false;
        self.cur.is_main = false;
        self.indent += 1;

        if !context_first {
            self.line(format!("fz_wait(&mut {flag})"));
        }
        // the locals of the context die at the end of this block, before the other side goes on
        let value = self.fresh("r");
        self.block(&format!("{value} :="), "", |g| {
            let mark = g.scope.vars.len();
            if let Some(p) = moved_in {
                let name = g.fresh("x");
                g.line(format!("mut {name} := {}", p.text));
                g.scope.declare(name, p.ty, true);
            }
            if !quiet {
                let n = g.rng.range(1, 4);
                g.stmts(n);
                g.shared_lock();
            }
            // the value leaves the context: it must not link to the context's own variables (D151)
            let inner = g.scope.vars.split_off(mark);
            let v = g.fresh("v");
            let e = g.ensure_expr(result);
            let added = g.scope.vars.split_off(mark);
            g.scope.vars.extend(inner);
            g.scope.vars.extend(added);
            g.line(format!("{result} {v} = {e}"));
            g.line(v);
        });
        if self.globals.slot.is_some() {
            // the values in the thread's `@tls` variables would be destroyed when the thread ends, at any time
            self.line(format!("{SLOT} = none"));
        }
        if context_first {
            self.line(format!("fz_signal(&mut {flag})"));
        }
        self.line(value);

        self.indent -= 1;
        self.cur = outer;
        self.scope.restore_visibility(&visibility);
    }

    /// A whole variable whose value can be moved (into a context, where it must be isolated).
    fn whole_value_to_move(&mut self) -> Option<Place> {
        self.pick_place(|s, p| {
            p.path.is_empty()
                && p.tracked
                && !p.is_target
                && matches!(p.ty, Ty::Owner(_) | Ty::Struct(_) | Ty::Buf(_) | Ty::Enum(_))
                && s.movable(p)
        })
    }

    /// The names of the variables in scope that occur in the lines emitted since `start`.
    fn names_used_since(&self, start: usize) -> Vec<String> {
        let words: Vec<&str> = self.out[start..]
            .iter()
            .flat_map(|l| l.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')))
            .collect();
        self.scope.vars.iter().map(|v| &v.name).filter(|n| words.contains(&n.as_str())).cloned().collect()
    }

    /// Joins `future` and uses its value.
    fn join(&mut self, future: &str, result: Ty) {
        let joined = match result == Ty::Int && self.rng.chance(40) {
            true => format!("fz_join({future})"),
            false => format!("Future::join({future})"),
        };
        if result != Ty::Int {
            let name = self.fresh("x");
            let mutable = self.rng.chance(50);
            self.line(format!("{}{result} {name} = {joined}", if mutable { "mut " } else { "" }));
            self.scope.declare(name, result, mutable);
        } else if self.cur.is_main && self.scope.visible("cs") {
            self.line(format!("cs = (cs * 31 + {joined}) % 100003"));
        } else {
            let tag = self.fresh("t");
            self.line(format!("io::println(f\"{tag} {{{joined}}}\")"));
        }
    }

    /// `sync i32 x = K`: a shared-mutable local.
    pub(super) fn sync_let(&mut self) -> bool {
        let name = self.fresh("x");
        let k = self.rng.below(20);
        self.line(format!("sync i32 {name} = {k}"));
        self.scope.declare_shared(name, Ty::Sync, true);
        true
    }

    /// A `lock` block on a shared-mutable integer that adds to it or reads it. Nothing in the block can wait.
    ///
    /// The blocks on the global `fz_shared` (an `i64`) have the shapes that the compiler lowers to atomic accesses
    /// on a one-word global: an update `v += t` or `v = (v + t) % 1000`, a read that copies the value out of the
    /// block. The blocks on shared-mutable locals (`i32`, never atomic) may also print inside.
    pub(super) fn sync_lock(&mut self) -> bool {
        let Some(p) = self.pick_place(|_, p| p.ty == Ty::Sync) else { return false };
        self.lock_block(&p.text)
    }

    /// Sometimes a `lock` block on `fz_shared`, on both sides of a context (in it and in the enclosing code before
    /// the join): these blocks may run at the same time, so they are contended and become atomic accesses.
    fn shared_lock(&mut self) {
        if self.globals.shared && self.rng.chance(50) {
            self.lock_block(SHARED);
        }
    }

    /// A `lock` block on the shared-mutable integer `place` (see [`Self::sync_lock`]).
    fn lock_block(&mut self, place: &str) -> bool {
        let shared = place == SHARED;
        let (word, cast) = match shared {
            true => ("i64", " as i64"),
            false => ("i32", ""),
        };
        let v = self.fresh("v");
        // the blocks on `fz_shared` never print inside
        let shapes = if shared { 85 } else { 100 };
        match self.rng.below(shapes) {
            0..60 => {
                let Some(e) = self.expr(&Ty::Int, 1) else { return false };
                let t = self.fresh("t");
                self.line(format!("i32 {t} = ({e}) % 1000"));
                self.line(format!("lock {place} as mut {v} {{"));
                match self.rng.chance(50) {
                    true => self.line(format!("    {v} += {t}{cast}")),
                    false => self.line(format!("    {v} = ({v} + {t}{cast}) % 1000")),
                }
            }
            60..85 => {
                let (r, tag) = (self.fresh("r"), self.fresh("t"));
                self.line(format!("{word} {r} = lock {place} as {v} {{"));
                self.line(format!("    {v}"));
                self.line("}");
                self.line(format!("io::println(f\"{tag} {{{r}}}\")"));
                return true;
            }
            _ => {
                let tag = self.fresh("t");
                self.line(format!("lock {place} as {v} {{"));
                self.line(format!("    io::println(f\"{tag} {{{v}}}\")"));
            }
        }
        self.line("}");
        true
    }

    /// A `lock` block on `fz_world` with inner locks (D142): a frame whose inner locks write one cell, two cells
    /// together, the array of cells itself (a push) or the epoch, or a read lock whose inner lock reads a cell.
    /// `fz_world` only grows, so its first cell always exists.
    pub(super) fn inner_lock(&mut self) -> bool {
        let Some(e) = self.expr(&Ty::Int, 1) else { return false };
        let (t, w, cs, a, b, tag) =
            (self.fresh("t"), self.fresh("w"), self.fresh("cs"), self.fresh("c"), self.fresh("c"), self.fresh("t"));
        self.line(format!("i32 {t} = ({e}) % 1000"));
        let k = self.rng.below(4);
        let lines: Vec<String> = match self.rng.below(6) {
            0 => vec![
                format!("lock fz_world as frame {w} {{"),
                format!("    lock {w}.cells as frame {cs} {{"),
                format!("        lock {cs}[{k} % {cs}.len] as mut {a} {{"),
                format!("            {a}.n = ({a}.n + {t}) % 1000"),
                format!("            {a}.xs.push({t})"),
                "        }".into(),
                "    }".into(),
                "}".into(),
            ],
            1 => vec![
                format!("lock fz_world as frame {w} {{"),
                format!("    lock {w}.cells as mut {cs} {{ {cs}.push(FzCell({t}, [])) }}"),
                "}".into(),
            ],
            2 => vec![
                format!("lock fz_world as frame {w} {{"),
                format!("    lock {w}.cells as frame {cs} {{"),
                format!("        if {cs}.len > 1 {{"),
                format!("            lock {cs}[0] as mut {a}, {cs}[{cs}.len - 1] as {b} {{ {a}.n = ({a}.n + {b}.n) % 1000 }}"),
                "        }".into(),
                "    }".into(),
                "}".into(),
            ],
            3 => vec![
                format!("lock fz_world as frame {w} {{"),
                format!("    lock {w}.epoch as mut {a} {{ {a} = ({a} + {t}) % 1000 }}"),
                format!("    lock {w}.cells[0] as mut {b} {{ {b}.n = ({b}.n + 1) % 1000 }}"),
                "}".into(),
            ],
            4 => vec![
                format!("lock fz_world as {w} {{"),
                format!("    lock {w}.cells[0] as {a} {{ io::println(f\"{tag} {{{a}.n}} {{{a}.xs.len}}\") }}"),
                "}".into(),
            ],
            _ => vec![
                format!("lock fz_world as {w} {{"),
                format!("    io::println(f\"{tag} {{{w}.cells.len}} {{{w}.epoch}} {{{w}.cells[0].n}}\")"),
                "}".into(),
            ],
        };
        for l in lines {
            self.line(l);
        }
        true
    }
}
