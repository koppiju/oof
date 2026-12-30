//! Statements: declarations, assignments (overwrites), buffer operations, calls, control flow, `lock` blocks,
//! `match`, early exits and failures. The statements of [`super::exchange`], [`super::concurrency`],
//! [`super::conditions`] and [`super::tuples`] are chosen here too.

use super::Gen;
use super::scope::{Place, Scope};
use super::types::{Ty, enum_name};

/// The kinds of statements, chosen by weight.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Let,
    Assign,
    StoreLink,
    Update,
    Print,
    Push,
    Grow,
    Pop,
    Guard,
    Call,
    If,
    While,
    For,
    Elements,
    Block,
    IfLet,
    Lock,
    Match,
    Return,
    Fail,
    Break,
    Discard,
    Assume,
    IndexedRead,
    LinkArray,
    Replace,
    Swap,
    Relink,
    Context,
    SyncLet,
    SyncLock,
    InnerLock,
    Conditioned,
    Tupled,
    CompareAddresses,
}

impl Gen {
    /// Up to `n` statements (fewer once the program's statement budget is used up).
    pub(super) fn stmts(&mut self, n: usize) {
        for _ in 0..n {
            if self.emitted >= self.limits.statements {
                return;
            }
            self.stmt();
        }
    }

    fn stmt(&mut self) {
        use Kind::*;
        let nest = self.cur.blocks < self.limits.block_depth;
        let in_loop = self.cur.loops > self.cur.break_floor;
        let may_exit = !self.cur.no_exit;
        let table: [(Kind, usize); 35] = [
            (Let, 26),
            (Assign, 16),
            (StoreLink, 8),
            (Update, 4),
            (Print, 8),
            (Push, 7),
            (Grow, if nest { 3 } else { 0 }),
            (Pop, 4),
            (Guard, if nest { 6 } else { 0 }),
            (Call, 10),
            (If, if nest { 6 } else { 0 }),
            (While, if nest { 3 } else { 0 }),
            (For, if nest { 3 } else { 0 }),
            (Elements, if nest { 4 } else { 0 }),
            (Block, if nest { 3 } else { 0 }),
            (IfLet, if nest { 7 } else { 0 }),
            (Lock, if nest && !self.limits.sequential { 3 } else { 0 }),
            (Match, if nest { 6 } else { 0 }),
            (Return, if self.cur.blocks > 0 && may_exit { 1 } else { 0 }),
            (Fail, if self.cur.fallible { 3 } else { 0 }),
            (Break, if in_loop { 2 } else { 0 }),
            (Discard, 4),
            (Assume, 2),
            (IndexedRead, if nest { 5 } else { 0 }),
            (LinkArray, 3),
            (Replace, 6),
            (Swap, 6),
            (Relink, 8),
            (Context, if nest { self.limits.context_weight } else { 0 }),
            (SyncLet, if self.limits.sequential { 0 } else { 1 }),
            (SyncLock, if self.limits.sequential { 0 } else { 4 }),
            (InnerLock, if self.globals.world { 5 } else { 0 }),
            (Conditioned, if nest { 5 } else { 0 }),
            (Tupled, 5),
            (CompareAddresses, 3),
        ];
        let mut weights: Vec<usize> = table.iter().map(|t| t.1).collect();
        while let Some(i) = self.rng.weighted(&weights) {
            weights[i] = 0;
            let start = self.out.len();
            let ok = match table[i].0 {
                Let => self.let_stmt(),
                Assign => self.assign(),
                StoreLink => self.store_link(),
                Update => self.update(),
                Print => self.print(),
                Push => self.push(),
                Grow => self.grow(),
                Pop => self.pop(),
                Guard => self.guard(),
                Call => self.call_stmt(),
                If => self.if_stmt(),
                While => self.while_stmt(),
                For => self.for_stmt(),
                Elements => self.elements_stmt(),
                Block => self.block_stmt(),
                IfLet => self.if_let(),
                Lock => self.lock(),
                Match => self.match_stmt(),
                Return => self.early_return(),
                Fail => self.fail(),
                Break => self.break_stmt(),
                Discard => self.discard(),
                Assume => self.assume(),
                IndexedRead => self.indexed_read(),
                LinkArray => self.link_array(),
                Replace => self.replace(),
                Swap => self.swap(),
                Relink => self.relink(),
                Context => self.context_stmt(),
                SyncLet => self.sync_let(),
                SyncLock => self.sync_lock(),
                InnerLock => self.inner_lock(),
                Conditioned => self.conditioned(),
                Tupled => self.tupled(),
                CompareAddresses => self.compare_addresses(),
            };
            if ok {
                self.emitted += 1;
                return;
            }
            debug_assert_eq!(self.out.len(), start, "failed statements emit nothing");
        }
    }

    /// A type for a new local, biased towards what the scope can provide.
    pub(super) fn local_type(&mut self) -> Ty {
        let s = Ty::Struct(self.rng.below(self.structs.len()));
        let m = self.rng.chance(50);
        let choices = [
            (Ty::Int, 10),
            (Ty::owner(s.clone()), 20),
            (Ty::opt(Ty::owner(s.clone())), 8),
            (Ty::link(m, s.clone()), 18),
            (Ty::opt(Ty::link(m, s.clone())), 7),
            (Ty::link(m, Ty::Int), 6),
            (Ty::buf(self.rng.pick(&[Ty::Int, Ty::owner(s.clone()), Ty::link(false, s.clone())]).clone()), 8),
            (Ty::slice(m, Ty::Int), 4),
            (s.clone(), 10),
            (Ty::link(m, Ty::opt(Ty::owner(s.clone()))), 3),
        ];
        let mut weights: Vec<usize> = choices.iter().map(|c| c.1).collect();
        if !self.enums.is_empty() {
            weights.push(10);
        }
        match self.rng.weighted(&weights) {
            Some(i) if i < choices.len() => choices[i].0.clone(),
            _ => Ty::Enum(0),
        }
    }

    fn let_stmt(&mut self) -> bool {
        let ty = self.local_type();
        let Some(value) = self.expr(&ty, 0) else { return false };
        let mutable = self.rng.chance(60);
        let name = self.fresh("x");
        self.line(format!("{}{ty} {name} = {value}", if mutable { "mut " } else { "" }));
        self.scope.declare(name, ty, mutable);
        true
    }

    /// Overwrites a place (destroying its old value) — the main source of lifetime checks.
    fn assign(&mut self) -> bool {
        let Some(p) = self.pick_place(|s, p| s.assignable(p) && !(p.is_target && p.ty.struct_behind().is_none()))
        else {
            return false;
        };
        let Some(value) = self.expr(&p.ty, 0) else { return false };
        if !self.scope.assignable(&p) {
            // the right-hand side moved (a part of) the destination's container
            return false;
        }
        self.line(format!("{} = {value}", p.text));
        self.scope.assigned(&p);
        true
    }

    /// Stores a link to a place (often a local, a field or an element) into an optional link field — typically of
    /// a heap object, where it may outlive its target.
    fn store_link(&mut self) -> bool {
        let Some(dest) = self.pick_place(|s, p| {
            s.assignable(p)
                && matches!(&p.ty, Ty::Opt(t) if matches!(**t, Ty::Link(..)))
                && p.path.len() + usize::from(!p.tracked) > 0
        }) else {
            return false;
        };
        let Ty::Opt(link) = &dest.ty else { unreachable!() };
        let Ty::Link(m, target) = &**link else { unreachable!() };
        let (m, target) = (*m, (**target).clone());
        let Some(src) = self.pick_place(|s, p| p.ty == target && s.readable(p) && (p.mutable || !m)) else {
            return false;
        };
        let amp = if m { "&mut " } else { "&" };
        self.line(format!("{} = some({amp}{})", dest.text, src.text));
        true
    }

    /// `if &p as #S == &q as #S { .. }`: links converted to raw pointers that are only compared (D163).
    fn compare_addresses(&mut self) -> bool {
        let Some(p) = self.pick_place(|s, p| matches!(p.ty, Ty::Struct(_)) && s.readable(p)) else { return false };
        let q = self.pick_place(|s, q| q.ty == p.ty && s.readable(q)).unwrap_or_else(|| p.clone());
        let tag = self.fresh("t");
        let ty = &p.ty;
        self.line(format!("if &{} as #{ty} == &{} as #{ty} {{ io::println(\"{tag} same\") }}", p.text, q.text));
        true
    }

    /// `a := [&p, &q]`: links held in a fixed-size array local, and a read through one of them.
    fn link_array(&mut self) -> bool {
        let Some(p) = self.pick_place(|s, p| matches!(p.ty, Ty::Struct(_)) && s.readable(p)) else { return false };
        let q = self.pick_place(|s, q| q.ty == p.ty && s.readable(q)).unwrap_or_else(|| p.clone());
        let (a, tag) = (self.fresh("a"), self.fresh("t"));
        let k = self.rng.below(2);
        self.line(format!("{a} := [&{}, &{}]", p.text, q.text));
        self.line(format!("io::println(f\"{tag} {{{a}[{k}].v}}\")"));
        true
    }

    fn update(&mut self) -> bool {
        let Some(p) = self.pick_place(|s, p| p.ty == Ty::Int && s.assignable(p) && s.readable(p)) else {
            return false;
        };
        let Some(e) = self.expr(&Ty::Int, 1) else { return false };
        self.line(format!("{} = ({} + {e}) % 1000", p.text, p.text));
        true
    }

    fn print(&mut self) -> bool {
        let Some(e) = self.expr(&Ty::Int, 0) else { return false };
        let tag = self.fresh("t");
        if self.cur.is_main && self.scope.visible("cs") && self.rng.chance(50) {
            self.line(format!("cs = (cs * 31 + {e}) % 100003"));
        } else {
            self.line(format!("io::println(f\"{tag} {{{e}}}\")"));
        }
        true
    }

    fn buffer(&mut self) -> Option<(Place, Ty)> {
        let p = self.pick_place(|s, p| matches!(p.ty, Ty::Buf(_)) && p.mutable && s.readable(p))?;
        let Ty::Buf(elem) = &p.ty else { unreachable!() };
        let elem = (**elem).clone();
        Some((p, elem))
    }

    fn push(&mut self) -> bool {
        let Some((b, elem)) = self.buffer() else { return false };
        let Some(v) = self.expr(&elem, 0) else { return false };
        if !self.scope.readable(&b) {
            return false;
        }
        self.line(format!("{}.push({v})", b.access));
        true
    }

    /// Pushes enough elements to relocate a buffer's storage.
    fn grow(&mut self) -> bool {
        let Some((b, elem)) = self.buffer() else { return false };
        let n = self.rng.range(4, 40);
        let i = self.fresh("i");
        self.scope.loop_depth += 1;
        let value = self.expr(&elem, 1);
        self.scope.loop_depth -= 1;
        let Some(value) = value else { return false };
        self.line(format!("for {i} in 0..{n} {{"));
        self.line(format!("    {}.push({value})", b.access));
        self.line("}");
        true
    }

    fn pop(&mut self) -> bool {
        let Some((b, elem)) = self.buffer() else { return false };
        if self.rng.chance(40) {
            self.line(format!("discard {}.pop()", b.access));
            return true;
        }
        let x = self.fresh("x");
        let mutable = self.rng.chance(40);
        let header = format!("if some({}{x}) = {}.pop()", if mutable { "mut " } else { "" }, b.access);
        self.conditional(&header, |g| {
            g.scope.declare(x, elem, mutable);
            let n = g.rng.range(1, 3);
            g.stmts(n);
        });
        true
    }

    /// `if b.len > K { .. }`: the body may access element `K`.
    fn guard(&mut self) -> bool {
        let Some(b) = self.pick_place(|s, p| matches!(p.ty, Ty::Buf(_) | Ty::Slice(..)) && s.readable(p)) else {
            return false;
        };
        let k = self.rng.below(3);
        let header = format!("if {}.len > {k}", b.access);
        self.conditional(&header, |g| {
            g.scope.push_guard(b.access.clone(), k);
            let n = g.rng.range(1, 3);
            g.stmts(n);
            g.scope.pop_guard();
        });
        true
    }

    fn call_stmt(&mut self) -> bool {
        if self.cur.callable == 0 {
            return false;
        }
        let f = self.rng.below(self.cur.callable);
        let Some(call) = self.call(f, 0) else { return false };
        match self.fns[f].ret.clone() {
            // a `catch` gets its expected type from a declaration (`discard (f() catch { none })` is a known
            // code generation bug, see findings/001)
            Some(t) if call.caught => {
                let name = self.fresh("x");
                self.line(format!("{t} {name} = {}", call.text));
                self.scope.declare(name, t, false);
            }
            Some(_) => self.line(format!("discard {}", call.expr())),
            None => self.line(call.text),
        }
        true
    }

    /// A block that may or may not run: the moves in it count as possible moves afterwards.
    pub(super) fn conditional(&mut self, header: &str, body: impl FnOnce(&mut Gen)) {
        let before = self.scope.snapshot();
        let after = self.block(header, "", body);
        self.scope.restore(&before);
        self.scope.merge(&after);
    }

    fn if_stmt(&mut self) -> bool {
        let Some(cond) = self.expr(&Ty::Bool, 0) else { return false };
        let before = self.scope.snapshot();
        self.line(format!("if {cond} {{"));
        self.branch();
        let then_end = self.leave();
        self.scope.restore(&before);
        if self.rng.chance(50) {
            self.line("} else {");
            self.branch();
            let else_end = self.leave();
            self.scope.restore(&else_end);
        }
        self.scope.merge(&then_end);
        self.line("}");
        true
    }

    /// Enters a block and fills it with a few statements (the caller leaves it).
    fn branch(&mut self) {
        self.enter();
        let n = self.rng.range(1, 3);
        self.stmts(n);
    }

    fn loop_body(&mut self, header: &str, prologue: Option<String>) {
        self.scope.loop_depth += 1;
        self.cur.loops += 1;
        self.conditional(header, |g| {
            if let Some(p) = prologue {
                g.line(p);
            }
            let n = g.rng.range(1, 4);
            g.stmts(n);
        });
        self.cur.loops -= 1;
        self.scope.loop_depth -= 1;
    }

    fn while_stmt(&mut self) -> bool {
        let w = self.fresh("w");
        let n = self.rng.range(1, 5);
        self.line(format!("mut i32 {w} = 0"));
        self.loop_body(&format!("while {w} < {n}"), Some(format!("{w} += 1")));
        true
    }

    fn for_stmt(&mut self) -> bool {
        let i = self.fresh("i");
        let n = self.rng.range(1, 5);
        self.loop_body(&format!("for {i} in 0..{n}"), None);
        true
    }

    /// `for x in b` over a growable array: consuming it (move elements, the array is moved-out afterwards), copying
    /// its copy elements, or linking to them (`for &x in b`, `for &mut x in b`). The body may leave a consuming
    /// loop early, which destroys the elements not reached (D94).
    fn elements_stmt(&mut self) -> bool {
        let Some(b) = self.pick_place(|s, p| matches!(p.ty, Ty::Buf(_)) && s.readable(p)) else { return false };
        let Ty::Buf(elem) = &b.ty else { unreachable!() };
        let elem = (**elem).clone();
        let consuming = !elem.is_copy() && b.tracked && self.scope.movable(&b) && self.rng.chance(60);
        // links to links or owners are not generated (the expressions would need explicit dereferences)
        let linkable = !matches!(elem, Ty::Link(..) | Ty::Owner(_));
        if !consuming && !elem.is_copy() && !linkable {
            return false;
        }
        let by_value = consuming || (elem.is_copy() && (!linkable || self.rng.chance(50)));
        let mutable = !by_value && b.mutable && self.rng.chance(40);
        let (binder, ty) = match (by_value, mutable) {
            (true, _) => ("", elem),
            (false, false) => ("&", Ty::link(false, elem)),
            (false, true) => ("&mut ", Ty::link(true, elem)),
        };
        if consuming {
            self.scope.moved(&b);
        }
        let x = self.fresh("x");
        self.scope.loop_depth += 1;
        self.cur.loops += 1;
        self.conditional(&format!("for {binder}{x} in {}", b.text), |g| {
            match by_value {
                true => g.scope.declare(x, ty, false),
                false => g.scope.declare_binding(x, ty, false),
            }
            let n = g.rng.range(1, 4);
            g.stmts(n);
        });
        self.cur.loops -= 1;
        self.scope.loop_depth -= 1;
        true
    }

    fn block_stmt(&mut self) -> bool {
        self.block("", "", |g| {
            let n = g.rng.range(1, 4);
            g.stmts(n);
        });
        true
    }

    /// `if some(x) = place`: by value (taking an owner out of a mutable optional place) or as a link.
    fn if_let(&mut self) -> bool {
        let Some(p) = self.pick_place(|s, p| matches!(p.ty, Ty::Opt(_)) && s.readable(p)) else { return false };
        let Ty::Opt(inner) = &p.ty else { unreachable!() };
        let x = self.fresh("x");
        let (header, ty, mutable) = match &**inner {
            Ty::Owner(t) if self.scope.movable(&p) && self.rng.chance(40) => {
                let mutable = self.rng.chance(50);
                let m = if mutable { "mut " } else { "" };
                (format!("if some({m}{x}) = {}", p.text), Ty::Owner(t.clone()), mutable)
            }
            Ty::Owner(t) => {
                let m = p.mutable && self.rng.chance(50);
                let amp = if m { "&mut " } else { "&" };
                (format!("if some({x}) = {amp}{}", p.text), Ty::link(m, (**t).clone()), false)
            }
            link => (format!("if some({x}) = {}", p.text), link.clone(), false),
        };
        self.conditional(&header, |g| {
            g.scope.declare(x, ty, mutable);
            let n = g.rng.range(1, 3);
            g.stmts(n);
        });
        true
    }

    /// `lock place as [mut] v { .. }`: a held view; accesses to the place other than through `v` conflict.
    fn lock(&mut self) -> bool {
        let Some(p) = self.pick_place(|s, p| matches!(p.ty, Ty::Struct(_)) && s.readable(p)) else { return false };
        let m = p.mutable && self.rng.chance(60);
        let v = self.fresh("v");
        let header = format!("lock {} as {}{v}", p.text, if m { "mut " } else { "" });
        self.conditional(&header, |g| {
            g.scope.declare_binding(v, p.ty.clone(), m);
            if p.tracked {
                g.scope.locked.push((p.var, p.path.clone()));
            }
            let n = g.rng.range(1, 3);
            g.stmts(n);
            if p.tracked {
                g.scope.locked.pop();
            }
        });
        true
    }

    /// `match` on an enum: by value (consuming a tracked place) or on the target of a link (binding links).
    fn match_stmt(&mut self) -> bool {
        let Some(p) = self.pick_place(|s, p| {
            matches!(p.ty, Ty::Enum(_)) && ((p.is_target && !p.tracked && s.readable(p)) || (p.tracked && s.movable(p)))
        }) else {
            return false;
        };
        let Ty::Enum(e) = p.ty else { unreachable!() };
        let owned = Ty::Struct(self.enums[e].owned);
        let payload = if p.tracked {
            self.scope.moved(&p);
            Ty::owner(owned)
        } else {
            Ty::link(p.mutable, owned)
        };
        let name = enum_name(e);
        self.line(format!("match {} {{", p.text));
        self.indent += 1;
        let before = self.scope.snapshot();
        let mut ends = Vec::new();
        let mut arms = vec![
            (format!("{name}::A"), Some(Ty::Int)),
            (format!("{name}::B"), Some(payload)),
            (format!("{name}::C"), None),
        ];
        if let Some(linked) = self.enums[e].linked {
            arms.push((format!("{name}::D"), Some(Ty::link(false, Ty::Struct(linked)))));
        }
        for (pat, binding) in arms {
            self.scope.restore(&before);
            let x = self.fresh("x");
            let header = match &binding {
                Some(_) => format!("{pat}({x}) =>"),
                None => format!("{pat} =>"),
            };
            let end = self.block(&header, ",", |g| {
                if let Some(t) = binding {
                    g.scope.declare(x, t, false);
                }
                let n = g.rng.range(0, 2);
                g.stmts(n);
            });
            ends.push(end);
        }
        self.scope.restore(&before);
        for end in &ends {
            self.scope.merge(end);
        }
        self.indent -= 1;
        self.line("}");
        true
    }

    fn early_return(&mut self) -> bool {
        let value = if self.cur.is_main {
            Some("0".to_string())
        } else {
            self.cur.ret.clone().map(|t| self.return_value(&t))
        };
        let Some(cond) = self.expr(&Ty::Bool, 0) else { return false };
        let ret = value.map_or("return".to_string(), |v| format!("return {v}"));
        self.line(format!("if {cond} {{ {ret} }}"));
        true
    }

    fn fail(&mut self) -> bool {
        let Some(cond) = self.expr(&Ty::Bool, 0) else { return false };
        let err = if self.rng.chance(50) { "BAD" } else { "WORSE" };
        self.line(format!("if {cond} {{ oof::{err} }}"));
        true
    }

    fn break_stmt(&mut self) -> bool {
        let Some(cond) = self.expr(&Ty::Bool, 0) else { return false };
        let kw = if self.rng.chance(50) { "break" } else { "continue" };
        self.line(format!("if {cond} {{ {kw} }}"));
        true
    }

    /// `discard value`: destroys a moved value right away.
    /// `assume unlinked(p)`, `assume unviewed(p)` or `assume unlocked` (D104): a runtime test that panics if it fails
    /// (in both modes), and a fact for the optimized analysis afterwards; one that the analysis proves is a warning.
    fn assume(&mut self) -> bool {
        if self.rng.chance(20) {
            self.line("assume unlocked");
            return true;
        }
        // shared-mutable storage can only be named inside a `lock` block
        let asked = |s: &Scope, p: &Place| !p.ty.is_copy() && !matches!(p.ty, Ty::Sync) && s.readable(p);
        let Some(p) = self.pick_place(asked) else { return false };
        let predicate = if self.rng.chance(70) { "unlinked" } else { "unviewed" };
        self.line(format!("assume {predicate}({})", p.text));
        true
    }

    fn discard(&mut self) -> bool {
        let Some(p) = self.pick_place(|s, p| !p.ty.is_copy() && s.movable(p)) else { return false };
        self.scope.moved(&p);
        self.line(format!("discard {}", p.text));
        true
    }
}
