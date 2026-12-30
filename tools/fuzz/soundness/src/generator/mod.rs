//! Generator of random, type-correct oof programs that stress hybrid borrow checking.
//!
//! Programs are built by construction from a small typed grammar: [`items`] declares structs (owner, link, buffer
//! and inline fields), an enum, an error enum, functions and methods; [`stmt`] and [`expr`] fill the bodies with
//! statements and expressions of the required types, consulting [`scope::Scope`] for the places in scope and their
//! static move state, so that the compiler's static rules (use after move, moves through immutable links, ...) are
//! respected; [`indexing`] adds reads with variable indices that may change through links, calls and destructors,
//! [`exchange`] `replace` and `swap`, [`concurrency`] context blocks and shared-mutable storage, [`tuples`]
//! tuples (D153), [`graphs`] graph and callback scenarios, [`inserts`] linked structures built by insert
//! functions and constructors, [`lending`] links lent by match arms and `lock` blocks to helpers (D193),
//! [`mirrors`] structures whose links can be mirrored, [`payloads`] links into enum payloads that leave their
//! match arm, [`destructors`] explicit and error-path destructors run by named calls, error exits and function
//! pointers, [`thread_locals`] links into the storage of `@tls` globals held over calls that grow it, [`frozen`]
//! destructors that change the ownership of storage a destruction may be walking, [`enclosing`] destructors that
//! change the storage enclosing the place they are overwritten in, and
//! [`structures`] intrusive lists and trees used through their operations, with rare writes that break their
//! invariants, [`counting`] the structures the counting rules are made for (intrusive lists, parent links, local
//! worklists, objects owned by locals), and [`errors`] chains of fallible functions whose errors are values (text,
//! structs, enums with payloads, union enums, linear handles, owners) forwarded, converted, caught and stored, and
//! [`extremes`] tests of values computed with constants at the limits of the integer types, around an operation with
//! a check.
//! Dynamic violations (dangling links, relocation while linked, ownership cycles, out-of-bounds indices, ...) are
//! *not* avoided: they are what the runtime checks have to catch.
//!
//! Every statement is printed on a line of its own and every block closes on a line of its own, which the
//! line-based [`crate::reduce`] relies on.

mod concurrency;
mod conditions;
mod counting;
mod destructors;
mod errors;
mod exchange;
mod extremes;
mod expr;
mod graphs;
mod indexing;
mod inserts;
mod items;
mod lending;
mod mirrors;
mod payloads;
mod scope;
mod script;
mod stmt;
mod enclosing;
mod frozen;
mod thread_locals;
mod structures;
mod tuples;
pub mod types;

pub use concurrency::SYNC_HELPERS;

use crate::rng::Rng;
use scope::Scope;
use types::{EnumDef, FnSig, Globals, StructDef, Ty};

/// Size knobs of the generated programs.
#[derive(Debug, Clone, Copy)]
pub struct Limits {
    /// maximum number of statements per program (approximate)
    pub statements: usize,
    /// maximum nesting depth of blocks
    pub block_depth: usize,
    /// the weight of context blocks among the statements that may nest
    pub context_weight: usize,
    /// no statement uses a `lock` block or shared-mutable storage (with a context weight of 0 the program is
    /// sequential: analyses that are off in programs with threads or locks see every program)
    pub sequential: bool,
    /// the percentage of programs with graph and callback scenarios ([`graphs`])
    pub graph_percent: usize,
    /// the percentage of programs with scenarios of insert functions and constructors ([`inserts`])
    pub insert_percent: usize,
    /// the percentage of programs with lending scenarios ([`lending`])
    pub lend_percent: usize,
    /// the percentage of programs with mirror scenarios ([`mirrors`])
    pub mirror_percent: usize,
    /// the percentage of programs with scenarios of links into enum payloads ([`payloads`])
    pub payload_percent: usize,
    /// the percentage of programs with destructor scenarios ([`destructors`])
    pub destructor_percent: usize,
    /// the percentage of programs with thread-local scenarios ([`thread_locals`])
    pub thread_local_percent: usize,
    /// the percentage of programs with frozen-storage scenarios ([`frozen`])
    pub frozen_percent: usize,
    /// the percentage of programs with enclosing-storage scenarios ([`enclosing`])
    pub enclosing_percent: usize,
    /// the percentage of programs with structure scenarios ([`structures`])
    pub structure_percent: usize,
    /// the percentage of the structure scenarios that work on structures with arrays of owners (an n-ary tree, a
    /// graph, a bag of mirrored pairs) instead of the lists and the search tree
    pub structure_array_percent: usize,
    /// the percentage of the structure scenarios that work on keyed structures (a scheduler with an observer link,
    /// a cache with an index of links) instead
    pub structure_keyed_percent: usize,
    /// the percentage of the keyed structure scenarios that work on the bucketed cache (a hash index of links) alone;
    /// the others work on a random set of the keyed structures
    pub structure_bucketed_percent: usize,
    /// percentage of the keyed structure scenarios on the graph with unique ids alone (checked before the bucketed
    /// cache)
    pub structure_unique_percent: usize,
    /// percentage of the keyed structure scenarios on the owning cache (buckets of owners, a recency list of links)
    /// alone (checked after the graph, before the bucketed cache)
    pub structure_owning_percent: usize,
    /// the percentage of the structure scenarios on lists and trees that also take objects out and put them back
    /// across calls
    pub structure_call_percent: usize,
    /// the percentage of programs with structure scenarios that declare `pub` functions which nothing calls and
    /// which would break an invariant
    pub structure_pub_percent: usize,
    /// the probability, in percent, that an operation of a structure scenario breaks an invariant
    pub structure_break_percent: usize,
    /// the percentage of programs with counting scenarios ([`counting`])
    pub count_percent: usize,
    /// the percentage of programs with error scenarios ([`errors`])
    pub error_percent: usize,
    /// the percentage of the error scenarios that lose a linear value, which the compiler must reject
    pub error_break_percent: usize,
    /// the percentage of programs with claims about values near the limits of the integer types ([`extremes`])
    pub extreme_percent: usize,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            statements: 36,
            block_depth: 3,
            context_weight: 5,
            sequential: false,
            graph_percent: 30,
            insert_percent: 30,
            lend_percent: 20,
            mirror_percent: 30,
            payload_percent: 20,
            destructor_percent: 20,
            thread_local_percent: 20,
            frozen_percent: 10,
            enclosing_percent: 10,
            structure_percent: 20,
            structure_array_percent: 40,
            structure_keyed_percent: 15,
            structure_bucketed_percent: 40,
            structure_unique_percent: 20,
            structure_owning_percent: 30,
            structure_call_percent: 30,
            structure_pub_percent: 10,
            structure_break_percent: 3,
            count_percent: 30,
            error_percent: 20,
            error_break_percent: 4,
            extreme_percent: 20,
        }
    }
}

/// Generates the program for `seed`.
pub fn generate(seed: u64, limits: Limits) -> String {
    Gen::new(seed, limits).program()
}

/// The function whose body is being generated.
#[derive(Debug, Clone, Default)]
struct FnCtx {
    /// functions `fns[..callable]` may be called (no recursion)
    callable: usize,
    ret: Option<Ty>,
    fallible: bool,
    is_main: bool,
    /// nesting of loops in this function (for `break`/`continue`)
    loops: usize,
    /// nesting of blocks in this function
    blocks: usize,
    /// nesting of context blocks around the code being generated
    context_depth: usize,
    /// the code cannot leave the function: it runs in a context block, or between the start of a context and its
    /// join (a future must be consumed on every path)
    no_exit: bool,
    /// `break`/`continue` are possible in loops nested deeper than this (the others lie outside of the context
    /// block, or would skip the join of a future)
    break_floor: usize,
    /// the number of variables in scope before the body: the globals and the parameters
    params_end: usize,
}

struct Gen {
    /// the seed of the program (scenarios with a random stream of their own derive it from the seed)
    seed: u64,
    rng: Rng,
    limits: Limits,
    structs: Vec<StructDef>,
    enums: Vec<EnumDef>,
    globals: Globals,
    /// number of hand-over flags of contexts declared so far (`fz_f1`, ...)
    flags: usize,
    fns: Vec<FnSig>,
    scope: Scope,
    cur: FnCtx,
    /// lines of the body being generated
    out: Vec<String>,
    indent: usize,
    /// counter for fresh names and print tags
    fresh: usize,
    /// statements emitted so far
    emitted: usize,
}

impl Gen {
    fn new(seed: u64, limits: Limits) -> Gen {
        Gen {
            seed,
            rng: Rng::new(seed),
            limits,
            structs: Vec::new(),
            enums: Vec::new(),
            globals: Globals::default(),
            flags: 0,
            fns: Vec::new(),
            scope: Scope::default(),
            cur: FnCtx::default(),
            out: Vec::new(),
            indent: 0,
            fresh: 0,
            emitted: 0,
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        self.fresh += 1;
        format!("{prefix}{}", self.fresh)
    }

    fn line(&mut self, text: impl AsRef<str>) {
        self.out.push(format!("{}{}", "    ".repeat(self.indent), text.as_ref()));
    }

    /// Enters a nested block (one level deeper, new scope) without emitting anything.
    fn enter(&mut self) {
        self.indent += 1;
        self.cur.blocks += 1;
        self.scope.push_scope();
    }

    /// Leaves the block entered last; returns the move state at its end (before its scope is popped).
    fn leave(&mut self) -> scope::MoveSnapshot {
        let end = self.scope.snapshot();
        self.scope.pop_scope();
        self.cur.blocks -= 1;
        self.indent -= 1;
        end
    }

    /// Emits `header {`, runs `body` in a nested block, and closes it with `}footer`. Returns the move state at the
    /// end of the block.
    fn block(&mut self, header: &str, footer: &str, body: impl FnOnce(&mut Gen)) -> scope::MoveSnapshot {
        self.line(if header.is_empty() { "{".to_string() } else { format!("{header} {{") });
        self.enter();
        body(self);
        let end = self.leave();
        self.line(format!("}}{footer}"));
        end
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use oof::datastructures::instrumentation::HbcMode;
    use oof::driver::{Options, compile};

    #[test]
    fn generation_is_deterministic() {
        assert_eq!(generate(7, Limits::default()), generate(7, Limits::default()));
        assert_ne!(generate(7, Limits::default()), generate(8, Limits::default()));
    }

    #[test]
    fn blocks_are_balanced_line_by_line() {
        for seed in 0..50 {
            let program = generate(seed, Limits::default());
            let mut depth = 0i32;
            for line in program.lines() {
                if line.trim_start().starts_with('}') {
                    depth -= 1;
                }
                if line.trim_end().ends_with('{') {
                    depth += 1;
                }
                assert!(depth >= 0, "seed {seed}: unbalanced at `{line}`");
            }
            assert_eq!(depth, 0, "seed {seed}");
        }
    }

    /// Every construct the generator knows shows up in a small sample of programs.
    #[test]
    fn constructs_are_generated() {
        let sample: String = (0..200).map(|seed| generate(seed, Limits::default())).collect();
        for construct in [
            ":= thread::spawn {",
            "fz_wait(&mut fz_f",
            "fz_signal(&mut fz_f",
            "= replace(&mut ",
            "swap(&mut ",
            "fz_relink0(&mut x",
            "sync i32 x",
            "lock fz_shared as ",
            "= lock fz_shared as ",
            "lock fz_world as frame ",
            "lock fz_world as ",
            "fz_slot = ",
            "&FZ_K",
            "::D(",
            ":= [&",
            "fz_quot(",
            "fz_pick(",
            "fz_pair(&mut ",
            "for &mut (",
            "fg_attach(&mut *ys[",
            "fg_join(&mut *xs[",
            "(&mut xs, ",
            "fg_each(&mut xs, ",
            "(unsafe &*(&",
            "fl_link_first(&mut ",
            "fl_move_first(&mut ",
            ":= fl_make(",
            "= fl_pick(&mut ",
            "fl_found(&mut ",
            "= pl_val(&mut t)",
            "if some(h1) = pl_many(&mut t) {",
            "pl_child(&mut t, ",
            "pl_opt(&mut o)",
            "->finish()!",
            ":= dt_pick(x + ",
            "DtPlain::drop(",
            ":= tl_first()",
            "= tl_map.get(&",
            "tl_pick(cs + ",
            ":= TlNoisy(",
            ".push_back(",
            "t.rotate_at(",
            ".bk_",
            "ct_push_back(&mut l",
            "ct_keys3(&mut l",
            "ct_take_relink(&mut l",
            "ct_bfs(&*gs[",
            "ct_local_node(&mut *bs[",
            "cs = (cs + er_run1()) % 1000",
        ] {
            assert!(sample.contains(construct), "no `{construct}` in the sample");
        }
    }

    /// The generator aims at type-correct programs: nearly all must pass the front end and the analysis. The
    /// breakers of the [`payloads`] scenarios are probes of the frozen-variant duty: the compiler rejects them on
    /// purpose while a link into the payload may still be used, so those rejections do not count. The programs have
    /// no breakers of the [`errors`] scenarios, which the compiler always rejects (tested there).
    #[test]
    fn programs_type_check() {
        let dir = std::env::temp_dir().join(format!("oof-fuzz-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("program.oof");
        let total = 100;
        let limits = Limits { error_break_percent: 0, ..Limits::default() };
        let mut rejected = Vec::new();
        for seed in 0..total {
            std::fs::write(&file, generate(seed, limits)).unwrap();
            // full instrumentation: the optimized analysis may legitimately refute a check
            if let Err(errs) = compile(&file, None, Options { hbc: HbcMode::Full, ..Options::default() })
                && !errs[0].contains("may change the variant of an enum while")
            {
                rejected.push(format!("seed {seed}: {}", errs[0]));
            }
        }
        std::fs::remove_dir_all(&dir).unwrap();
        assert!(
            rejected.len() * 10 <= total as usize,
            "{} of {total} rejected:\n{}",
            rejected.len(),
            rejected.join("\n")
        );
    }
}
