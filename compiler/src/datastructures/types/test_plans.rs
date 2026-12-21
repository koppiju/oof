//! What the test runner needs to know about a test beyond its signature (`@test(..)`, book: `items/functions.md`,
//! "Parameterized tests"): how it chooses the inputs, and which mutable globals are inputs too (`test::any()`).
//! The type checker fills it in; the inputs themselves are the parameters (with their preconditions) and these
//! globals (with their conditions).

use super::def::{DefId, ModuleId};

/// How the runner chooses the inputs of a test: the argument of `@test`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum TestMode {
    /// `@test`: every input if there are at most [`TestMode::AUTO_LIMIT`], otherwise the boundary values and a
    /// seeded sample, that many in all
    #[default]
    Auto,
    /// `@test(exhaustive)`: every input the conditions admit
    Exhaustive,
    /// `@test(sample = count, seed = seed)`: the boundary values and a sample of the seed, `count` in all (every
    /// input if there are at most `count`); without `seed`, the seed of [`TestMode::Auto`]
    Sample { count: u64, seed: Option<u64> },
}

impl TestMode {
    /// The number of cases of [`TestMode::Auto`] at most.
    pub const AUTO_LIMIT: u64 = 1024;
}

/// The plan of one test.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TestPlan {
    pub mode: TestMode,
    /// the mutable globals that are inputs (`g = test::any()`), in the order of the assignments, which is the order
    /// the test takes their values in
    pub globals: Vec<DefId>,
}

/// A system under test of a test (`@test(sut = ..)`, D-2026-12-21i): the test sees the private items of its module
/// as if they were public, and it tests the item and, for a type or module, what it contains.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SutTarget {
    /// a function, method or type
    Item(DefId),
    /// a module, with every item in it
    Module(ModuleId),
}
