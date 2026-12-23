//! Running code for inputs that the compiler chooses: the cases of parameterized tests (`oofc test`, `poof test`;
//! book: `items/functions.md`, "Parameterized tests") and the test runs of preconditions (`--report=panics`,
//! `passes::report::probe`). Both share the choice of inputs ([`domain`]: every input if there are few, otherwise
//! the boundary values and a seeded sample), the runner ([`runner`]: a process runs the inputs and reports each
//! outcome) and the bisection that narrows a failing input ([`shrink`]).
//!
//! [`run`] runs the tests of a program built for testing: a test without inputs once, in a process of its own, as
//! before parameterized tests existed; a parameterized test once per case ([`space`]), each case in a process of its
//! own that starts with the initial values of the globals. A failing case is shrunk and reported with the command
//! that reruns exactly it ([`case`]). A test also fails if an `ensure` in it is not proven.

pub(crate) mod case;
pub(crate) mod domain;
mod run;
pub(crate) mod runner;
pub(crate) mod shrink;
pub(crate) mod space;
pub(crate) mod sut;

pub use self::run::{DEFAULT_BUDGET, Selection, TestResult, run_selected, run_tests};
pub(crate) use self::run::parse_duration;
