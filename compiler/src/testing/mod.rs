//! Running code for inputs that the compiler chooses: the test runs of preconditions (`--report=panics`,
//! `passes::report::probe`). The choice of inputs ([`domain`]: every input if there are few, otherwise the boundary
//! values and a seeded sample), the runner ([`runner`]: a process runs the inputs and reports each outcome) and the
//! bisection that narrows a failing input ([`shrink`]) do not depend on the report.

pub(crate) mod domain;
pub(crate) mod runner;
pub(crate) mod shrink;
