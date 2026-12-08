//! Error traces (D227, book: `errors.md#error-traces`): with them, every site where an error leaves a function
//! ([`ErrorExit`]: `oof::E`, `oof e`, `f()!`) records its number in the trace of the running thread (`oofrt.h`,
//! "error traces"). The sites are numbered in the order code generation meets them, and their locations go into
//! one table, `oofrt_traces`, which the runtime prints from. Without error traces no site is numbered and no table
//! is emitted: the generated code is the same as before traces existed.

use std::fmt::Write as _;

use super::{Cx, c_str};
use crate::datastructures::ir::mir::{ErrorExit, Origin};
use crate::datastructures::types::def::{DefId, ModuleId};
use crate::utils::items;

/// The error trace sites of the generated code.
#[derive(Debug, Default)]
pub(crate) struct TraceSites {
    /// whether the program records error traces (`--error-traces`)
    pub(crate) enabled: bool,
    /// the C initializers of the sites (`oofrt_trace_site`), indexed by their numbers
    sites: Vec<String>,
}

impl Cx<'_> {
    /// The C statement that records the exit `exit` of the error `error` (a C expression) at `origin` in the
    /// function `func` of `module`, with a leading space; empty without error traces.
    pub(super) fn trace_exit(
        &mut self,
        exit: ErrorExit,
        error: &str,
        func: DefId,
        module: ModuleId,
        origin: Origin,
    ) -> String {
        match self.trace_site(exit, func, module, origin) {
            Some((record, site)) => format!(" {record}({error}, {site});"),
            None => String::new(),
        }
    }

    /// The runtime function that records the exit `exit` at `origin` in the function `func` of `module`, and the
    /// number of the new trace site it records; `None` without error traces.
    pub(crate) fn trace_site(&mut self, exit: ErrorExit, func: DefId, module: ModuleId, origin: Origin) -> Option<(&'static str, u32)> {
        if !self.traces.enabled {
            return None;
        }
        let (file, line, col) = self.location(module, origin.span.lo);
        let (kind, record) = match exit {
            ErrorExit::Raise => ("OOFRT_TRACE_RAISE", "oofrt_trace_raise"),
            ErrorExit::Rethrow => ("OOFRT_TRACE_RETHROW", "oofrt_trace_pass"),
            ErrorExit::Forward => ("OOFRT_TRACE_FORWARD", "oofrt_trace_pass"),
            ErrorExit::Convert => ("OOFRT_TRACE_FORWARD", "oofrt_trace_convert"),
        };
        let item = items::item_path(self.program, func);
        let site = self.traces.sites.len() as u32;
        self.traces.sites.push(format!(
            "{{{}, {}, {line}, {col}, {kind}}}",
            c_str(file.as_bytes()),
            c_str(item.as_bytes())
        ));
        Some((record, site))
    }

    /// The table of the error trace sites, which tells the runtime that the program records traces; empty if it
    /// records none.
    pub(super) fn trace_table(&self) -> String {
        let sites = &self.traces.sites;
        if sites.is_empty() {
            return String::new();
        }
        let mut out = String::from("\n/* error trace sites */\nstatic const oofrt_trace_site oof_trace_sites[] = {\n");
        for site in sites {
            let _ = writeln!(out, "    {site},");
        }
        out.push_str("};\n");
        let _ = writeln!(out, "static const oofrt_trace_table oof_trace_table = {{oof_trace_sites, {}}};", sites.len());
        out.push_str("const oofrt_trace_table *oofrt_traces = &oof_trace_table;\n");
        out
    }
}
