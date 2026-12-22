//! Runtime operations of hybrid borrow checking (`RtOpKind`) and the failures of runtime checks.
//!
//! Unit 1 runs the checks that need no metadata (bounds `B`, measures `M`, assumptions `S`, unreachable code `N`)
//! as the runtime does. It does not keep link counts, views, ownership parents or locks yet: the operations that
//! record them stop the run as not supported. That makes the checks that only read them exact: until a link is
//! retained (which stops the run), every count is zero, so lifetime (`L`), relocation (`R`) and isolation (`T`)
//! checks pass; until a view is entered or a lock is taken, access (`A`) and deadlock (`D`) checks pass.

use super::Machine;
use crate::datastructures::ir::mir::{InstrId, RtOp, RtOpKind};
use crate::datastructures::span::Span;
use crate::interpreter::limits::{Run, Stop};
use crate::interpreter::values::Val;
use crate::utils::items;

impl<'a> Machine<'a> {
    /// Executes the runtime operation `op` at `span`.
    pub(crate) fn rt_op(&mut self, op: &RtOp, span: Span) -> Run<()> {
        if let Some(result) = &op.test {
            let passes = self.test_passes(&op.kind)?;
            return self.store_result(result, Val::bool(passes));
        }
        match &op.kind {
            RtOpKind::CheckBounds { index, len } => {
                let usize_ = Some(self.typed.common.usize);
                let (i, n) = (self.operand(index, usize_)?.bits(), self.operand(len, usize_)?.bits());
                if i >= n {
                    return Err(self.check_failed(op.id, &format!("index {i} out of range for length {n}"), span));
                }
                Ok(())
            }
            RtOpKind::CheckMeasure { new, old } => {
                let (now, before) = (self.operand(new, None)?.bits(), self.operand(old, None)?.bits());
                if now >= before {
                    let msg = format!("the measure did not decrease (from {before} to {now})");
                    return Err(self.check_failed(op.id, &msg, span));
                }
                Ok(())
            }
            RtOpKind::FailAssumption { text, .. } => {
                Err(self.check_failed(op.id, &format!("the assumed condition `{text}` does not hold"), span))
            }
            RtOpKind::FailUnreachable { reason } => {
                Err(self.check_failed(op.id, &RtOpKind::unreachable_message(reason.as_deref()), span))
            }
            // checks of metadata that is never recorded (see the module documentation)
            RtOpKind::CheckUnlinked { .. }
            | RtOpKind::CheckBufferUnlinked { .. }
            | RtOpKind::CheckIsolated { .. }
            | RtOpKind::CheckAccess { .. }
            | RtOpKind::CheckNoLocksHeld
            | RtOpKind::CheckLockOrder { .. } => Ok(()),
            kind => Err(self.unsupported(&format!("the runtime operation `{}` ({})", op.id, operation_name(kind)))),
        }
    }

    /// Whether the check of a memory predicate's test (`unlinked`, `unviewed`, `unlocked`, `owns`) would succeed.
    fn test_passes(&self, kind: &RtOpKind) -> Run<bool> {
        match kind {
            RtOpKind::CheckUnlinked { .. } | RtOpKind::CheckAccess { .. } | RtOpKind::CheckNoLocksHeld => Ok(true),
            kind => Err(self.unsupported(&format!("the test of {}", operation_name(kind)))),
        }
    }

    /// The failure of the runtime check `id` with `msg` at `span`, as `oofrt_fail` writes it.
    pub(crate) fn check_failed(&self, id: InstrId, msg: &str, span: Span) -> Stop {
        let item = items::item_path(self.program, id.item);
        let (file, line, col) = items::location(self.program, self.frame().module, span.lo);
        Stop::Panic(format!("panic: runtime check {id} in {item} failed: {msg}\n  at {file}:{line}:{col}\n"))
    }
}

/// What a runtime operation does, for the message of an unsupported one.
fn operation_name(kind: &RtOpKind) -> &'static str {
    match kind {
        RtOpKind::Retain { .. } | RtOpKind::Release { .. } | RtOpKind::Replace { .. } => "link counting",
        RtOpKind::Expose { .. } => "recording a link converted to a raw pointer",
        RtOpKind::EnterView { .. } | RtOpKind::ExitView { .. } => "a held view",
        RtOpKind::SetParent { .. } => "ownership parents",
        RtOpKind::CheckNotAncestor { .. } => "the ownership check",
        RtOpKind::AcquireLocks { .. } | RtOpKind::InnerMark { .. } | RtOpKind::InnerLock { .. } => "locks",
        RtOpKind::CheckDistinctLocks { .. } => "the distinct-locks check",
        _ => "a runtime check",
    }
}
