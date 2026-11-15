//! Diagnostics of the definite-initialization analysis: uses of uninitialized or moved places and second
//! assignments to immutable variables. At most one error is reported per variable.

use std::collections::HashSet;

use super::dataflow::{Analysis, State};
use crate::datastructures::ir::mir::{
    Body, Callee, Local, Operand, Origin, Place, Projection, RETURN_PLACE, RtOpKind, StatementKind, Terminator,
    TerminatorKind,
};
use crate::datastructures::types::def::ModuleId;
use crate::utils::diag::Diag;

pub(super) struct UseChecker<'c, 't, 'a> {
    pub cx: &'c Analysis<'t, 'a>,
    pub body: &'c Body,
    pub module: ModuleId,
    /// variables an error has been reported for
    pub reported: HashSet<Local>,
    pub diags: Vec<Diag>,
}

impl UseChecker<'_, '_, '_> {
    /// Checks the places a statement reads and writes in state `s` (before the statement).
    pub fn statement(&mut self, s: &State, st: &StatementKind, origin: Origin) {
        match st {
            StatementKind::Assign(dest, rv) => {
                for p in rv.operands().into_iter().filter_map(|o| o.place()).chain(rv.place()) {
                    self.read(s, p, origin);
                }
                self.write(s, dest, origin);
            }
            StatementKind::Rt(op) => {
                if let RtOpKind::CheckBounds { index, len } = &op.kind {
                    for p in [index, len].into_iter().filter_map(|o| o.place()) {
                        self.read(s, p, origin);
                    }
                }
            }
            _ => {}
        }
    }

    /// Checks the operands a terminator reads.
    pub fn terminator(&mut self, s: &State, t: &Terminator) {
        let mut ops: Vec<&Operand> = Vec::new();
        match &t.kind {
            TerminatorKind::If { cond, .. } => ops.push(cond),
            TerminatorKind::Switch { value, .. } | TerminatorKind::PanicError { error: value, .. } => ops.push(value),
            TerminatorKind::Call { callee, args, .. } => {
                if let Callee::Indirect(o) = callee {
                    ops.push(o);
                }
                ops.extend(args.iter());
            }
            _ => {}
        }
        for p in ops.into_iter().filter_map(|o| o.place()) {
            self.read(s, p, t.origin);
        }
    }

    fn read(&mut self, s: &State, place: &Place, origin: Origin) {
        let Some((i, _)) = self.cx.paths.lookup(self.cx.tcx, &self.body.locals, place) else { return };
        if !self.cx.fully(i, s) {
            self.report(s, i, origin);
        }
    }

    fn write(&mut self, s: &State, dest: &Place, origin: Origin) {
        let cx = self.cx;
        let Some((i, exact)) = cx.paths.lookup(cx.tcx, &self.body.locals, dest) else { return };
        if !exact {
            // writing through a link / into an element reads the prefix
            if !cx.fully(i, s) {
                self.report(s, i, origin);
            }
            return;
        }
        // owners dereferenced on the way must hold a value
        let mut a = cx.paths.paths[i].parent;
        let mut child_proj = cx.paths.paths[i].proj.last().cloned();
        while let Some(p) = a {
            if child_proj == Some(Projection::Deref) && s.maybe_uninit(p) {
                self.report(s, p, origin);
                return;
            }
            child_proj = cx.paths.paths[p].proj.last().cloned();
            a = cx.paths.paths[p].parent;
        }
        // second initialization of an immutable variable
        let path = &cx.paths.paths[i];
        if path.proj.is_empty() {
            let decl = &self.body.locals[path.local.0 as usize];
            if decl.name.is_some()
                && !decl.mutable
                && !cx.is_arg(path.local)
                && s.maybe_init(i)
                && self.reported.insert(path.local)
            {
                let name = decl.name.clone().unwrap_or_default();
                self.diags.push(
                    Diag::error(self.module, origin.span, format!("cannot assign twice to immutable variable `{name}`"))
                        .label(self.module, decl.span, format!("`{name}` declared here"))
                        .note("declare the variable `mut` to assign it more than once"),
                );
            }
        }
    }

    /// Reports a use of the (not fully initialized) path `i`.
    fn report(&mut self, s: &State, i: usize, origin: Origin) {
        let cx = self.cx;
        let paths = &cx.paths.paths;
        // name the outermost uninitialized ancestor (`v` rather than `v.p` after `w := v`)
        let mut i = i;
        while let Some(p) = paths[i].parent {
            if !s.maybe_uninit(p) {
                break;
            }
            i = p;
        }
        let local = paths[i].local;
        let decl = &self.body.locals[local.0 as usize];
        if decl.name.is_none() || local == RETURN_PLACE || !self.reported.insert(local) {
            return;
        }
        let name = cx.tcx.place_desc(&self.body.locals, &cx.paths.place(i));
        // the state of the place and its ancestors
        let mut moved = cx.maybe_moved(i, s);
        let mut a = paths[i].parent;
        while let Some(p) = a {
            moved |= s.maybe_moved_own(p);
            a = paths[p].parent;
        }
        let partial = !s.maybe_uninit(i) && cx.maybe_moved(i, s);
        let msg = if partial {
            format!("use of partially moved value `{name}`")
        } else if moved {
            format!("use of moved value `{name}`")
        } else if cx.maybe_any(i, s) {
            format!("use of possibly uninitialized variable `{name}`")
        } else {
            format!("use of uninitialized variable `{name}`")
        };
        let mut d = Diag::error(self.module, origin.span, msg);
        if moved {
            d = d.note("the value was moved on some path before this point; assign it a new value before using it again");
        }
        d = d.label(self.module, decl.span, format!("`{}` declared here", decl.name.as_deref().unwrap_or("?")));
        self.diags.push(d);
    }
}
