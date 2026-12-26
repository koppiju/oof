//! A run that an analysis follows step by step ([`Follower`]): the calls that tell it where the run is, and the
//! memory as it may read it.

use super::Machine;
use crate::datastructures::followed_run::{Follower, RealHeap};
use crate::datastructures::ir::mir::Local;
use crate::datastructures::types::ty::TyId;
use crate::interpreter::layout::Class;
use crate::interpreter::limits::{Run, Stop};
use crate::interpreter::memory::Addr;
use crate::utils::items;

impl<'a> Machine<'a> {
    /// Has `follower` follow the run from here on.
    pub(crate) fn follow_with(&mut self, follower: &'a mut (dyn Follower + 'a)) {
        self.follower = Some(follower);
    }

    /// Tells the follower that the current frame is about to execute the statement `stmt` of its block. A run with
    /// several tasks is not followed any more: the frames of the tasks are no single stack.
    pub(super) fn show_follower(&mut self, stmt: usize) -> Run<()> {
        let Some(follower) = self.follower.take() else { return Ok(()) };
        if self.tasks.len() > 1 {
            return Ok(());
        }
        let block = self.frame().block;
        let result = follower.executes(self, block, stmt);
        self.follower = Some(follower);
        result.map_err(|why| {
            let (file, line, col) = items::location(self.program, self.frame().module, self.span.lo);
            Stop::WrongProof(format!("{why} ({file}:{line}:{col})"))
        })
    }
}

impl RealHeap for Machine<'_> {
    fn local(&self, l: Local) -> Option<u64> {
        let f = self.frame();
        let offset = f.layout.offsets.get(l.0 as usize).copied().flatten()?;
        Some(Addr::new(self.mem.stack(), f.base + offset).0)
    }

    fn field(&mut self, strukt: TyId, at: u64, i: u32) -> u64 {
        Addr(at).offset_by(self.layouts.field_offset(strukt, i)).0
    }

    fn is_some(&mut self, at: u64, ty: TyId) -> Option<bool> {
        Machine::is_some(self, ty, Addr(at)).ok()
    }

    fn payload(&mut self, at: u64, ty: TyId) -> (u64, TyId) {
        let (at, ty) = Machine::payload(self, ty, Addr(at));
        (at.0, ty)
    }

    fn pointer(&mut self, at: u64, ty: TyId) -> Option<Option<u64>> {
        Some(self.pointer_at(Addr(at), ty)?.map(|target| target.0))
    }

    fn scalar(&mut self, at: u64, ty: TyId) -> Option<u128> {
        let scalar = self.layouts.scalar(ty)?;
        let bits = self.mem.read_uint(Addr(at), scalar.size).ok()?;
        let unused = 64 - 8 * scalar.size as u32;
        match scalar.class {
            Class::Signed => Some((((bits << unused) as i64) >> unused) as i128 as u128),
            Class::Unsigned | Class::Bool => Some(u128::from(bits)),
            Class::Float | Class::Ptr => None,
        }
    }

    fn elements(&mut self, at: u64, ty: TyId, elem: TyId) -> Vec<u64> {
        self.buffer_elements(Addr(at), ty, elem).into_iter().map(|a| a.0).collect()
    }

    fn is_live(&self, at: u64) -> bool {
        self.mem.kind(Addr(at)).is_some()
    }
}
