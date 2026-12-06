//! Concurrency: shared-mutable integers and `lock` blocks on them.

use super::Gen;
use super::types::Ty;

impl Gen {
    /// `smu i32 x = K`: a shared-mutable local.
    pub(super) fn smu_let(&mut self) -> bool {
        let name = self.fresh("x");
        let k = self.rng.below(20);
        self.line(format!("smu i32 {name} = {k}"));
        self.scope.declare_shared(name, Ty::Smu, true);
        true
    }

    /// A `lock` block on a shared-mutable integer that adds to it or prints it. Nothing in the block can wait.
    pub(super) fn smu_lock(&mut self) -> bool {
        let Some(p) = self.pick_place(|_, p| p.ty == Ty::Smu) else { return false };
        let v = self.fresh("v");
        if self.rng.chance(60) {
            let Some(e) = self.expr(&Ty::Int, 1) else { return false };
            let t = self.fresh("t");
            self.line(format!("i32 {t} = {e}"));
            self.line(format!("lock {} as mut {v} {{", p.text));
            self.line(format!("    {v} = ({v} + {t}) % 1000"));
        } else {
            let tag = self.fresh("t");
            self.line(format!("lock {} as {v} {{", p.text));
            self.line(format!("    io::println(\"{tag} %\", {v})"));
        }
        self.line("}");
        true
    }
}
