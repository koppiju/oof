//! What the type checker settles of the termination declarations (D-2026-12-13b; book: `items/capabilities.md`,
//! "Termination"): an implementation of a trait member declared `@halts` promises `@halts` itself. The termination
//! inference (`passes::report::termination`) then checks every implementation like a function declared `@halts`, and
//! a call through a bound (`x.size()` on `T: Size`), which monomorphization turns into a call of an implementation,
//! relies on that promise.

use super::Checker;
use crate::datastructures::capabilities::Capability;
use crate::datastructures::types::def::DefId;
use crate::utils::diag::Diag;
use crate::utils::items::item_path;

impl Checker<'_> {
    /// Makes every implementation of a `@halts` trait member `@halts`, unless it declares `@halts` itself; reports
    /// one declared `@diverges` or `@halts(input)`, which promise less.
    pub(super) fn inherit_halts(&mut self) {
        let pairs: Vec<(DefId, DefId)> =
            self.trait_impls.iter().flat_map(|i| i.members.iter().map(|(m, f)| (*m, *f))).collect();
        for (member, f) in pairs {
            let Some(promise) = self.fns.get(&member).and_then(|s| s.caps.attr(Capability::Halts)) else { continue };
            let Some(sig) = self.fns.get_mut(&f) else { continue };
            if let Some(diverges) = sig.diverges {
                let (name, member_name) = (item_path(self.program, f), item_path(self.program, member));
                let module = self.program.def(f).module;
                let msg =
                    format!("`{name}` cannot be declared `@diverges`: it implements `{member_name}`, which is declared `@halts`");
                let d = Diag::error(module, diverges, msg)
                    .label(self.program.def(member).module, promise, format!("`{member_name}` is declared `@halts` here"))
                    .note("every implementation of a `@halts` trait member must halt: calls through the trait rely on it")
                    .hint(format!("remove `@diverges` and make `{name}` halt, or remove `@halts` from `{member_name}`"));
                self.emit(d);
                continue;
            }
            if let Some(input) = sig.caps.halts_input {
                let (name, member_name) = (item_path(self.program, f), item_path(self.program, member));
                let module = self.program.def(f).module;
                let msg = format!(
                    "`{name}` cannot be declared `@halts(input)`: it implements `{member_name}`, which is declared `@halts`"
                );
                let d = Diag::error(module, input, msg)
                    .label(self.program.def(member).module, promise, format!("`{member_name}` is declared `@halts` here"))
                    .note(format!(
                        "`@halts` on `{member_name}` promises that every call ends in any case; `@halts(input)` only that \
                         it ends once its inputs arrive, so a call through the trait could wait for input forever"
                    ))
                    .hint(format!(
                        "remove `@halts(input)` and make `{name}` halt without waiting for input, or declare \
                         `{member_name}` `@halts(input)` instead of `@halts`"
                    ));
                self.emit(d);
                continue;
            }
            if !sig.caps.caps.contains(Capability::Halts) {
                sig.caps.caps.insert(Capability::Halts);
                sig.caps.halts_member = Some((member, promise));
            }
        }
    }
}
