//! Where operations that the compiler cannot check are allowed (`docs/language-reference/src/unsafe.md`): inside of `unsafe`.
//!
//! Who writes `unsafe` vouches for the code in it. In generated code, two write: an `unsafe` of the generator's template does
//! not hold for the parts that came from the user (`std.meta::source`, a default value), who has never seen it. Such a part
//! needs an `unsafe` of its own.

use super::calls::CallSite;
use crate::datastructures::span::Span;
use crate::datastructures::types::def::DefId;
use crate::passes::type_checker::Checker;
use crate::utils::diag::Diag;

impl Checker<'_> {
    /// Whether an unsafe operation may stand at `at`: the operation, or the name of the function it calls.
    pub(super) fn allows_unsafe(&self, at: Span) -> bool {
        match self.program.expansions.user_part_at(self.module, at) {
            Some(part) => self.b.unsafe_blocks.iter().any(|block| part.contains(*block)),
            None => !self.b.unsafe_blocks.is_empty(),
        }
    }

    /// `d`, the error of an unsafe operation at `at`, with the reason if there is an `unsafe` around it.
    pub(super) fn explain_unsafe_around(&self, d: Diag, at: Span) -> Diag {
        match self.b.unsafe_blocks.is_empty() || self.allows_unsafe(at) {
            true => d,
            false => d.note(
                "the `unsafe` in the code of the generator around it does not hold for code that you wrote: the library \
                 cannot know what your code does",
            ),
        }
    }

    /// Reports the call at `site` of the function `def`, called `name`, if it is `unsafe` and not inside of `unsafe`.
    pub(super) fn check_unsafe_call(&mut self, def: DefId, name: &str, site: CallSite) {
        if !self.fns[&def].is_unsafe || self.allows_unsafe(site.name) {
            return;
        }
        let label = self.def_label(def, format!("`{name}` is declared `unsafe` here"));
        let d = self
            .err(site.span, format!("call to unsafe function `{name}` requires an unsafe context"))
            .with_label(label)
            .note("an unsafe function may break memory safety if its contract is not kept; the compiler cannot check it")
            .hint(format!("wrap the call in `unsafe` after checking the contract: `unsafe {name}(..)`"));
        let d = self.explain_unsafe_around(d, site.name);
        self.emit(d);
    }
}
