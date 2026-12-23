//! Mirrored links (`passes::hbc::mirrors`, book: `hbc/runtime-checks.md`, "Mirrored links"): the ownership walk
//! along mirrored back links.
//!
//! For a back link `S.f -> P` mirrored by the owner fields `g..` of `P`, the link in `x.f` is mirrored if
//! `x.f->g == x` for one of them: `x` is then owned by `*x.f`, which is its ownership parent. An ownership check
//! walks up such links from the destination of the move (`oof_up_S`) and reads the ownership word of a root only
//! where no mirrored back link leads on. The code generator clears an owner field that mirrors a back link when
//! its owner is moved out (`body::mirrors`), so a link is never mirrored by an owner that is gone.

use std::fmt::Write as _;

use super::Cx;
use super::units::INTERNAL;
use crate::datastructures::types::ty::TyId;

impl<'a> Cx<'a> {
    /// C expression: the object `n` (a `P *`) has a mirror field among `fields` that holds `y`.
    fn mirror_holds(fields: &[u32], n: &str, y: &str) -> String {
        let tests: Vec<String> =
            fields.iter().map(|g| format!("(const void *){n}->f{g} == (const void *){y}")).collect();
        match tests.is_empty() {
            true => "false".to_string(),
            false => format!("({})", tests.join(" || ")),
        }
    }

    /// Name of the function `const void *oof_up_S(S *cur, oofrt_header *owned, const oofrt_site *site)` that
    /// walks up the ownership parents of `*cur` along mirrored back links: every object whose back link is
    /// mirrored by an owner field of its target is a heap root owned by that target. It fails if such a root is
    /// `owned` (and returns `NULL`); else it returns the first object without a mirrored back link, from whose
    /// root the walk over the ownership words continues. `None` if the plan has no such back link for the type.
    pub(crate) fn mirror_walk(&mut self, holder: TyId) -> Option<String> {
        let links = self.mirrors.parents_of(holder).to_vec();
        if links.is_empty() {
            return None;
        }
        let name = format!("oof_up_{}", holder.0);
        if !self.mirror_fns.insert(name.clone()) {
            return Some(name);
        }
        let cty = self.cty(holder);
        let proto = format!("{INTERNAL} const void *{name}({cty} *cur, oofrt_header *owned, const oofrt_site *site)");
        let _ = writeln!(self.glue_protos, "{proto};");
        let mut steps = String::new();
        for link in &links {
            let tcty = self.cty(link.target);
            let holds = Self::mirror_holds(&link.mirrors, "p", "cur");
            let next = match (link.target == holder, self.mirror_walk(link.target)) {
                (true, _) => format!("cur = ({cty} *)p; continue;"),
                (false, Some(up)) => format!("return {up}(p, owned, site);"),
                (false, None) => "return p;".to_string(),
            };
            let _ = write!(
                steps,
                "        {{ {tcty} *p = ({tcty} *)cur->f{f};\n          if (p && {holds}) {{\n            \
                 OOFRT_OWNERSHIP_STEP();\n            \
                 if ((const oofrt_header *)cur == owned) {{ oofrt_fail(site, \"{CYCLE}\"); return NULL; }}\n            \
                 {next}\n          }} }}\n",
                f = link.field,
            );
        }
        self.define_glue(format!("{proto} {{\n    for (;;) {{\n{steps}        return cur;\n    }}\n}}\n"));
        Some(name)
    }
}

/// The failure message of an ownership check (the runtime's).
const CYCLE: &str = "moving the owner here would make the object own itself";
