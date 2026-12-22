//! Variant ids in the generated C (D228, `docs/language-reference/src/items/enums.md#variant-ids`): a value of a
//! plain enum is stored as its discriminant (`.tag`), while error words and the name tables use the program-wide
//! variant id (`VariantIds::code`). The conversions between the two are arithmetic when the discriminants are
//! consecutive (the usual case) and a chain of comparisons otherwise (the operand is a place or a constant, so
//! evaluating it repeatedly is harmless); both fold to constants for constant operands.

use super::Cx;
use crate::datastructures::types::def::DefId;

impl Cx<'_> {
    /// The C expression (a `uint32_t`) of the variant id of `v`, a C value of the plain enum `def`.
    pub(crate) fn variant_id_of(&mut self, def: DefId, v: &str) -> String {
        let pairs = self.ids_and_discriminants(def);
        match consecutive(&pairs) {
            Some((id0, 0)) => format!("((uint32_t)({v}).tag + {id0}u)"),
            Some((id0, d0)) => format!("((uint32_t)(({v}).tag - INT64_C({d0}) + {id0}))"),
            None => {
                let tag = format!("(int64_t)({v}).tag");
                let chain: String = pairs.iter().map(|(id, d)| format!("{tag} == INT64_C({d}) ? {id}u : ")).collect();
                format!("((uint32_t)({chain}0u))")
            }
        }
    }

    /// The C expression of the value of the plain enum `def` whose variant id is `id` (a `uint32_t` that is the id
    /// of one of its variants).
    pub(crate) fn variant_of_id(&mut self, def: DefId, id: &str) -> String {
        let cty = self.adt_cty(def);
        let repr = self.typed.enums.get(&def).map(|e| self.cty(e.repr)).unwrap_or_else(|| "uint8_t".into());
        let pairs = self.ids_and_discriminants(def);
        let tag = match consecutive(&pairs) {
            Some((id0, d0)) => format!("({repr})((int64_t)({id}) - {id0} + INT64_C({d0}))"),
            None => {
                let chain: String = pairs.iter().map(|(i, d)| format!("({id}) == {i}u ? INT64_C({d}) : ")).collect();
                format!("({repr})({chain}0)")
            }
        };
        format!("(({cty}){{ .tag = {tag} }})")
    }

    /// The variant id and discriminant of every variant of the plain enum `def`, in declaration order.
    fn ids_and_discriminants(&self, def: DefId) -> Vec<(u32, i128)> {
        let variants = self.typed.enums.get(&def).map(|e| e.variants.as_slice()).unwrap_or_default();
        variants.iter().map(|v| (self.typed.variant_ids.code(v.def), v.discriminant)).collect()
    }
}

/// The variant id and discriminant of the first variant if both grow by one from variant to variant (ids always
/// do), so that `id = tag - d0 + id0`.
fn consecutive(pairs: &[(u32, i128)]) -> Option<(u32, i128)> {
    let &(id0, d0) = pairs.first()?;
    let fits = pairs.iter().zip(0..).all(|((_, d), i)| *d == d0 + i);
    fits.then_some((id0, d0))
}
