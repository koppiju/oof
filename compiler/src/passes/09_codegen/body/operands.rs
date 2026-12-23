//! C expressions of constants, of optional values and of format specifications.
use crate::datastructures::ir::mir::Const;
use crate::datastructures::types::def::DefKind;
use crate::datastructures::types::ty::{FloatTy, TyId, TyKind};
use crate::passes::codegen::types::OptRepr;
use crate::passes::codegen::{Cx, EMPTY_BUFFER};
use crate::utils::format_spec::{Align, FormatSpec, Radix};

impl Cx<'_> {

    /// C expression of a constant (`expected`: the type of the destination, for `none`).
    pub(crate) fn constant(&mut self, c: &Const, expected: Option<TyId>) -> String {
        match c {
            Const::Int { value, ty } => {
                let cty = self.cty(*ty);
                format!("(({cty})UINT64_C({}))", *value as u64)
            }
            Const::Float { value, ty } => {
                let lit = if value.is_nan() {
                    "(0.0 / 0.0)".to_string()
                } else if value.is_infinite() {
                    if *value > 0.0 { "(1.0 / 0.0)".into() } else { "(-1.0 / 0.0)".into() }
                } else {
                    format!("{value:e}")
                };
                match self.kind(*ty) {
                    TyKind::Float(FloatTy::F32) => format!("((float){lit})"),
                    _ => format!("((double){lit})"),
                }
            }
            Const::Bool(b) => if *b { "true" } else { "false" }.to_string(),
            Const::Char(c) => format!("((uint8_t){c})"),
            Const::Unit => "/* u0 */ 0".to_string(),
            Const::Str { bytes, ty } => {
                let name = self.string_literal(bytes);
                match self.kind(*ty) {
                    TyKind::Slice { .. } => {
                        let cty = self.cty(*ty);
                        self.new_slice(&cty, &name, "NULL", &bytes.len().to_string())
                    }
                    // `&[char; N]`: the static storage has no header, so the link is uncounted
                    _ => self.new_link(*ty, &name, "NULL"),
                }
            }
            Const::EmptySequence { ty } => match self.kind(*ty) {
                TyKind::Slice { .. } => {
                    let cty = self.cty(*ty);
                    self.new_slice(&cty, "NULL", "NULL", "0")
                }
                // `&[T]`: the static storage has no header, so the link is uncounted
                _ => self.new_link(*ty, &format!("&{EMPTY_BUFFER}"), "NULL"),
            },
            Const::Fn(d) => self.fn_name(*d),
            Const::VariantId(d) => format!("((uint32_t){})", self.typed.variant_ids.code(*d)),
            Const::Def(d) => {
                if (d.0 as usize) >= self.program.defs.len() {
                    return format!("((uint32_t){})", d.0);
                }
                let def = self.program.def(*d);
                match def.kind {
                    DefKind::Variant => {
                        let Some(parent) = def.parent else { return "0".into() };
                        let cty = self.adt_cty(parent);
                        let (repr, disc) = match self.typed.enums.get(&parent) {
                            Some(sig) => {
                                let disc = sig.variants.iter().find(|v| v.def == *d).map(|v| v.discriminant).unwrap_or(0);
                                (self.cty(sig.repr), disc)
                            }
                            None => ("int64_t".to_string(), 0),
                        };
                        format!("(({cty}){{ .tag = ({repr})INT64_C({disc}) }})")
                    }
                    _ => format!("((uint32_t){})", d.0),
                }
            }
            Const::None { ty } => {
                let opt = match expected {
                    Some(e) if matches!(self.kind(e), TyKind::Optional(_)) => e,
                    _ => *ty,
                };
                self.none_expr(opt)
            }
        }
    }

    /// C expression of `none` of the optional type `opt`.
    pub(super) fn none_expr(&mut self, opt: TyId) -> String {
        match self.kind(opt).clone() {
            TyKind::Optional(inner) => match self.opt_repr(inner) {
                OptRepr::Ptr => "NULL".to_string(),
                _ => format!("(({}){{0}})", self.cty(opt)),
            },
            _ => "NULL".to_string(),
        }
    }

}

/// The C expression of the format specification `spec`: `NULL` for the default one.
pub(crate) fn c_spec(spec: &FormatSpec) -> String {
    if *spec == FormatSpec::default() {
        return "NULL".into();
    }
    let align = match spec.align {
        Align::Auto => "OOFRT_ALIGN_AUTO",
        Align::Left => "OOFRT_ALIGN_LEFT",
        Align::Right => "OOFRT_ALIGN_RIGHT",
        Align::Center => "OOFRT_ALIGN_CENTER",
    };
    let radix = match spec.radix {
        Radix::Decimal => "OOFRT_RADIX_DECIMAL",
        Radix::Hex => "OOFRT_RADIX_HEX",
        Radix::HexUpper => "OOFRT_RADIX_HEX_UPPER",
        Radix::Octal => "OOFRT_RADIX_OCTAL",
        Radix::Binary => "OOFRT_RADIX_BINARY",
    };
    let precision = spec.precision.map_or(-1, |p| p as i64);
    format!(
        "&(oofrt_spec){{{}, {align}, {}, {radix}, {}, {}, {precision}}}",
        spec.fill,
        u8::from(spec.zero),
        u8::from(spec.alternate && spec.has_radix()),
        spec.width
    )
}
