//! Explanations for numeric type mismatches: why an integer or floating point value does not convert implicitly
//! (only exact conversions are implicit, `docs/language-reference/src/types/conversions.md`) and how to convert explicitly.

use crate::datastructures::types::ty::{FloatTy, IntTy, TyKind};

/// The table of implicit integer → floating point conversions, shown below an int → float mismatch.
const INT_TO_FLOAT_TABLE: &str = "implicit integer → float conversions (only exact ones):\n\
     from                    │ to f32 │ to f64\n\
     ────────────────────────┼────────┼───────\n\
     u8  u16  i8  i16        │  yes   │  yes\n\
     u32  i32                │  no    │  yes\n\
     u64  i64  usize  isize  │  no    │  no";

/// The notes explaining why a value of kind `from` does not convert implicitly to `to`, or none if the mismatch is
/// not between two numeric types.
pub(super) fn numeric_mismatch_notes(from: &TyKind, to: &TyKind) -> Vec<String> {
    match (from, to) {
        (TyKind::Int(a), TyKind::Float(f)) => int_to_float(*a, *f),
        (TyKind::Int(a), TyKind::Int(b)) => int_to_int(*a, *b),
        (TyKind::Float(_), TyKind::Int(b)) => vec![
            "floating point values never convert implicitly to integers: the fraction would be lost".into(),
            format!("hint: convert explicitly with `as {}` (rounds toward zero, saturates at the bounds)", b.name()),
        ],
        (TyKind::Float(FloatTy::F64), TyKind::Float(FloatTy::F32)) => vec![
            "`f64` does not convert implicitly to `f32`: precision and range would be lost".into(),
            "hint: convert explicitly with `as f32` (rounds to the nearest `f32`)".into(),
        ],
        _ => Vec::new(),
    }
}

/// The number of significand bits of `f`, i.e. integers up to `2^bits` are exactly representable.
fn significand_bits(f: FloatTy) -> u32 {
    match f {
        FloatTy::F32 => 24,
        FloatTy::F64 => 53,
    }
}

fn float_name(f: FloatTy) -> &'static str {
    match f {
        FloatTy::F32 => "f32",
        FloatTy::F64 => "f64",
    }
}

fn int_to_float(a: IntTy, f: FloatTy) -> Vec<String> {
    let (name, fname, bits) = (a.name(), float_name(f), significand_bits(f));
    let first_inexact = (1u64 << bits) + 1;
    let mut notes = vec![
        format!(
            "`{name}` does not convert implicitly to `{fname}`: `{fname}` represents every integer exactly only up to \
             2^{bits} = {}, but `{name}` has larger values (e.g. {first_inexact} is not exactly representable)",
            1u64 << bits
        ),
        INT_TO_FLOAT_TABLE.into(),
    ];
    let wider = if f == FloatTy::F32 && a.bits() <= 32 { ", or use `f64`, which represents every value exactly" } else { "" };
    notes.push(format!("hint: convert explicitly with `as {fname}` (rounds to the nearest value){wider}"));
    notes
}

/// The notes explaining why an integer literal that is not exactly representable in `f` is rejected where a value
/// of `f` is expected (D119).
pub(super) fn inexact_int_literal_notes(f: FloatTy) -> Vec<String> {
    let (fname, bits) = (float_name(f), significand_bits(f));
    vec![
        format!(
            "`{fname}` represents every integer exactly only up to 2^{bits} = {}; larger integers are exact only if \
             they are multiples of a power of two, the others are rounded",
            1u64 << bits
        ),
        "an integer literal converts implicitly to a float type only if the value stays exact, like the integer \
         types do"
            .into(),
        INT_TO_FLOAT_TABLE.into(),
    ]
}

fn int_to_int(a: IntTy, b: IntTy) -> Vec<String> {
    let (an, bn) = (a.name(), b.name());
    let why = if a.is_signed() && !b.is_signed() {
        format!("`{bn}` cannot hold the negative values of `{an}`")
    } else if b.bits() < a.bits() {
        format!("`{bn}` is narrower than `{an}`")
    } else {
        format!("`{bn}` is not wider than `{an}`, so it cannot hold every value")
    };
    vec![
        format!("`{an}` does not convert implicitly to `{bn}`: {why}; only lossless widening is implicit"),
        format!("hint: convert explicitly with `as {bn}` (truncates in two's complement), or check the range first"),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn int_to_float_names_the_limit_and_shows_the_table() {
        let notes = numeric_mismatch_notes(&TyKind::Int(IntTy::U32), &TyKind::Float(FloatTy::F32));
        assert!(notes[0].contains("2^24 = 16777216"), "{notes:?}");
        assert!(notes[0].contains("16777217"), "{notes:?}");
        assert!(notes[1].contains("u32  i32                │  no    │  yes"), "{notes:?}");
        assert!(notes[2].contains("as f32") && notes[2].contains("use `f64`"), "{notes:?}");
        let notes = numeric_mismatch_notes(&TyKind::Int(IntTy::I64), &TyKind::Float(FloatTy::F64));
        assert!(notes[0].contains("2^53") && !notes[2].contains("use `f64`"), "{notes:?}");
    }

    #[test]
    fn integer_mismatches_say_why() {
        let sign = numeric_mismatch_notes(&TyKind::Int(IntTy::I8), &TyKind::Int(IntTy::U64));
        assert!(sign[0].contains("negative values"), "{sign:?}");
        let narrow = numeric_mismatch_notes(&TyKind::Int(IntTy::U32), &TyKind::Int(IntTy::U16));
        assert!(narrow[0].contains("narrower"), "{narrow:?}");
        assert!(numeric_mismatch_notes(&TyKind::Float(FloatTy::F64), &TyKind::Int(IntTy::I32))[1].contains("as i32"));
        assert!(numeric_mismatch_notes(&TyKind::Bool, &TyKind::Int(IntTy::I32)).is_empty());
    }
}
