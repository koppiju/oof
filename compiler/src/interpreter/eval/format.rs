//! The runtime's formatting of values (`oofrt_fmt_*` in `oofrt.c`), byte for byte: integers in a radix, floating
//! point numbers in their shortest `%g` form that reads back as the same value, padding by a format
//! specification.

use crate::utils::format_spec::{Align, FormatSpec, Radix};

/// The runtime's form of a format specification (`oofrt_spec`): `None` is the default one, which pads nothing.
/// The alternate form is kept only for an integer in another radix (`c_spec` of the code generator).
pub(crate) fn runtime_spec(spec: &FormatSpec) -> Option<FormatSpec> {
    if *spec == FormatSpec::default() {
        return None;
    }
    Some(FormatSpec { alternate: spec.alternate && spec.has_radix(), ..*spec })
}

/// `bytes` padded to the width of `spec`; numbers (`numeric`) are aligned to the right by default and may be padded
/// with zeros after their sign and radix prefix (`oofrt_out_padded`).
pub(crate) fn padded(bytes: &[u8], spec: Option<&FormatSpec>, numeric: bool) -> Vec<u8> {
    let Some(spec) = spec.filter(|s| s.width as usize > bytes.len()) else { return bytes.to_vec() };
    let pad = spec.width as usize - bytes.len();
    let mut out = Vec::with_capacity(spec.width as usize);
    if numeric && spec.zero && spec.align == Align::Auto {
        let mut lead = usize::from(bytes.first().is_some_and(|c| *c == b'-' || *c == b'+'));
        lead += if radix_prefix(Some(spec)).is_some() { 2 } else { 0 };
        out.extend_from_slice(&bytes[..lead.min(bytes.len())]);
        out.extend(std::iter::repeat_n(b'0', pad));
        out.extend_from_slice(&bytes[lead.min(bytes.len())..]);
        return out;
    }
    let align = match spec.align {
        Align::Auto if numeric => Align::Right,
        Align::Auto => Align::Left,
        a => a,
    };
    let before = match align {
        Align::Right => pad,
        Align::Center => pad / 2,
        _ => 0,
    };
    out.extend(std::iter::repeat_n(spec.fill, before));
    out.extend_from_slice(bytes);
    out.extend(std::iter::repeat_n(spec.fill, pad - before));
    out
}

/// The prefix of an integer written in the alternate form of another radix (`{x:#x}`).
fn radix_prefix(spec: Option<&FormatSpec>) -> Option<&'static str> {
    let spec = spec.filter(|s| s.alternate)?;
    match spec.radix {
        Radix::Hex | Radix::HexUpper => Some("0x"),
        Radix::Octal => Some("0o"),
        Radix::Binary => Some("0b"),
        Radix::Decimal => None,
    }
}

/// The digits of `v` in the radix of `spec`.
fn digits(mut v: u64, spec: Option<&FormatSpec>) -> Vec<u8> {
    let (radix, table): (u64, &[u8]) = match spec.map_or(Radix::Decimal, |s| s.radix) {
        Radix::Hex => (16, b"0123456789abcdef"),
        Radix::HexUpper => (16, b"0123456789ABCDEF"),
        Radix::Octal => (8, b"01234567"),
        Radix::Binary => (2, b"01"),
        Radix::Decimal => (10, b"0123456789"),
    };
    let mut out = Vec::new();
    loop {
        out.push(table[(v % radix) as usize]);
        v /= radix;
        if v == 0 {
            break;
        }
    }
    out.reverse();
    out
}

/// `oofrt_fmt_u64`.
pub(crate) fn fmt_u64(v: u64, spec: Option<&FormatSpec>) -> Vec<u8> {
    let mut text = radix_prefix(spec).map(|p| p.as_bytes().to_vec()).unwrap_or_default();
    text.extend(digits(v, spec));
    padded(&text, spec, true)
}

/// `oofrt_fmt_i64`.
pub(crate) fn fmt_i64(v: i64, spec: Option<&FormatSpec>) -> Vec<u8> {
    let mut text = if v < 0 { b"-".to_vec() } else { Vec::new() };
    text.extend(digits(v.unsigned_abs(), spec));
    padded(&text, spec, true)
}

/// `oofrt_fmt_f64` / `oofrt_fmt_f32` (`single`): with a precision, that many digits after the point; otherwise the
/// shortest `%g` form with at least 6 significant digits that reads back as exactly `v`.
pub(crate) fn fmt_float(v: f64, single: bool, spec: Option<&FormatSpec>) -> Vec<u8> {
    let text = match spec.and_then(|s| s.precision) {
        Some(p) => c_fixed(v, p as usize),
        None => shortest(v, single),
    };
    padded(text.as_bytes(), spec, true)
}

/// `oofrt_format_shortest`.
fn shortest(v: f64, single: bool) -> String {
    if !v.is_finite() {
        return c_general(v, 6);
    }
    let max = if single { 9 } else { 17 };
    let mut text = String::new();
    for digits in 6..=max {
        text = c_general(v, digits);
        let back = if single { text.parse::<f32>().map(f64::from).ok() } else { text.parse::<f64>().ok() };
        let same = if single { back == Some(f64::from(v as f32)) } else { back == Some(v) };
        if same {
            break;
        }
    }
    text
}

/// C's `%.*f`.
fn c_fixed(v: f64, precision: usize) -> String {
    match special(v) {
        Some(s) => s,
        None => format!("{v:.precision$}"),
    }
}

/// The text of an infinite or NaN value: `inf`, `-inf` or `nan` (the sign of a NaN is unspecified and never shown).
fn special(v: f64) -> Option<String> {
    if v.is_nan() {
        return Some("nan".to_string());
    }
    v.is_infinite().then(|| if v < 0.0 { "-inf" } else { "inf" }.to_string())
}

/// C's `%.*g` with `p` significant digits: the exponent form if the exponent is below -4 or not below `p`,
/// the fixed form otherwise; trailing zeros (and a trailing point) removed.
fn c_general(v: f64, p: usize) -> String {
    if let Some(s) = special(v) {
        return s;
    }
    let p = p.max(1);
    let e = format!("{v:.prec$e}", prec = p - 1);
    let (mantissa, exp) = e.split_once('e').expect("an exponent");
    let x: i32 = exp.parse().expect("a decimal exponent");
    if x < -4 || x >= p as i32 {
        let sign = if x < 0 { '-' } else { '+' };
        format!("{}e{sign}{:02}", strip_zeros(mantissa), x.abs())
    } else {
        let decimals = (p as i32 - 1 - x) as usize;
        strip_zeros(&format!("{v:.decimals$}")).to_string()
    }
}

/// `text` without the trailing zeros of its fraction, and without the point if nothing follows it.
fn strip_zeros(text: &str) -> &str {
    if !text.contains('.') {
        return text;
    }
    text.trim_end_matches('0').trim_end_matches('.')
}

/// `oofrt_fmt_bool`.
pub(crate) fn fmt_bool(v: bool, spec: Option<&FormatSpec>) -> Vec<u8> {
    padded(if v { b"true" } else { b"false" }, spec, false)
}

/// `oofrt_fmt_str` (also `oofrt_fmt_char` for one byte): a precision shortens the text.
pub(crate) fn fmt_str(bytes: &[u8], spec: Option<&FormatSpec>) -> Vec<u8> {
    let len = match spec.and_then(|s| s.precision) {
        Some(p) => bytes.len().min(p as usize),
        None => bytes.len(),
    };
    padded(&bytes[..len], spec, false)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn text(v: f64) -> String {
        String::from_utf8(fmt_float(v, false, None)).unwrap()
    }

    #[test]
    fn floats_are_written_in_their_shortest_g_form() {
        assert_eq!(text(0.1), "0.1");
        assert_eq!(text(0.1 + 0.2), "0.30000000000000004");
        assert_eq!(text(1e15), "1e+15");
        assert_eq!(text(123456.0), "123456");
        assert_eq!(text(1234567.0), "1234567");
        assert_eq!(text(1.23456), "1.23456");
        assert_eq!(text(0.0001), "0.0001");
        assert_eq!(text(0.00001), "1e-05");
        assert_eq!(text(-0.0), "-0");
        assert_eq!(text(f64::INFINITY), "inf");
        assert_eq!(text(12.0), "12");
    }

    #[test]
    fn f32_reads_back_as_a_float() {
        assert_eq!(String::from_utf8(fmt_float(f64::from(0.1f32), true, None)).unwrap(), "0.1");
    }

    #[test]
    fn a_precision_gives_the_digits_after_the_point() {
        let spec = FormatSpec { precision: Some(2), ..FormatSpec::default() };
        assert_eq!(fmt_float(2.0 / 3.0, false, Some(&spec)), b"0.67");
    }

    #[test]
    fn integers_are_padded_and_prefixed() {
        let spec = FormatSpec { width: 6, zero: true, radix: Radix::Hex, alternate: true, ..FormatSpec::default() };
        assert_eq!(fmt_u64(255, Some(&spec)), b"0x00ff");
        let spec = FormatSpec { width: 4, ..FormatSpec::default() };
        assert_eq!(fmt_i64(-7, Some(&spec)), b"  -7");
        assert_eq!(fmt_str(b"ab", Some(&spec)), b"ab  ");
    }
}
