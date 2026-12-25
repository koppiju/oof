//! Format specifications of f-string holes (D115, `docs/language-reference/src/lexical/literals.md#f-strings`):
//! `{x:>8}`, `{x:.2}`, `{x:08x}`, `{e:#}`, and the templates of the formatting intrinsics, in which the holes are replaced by
//! their specifications (`"x = {:>8}\n"`). The lexer parses the specifications of f-strings, the type checker
//! builds the templates and the code generator reads them back.

/// The alignment of a padded value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Align {
    /// numbers to the right, everything else to the left
    #[default]
    Auto,
    Left,
    Right,
    Center,
}

/// How an integer is written.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Radix {
    #[default]
    Decimal,
    /// `x`
    Hex,
    /// `X`
    HexUpper,
    /// `o`
    Octal,
    /// `b`
    Binary,
}

/// `[[fill]align][#][0][width][.precision][x|X|o|b]`, or `trace`
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FormatSpec {
    pub fill: u8,
    pub align: Align,
    /// `#`, the alternate form: a variant of a plain enum with its enum, `FsErr::NotFound` (D154); an integer in
    /// another radix with its prefix, `0xff`
    pub alternate: bool,
    /// `0`: numbers are padded with zeros after the sign
    pub zero: bool,
    /// the minimum width in bytes (0: none)
    pub width: u32,
    /// digits after the point of a floating point number, or the maximum length of a string
    pub precision: Option<u32>,
    pub radix: Radix,
    /// `trace` (D227): the error trace of a caught error instead of its variant; the type checker replaces the value by
    /// its trace, so the specification never reaches code generation
    pub trace: bool,
}

impl Default for FormatSpec {
    fn default() -> Self {
        FormatSpec { fill: b' ', align: Align::Auto, alternate: false, zero: false, width: 0, precision: None, radix: Radix::Decimal, trace: false }
    }
}

/// The largest width and precision a specification may give.
pub const MAX_WIDTH: u32 = 1 << 16;

impl FormatSpec {
    /// Parses the text after the `:` of a hole. The error tells what is wrong.
    pub fn parse(text: &str) -> Result<FormatSpec, String> {
        if text == "trace" {
            return Ok(FormatSpec { trace: true, ..FormatSpec::default() });
        }
        let b = text.as_bytes();
        let mut spec = FormatSpec::default();
        let mut i = 0;
        let align_of = |c: u8| match c {
            b'<' => Some(Align::Left),
            b'>' => Some(Align::Right),
            b'^' => Some(Align::Center),
            _ => None,
        };
        if b.len() >= 2 && align_of(b[1]).is_some() {
            if !b[0].is_ascii() || b[0] == b'{' || b[0] == b'}' {
                return Err("the fill character must be an ASCII character other than `{` and `}`".into());
            }
            (spec.fill, spec.align, i) = (b[0], align_of(b[1]).unwrap_or_default(), 2);
        } else if let Some(a) = b.first().and_then(|c| align_of(*c)) {
            (spec.align, i) = (a, 1);
        }
        if b.get(i) == Some(&b'#') {
            spec.alternate = true;
            i += 1;
        }
        if b.get(i) == Some(&b'0') {
            spec.zero = true;
            i += 1;
        }
        let digits = |i: &mut usize| -> Result<Option<u32>, String> {
            let start = *i;
            while b.get(*i).is_some_and(u8::is_ascii_digit) {
                *i += 1;
            }
            if start == *i {
                return Ok(None);
            }
            match text[start..*i].parse::<u32>() {
                Ok(n) if n <= MAX_WIDTH => Ok(Some(n)),
                _ => Err(format!("widths and precisions are at most {MAX_WIDTH}")),
            }
        };
        spec.width = digits(&mut i)?.unwrap_or(0);
        if b.get(i) == Some(&b'.') {
            i += 1;
            spec.precision = Some(digits(&mut i)?.ok_or("expected the number of digits after `.`, e.g. `{x:.2}`")?);
        }
        if let Some(c) = b.get(i) {
            spec.radix = match c {
                b'x' => Radix::Hex,
                b'X' => Radix::HexUpper,
                b'o' => Radix::Octal,
                b'b' => Radix::Binary,
                _ => return Err(format!("unknown format `{}`", &text[i..])),
            };
            i += 1;
        }
        match i == b.len() {
            true => Ok(spec),
            false => Err(format!("unexpected `{}` at the end of the format specification", &text[i..])),
        }
    }

    /// Whether the specification asks for an integer radix other than decimal.
    pub fn has_radix(&self) -> bool {
        self.radix != Radix::Decimal
    }

    /// The specification as written after the `:` of a hole (empty for the default one).
    pub fn text(&self) -> String {
        if self.trace {
            return "trace".into();
        }
        let mut s = String::new();
        let align = match self.align {
            Align::Auto => None,
            Align::Left => Some('<'),
            Align::Right => Some('>'),
            Align::Center => Some('^'),
        };
        if let Some(a) = align {
            if self.fill != b' ' {
                s.push(self.fill as char);
            }
            s.push(a);
        }
        if self.alternate {
            s.push('#');
        }
        if self.zero {
            s.push('0');
        }
        if self.width > 0 {
            s.push_str(&self.width.to_string());
        }
        if let Some(p) = self.precision {
            s.push_str(&format!(".{p}"));
        }
        s.push_str(match self.radix {
            Radix::Decimal => "",
            Radix::Hex => "x",
            Radix::HexUpper => "X",
            Radix::Octal => "o",
            Radix::Binary => "b",
        });
        s
    }
}

/// A part of a formatting template.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Piece {
    Text(Vec<u8>),
    /// the next value, formatted as specified
    Hole(FormatSpec),
    /// the next value of a derived `Fmt`: a variant takes the form of the formatter written to
    Nested,
}

/// The template of `pieces`: text with `{` and `}` doubled, holes as `{}`, `{:spec}` or `{*}` (a nested value).
pub fn template(pieces: &[Piece]) -> Vec<u8> {
    let mut out = Vec::new();
    for p in pieces {
        match p {
            Piece::Text(t) => {
                for &c in t {
                    out.push(c);
                    if c == b'{' || c == b'}' {
                        out.push(c);
                    }
                }
            }
            Piece::Nested => out.extend(b"{*}"),
            Piece::Hole(spec) => {
                out.push(b'{');
                let text = spec.text();
                if !text.is_empty() {
                    out.push(b':');
                    out.extend(text.bytes());
                }
                out.push(b'}');
            }
        }
    }
    out
}

/// The pieces of a template made by [`template`] (adjacent text joined).
pub fn pieces(template: &[u8]) -> Vec<Piece> {
    let mut out = Vec::new();
    let mut text = Vec::new();
    let mut i = 0;
    while i < template.len() {
        let c = template[i];
        if (c == b'{' || c == b'}') && template.get(i + 1) == Some(&c) {
            text.push(c);
            i += 2;
            continue;
        }
        if c == b'{' {
            let end = template[i..].iter().position(|&x| x == b'}').map_or(template.len(), |p| i + p);
            let inner = String::from_utf8_lossy(&template[i + 1..end]);
            if !text.is_empty() {
                out.push(Piece::Text(std::mem::take(&mut text)));
            }
            out.push(match &*inner {
                "*" => Piece::Nested,
                _ => Piece::Hole(inner.strip_prefix(':').map(FormatSpec::parse).and_then(Result::ok).unwrap_or_default()),
            });
            i = end + 1;
            continue;
        }
        text.push(c);
        i += 1;
    }
    if !text.is_empty() {
        out.push(Piece::Text(text));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn specifications() {
        let s = FormatSpec::parse("*>8").unwrap();
        assert_eq!((s.fill, s.align, s.width), (b'*', Align::Right, 8));
        let s = FormatSpec::parse("08.3").unwrap();
        assert_eq!((s.zero, s.width, s.precision), (true, 8, Some(3)));
        assert_eq!(FormatSpec::parse("x").unwrap().radix, Radix::Hex);
        assert_eq!(FormatSpec::parse("<4X").unwrap().text(), "<4X");
        assert!(FormatSpec::parse("q").unwrap_err().contains("unknown format"));
        assert!(FormatSpec::parse(".").is_err());
        assert!(FormatSpec::parse("8x!").is_err());
        let s = FormatSpec::parse("#").unwrap();
        assert!(s.alternate && s.text() == "#");
        let s = FormatSpec::parse("#>#10").unwrap();
        assert_eq!((s.fill, s.align, s.alternate, s.width, s.text().as_str()), (b'#', Align::Right, true, 10, "#>#10"));
    }

    #[test]
    fn templates_round_trip() {
        let spec = FormatSpec { width: 3, ..FormatSpec::default() };
        let ps = vec![
            Piece::Text(b"a{".to_vec()),
            Piece::Hole(FormatSpec::default()),
            Piece::Hole(spec),
            Piece::Text(b"}".to_vec()),
        ];
        let t = template(&ps);
        assert_eq!(t, b"a{{{}{:3}}}".to_vec());
        assert_eq!(pieces(&t), ps);
    }
}
