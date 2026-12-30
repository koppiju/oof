use super::*;

fn kinds(src: &str) -> Vec<TokenKind> {
    let (tokens, errors) = lex(src);
    assert!(errors.is_empty(), "unexpected errors: {:?}", errors);
    tokens.into_iter().map(|t| t.kind).filter(|k| *k != TokenKind::Eof).collect()
}

fn errors(src: &str) -> Vec<String> {
    lex(src).1.into_iter().map(|e| e.msg).collect()
}

fn int(value: u64) -> TokenKind {
    TokenKind::Int { value, suffix: None }
}

#[test]
fn identifiers_and_keywords() {
    assert_eq!(
        kinds("mut var x_1 Self self"),
        vec![
            TokenKind::Keyword(Keyword::Mut),
            TokenKind::Ident("var".into()),
            TokenKind::Ident("x_1".into()),
            TokenKind::Keyword(Keyword::SelfType),
            TokenKind::Ident("self".into()),
        ]
    );
}

#[test]
fn longest_match_punctuation() {
    assert_eq!(
        kinds("a!!b ?? c?! <<= ..= .. :: => -> ?. ?-> ?.."),
        vec![
            TokenKind::Ident("a".into()),
            TokenKind::Punct(Punct::BangBang),
            TokenKind::Ident("b".into()),
            TokenKind::Punct(Punct::QuestionQuestion),
            TokenKind::Ident("c".into()),
            TokenKind::Punct(Punct::QuestionBang),
            TokenKind::Punct(Punct::ShlEq),
            TokenKind::Punct(Punct::DotDotEq),
            TokenKind::Punct(Punct::DotDot),
            TokenKind::Punct(Punct::ColonColon),
            TokenKind::Punct(Punct::FatArrow),
            TokenKind::Punct(Punct::Arrow),
            TokenKind::Punct(Punct::QuestionDot),
            TokenKind::Punct(Punct::QuestionArrow),
            TokenKind::Punct(Punct::Question),
            TokenKind::Punct(Punct::DotDot),
        ]
    );
}

#[test]
fn nested_block_comments() {
    assert_eq!(kinds("1 /* a /* b */ c */ 2 // rest\n3"), vec![int(1), int(2), int(3)]);
    assert_eq!(errors("/* /* */"), vec!["unterminated block comment".to_string()]);
}

#[test]
fn integer_literals() {
    assert_eq!(
        kinds("0 1_000 0xff 0b1010 0o17 7u8 18446744073709551615"),
        vec![
            int(0),
            int(1000),
            int(255),
            int(10),
            int(15),
            TokenKind::Int { value: 7, suffix: Some(IntSuffix::U8) },
            int(u64::MAX),
        ]
    );
    assert_eq!(errors("18446744073709551616"), vec!["integer literal is too large".to_string()]);
    assert_eq!(errors("7u7"), vec!["invalid suffix 'u7' for an integer literal".to_string()]);
}

#[test]
fn float_literals() {
    assert_eq!(
        kinds("1.5 2e3 1.0e-2 3f32"),
        vec![
            TokenKind::Float { value: 1.5, suffix: None },
            TokenKind::Float { value: 2000.0, suffix: None },
            TokenKind::Float { value: 0.01, suffix: None },
            TokenKind::Float { value: 3.0, suffix: Some(FloatSuffix::F32) },
        ]
    );
}

#[test]
fn ranges_and_field_access_are_not_floats() {
    assert_eq!(
        kinds("0..10 t.0"),
        vec![
            int(0),
            TokenKind::Punct(Punct::DotDot),
            int(10),
            TokenKind::Ident("t".into()),
            TokenKind::Punct(Punct::Dot),
            int(0),
        ]
    );
}

#[test]
fn element_indexes_after_a_dot_are_integers() {
    let dot = TokenKind::Punct(Punct::Dot);
    let t = TokenKind::Ident("t".into());
    assert_eq!(kinds("t.0.1"), vec![t.clone(), dot.clone(), int(0), dot.clone(), int(1)]);
    assert_eq!(kinds("t.1.0.2"), vec![t, dot.clone(), int(1), dot.clone(), int(0), dot, int(2)]);
    assert_eq!(kinds("x = 0.5"), vec![TokenKind::Ident("x".into()), TokenKind::Punct(Punct::Eq), TokenKind::Float { value: 0.5, suffix: None }]);
}

#[test]
fn char_literals() {
    assert_eq!(
        kinds(r"'a' '\n' '\x41' '\''"),
        vec![TokenKind::Char(b'a'), TokenKind::Char(b'\n'), TokenKind::Char(0x41), TokenKind::Char(b'\'')]
    );
    assert_eq!(errors("'ab'").len(), 1);
    assert_eq!(
        errors("'outer: loop {}"),
        vec!["oof has no loop labels; `break` and `continue` apply to the innermost loop".to_string()]
    );
    assert_eq!(errors(r"'\q'"), vec!["unknown escape sequence".to_string()]);
}

#[test]
fn string_literals() {
    assert_eq!(kinds(r#""hi\t\"x\"""#), vec![TokenKind::Str(b"hi\t\"x\"".to_vec())]);
    assert_eq!(kinds("\"äö\""), vec![TokenKind::Str("äö".as_bytes().to_vec())]);
    assert_eq!(errors("\"open"), vec!["unterminated string literal".to_string()]);
}

/// The value of the single string literal in `src`.
fn value(src: &str) -> String {
    let [TokenKind::Str(bytes)] = &kinds(src)[..] else { panic!("not a single string literal: {src}") };
    String::from_utf8(bytes.clone()).unwrap()
}

#[test]
fn raw_strings() {
    assert_eq!(value(r##"r"\d+\n""##), "\\d+\\n");
    assert_eq!(value(r##"r"C:\""##), "C:\\");
    assert_eq!(value(r###"r#"say "hi""#"###), "say \"hi\"");
    assert_eq!(value(r####"r##"a"# b"##"####), "a\"# b");
    assert_eq!(value(r##"r#"""#"##), "\"");
    assert_eq!(value(r##"r#""a""#"##), "\"a\"");
    assert_eq!(value(r#"r"""#), "");
    // `r` directly before a quote only
    let name = TokenKind::Ident("r".into());
    assert_eq!(kinds("r \"a\""), vec![name.clone(), TokenKind::Str(b"a".to_vec())]);
    assert_eq!(kinds("r#own"), vec![name, TokenKind::Punct(Punct::Hash), TokenKind::Ident("own".into())]);
    assert_eq!(kinds("for\"a\""), vec![TokenKind::Keyword(Keyword::For), TokenKind::Str(b"a".to_vec())]);
}

#[test]
fn strings_over_several_lines() {
    assert_eq!(value("\"\"\"\n  a\n    b\n\n  c\n  \"\"\""), "a\n  b\n\nc");
    assert_eq!(value("\"\"\"\na\n\"\"\""), "a");
    assert_eq!(value("\"\"\"  \n\"\"\""), "", "no line");
    assert_eq!(value("\"\"\"\n\n\"\"\""), "", "one empty line");
    assert_eq!(value("\"\"\"\na\n\n\"\"\""), "a\n", "an empty line at the end is a line break at the end");
    // escapes; the indentation is that of the source, not of the text
    assert_eq!(value("\"\"\"\n  \\ta\\n \"b\" \\\"\"\" \"\"\n  \"\"\""), "\ta\n \"b\" \"\"\" \"\"");
    // blank lines may be shorter than the indentation, and keep what is longer
    assert_eq!(value("\"\"\"\n    a\n  \n      \n    \"\"\""), "a\n\n  ");
    // the line breaks are `\n`, whatever the file has
    assert_eq!(value("\"\"\"\r\n  a\r\n\r\n  b\r\n  \"\"\""), "a\n\nb");
    assert_eq!(value("r\"\"\"\n  \\d\\\n  b\n  \"\"\""), "\\d\\\nb");
    assert_eq!(value("r#\"\"\"\n  a \"\"\"\n  \"\"\"#"), "a \"\"\"");
}

#[test]
fn fstrings_over_several_lines() {
    let text = |t: &str| FPart::Text(t.as_bytes().to_vec());
    let src = "f\"\"\"\n    {{ {x:>4} }}\n    {f(\"a\")} \"\"\n    \"\"\"";
    let [TokenKind::FStr(parts)] = &kinds(src)[..] else { panic!() };
    let [FPart::Text(open), FPart::Hole(x), close, FPart::Hole(call), end] = &parts[..] else { panic!("{parts:?}") };
    assert_eq!((&open[..], close, end), (&b"{ "[..], &text(" }\n"), &text(" \"\"")));
    assert_eq!(&src[x.span.lo..x.span.hi], "{x:>4}");
    assert_eq!(&src[call.span.lo..call.span.hi], "{f(\"a\")}");
    assert!(!call.tokens[0].newline_before);
}

/// The tokens of the holes of the single f-string in `src`, rendered as their kinds.
fn hole_tokens(src: &str) -> Vec<Vec<TokenKind>> {
    let tokens = kinds(src);
    let [TokenKind::FStr(parts)] = tokens.as_slice() else { panic!("not a single f-string: {src}") };
    let holes = parts.iter().filter_map(|p| match p {
        FPart::Hole(h) => Some(h.tokens.iter().map(|t| t.kind.clone()).filter(|k| *k != TokenKind::Eof).collect()),
        FPart::Text(_) => None,
    });
    holes.collect()
}

#[test]
fn fstring_holes_contain_ordinary_literals() {
    let call = |arg: &[u8]| {
        let ident = |s: &str| TokenKind::Ident(s.to_string());
        let punct = TokenKind::Punct;
        vec![ident("f"), punct(Punct::LParen), TokenKind::Str(arg.to_vec()), punct(Punct::RParen)]
    };
    assert_eq!(hole_tokens(r#"f"{f("17")}""#), vec![call(b"17")]);
    // `\"` inside a hole stands for `"`
    assert_eq!(hole_tokens(r#"f"{f(\"17\")}""#), vec![call(b"17")]);
    // braces and quotes inside literals, escapes resolved as in any string
    assert_eq!(hole_tokens(r#"f"{f("}{\"")} {f(\"a\n\")}""#), vec![call(b"}{\""), call(b"a\n")]);
    assert_eq!(hole_tokens(r#"f"{'"'}""#), vec![vec![TokenKind::Char(b'"')]]);
    let [inner] = &hole_tokens(r#"f"{f"<{x}>"}""#)[..] else { panic!() };
    assert!(matches!(inner[..], [TokenKind::FStr(_)]));
    assert_eq!(hole_tokens("f\"{ {x} }\"")[0].len(), 3);
}

/// The errors of `src` with the source text they point at and the texts of their labels.
fn located_errors(src: &str) -> Vec<(String, &str, Vec<&str>)> {
    let text = |s: Span| &src[s.lo..s.hi];
    let errors = lex(src).1.into_iter();
    errors.map(|e| (e.msg, text(e.loc), e.labels.iter().map(|(s, _)| text(*s)).collect())).collect()
}

#[test]
fn malformed_fstrings_are_reported_at_the_fstring() {
    let expected = (String::from("unterminated hole in an f-string"), "{", vec!["f\""]);
    let unclosed_hole = |src| expected == located_errors(src)[0];
    // the hole would have to continue on the next line
    assert!(unclosed_hole("p(f\"{x\")\nq()\n"));
    assert!(unclosed_hole("p(f\"{x:>4\")\nq()\n"));
    // the string inside the hole swallows the f-string's closing quote
    assert!(unclosed_hole("p(f\"{g(\"a)}\")\nq()\n"));
    for src in ["p(f\"{x\")\nq()\n", "p(f\"{g(\"a)}\")\nq()\n", "p(f\"{a(\\\"x)}\")\nq()\n"] {
        assert_eq!(lex(src).1.len(), 1, "{src}");
        // lexing resumes after the f-string on its line
        let (tokens, _) = lex(src);
        let kinds: Vec<_> = tokens.into_iter().map(|t| t.kind).collect();
        let rest = &kinds[kinds.iter().position(|k| *k == TokenKind::Error).unwrap() + 1..];
        assert_eq!(rest[0], TokenKind::Punct(Punct::RParen), "{src}");
        assert_eq!(rest[1], TokenKind::Ident("q".to_string()), "{src}");
    }
    let escaped = located_errors("p(f\"{a(\\\"x)}\")\n");
    assert_eq!(escaped[0].0, "unterminated string literal in a hole of an f-string");
    assert_eq!(escaped[0].1, "\\\"");
    let stray = located_errors("f\"a}b\"");
    assert_eq!(stray, vec![("a single `}` in an f-string must be doubled".to_string(), "}", vec!["f\""])]);
    assert_eq!(located_errors("f\"ab\n")[0].1, "f\"ab");
    assert_eq!(kinds("f\"{{a}}\""), vec![TokenKind::FStr(vec![FPart::Text(b"{a}".to_vec())])]);
}

/// The single error of `src`: its message, the text it points at, the texts of its labels and its hint.
fn error(src: &str) -> (String, String, Vec<String>, String) {
    let errors = lex(src).1;
    let [e] = &errors[..] else { panic!("not a single error: {errors:?}") };
    let text = |s: Span| src[s.lo..s.hi].to_string();
    (e.msg.clone(), text(e.loc), e.labels.iter().map(|(s, _)| text(*s)).collect(), e.hint.to_string())
}

#[test]
fn unterminated_texts() {
    let (msg, at, _, hint) = error("f(\"ab\ng");
    assert_eq!((&msg[..], &at[..]), ("unterminated string literal", "\"ab"));
    assert!(hint.contains("starts with `\"\"\"` at the end of a line"), "{hint}");
    // a backslash does not take the line break with it
    assert_eq!(error("f(\"ab\\\ng").1, "\"ab\\");
    let (msg, at, labels, hint) = error("r#\"ab\" c\ng");
    assert_eq!((&msg[..], &at[..]), ("unterminated raw string literal", "r#\"ab\" c"));
    assert_eq!(labels, vec!["\""]);
    assert!(hint.starts_with("close it with `\"#` on the same line"), "{hint}");
    let (msg, at, ..) = error("x := \"\"\"\n  ab\n  c");
    assert_eq!((&msg[..], &at[..]), ("unterminated string literal", "\"\"\""));
    let (_, at, labels, _) = error("r#\"\"\"\n  ab\n  \"\"\"\n");
    assert_eq!((&at[..], labels), ("r#\"\"\"", vec!["\"\"\"".to_string()]));
}

#[test]
fn misplaced_quotes_of_texts_over_several_lines() {
    let (msg, at, labels, _) = error("\"\"\" ab \n  c\n  \"\"\" d");
    assert_eq!((&msg[..], &at[..]), ("a text over several lines starts on the line after its opening `\"\"\"`", "ab"));
    assert_eq!(labels, vec!["\"\"\""]);
    let (_, at, _, hint) = error("f(\"\"\"ab\"\"\")");
    assert_eq!(at, "ab\"\"\"");
    assert!(hint.starts_with("write a text on one line with single quotes"), "{hint}");
    let (msg, at, labels, _) = error("f\"\"\"\n  ab\"\"\" + 1");
    assert!(msg.starts_with("the closing quotes of a text over several lines must be the first"), "{msg}");
    assert_eq!((&at[..], labels), ("\"\"\"", vec!["f\"\"\"".to_string()]));
}

#[test]
fn indentation_of_texts_over_several_lines() {
    let (msg, at, labels, _) = error("\"\"\"\n    a\n  b c\nd\n    \"\"\"");
    assert_eq!((&msg[..], &at[..]), ("this line is indented less than the closing quotes of the text", "b c"));
    assert_eq!(labels, vec!["\"\"\"", "d"]);
    let (msg, at, ..) = error("\"\"\"\n\ta\n    \"\"\"");
    assert_eq!((&msg[..], &at[..]), ("this line is indented with other blanks than the closing quotes of the text", "\t"));
}

#[test]
fn escapes_in_texts() {
    let (msg, at, _, hint) = error(r#""\d+""#);
    assert_eq!((&msg[..], &at[..]), ("unknown escape sequence", r"\d"));
    assert!(hint.contains(r#"`r"\d"`"#), "{hint}");
    assert!(!error(r#"f"\d+""#).3.contains("raw"), "there are no raw f-strings");
    // located on its line, whole characters only
    let (_, at, labels, _) = error("\"\"\"\n  a\n  b\\ä\n  \"\"\"");
    assert_eq!((&at[..], labels), ("\\ä", vec!["\"\"\"".to_string()]));
    let (msg, at, ..) = error("\"\"\"\n  a\\\n  b\n  \"\"\"");
    assert_eq!((&msg[..36], &at[..]), ("a backslash at the end of a line is ", "\\"));
}

#[test]
fn holes_in_texts_over_several_lines() {
    // the other lines are lexed all the same
    let src = "f\"\"\"\n  {x\n  a}\n  \"\"\" g";
    let found: Vec<_> = located_errors(src).into_iter().map(|(msg, at, _)| (msg, at)).collect();
    let unclosed = ("unterminated hole in an f-string".to_string(), "{");
    assert_eq!(found, vec![unclosed, ("a single `}` in an f-string must be doubled".to_string(), "}")]);
    assert_eq!(lex(src).0[1].kind, TokenKind::Ident("g".into()));
    let (msg, at, ..) = error("f\"{g(\"\"\"\n  a\n");
    assert!(msg.starts_with("a text over several lines cannot stand in a hole"), "{msg}");
    assert_eq!(at, "\"\"\"");
}

#[test]
fn newline_before() {
    let (tokens, _) = lex("a b\nc /* x\n */ d // e\n f");
    let flags: Vec<bool> = tokens.iter().map(|t| t.newline_before).collect();
    assert_eq!(flags, vec![false, false, true, true, true, false]);
}

#[test]
fn locations() {
    let (tokens, _) = lex("ab  12");
    assert_eq!(tokens[0].loc, Span { lo: 0, hi: 2 });
    assert_eq!(tokens[1].loc, Span { lo: 4, hi: 6 });
    assert_eq!(tokens[2].kind, TokenKind::Eof);
}

#[test]
fn invalid_characters_are_reported_and_skipped() {
    let (tokens, errors) = lex("a ` b");
    assert_eq!(errors.len(), 1);
    assert_eq!(tokens.len(), 4); // a, error, b, eof
}
