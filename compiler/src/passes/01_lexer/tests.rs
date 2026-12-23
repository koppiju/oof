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
