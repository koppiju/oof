use mini_oof_compiler::passes::parser::grammer;
use mini_oof_compiler::datastructures::ir::ast::*;

#[test]
fn iteral_bool_true() {
    let source = "true";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::Bool( value) ) => {
            assert_eq!(value, true);
        },
        _ => panic!("expected boolean literal"),
    }
}

#[test]
fn literal_bool_false() {
    let source = "false";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::Bool( value) ) => {
            assert_eq!(value, false);
        },
        _ => panic!("expected boolean literal"),
    }
}

#[test]
fn literal_char_letter() {
    let source = "'a'";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::Char( value) ) => {
            assert_eq!(value, 'a');
        },
        _ => panic!("expected character literal"),
    }
}

#[test]
fn literal_char_num() {
    let source = "'4'";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::Char( value) ) => {
            assert_eq!(value, '4');
        },
        _ => panic!("expected character literal"),
    }
}

#[test]
fn literal_char_newline() {
    let source = "'\\n'";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::Char( value) ) => {
            assert_eq!(value, '\n');
        },
        _ => panic!("expected character literal"),
    }
}

#[test]
fn literal_char_nul() {
    let source = "'\\0'";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::Char( value) ) => {
            assert_eq!(value, '\0');
        },
        _ => panic!("expected character literal"),
    }
}

#[test]
fn literal_uint_small() {
    let source = "42";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::Int( value) ) => {
            assert_eq!(value, 42);
        },
        _ => panic!("expected integer literal"),
    }
}

#[test]
fn literal_uint_large() {
    let source = "170141183460469231731687303715884105723";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::Int( value) ) => {
            assert_eq!(value, 170_141_183_460_469_231_731_687_303_715_884_105_723);
        },
        _ => panic!("expected integer literal"),
    }
}

#[test]
fn literal_float() {
    let source = "3.1415";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::Float( value) ) => {
            assert_eq!(value, 3.1415);
        },
        _ => panic!("expected float literal"),
    }
}

#[test]
fn literal_string() {
    let source = "\"Hello, world!\"";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::String( value) ) => {
            assert_eq!(value, "Hello, world!");
        },
        _ => panic!("expected string literal"),
    }
}

#[test]
fn literal_string_empty() {
    let source = "\"\"";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::String( value) ) => {
            assert_eq!(value, "");
        },
        _ => panic!("expected string literal"),
    }
}

#[test]
fn literal_string_with_escapes() {
    let source = "\"Hello, \\nworld!\\0\"";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal( Literal::String( value) ) => {
            assert_eq!(value, "Hello, \nworld!\0");
        },
        _ => panic!("expected string literal"),
    }
}