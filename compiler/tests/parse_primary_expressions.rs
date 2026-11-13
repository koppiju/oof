use mini_oof::datastructures::ir::legacy::ast::*;
use mini_oof::passes::legacy::parser::grammer;

// --------------------------------------------------------
// LITERALS
// --------------------------------------------------------

#[test]
fn parse_primary_literal_bool_true() {
    let source = "true";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::Bool(value)) => {
            assert_eq!(value, true);
        }
        _ => panic!("expected boolean literal"),
    }
}

#[test]
fn parse_primary_literal_bool_false() {
    let source = "false";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::Bool(value)) => {
            assert_eq!(value, false);
        }
        _ => panic!("expected boolean literal"),
    }
}

#[test]
fn parse_primary_literal_char_letter() {
    let source = "'a'";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::Char(value)) => {
            assert_eq!(value, 'a');
        }
        _ => panic!("expected character literal"),
    }
}

#[test]
fn parse_primary_literal_char_num() {
    let source = "'4'";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::Char(value)) => {
            assert_eq!(value, '4');
        }
        _ => panic!("expected character literal"),
    }
}

#[test]
fn parse_primary_literal_char_newline() {
    let source = "'\\n'";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::Char(value)) => {
            assert_eq!(value, '\n');
        }
        _ => panic!("expected character literal"),
    }
}

#[test]
fn parse_primary_literal_char_nul() {
    let source = "'\\0'";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::Char(value)) => {
            assert_eq!(value, '\0');
        }
        _ => panic!("expected character literal"),
    }
}

#[test]
fn parse_primary_literal_uint_small() {
    let source = "42";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::Int(value)) => {
            assert_eq!(value, 42);
        }
        _ => panic!("expected integer literal"),
    }
}

#[test]
fn parse_primary_literal_uint_large() {
    let source = "170141183460469231731687303715884105723";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::Int(value)) => {
            assert_eq!(value, 170_141_183_460_469_231_731_687_303_715_884_105_723);
        }
        _ => panic!("expected integer literal"),
    }
}

#[test]
fn parse_primary_literal_float() {
    let source = "12.625";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::Float(value)) => {
            assert_eq!(value, 12.625);
        }
        _ => panic!("expected float literal"),
    }
}

#[test]
fn parse_primary_literal_string() {
    let source = "\"Hello, world!\"";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::String(value)) => {
            assert_eq!(value, "Hello, world!");
        }
        _ => panic!("expected string literal"),
    }
}

#[test]
fn parse_primary_literal_string_empty() {
    let source = "\"\"";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::String(value)) => {
            assert_eq!(value, "");
        }
        _ => panic!("expected string literal"),
    }
}

#[test]
fn parse_primary_literal_string_with_escapes() {
    let source = "\"Hello, \\nworld!\\0\"";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::String(value)) => {
            assert_eq!(value, "Hello, \nworld!\0");
        }
        _ => panic!("expected string literal"),
    }
}

// --------------------------------------------------------
// IDENTIFIERS
// --------------------------------------------------------

#[test]
fn parse_primary_identifier_underline() {
    let source = "_";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Identifier(value) => {
            assert_eq!(value, "_");
        }
        _ => panic!("expected identifier"),
    }
}

#[test]
fn parse_primary_identifier_short() {
    let source = "a";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Identifier(value) => {
            assert_eq!(value, "a");
        }
        _ => panic!("expected identifier"),
    }
}

#[test]
fn parse_primary_identifier_long() {
    let source = "abcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyz";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Identifier(value) => {
            assert_eq!(
                value,
                "abcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyzabcdefghijklmnopqrstuvwxyz"
            );
        }
        _ => panic!("expected identifier"),
    }
}

// --------------------------------------------------------
// BRACKETS
// --------------------------------------------------------

#[test]
fn parse_primary_brackets_around_primary() {
    let source = "(42)";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Literal(Literal::Int(value)) => {
            assert_eq!(value, 42);
        }
        _ => panic!("expected integer literal"),
    }
}

#[test]
fn parse_primary_brackets_around_composite() {
    let source = "(42 + 23)";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Binary {
            left,
            operator,
            right,
        } => {
            assert!(matches!(operator.node, Operator::Add));

            match *left.node {
                Expression::Literal(Literal::Int(value)) => {
                    assert_eq!(value, 42);
                }
                _ => panic!("expected lhs integer literal"),
            }

            match *right.node {
                Expression::Literal(Literal::Int(value)) => {
                    assert_eq!(value, 23);
                }
                _ => panic!("expected rhs integer literal"),
            }
        }
        _ => panic!("expected binary addition expression"),
    }
}

#[test]
fn parse_primary_brackets_nested() {
    let source = "((42 + 23) * (42 + 23))";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::Binary {
            left,
            operator,
            right,
        } => {
            assert!(matches!(operator.node, Operator::Multiply));

            match *left.node {
                Expression::Binary {
                    left,
                    operator,
                    right,
                } => {
                    assert!(matches!(operator.node, Operator::Add));

                    match *left.node {
                        Expression::Literal(Literal::Int(value)) => {
                            assert_eq!(value, 42);
                        }
                        _ => panic!("expected lhs/lhs integer literal"),
                    }

                    match *right.node {
                        Expression::Literal(Literal::Int(value)) => {
                            assert_eq!(value, 23);
                        }
                        _ => panic!("expected lhs/rhs integer literal"),
                    }
                }
                _ => panic!("expected lhs addition expression"),
            }

            match *right.node {
                Expression::Binary {
                    left,
                    operator,
                    right,
                } => {
                    assert!(matches!(operator.node, Operator::Add));

                    match *left.node {
                        Expression::Literal(Literal::Int(value)) => {
                            assert_eq!(value, 42);
                        }
                        _ => panic!("expected rhs/lhs integer literal"),
                    }

                    match *right.node {
                        Expression::Literal(Literal::Int(value)) => {
                            assert_eq!(value, 23);
                        }
                        _ => panic!("expected rhs/rhs integer literal"),
                    }
                }
                _ => panic!("expected rhs addition expression"),
            }
        }
        _ => panic!("expected binary multiplication expression"),
    }
}

// --------------------------------------------------------
// LIST
// --------------------------------------------------------

#[test]
fn parse_primary_list_empty() {
    let source = "[]";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::List(value) => {
            assert_eq!(value.len(), 0);
        }
        _ => panic!("expected identifier"),
    }
}

#[test]
fn parse_primary_list_single_elem() {
    let source = "[42]";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::List(value) => {
            assert_eq!(value.len(), 1);
        }
        _ => panic!("expected identifier"),
    }
}

#[test]
fn parse_primary_list_multi_elem() {
    let source = "[42, 43, 44, 45]";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::List(value) => {
            assert_eq!(value.len(), 4);
        }
        _ => panic!("expected identifier"),
    }
}

#[test]
fn parse_primary_list_initializer() {
    let source = "[0; 16]";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    match *result.unwrap().node {
        Expression::ListInitializer {
            init_elem: _,
            n_elements,
        } => {
            assert_eq!(n_elements, 16);
        }
        _ => panic!("expected identifier"),
    }
}

// --------------------------------------------------------
// CONSTRUCTORS
// --------------------------------------------------------

#[test]
fn parse_primitive_ctor() {
    let source = "int(3)";
    let result = grammer::ExprParser::new().parse(source);
    assert!(result.is_ok(), "parser error: {:?}", result.err().unwrap());

    let Expression::Unary {
        operator: call_operator,
        operand: constructor,
    } = *result.unwrap().node
    else {
        panic!("expected constructor call");
    };
    assert!(matches!(call_operator.node, Operator::Call(arguments) if arguments.len() == 1));
    assert!(matches!(*constructor.node, Expression::Identifier(name) if name == "int"));
}
