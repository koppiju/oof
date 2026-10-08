use crate::datastructures::ir::ast::{
    CompositeDatatype, Datatype, Expression, Located, LocatedDatatype, LocatedExpression, Operator,
    PrimitiveDatatype,
};

fn primitive_datatype(name: &str) -> Option<PrimitiveDatatype> {
    match name {
        "void" => Some(PrimitiveDatatype::Void),
        "bool" => Some(PrimitiveDatatype::Bool),
        "char" => Some(PrimitiveDatatype::Char),
        "int" => Some(PrimitiveDatatype::Int),
        "float" => Some(PrimitiveDatatype::Float),
        _ => None,
    }
}

fn type_path_to_string(expr: LocatedExpression) -> String {
    let Located { node, .. } = expr;

    match *node {
        Expression::Identifier(name) => name,
        Expression::Binary {
            left,
            operator,
            right,
        } => match operator.node {
            Operator::NamespaceResolution => {
                format!(
                    "{}::{}",
                    type_path_to_string(left),
                    type_path_to_string(right)
                )
            }
            _ => unreachable!("invalid operator in type path"),
        },
        _ => unreachable!("invalid expression in type path"),
    }
}

pub fn expr_to_type(expr: LocatedExpression) -> LocatedDatatype {
    let lo = expr.location.lo;
    let hi = expr.location.hi;

    match *expr.node {
        Expression::Identifier(name) => {
            if let Some(primitive) = primitive_datatype(&name) {
                LocatedDatatype::new(
                    lo,
                    hi,
                    Box::new(Datatype::Primitive(Located::new(lo, hi, primitive))),
                )
            } else {
                LocatedDatatype::new(
                    lo,
                    hi,
                    Box::new(Datatype::Custom(Located::new(lo, hi, name))),
                )
            }
        }
        Expression::Binary {
            left,
            operator,
            right,
        } => match operator.node {
            Operator::NamespaceResolution => LocatedDatatype::new(
                lo,
                hi,
                Box::new(Datatype::Custom(Located::new(
                    lo,
                    hi,
                    format!(
                        "{}::{}",
                        type_path_to_string(left),
                        type_path_to_string(right)
                    ),
                ))),
            ),
            _ => unreachable!("invalid binary operator in type expression"),
        },
        Expression::Unary { operator, operand } => {
            let composite = match operator.node {
                Operator::Deref => match *operand.node {
                    Expression::List(items) => {
                        let mut items = items;
                        assert!(
                            items.len() == 1,
                            "vector type expects exactly one element type"
                        );
                        CompositeDatatype::Vector{ base: expr_to_type(items.remove(0)), is_mut: false }
                    }
                    other => CompositeDatatype::Pointer{
                        base: expr_to_type(LocatedExpression::new(
                            operand.location.lo,
                            operand.location.hi,
                            Box::new(other),
                        )),
                        is_mut: false
                    }
                },
                Operator::AddressOf => match *operand.node {
                    Expression::List(items) => {
                        let mut items = items;
                        assert!(
                            items.len() == 1,
                            "slice type expects exactly one element type"
                        );
                        CompositeDatatype::Slice{ base: expr_to_type(items.remove(0)), is_mut: false }
                    }
                    other => CompositeDatatype::Reference{
                        base: expr_to_type(LocatedExpression::new(
                            operand.location.lo,
                            operand.location.hi,
                            Box::new(other),
                        )),
                        is_mut: false
                    },
                },
                Operator::MutableBorrow => match *operand.node {
                    Expression::List(items) => {
                        let mut items = items;
                        assert!(
                            items.len() == 1,
                            "slice type expects exactly one element type"
                        );
                        CompositeDatatype::Slice{ base: expr_to_type(items.remove(0)), is_mut: true }
                    }
                    other => CompositeDatatype::Reference{
                        base: expr_to_type(LocatedExpression::new(
                            operand.location.lo,
                            operand.location.hi,
                            Box::new(other),
                        )),
                        is_mut: true
                    },
                },
                Operator::MutablePointerType => CompositeDatatype::Pointer{ base: expr_to_type(operand), is_mut: true },
                Operator::RawPointerType => CompositeDatatype::RawPointer{ base: expr_to_type(operand), is_mut: false },
                Operator::OptionalType => CompositeDatatype::Option(expr_to_type(operand)),
                _ => unreachable!("invalid unary operator '{:#?}' in type expression", operator.node),
            };

            LocatedDatatype::new(
                lo,
                hi,
                Box::new(Datatype::Composite(Located::new(lo, hi, composite))),
            )
        }
        Expression::ListInitializer {
            init_elem,
            n_elements,
        } => LocatedDatatype::new(
            lo,
            hi,
            Box::new(Datatype::Composite(Located::new(
                lo,
                hi,
                CompositeDatatype::Array {
                    element_type: expr_to_type(init_elem),
                    size: n_elements,
                },
            ))),
        ),
        Expression::List(mut init_elem) => {
            assert!(
                init_elem.len() == 1,
                "invalid vector type -> should become a diagnostic!",
            );

            let base_type = expr_to_type(init_elem.remove(0));
            LocatedDatatype::new(
                lo,
                hi,
                Box::new(Datatype::Composite(Located::new(
                    lo,
                    hi,
                    CompositeDatatype::Vector{base: base_type, is_mut: false},
                ))),
            )
        }
        _ => unreachable!("invalid expression in type expression {:?}", expr),
    }
}
