use crate::datastructures::ir::legacy::ast::{
    CompositeDatatype, Datatype, Expression, Located, LocatedDatatype, LocatedExpression, Operator,
    PrimitiveDatatype,
};

/// message and location (lo, hi) of an expression that does not denote a type
pub type TypeExprError = (&'static str, usize, usize);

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

fn type_path_to_string(expr: LocatedExpression) -> Result<String, TypeExprError> {
    let Located { node, location, .. } = expr;

    Ok(match *node {
        Expression::Identifier(name) => name,
        Expression::Binary {
            left,
            operator,
            right,
        } => match operator.node {
            Operator::NamespaceResolution => {
                format!(
                    "{}::{}",
                    type_path_to_string(left)?,
                    type_path_to_string(right)?
                )
            }
            _ => return Err(("invalid operator in type path", location.lo, location.hi)),
        },
        _ => return Err(("invalid expression in type path", location.lo, location.hi)),
    })
}

pub fn expr_to_type(expr: LocatedExpression) -> Result<LocatedDatatype, TypeExprError> {
    let lo = expr.location.lo;
    let hi = expr.location.hi;

    Ok(match *expr.node {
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
                        type_path_to_string(left)?,
                        type_path_to_string(right)?
                    ),
                ))),
            ),
            _ => return Err(("invalid binary operator in type expression", lo, hi)),
        },
        Expression::Unary { operator, operand } => {
            let composite = match operator.node {
                Operator::Deref => match *operand.node {
                    Expression::List(items) => {
                        let mut items = items;
                        if !(items.len() == 1) {
                            return Err(("vector type expects exactly one element type", lo, hi));
                        }
                        CompositeDatatype::Vector{ base: expr_to_type(items.remove(0))?, is_mut: false }
                    }
                    other => CompositeDatatype::Pointer{
                        base: expr_to_type(LocatedExpression::new(
                            operand.location.lo,
                            operand.location.hi,
                            Box::new(other),
                        ))?,
                        is_mut: false
                    }
                },
                Operator::AddressOf => match *operand.node {
                    Expression::List(items) => {
                        let mut items = items;
                        if !(items.len() == 1) {
                            return Err(("slice type expects exactly one element type", lo, hi));
                        }
                        CompositeDatatype::Slice{ base: expr_to_type(items.remove(0))?, is_mut: false }
                    }
                    other => CompositeDatatype::Reference{
                        base: expr_to_type(LocatedExpression::new(
                            operand.location.lo,
                            operand.location.hi,
                            Box::new(other),
                        ))?,
                        is_mut: false
                    },
                },
                Operator::MutableBorrow => match *operand.node {
                    Expression::List(items) => {
                        let mut items = items;
                        if !(items.len() == 1) {
                            return Err(("slice type expects exactly one element type", lo, hi));
                        }
                        CompositeDatatype::Slice{ base: expr_to_type(items.remove(0))?, is_mut: true }
                    }
                    other => CompositeDatatype::Reference{
                        base: expr_to_type(LocatedExpression::new(
                            operand.location.lo,
                            operand.location.hi,
                            Box::new(other),
                        ))?,
                        is_mut: true
                    },
                },
                Operator::MutablePointerType => CompositeDatatype::Pointer{ base: expr_to_type(operand)?, is_mut: true },
                Operator::RawPointerType => CompositeDatatype::RawPointer{ base: expr_to_type(operand)?, is_mut: false },
                Operator::OptionalType => CompositeDatatype::Option(expr_to_type(operand)?),
                _ => return Err(("invalid unary operator in type expression", lo, hi)),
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
                    element_type: expr_to_type(init_elem)?,
                    size: n_elements,
                },
            ))),
        ),
        Expression::List(mut init_elem) => {
            if !(init_elem.len() == 1) {
                            return Err(("invalid vector type -> should become a diagnostic!", lo, hi));
                        }

            let base_type = expr_to_type(init_elem.remove(0))?;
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
        _ => return Err(("expected a type", lo, hi)),
    })
}
