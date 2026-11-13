use crate::datastructures::context::{Context, Ty, TypeId};
use crate::datastructures::ir::legacy::ast::{Expression, LocatedExpression};
use crate::passes::legacy::resolver::{BOOL_TY_ID, CHAR_TY_ID, FLOAT_TY_ID, INT_TY_ID};

pub fn can_weaken_pointer_mutability(ctx: &Context, from: TypeId, to: TypeId) -> bool {
    matches!(
        (&ctx.types[from.0], &ctx.types[to.0]),
        (
            Ty::Pointer { base: from_base, is_mut: true },
            Ty::Pointer { base: to_base, is_mut: false },
        ) if from_base == to_base
    )
}

pub fn can_borrow_pointer_as_reference(ctx: &Context, from: TypeId, to: TypeId) -> bool {
    matches!(
        (&ctx.types[from.0], &ctx.types[to.0]),
        (
            Ty::Pointer {
                base: from_base,
                is_mut: from_mut,
            },
            Ty::Reference {
                base: to_base,
                is_mut: to_mut,
            },
        ) if from_base == to_base && (!to_mut || *from_mut)
    )
}

pub fn can_weaken_reference_mutability(ctx: &Context, from: TypeId, to: TypeId) -> bool {
    matches!(
        (&ctx.types[from.0], &ctx.types[to.0]),
        (
            Ty::Reference { base: from_base, is_mut: true },
            Ty::Reference { base: to_base, is_mut: false },
        ) if from_base == to_base
    )
}

pub fn is_implicitly_convertable_from(ctx: &Context, value: &LocatedExpression, to: TypeId) -> bool {
    match &*value.node {
        Expression::Unsafe(inner) => return is_implicitly_convertable_from(ctx, inner, to),
        Expression::Block(expressions, false) => {
            return expressions
                .last()
                .is_some_and(|last| is_implicitly_convertable_from(ctx, last, to));
        }
        _ => (),
    }

    let from = ctx.type_of[&value.node_id];
    if let (
        Ty::Array(from_base, _),
        Ty::Slice {
            base: to_base,
            is_mut: true,
        },
    ) = (&ctx.types[from.0], &ctx.types[to.0])
    {
        return from_base == to_base && super::is_mutable_place(ctx, value);
    }

    is_implicitly_convertable(ctx, from, to)
}

pub fn is_implicitly_convertable(ctx: &Context, from: TypeId, to: TypeId) -> bool {
    if from == to
        || can_weaken_pointer_mutability(ctx, from, to)
        || can_weaken_reference_mutability(ctx, from, to)
    {
        return true;
    }

    // bool -> char, bool -> int, bool -> float
    if from.0 == BOOL_TY_ID && (to.0 == CHAR_TY_ID || to.0 == INT_TY_ID || to.0 == FLOAT_TY_ID) {
        return true;
    }
    // char -> int, char -> float
    else if from.0 == CHAR_TY_ID && (to.0 == INT_TY_ID || to.0 == FLOAT_TY_ID) {
        return true;
    }
    // int -> float
    else if from.0 == INT_TY_ID && to.0 == FLOAT_TY_ID {
        return true;
    }

    let from_ty = &ctx.types[from.0];
    let to_ty = &ctx.types[to.0];

    match from_ty {
        Ty::Array(from_base, _) => {
            let base_from_id = ctx.get_type(*from_base.clone());

            // arr -> vec
            if let Ty::Vector{base, is_mut: _} = to_ty {
                let base_to_id = ctx.get_type(*base.clone());
                return base_from_id == base_to_id;
            }
            // arr -> slice
            else if let Ty::Slice{base, is_mut} = to_ty {
                let base_to_id = ctx.get_type(*base.clone());
                return base_from_id == base_to_id && !is_mut;
            } else {
                false
            }
        }
        Ty::Pointer { .. } => can_borrow_pointer_as_reference(ctx, from, to),
        Ty::Reference{base: from_base, is_mut: _} => {
            // ref -> raw ptr
            if let Ty::RawPointer{base: to_base, is_mut} = to_ty {
                let base_from_id = ctx.get_type(*from_base.clone());
                let base_to_id = ctx.get_type(*to_base.clone());
                base_from_id == base_to_id
            } else {
                false
            }
        }
        Ty::Slice{base: from_base, is_mut: _} => {
            // slice -> raw ptr
            if let Ty::RawPointer{base: to_base, is_mut: _} = to_ty {
                let base_from_id = ctx.get_type(*from_base.clone());
                let base_to_id = ctx.get_type(*to_base.clone());
                base_from_id == base_to_id
            } else {
                false
            }
        }
        Ty::Vector{base: from_base, is_mut: from_mut} => {
            // vec -> slice
            if let Ty::Slice{base: to_base, is_mut: to_mut}= to_ty {
                let base_from_id = ctx.get_type(*from_base.clone());
                let base_to_id = ctx.get_type(*to_base.clone());
                base_from_id == base_to_id && (!to_mut || *from_mut)
            } else {
                false
            }
        }
        _ => false,
    }
}
