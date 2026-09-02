use crate::datastructures::context::context::{Context, Ty, TypeId};
use crate::passes::resolver::{BOOL_TY_ID, CHAR_TY_ID, FLOAT_TY_ID, INT_TY_ID};

pub fn is_implicitly_convertable(ctx: &Context, from: TypeId, to: TypeId) -> bool {
    if from == to {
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
            if let Ty::Vector(to_base) = to_ty {
                let base_to_id = ctx.get_type(*to_base.clone());
                return base_from_id == base_to_id;
            }
            // arr -> slice
            else if let Ty::Slice(to_base) = to_ty {
                let base_to_id = ctx.get_type(*to_base.clone());
                return base_from_id == base_to_id;
            } else {
                false
            }
        }
        Ty::Pointer(from_base) => {
            // ptr -> ref
            if let Ty::Reference(to_base) = to_ty {
                let base_from_id = ctx.get_type(*from_base.clone());
                let base_to_id = ctx.get_type(*to_base.clone());
                base_from_id == base_to_id
            } else {
                false
            }
        }
        Ty::Reference(from_base) => {
            // ref -> raw ptr
            if let Ty::RawPointer(to_base) = to_ty {
                let base_from_id = ctx.get_type(*from_base.clone());
                let base_to_id = ctx.get_type(*to_base.clone());
                base_from_id == base_to_id
            } else {
                false
            }
        }
        Ty::Slice(from_base) => {
            // slice -> raw ptr
            if let Ty::RawPointer(to_base) = to_ty {
                let base_from_id = ctx.get_type(*from_base.clone());
                let base_to_id = ctx.get_type(*to_base.clone());
                base_from_id == base_to_id
            } else {
                false
            }
        }
        Ty::Vector(from_base) => {
            // vec -> slice
            if let Ty::Slice(to_base) = to_ty {
                let base_from_id = ctx.get_type(*from_base.clone());
                let base_to_id = ctx.get_type(*to_base.clone());
                base_from_id == base_to_id
            } else {
                false
            }
        }
        _ => false,
    }
}
