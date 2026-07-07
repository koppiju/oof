use crate::datastructures::context::context::{Context, TypeId};
use crate::passes::resolver::{bool_ty_id, char_ty_id, float_ty_id, int_ty_id, void_ty_id};

pub fn is_implicitly_convertable(ctx: &Context, from: TypeId, to: TypeId) -> bool {

    // only primitive conversions are implicit (for now)
    if from.0 >= 5 || to.0 >= 5 {
        return false;
    }

    // bool -> char, bool -> int, bool -> float
    else if from.0 == bool_ty_id && (to.0 == char_ty_id || to.0 == int_ty_id || to.0 == float_ty_id) {
        return true
    }

    // char -> int, char -> float
    else if from.0 == char_ty_id && (to.0 == int_ty_id || to.0 == float_ty_id) {
        return true
    }

    // int -> float
    else if from.0 == int_ty_id && to.0 == float_ty_id {
        return true
    }

    false
}
