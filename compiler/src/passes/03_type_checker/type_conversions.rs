use crate::datastructures::context::context::{Context, TypeId};
use crate::passes::resolver::{BOOL_TY_ID, CHAR_TY_ID, FLOAT_TY_ID, INT_TY_ID, VOID_TY_ID};

pub fn is_implicitly_convertable(ctx: &Context, from: TypeId, to: TypeId) -> bool {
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

    false
}
