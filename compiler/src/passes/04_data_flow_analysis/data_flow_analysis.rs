use crate::datastructures::context::context::Context;
mod ast_to_oir;
pub mod expr_to_place;

pub fn analyse(ctx: &mut Context) {
    ast_to_oir::ast_to_oir(ctx);
}
