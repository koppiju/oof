use crate::datastructures::context::context::Context;
mod ast_to_oir;

pub fn analyse(ctx: &mut Context) {
    ast_to_oir::ast_to_oir(ctx);
}