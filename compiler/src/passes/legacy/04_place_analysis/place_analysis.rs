mod ast_to_oir;
mod expr_to_place;
mod function_summary;
mod obligation_checker;

use crate::datastructures::context::Context;
use crate::utils::out;

pub fn analyse(ctx: &mut Context) {
    ast_to_oir::ast_to_oir(ctx);
    function_summary::resolve_call_results(ctx);
    obligation_checker::check(ctx);
    out::oir(ctx);
}
