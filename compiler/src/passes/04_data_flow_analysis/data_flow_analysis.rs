use crate::datastructures::context::context::Context;
mod ast_to_oir;
pub mod expr_to_place;
mod function_summary;

use crate::utils::configuration::Verbosity;
use crate::utils::out;

pub fn analyse(ctx: &mut Context) {
    ast_to_oir::ast_to_oir(ctx);
    function_summary::resolve_call_results(ctx);
    out::oir(ctx);
}
