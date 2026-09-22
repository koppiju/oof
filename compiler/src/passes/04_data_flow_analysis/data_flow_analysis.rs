use crate::datastructures::context::context::Context;
mod ast_to_oir;
pub mod expr_to_place;
mod function_summary;

use crate::utils::configuration::Verbosity;
use crate::utils::out_dir;

pub fn analyse(ctx: &mut Context) {
    ast_to_oir::ast_to_oir(ctx);
    function_summary::resolve_call_results(ctx);

    // if the verbosity mode requires it, write the entire oir
    // into the '<project>/out/' directory ( for compiler debug )
    if matches!(ctx.configuration.verbosity, Verbosity::DO) 
    || matches!(ctx.configuration.verbosity, Verbosity::DAO) {
        out_dir::persist_oir(ctx);
    }
}
