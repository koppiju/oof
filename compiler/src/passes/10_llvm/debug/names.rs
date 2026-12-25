//! The names under which a debugger shows the locals of a function, the same with both backends.
//!
//! A local declared in the source is shown under its name. oof has no shadowing, but two sibling blocks may each
//! declare a variable of the same name (`for i in ..` twice): the first one keeps the name, every later one is
//! shown as `name__<local index>`. Debugger front ends map a shown name back to the source name by removing a
//! trailing `__<digits>` ([`source_name`]). The compiler's own locals (temporaries, `<arg>`) get no name.

use std::collections::HashSet;

use crate::datastructures::ir::hir::is_source_name;
use crate::datastructures::ir::mir::Body;

/// The separator between a source name and the local index that makes it unique.
const SUFFIX: &str = "__";

/// The debugger name of every local of `body` (indexed by local), `None` for the compiler's own locals.
pub(crate) fn local_names(body: &Body) -> Vec<Option<String>> {
    let mut taken = HashSet::new();
    body.locals
        .iter()
        .enumerate()
        .map(|(i, decl)| {
            let name = decl.name.as_deref().filter(|n| is_source_name(n))?;
            Some(if taken.insert(name.to_string()) { name.to_string() } else { indexed(name, i) })
        })
        .collect()
}

/// `name` made unique by the index of its local: `name__<index>`.
pub(crate) fn indexed(name: &str, index: usize) -> String {
    format!("{name}{SUFFIX}{index}")
}

/// The source name of a debugger name: without a trailing `__<digits>`.
#[cfg(test)]
pub(crate) fn source_name(shown: &str) -> &str {
    match shown.rsplit_once(SUFFIX) {
        Some((name, index)) if !name.is_empty() && !index.is_empty() && index.bytes().all(|b| b.is_ascii_digit()) => {
            name
        }
        _ => shown,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shown_names_map_back_to_source_names() {
        assert_eq!(source_name(&indexed("i", 7)), "i");
        assert_eq!(source_name("total"), "total");
        assert_eq!(source_name("a__b"), "a__b");
        assert_eq!(source_name("__3"), "__3");
    }
}
