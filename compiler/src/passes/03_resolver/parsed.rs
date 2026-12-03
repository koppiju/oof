//! The syntax trees of modules, ready for collecting: parsed, with the provided destructors added
//! ([`destructors`](super::destructors)). A module's tree is shared ([`Arc`]) rather than copied, so that the trees
//! of library modules can be cached for the whole process ([`parse_library_module`]): programs, the tests and the
//! language server compile many programs in one process, and every program loads the modules of the prelude.

use std::collections::HashMap;
use std::hash::{Hash, Hasher};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};

use super::destructors;
use crate::datastructures::ir::ast;
use crate::passes::parser::{ParseError, parse_module};

/// A parsed module: its syntax tree and the syntax errors found.
pub(super) type Parsed = (Arc<ast::Module>, Vec<ParseError>);

/// Parses the module with the source text `src`.
pub(super) fn parse(src: &str) -> Parsed {
    let (mut module, errors) = parse_module(src);
    destructors::add_provided_destructors(&mut module);
    (Arc::new(module), errors)
}

/// Like [`parse`], for source text that does not change while the compiler runs (the modules of the library and the
/// SAL reference modules): each text is parsed once per process; later calls share the tree.
pub(super) fn parse_library_module(src: &str) -> Parsed {
    let key = SourceKey(src.to_string());
    if let Some(parsed) = cache().get(&key) {
        return parsed.clone();
    }
    let parsed = parse(src);
    cache().insert(key, parsed.clone());
    parsed
}

/// The parsed library modules by their source texts, locked.
fn cache() -> MutexGuard<'static, HashMap<SourceKey, Parsed>> {
    static PARSED: OnceLock<Mutex<HashMap<SourceKey, Parsed>>> = OnceLock::new();
    PARSED.get_or_init(Default::default).lock().unwrap_or_else(|e| e.into_inner())
}

/// A source text as the key of the cache. Hashing the whole text would cost about as much as a tenth of parsing it,
/// so the hash covers only its length and its first bytes (which differ between modules: each begins with its own
/// documentation); equal hashes are told apart by comparing the texts.
#[derive(PartialEq, Eq)]
struct SourceKey(String);

/// The number of leading bytes of a source text that its hash covers.
const HASHED_PREFIX: usize = 256;

impl Hash for SourceKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let bytes = self.0.as_bytes();
        bytes.len().hash(state);
        bytes[..bytes.len().min(HASHED_PREFIX)].hash(state);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn library_trees_are_shared_and_told_apart_by_their_whole_text() {
        let prefix = "// the same beginning\n".repeat(HASHED_PREFIX);
        let (a, b) = (format!("{prefix}pub u32 a() {{ 1 }}\n"), format!("{prefix}pub u32 b() {{ 2 }}\n"));
        let (first, _) = parse_library_module(&a);
        let (again, _) = parse_library_module(&a);
        assert!(Arc::ptr_eq(&first, &again), "the second parse is served from the cache");
        let (other, _) = parse_library_module(&b);
        assert!(!Arc::ptr_eq(&first, &other), "texts with the same length and prefix are different keys");
    }
}
