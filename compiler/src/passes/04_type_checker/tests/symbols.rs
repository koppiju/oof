//! The symbol table (`type_checker::symbols`): the declarations and what hover shows of them.

use crate::datastructures::symbols::{Symbol, SymbolTable};
use crate::passes::resolver::{Program, load_source};
use crate::passes::type_checker::{check_program, collect_symbols};
use crate::utils::diag::Diags;

/// A program (possibly with errors) with its symbol table.
struct Symbols {
    src: String,
    program: Program,
    table: SymbolTable,
}

fn symbols(src: &str) -> Symbols {
    let mut diags = Diags::default();
    let program = load_source(src, &mut diags);
    let typed = check_program(&program, &mut diags);
    let table = collect_symbols(&program, &typed);
    Symbols { src: src.to_string(), program, table }
}

impl Symbols {
    /// The byte offset of the `n`-th (from 0) occurrence of the word `needle`.
    #[track_caller]
    fn offset(&self, needle: &str, n: usize) -> usize {
        let is_word = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
        let whole = |i: usize| !is_word(self.src[..i].chars().next_back()) && !is_word(self.src[i + needle.len()..].chars().next());
        let found = self.src.match_indices(needle).map(|(i, _)| i).filter(|i| whole(*i)).nth(n);
        found.unwrap_or_else(|| panic!("no occurrence {n} of `{needle}`"))
    }

    /// The symbol named by the `n`-th occurrence of `needle` (at its first character).
    #[track_caller]
    fn at(&self, needle: &str, n: usize) -> &Symbol {
        let (id, _) = self.table.at(self.program.root, self.offset(needle, n)).expect("no symbol there");
        self.table.symbol(id)
    }
}

#[test]
fn signatures_show_the_kind_of_types_and_doc_comments() {
    let s = symbols(
        "/// A point.\n/// On a grid.\ncopy struct P(i32 x)\n@affine struct A(i32 a)\nstruct L(i32 l)\n\
         /// Fails.\nunsafe u32 g(mut u32 n) !all { n }\n",
    );
    let p = s.at("P", 0);
    assert_eq!((p.signature.as_str(), p.docs.as_deref()), ("copy struct P(i32 x)", Some("A point.\nOn a grid.")));
    assert_eq!(s.at("A", 1).signature, "affine struct A(i32 a)");
    assert_eq!(s.at("L", 0).signature, "linear struct L(i32 l)");
    let g = s.at("g", 0);
    assert_eq!((g.signature.as_str(), g.docs.as_deref()), ("unsafe u32 g(mut u32 n) !all", Some("Fails.")));
    assert_eq!(s.at("x", 0).docs, None);
}

