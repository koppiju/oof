//! What the tokens of a module mean to the rules that need more than the brackets: where items and their attributes
//! start, and so on ([`Role`]). The roles come from the syntax tree
//! ([`Outline`]); each stays with its token when rules insert, remove or reorder tokens.

use crate::datastructures::ir::ast::*;
use crate::passes::lexer::{Punct, Token, TokenKind};

/// The meaning of a token that starts a construct a rule lays out.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
    /// the `@` of an attribute of an item (not of a parameter, a field or a variant)
    Attribute,
    /// the first token of an item after its attributes, except of a `use`
    Item,
    /// the first token of a `use` after its attributes
    Use,
    /// the `(` of a struct with more than one field
    Fields,
}

/// The roles of the tokens of a module, collected in a walk over its syntax tree.
pub struct Outline<'t> {
    pub tokens: &'t [Token],
    /// for each token, its role
    pub roles: Vec<Option<Role>>,
}

impl<'t> Outline<'t> {
    /// The outline of `module`, parsed from `tokens` without errors.
    pub fn new(module: &Module, tokens: &'t [Token]) -> Outline<'t> {
        let mut outline = Outline { tokens, roles: vec![None; tokens.len()] };
        outline.items(&module.items);
        outline
    }

    /// The first token at or after the byte offset `offset`.
    fn token_from(&self, offset: usize) -> usize {
        self.tokens.partition_point(|t| t.loc.lo < offset)
    }

    /// Gives the token `i` the role `role` if it is the punctuation `p` (code that the parser builds itself, such as
    /// the block around the call of `spawn f()`, has no brackets in the source).
    fn mark(&mut self, i: usize, p: Punct, role: Role) {
        if self.tokens[i].kind == TokenKind::Punct(p) {
            self.roles[i] = Some(role);
        }
    }

    fn items(&mut self, items: &[Item]) {
        let mut helper_attribute = None;
        for item in items {
            // the declaration of a helper attribute declares a struct as well, which is not written
            if helper_attribute != Some(item.span) {
                self.item(item);
            }
            helper_attribute = matches!(item.kind, ItemKind::Attr(_)).then_some(item.span);
        }
    }

    fn item(&mut self, item: &Item) {
        let start = self.token_from(item.attrs.last().map_or(item.span.lo, |a| a.span.hi));
        if matches!(item.kind, ItemKind::Use(_)) {
            self.roles[start] = Some(Role::Use);
            return; // it takes no attributes, and other rules move it as one line
        }
        for attr in &item.attrs {
            self.mark(self.token_from(attr.span.lo), Punct::At, Role::Attribute);
        }
        self.roles[start] = Some(Role::Item);
        match &item.kind {
            ItemKind::Struct(s) if s.fields.len() > 1 => {
                let first = &s.fields[0];
                let lo = first.attrs.first().map_or(first.span.lo, |a| a.span.lo);
                self.mark(self.token_from(lo) - 1, Punct::LParen, Role::Fields);
            }
            ItemKind::Trait(t) => self.items(&t.items),
            ItemKind::Impl(i) => self.items(&i.items),
            ItemKind::Extern(e) => self.items(&e.items),
            _ => {}
        }
    }
}
