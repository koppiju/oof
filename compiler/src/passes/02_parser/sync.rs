//! The contextual word `sync` (D244, `docs/language-reference/src/concurrency.md#shared-variables`): the modifier of
//! a variable that tasks share (`sync i64 counter = 0`) and the qualifier of the storage a link or owner points to
//! (`&sync T`, `&mut sync T`, `*mut sync T`). Elsewhere `sync` is an ordinary name (`file.sync()`).
//!
//! The former spelling `smu` (shared-mutable) is still recognized in the same places and reported with the fix to
//! the new spelling, so that old code migrates mechanically: `smu x` is `sync x`, `&smu T` is `&mut sync T`.

use super::{PResult, ParseError, Parser};
use crate::datastructures::ir::ast::{DeclModifier, Type, TypeKind};
use crate::datastructures::span::Span;
use crate::passes::lexer::{Keyword, Punct, TokenKind};
use crate::utils::diag::Fix;

/// The former spelling of `sync`, reserved for the migration error through 0.1.x.
const OLD_SPELLING: &str = "smu";

impl Parser {
    /// Whether the token `offset` tokens ahead is the word `sync` (or its former spelling `smu`).
    pub(super) fn is_sync_word_at(&self, offset: usize) -> bool {
        matches!(self.peek_at(offset), TokenKind::Ident(name) if name == "sync" || name == OLD_SPELLING)
    }

    /// Whether `sync` at the current position qualifies a type (`&sync Node`, `sync i32`): the next token starts a
    /// type. Otherwise it is an ordinary name.
    pub(super) fn at_sync_qualifier(&self) -> bool {
        self.is_sync_word_at(0) && self.type_starts_at(1)
    }

    /// Consumes the word `sync` at the current position. The former spelling `smu` is reported with the fix to
    /// write `replacement` instead; returns whether it was the former spelling.
    pub(super) fn eat_sync_word(&mut self, replacement: &str) -> bool {
        let old = matches!(self.peek(), TokenKind::Ident(name) if name == OLD_SPELLING);
        let span = self.bump();
        if old {
            let mut error = ParseError::new(format!("`smu` is now written `{replacement}`"), span);
            error.notes.push(
                "`sync` marks storage that tasks share; who may write it says `mut` on the link or owner, as \
                 everywhere else (D244)"
                    .into(),
            );
            error.fixes.push(Fix::replace(format!("write `{replacement}`"), span, replacement));
            self.push_error(error);
        }
        old
    }

    /// After `&` or `*`: `[mut] T` or `[mut] sync T`, with whether the link or owner is `mut`. The former `&smu T` /
    /// `*smu T` gave write access, so it reads as `&mut sync T` / `*mut sync T` (and is reported with that fix).
    pub(super) fn pointee(&mut self) -> PResult<(bool, Type)> {
        let mutable = self.eat_kw(Keyword::Mut);
        if !self.at_sync_qualifier() {
            return Ok((mutable, self.unary_ty()?));
        }
        let lo = self.span().lo;
        let old = self.eat_sync_word(if mutable { "sync" } else { "mut sync" });
        let inner = self.unary_ty()?;
        Ok((mutable || old, Type { kind: TypeKind::Sync(Box::new(inner)), span: self.span_from(lo) }))
    }

    /// Whether the word `sync` at `offset` is the modifier of a declaration: followed by `name :=`, `name ,`
    /// (unpacking) or a typed declaration `T name = ..` / `T name;`. (`sync x;` declares `x` of a type `sync`.)
    pub(super) fn sync_modifier_at(&mut self, offset: usize) -> bool {
        if !self.is_sync_word_at(offset) {
            return false;
        }
        if matches!(self.peek_at(offset + 1), TokenKind::Ident(_))
            && (self.nth_is(offset + 2, Punct::ColonEq) || self.nth_is(offset + 2, Punct::Comma))
        {
            return true;
        }
        let snap = self.snapshot();
        for _ in 0..=offset {
            self.bump();
        }
        let is_decl = self.at_type_start() && self.at_typed_decl();
        self.restore(snap);
        is_decl
    }

    /// Consumes the modifier `sync`, `mut sync` or `mut` at the current position, as found by the caller. `mut sync`
    /// is reported as redundant, with the fix to remove `mut`: a `sync` variable is always written in `lock` blocks.
    pub(super) fn eat_modifier(&mut self, modifier: DeclModifier) {
        match modifier {
            DeclModifier::None => {}
            DeclModifier::Mut => {
                self.bump();
            }
            DeclModifier::Sync => {
                if self.at_kw(Keyword::Mut) {
                    let mut_span = self.bump();
                    self.report_mut_sync(mut_span);
                }
                self.eat_sync_word("sync");
            }
        }
    }

    /// Reports the redundant `mut` (at `mut_span`) of a `mut sync` declaration.
    fn report_mut_sync(&mut self, mut_span: Span) {
        let mut error = ParseError::new("a `sync` variable is declared without `mut`", mut_span);
        error.notes.push(
            "`sync` storage is shared by tasks and always written in `lock` blocks; `mut` is given to the links that \
             may write it (`&mut sync T`)"
                .into(),
        );
        let removal = Span::new(mut_span.lo, self.span().lo);
        error.fixes.push(Fix::replace("remove `mut`: `sync x`", removal, ""));
        self.push_error(error);
    }
}
