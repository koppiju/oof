//! Signature help: the declaration of the function, method, constructor or variant called at the position, with the
//! parameter that the argument at the position is passed to (counted by the commas before it; the receiver of a
//! move call `x->f(..)` is the first argument).
//!
//! The callee is the name before the `(` of the innermost call that is open at the position: the symbol the name
//! refers to if the call was checked, otherwise what the name resolves to like completion resolves it (a method of
//! the receiver, an item of a path, a name in scope). A struct or enum called as `T(..)` shows its constructors
//! `Self init(..)` (and a struct its field-wise constructor); an extension type `Meters(..)` shows the value it
//! converts.

use lsp_types::{ParameterInformation, ParameterLabel, Position, SignatureHelp, SignatureInformation};

use crate::datastructures::builtins::{self, Builtin};
use crate::datastructures::ir::ast;
use crate::datastructures::span::Span;
use crate::datastructures::symbols::{Entity, SymbolId, SymbolKind};
use crate::datastructures::types::def::DefId;
use crate::passes::lexer::{Token, TokenKind, lex};
use crate::passes::resolver::Binding;

use super::FileView;
use super::context::{Trigger, is_name_char, name_start, trigger};

impl FileView<'_> {
    /// The signatures of the call open at `position`, with the active parameter.
    pub fn signature_help(&self, position: Position) -> Option<SignatureHelp> {
        let call = self.open_call_at(self.offset(position)?)?;
        let active = call.active;
        let builtin = self.called_builtin(&call).and_then(|b| signature(b.declaration, b.name));
        let signatures: Vec<_> = match builtin {
            Some(signature) => vec![signature],
            None => self.called(&call).into_iter().filter_map(|id| self.called_signature(id)).collect(),
        };
        if signatures.is_empty() {
            return None;
        }
        // the first overload that takes the argument at the position
        let fits = signatures.iter().position(|s| s.parameters.as_ref().is_some_and(|p| p.len() > active as usize));
        Some(SignatureHelp {
            signatures,
            active_signature: Some(fits.unwrap_or(0) as u32),
            active_parameter: Some(active),
        })
    }

    /// The innermost call that is open at `offset`.
    pub(super) fn open_call_at(&self, offset: usize) -> Option<OpenCall> {
        let source = &self.analysis.program.module(self.module).source;
        let (open, commas) = open_call(source, offset)?;
        let name_end = source[..open].trim_end().len();
        let start = name_start(source, name_end);
        if start == name_end {
            return None;
        }
        // `x->f(..)` passes `x` as the first parameter (D101)
        let moves = matches!(trigger(source, start), Some((_, Trigger::Move { .. })));
        Some(OpenCall { callee: Span::new(start, name_end), open, active: commas + u32::from(moves) })
    }

    /// The functions, structs and variants that `call` may call.
    pub(super) fn called(&self, call: &OpenCall) -> Vec<SymbolId> {
        let callees = self.callees(call.callee.lo, call.callee.hi).into_iter();
        callees.flat_map(|id| self.constructors(id)).collect()
    }

    /// The function or method of the compiler that `call` calls.
    fn called_builtin(&self, call: &OpenCall) -> Option<&'static Builtin> {
        let Span { lo, hi } = call.callee;
        if let Some((builtin, _)) = self.table().builtin_at(self.module, lo) {
            return Some(builtin);
        }
        let source = &self.analysis.program.module(self.module).source;
        let name = &source[lo..hi];
        let binding = match trigger(source, lo).map(|(_, t)| t)? {
            Trigger::Member { dot: end } | Trigger::Move { arrow: end } => {
                let receiver = self.receiver_type(&self.body_at(end)?, end)?;
                let owners = self.builtin_owners(receiver).iter();
                return owners.flat_map(|owner| builtins::members(*owner)).find(|b| b.name == name);
            }
            Trigger::Path(mut segments) => {
                segments.push(name);
                self.resolve(&segments)
            }
            Trigger::Name { .. } => self.resolve(&[name]),
        };
        let program = &self.analysis.program;
        let def = program.def(*binding.map(binding_defs)?.first()?);
        builtins::function(&program.module(def.module).name, &def.name)
    }

    /// The symbols that the callee name at `start..end` may denote (several overloads of a function).
    fn callees(&self, start: usize, end: usize) -> Vec<SymbolId> {
        let callable = |id: &SymbolId| is_callable(self.table().symbol(*id).kind);
        if let Some((id, _)) = self.table().at(self.module, start).filter(|(id, _)| callable(id)) {
            return vec![id];
        }
        let source = &self.analysis.program.module(self.module).source;
        let name = &source[start..end];
        let defs: Vec<DefId> = match trigger(source, start).map(|(_, t)| t) {
            Some(Trigger::Member { dot }) => self.methods_named(dot, name),
            Some(Trigger::Move { arrow }) => self.consuming_fns_named(arrow, name),
            Some(Trigger::Path(segments)) => {
                let mut segments = segments;
                segments.push(name);
                self.resolve(&segments).map(binding_defs).unwrap_or_default()
            }
            Some(Trigger::Name { .. }) => self.resolve(&[name]).map(binding_defs).unwrap_or_default(),
            None => Vec::new(),
        };
        defs.into_iter().filter_map(|d| self.table().of(Entity::Def(d))).filter(callable).collect()
    }

    /// The signature that a call of `id` shows: the declaration of the symbol, or for an extension type, which converts a
    /// value, one with that value as the parameter.
    fn called_signature(&self, id: SymbolId) -> Option<SignatureInformation> {
        let name = &self.table().symbol(id).name;
        let (SymbolKind::Extension, Entity::Def(def)) = (self.table().symbol(id).kind, self.table().entity(id)) else {
            return signature(&self.signature(id), name);
        };
        let original = self.analysis.typed.as_ref()?.exts.get(&def)?.repr;
        signature(&format!("{name}({} value)", self.ty_text(original)), name)
    }

    /// The signatures that a call of the symbol `id` may take: those of the constructors `init` for a struct or
    /// enum (and the field-wise one of a struct, its declaration), otherwise the symbol's own. A type alias, or an
    /// extension type of a struct or enum, is called like the type it is made from.
    fn constructors(&self, id: SymbolId) -> Vec<SymbolId> {
        let id = self.type_behind(id);
        let kind = self.table().symbol(id).kind;
        let (SymbolKind::Struct | SymbolKind::Enum, Entity::Def(def)) = (kind, self.table().entity(id)) else {
            return vec![id];
        };
        let inits = self.analysis.program.assoc_fns(def, "init").into_iter();
        let inits = inits.filter_map(|f| self.table().of(Entity::Def(f)));
        (kind == SymbolKind::Struct).then_some(id).into_iter().chain(inits).collect()
    }

    /// The named type that the type alias or extension type `id` is made from, through further ones; `id` itself if it is
    /// made from another type, and for all other symbols.
    fn type_behind(&self, id: SymbolId) -> SymbolId {
        /// An erroneous program may declare extension types made from each other.
        const MOST_STEPS: usize = 16;
        let Entity::Def(def) = self.table().entity(id) else { return id };
        let target = |def: &DefId| match self.analysis.program.named_target(*def) {
            Some(Binding::Def(target)) => Some(target),
            _ => None,
        };
        let last = std::iter::successors(Some(def), target).take(MOST_STEPS).last();
        last.and_then(|def| self.table().of(Entity::Def(def))).unwrap_or(id)
    }

    /// The methods named `name` of the receiver that ends at `dot`.
    fn methods_named(&self, dot: usize, name: &str) -> Vec<DefId> {
        let Some(body) = self.body_at(dot) else { return Vec::new() };
        let Some(receiver) = self.receiver_at(&body, dot) else { return Vec::new() };
        let methods = self.methods_of(body.owner, receiver.query());
        methods.into_iter().filter(|d| self.analysis.program.def(*d).name == name).collect()
    }

    /// The functions named `name` that `->` may call with the receiver that ends at `arrow`.
    fn consuming_fns_named(&self, arrow: usize, name: &str) -> Vec<DefId> {
        let Some(body) = self.body_at(arrow) else { return Vec::new() };
        let Some(ty) = self.receiver_type(&body, arrow) else { return Vec::new() };
        self.consuming_fns(ty).into_iter().filter(|d| self.analysis.program.def(*d).name == name).collect()
    }

    /// What the path `segments` resolves to in this file.
    fn resolve(&self, segments: &[&str]) -> Option<Binding> {
        let idents = segments.iter().map(|s| ast::Ident { name: s.to_string(), span: Span::new(0, 0) }).collect();
        self.analysis.program.resolve_path(self.module, &ast::Path { segments: idents, span: Span::new(0, 0) })
    }
}

/// A call whose arguments are being written.
pub(super) struct OpenCall {
    /// the name of what is called
    callee: Span,
    /// the offset of its `(`
    pub(super) open: usize,
    /// the index of the parameter that the argument at the position is for, if no argument is named
    pub(super) active: u32,
}

/// The arguments in `text`, what follows the `(` of a call, separated by commas; the last one may be unfinished.
pub(super) fn arguments(text: &str) -> Vec<&str> {
    let (mut depth, mut start) = (0usize, 0);
    let mut out = Vec::new();
    for (i, c) in outside_literals(text) {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                out.push(&text[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&text[start..]);
    out
}

/// The definitions a binding denotes.
fn binding_defs(binding: Binding) -> Vec<DefId> {
    match binding {
        Binding::Def(d) => vec![d],
        Binding::Fns(fs) => fs,
        Binding::Module(_) => Vec::new(),
    }
}

/// Whether a symbol of `kind` is called with an argument list.
fn is_callable(kind: SymbolKind) -> bool {
    use SymbolKind::*;
    matches!(kind, Function | Method | AssocFn | Struct | Enum | Variant | TypeAlias | Extension)
}

/// The `(` of the innermost call open at `offset` and the number of commas between it and `offset` (the index of
/// the argument at `offset`). `None` if no call is open in the statement at `offset`.
fn open_call(source: &str, offset: usize) -> Option<(usize, u32)> {
    let mut depth = 0usize;
    let mut commas = 0;
    for (i, c) in outside_literals(&source[..offset]).collect::<Vec<_>>().into_iter().rev() {
        match c {
            ')' | ']' => depth += 1,
            '(' | '[' if depth > 0 => depth -= 1,
            '(' => return Some((i, commas)),
            '[' => commas = 0,
            ',' if depth == 0 => commas += 1,
            '{' | '}' | ';' if depth == 0 => return None,
            _ => {}
        }
    }
    None
}

/// The signature of the declaration `declaration` (as the symbol table spells it) of `name`, with the parameters
/// in its first parenthesized list after the name. `None` if it has no parameter list.
pub(super) fn signature(declaration: &str, name: &str) -> Option<SignatureInformation> {
    let after_name = word(declaration, name).map_or(0, |i| i + name.len());
    let open = after_name + declaration[after_name..].find('(')?;
    let mut parameters = Vec::new();
    let (mut depth, mut start) = (0usize, open + 1);
    for (i, c) in outside_literals(declaration).filter(|(i, _)| *i > open) {
        match c {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' if depth > 0 => depth -= 1,
            ',' | ')' if depth == 0 => {
                if !declaration[start..i].trim().is_empty() {
                    parameters.push(parameter(declaration, start, i));
                }
                if c == ')' {
                    break;
                }
                start = i + 1;
            }
            _ => {}
        }
    }
    Some(SignatureInformation {
        label: declaration.to_string(),
        documentation: None,
        parameters: Some(parameters),
        active_parameter: None,
    })
}

/// The characters of `text` with their offsets, without those of the string and character literals (a default value
/// may be one). An f-string that is not finished yet counts as code: the position may lie in one of its holes.
fn outside_literals(text: &str) -> impl Iterator<Item = (usize, char)> {
    let is_literal = |t: &Token| match t.kind {
        TokenKind::Str(_) | TokenKind::FStr(_) | TokenKind::Char(_) => true,
        TokenKind::Error => text[t.loc.lo..].starts_with(['"', '\'', 'r']),
        _ => false,
    };
    let mut literals = lex(text).0.into_iter().filter(is_literal).map(|t| t.loc).peekable();
    text.char_indices().filter(move |(i, _)| {
        while literals.next_if(|l| l.hi <= *i).is_some() {}
        literals.peek().is_none_or(|l| *i < l.lo)
    })
}

/// The offset of the first occurrence of `name` in `text` as a whole word.
fn word(text: &str, name: &str) -> Option<usize> {
    let is_name_char = |c: Option<char>| c.is_some_and(is_name_char);
    let whole = |i: &usize| {
        !is_name_char(text[..*i].chars().next_back()) && !is_name_char(text[i + name.len()..].chars().next())
    };
    text.match_indices(name).map(|(i, _)| i).find(whole)
}

/// The parameter at `start..end` of `declaration` (blanks excluded), with its offsets in UTF-16 code units.
fn parameter(declaration: &str, start: usize, end: usize) -> ParameterInformation {
    let text = &declaration[start..end];
    let lo = start + (text.len() - text.trim_start().len());
    let hi = start + text.trim_end().len();
    let units = |i: usize| declaration[..i].encode_utf16().count() as u32;
    ParameterInformation { label: ParameterLabel::LabelOffsets([units(lo), units(hi)]), documentation: None }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn open_calls_are_found_by_their_parentheses() {
        assert_eq!(open_call("f(a, g(b, c), ", 14), Some((1, 2)));
        assert_eq!(open_call("f(a, g(b, ", 10), Some((6, 1)));
        assert_eq!(open_call("x := f(a[1, 2], ", 16), Some((6, 1)));
        assert_eq!(open_call("f(a) + 1", 8), None);
        assert_eq!(open_call("f(a) {\n    b", 12), None);
        // not by those in texts, finished or not
        let at_end = |text: &str| open_call(text, text.len());
        assert_eq!(at_end(r#"f("(,", r"(\", "#), Some((1, 2)));
        assert_eq!(at_end("f(\"a, ("), Some((1, 0)));
        assert_eq!(at_end("f(\"\"\"\n  a, (b\n  \"\"\", x"), Some((1, 1)));
        // but in the hole of an f-string
        assert_eq!(at_end("f\"a {g(x, "), Some((6, 1)));
    }

    #[test]
    fn parameters_are_located_in_the_declaration() {
        let s = signature("T first[T](T a, fn u0 (T, T) f)", "first").unwrap();
        let labels: Vec<_> = s.parameters.unwrap().into_iter().map(|p| p.label).collect();
        assert_eq!(labels, vec![ParameterLabel::LabelOffsets([11, 14]), ParameterLabel::LabelOffsets([16, 30])]);
        assert_eq!(signature("u8 main()", "main").unwrap().parameters, Some(vec![]));
        assert!(signature("@copy enum Color(Red)", "Red").is_none());
        let s = signature(r#"u0 f([]char a = ",)", char b = ')', u32 c = { g(1, 2) })"#, "f").unwrap();
        assert_eq!(s.parameters.unwrap().len(), 3, "literals and blocks in default values are no separators");
        // the name as a whole word: not the `o` of `copy`
        assert_eq!(signature("@copy struct o(i32 v)", "o").unwrap().parameters.unwrap().len(), 1);
    }
}
