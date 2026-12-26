//! The names of the parameters of a call, offered where an argument starts (`draw(4, ` → `width:`, `color:`): those that
//! no argument is for yet, with their declaration, which shows a default value, as detail.

use lsp_types::{CompletionItem, CompletionItemKind, ParameterLabel};

use super::{Rank, fn_sig, plain_item};
use crate::datastructures::symbols::{Entity, SymbolId};
use crate::datastructures::types::def::DefKind;
use crate::lsp::features::FileView;
use crate::lsp::features::signature_help::{arguments, signature};

impl FileView<'_> {
    /// The items for the argument that starts at `start`, if one does.
    pub(super) fn named_argument_items(&self, start: usize) -> Vec<CompletionItem> {
        let Some(call) = self.open_call_at(start) else { return Vec::new() };
        let source = &self.analysis.program.module(self.module).source;
        let written = arguments(&source[call.open + 1..start]);
        // (the last one is the argument at `start`, of which nothing may be written yet)
        let Some((_, before)) = written.split_last().filter(|(current, _)| current.trim().is_empty()) else {
            return Vec::new();
        };
        let named: Vec<&str> = before.iter().filter_map(|a| argument_name(a)).collect();
        let positional = call.active as usize - named.len();
        let mut items: Vec<CompletionItem> = Vec::new();
        for id in self.called(&call) {
            for (name, declaration) in self.parameters(id).into_iter().skip(positional) {
                let label = format!("{name}:");
                if named.contains(&name.as_str()) || items.iter().any(|i| i.label == label) {
                    continue;
                }
                let item = plain_item(&label, CompletionItemKind::FIELD, &declaration, Rank::Member);
                items.push(CompletionItem { insert_text: Some(format!("{name}: ")), filter_text: Some(name), ..item });
            }
        }
        items
    }

    /// The names of the parameters or fields that a call of the symbol `id` has arguments for, with their declarations.
    fn parameters(&self, id: SymbolId) -> Vec<(String, String)> {
        let declaration = self.signature(id);
        let labels = signature(&declaration, &self.table().symbol(id).name).and_then(|s| s.parameters).unwrap_or_default();
        let units: Vec<u16> = declaration.encode_utf16().collect();
        let texts = labels.iter().map(|p| match &p.label {
            ParameterLabel::LabelOffsets([lo, hi]) => String::from_utf16_lossy(&units[*lo as usize..*hi as usize]),
            ParameterLabel::Simple(text) => text.clone(),
        });
        self.parameter_names(id).into_iter().zip(texts).collect()
    }

    /// The names of the parameters of a function, of the fields of a struct or of the payload of a variant.
    fn parameter_names(&self, id: SymbolId) -> Vec<String> {
        let (Some(typed), Entity::Def(def)) = (&self.analysis.typed, self.table().entity(id)) else { return Vec::new() };
        let decl = self.analysis.program.def(def);
        match decl.kind {
            DefKind::Struct => {
                typed.structs.get(&def).map(|s| s.fields.iter().map(|f| f.name.clone()).collect()).unwrap_or_default()
            }
            DefKind::Variant => {
                let sig = decl.parent.and_then(|e| typed.enums.get(&e));
                let variant = sig.and_then(|e| e.variants.iter().find(|v| v.def == def));
                variant.map(|v| v.field_names.clone()).unwrap_or_default()
            }
            _ => fn_sig(typed, def).map(|s| s.params.iter().map(|p| p.name.clone()).collect()).unwrap_or_default(),
        }
    }
}

/// The name in the argument `name: value`.
fn argument_name(argument: &str) -> Option<&str> {
    let (name, rest) = argument.split_once(':')?;
    let name = name.trim();
    let is_name = !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '_');
    (is_name && !rest.starts_with(':')).then_some(name)
}

#[cfg(test)]
mod tests {
    use super::argument_name;

    #[test]
    fn a_path_is_no_argument_name() {
        assert_eq!(argument_name(" width: 3"), Some("width"));
        assert_eq!(argument_name("Color::Red"), None);
        assert_eq!(argument_name("f(a: 1)"), None);
    }
}
