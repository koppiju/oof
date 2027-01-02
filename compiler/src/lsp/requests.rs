//! The requests about documents: the capabilities that announce them and their dispatch to the features of a file.

use std::collections::BTreeMap;
use std::path::PathBuf;

use lsp_types::{
    ApplyWorkspaceEditParams, CodeActionKind, CodeActionOptions, CodeActionOrCommand, CodeActionParams,
    CodeActionProviderCapability, CodeLensOptions, CodeLensParams, CompletionOptions, CompletionParams,
    CompletionResponse, DocumentSymbolParams, DocumentSymbolResponse, ExecuteCommandOptions, ExecuteCommandParams,
    GotoDefinitionParams, GotoDefinitionResponse, HoverParams, HoverProviderCapability, InlayHintParams, Location,
    OneOf, ReferenceParams, RenameOptions, RenameParams, SaveOptions, SemanticTokensParams, SemanticTokensResult,
    SemanticTokensServerCapabilities, ServerCapabilities, SignatureHelpOptions, SignatureHelpParams,
    TextDocumentPositionParams, TextDocumentSyncCapability, TextDocumentSyncKind, TextDocumentSyncOptions,
    TextDocumentSyncSaveOptions, Url, VersionedTextDocumentIdentifier, WorkDoneProgressOptions, WorkspaceEdit,
};
use serde::de::DeserializeOwned;
use serde_json::Value;

use super::analysis::Analysis;
use super::features::{self, FileView};
use super::settings::Settings;
use crate::passes::resolver::Overlay;

/// The requests about a document that the server answers (besides the lifecycle requests).
const DOCUMENT_REQUESTS: [&str; 12] = [
    "textDocument/hover",
    "textDocument/definition",
    "textDocument/references",
    "textDocument/documentSymbol",
    "textDocument/codeAction",
    "textDocument/semanticTokens/full",
    "textDocument/completion",
    "textDocument/signatureHelp",
    "textDocument/prepareRename",
    "textDocument/rename",
    "textDocument/inlayHint",
    "textDocument/codeLens",
];

/// Why a document request has no result.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RequestError {
    /// the parameters are malformed
    InvalidParams(String),
    /// the request cannot be carried out, for the reason given (shown to the user)
    Failed(String),
}

/// Whether `method` is a request about a document that the server answers.
pub fn is_document_request(method: &str) -> bool {
    DOCUMENT_REQUESTS.contains(&method)
}

/// The capabilities of the server: full document synchronization (diagnostics are pushed), the document requests and
/// the command of the code lenses.
pub fn capabilities() -> ServerCapabilities {
    let sync = TextDocumentSyncOptions {
        open_close: Some(true),
        change: Some(TextDocumentSyncKind::FULL),
        save: Some(TextDocumentSyncSaveOptions::SaveOptions(SaveOptions { include_text: Some(false) })),
        ..TextDocumentSyncOptions::default()
    };
    let quick_fixes = Some(vec![CodeActionKind::QUICKFIX]);
    let code_actions = CodeActionOptions { code_action_kinds: quick_fixes, ..CodeActionOptions::default() };
    ServerCapabilities {
        text_document_sync: Some(TextDocumentSyncCapability::Options(sync)),
        hover_provider: Some(HoverProviderCapability::Simple(true)),
        definition_provider: Some(OneOf::Left(true)),
        references_provider: Some(OneOf::Left(true)),
        document_symbol_provider: Some(OneOf::Left(true)),
        completion_provider: Some(CompletionOptions {
            trigger_characters: Some(vec![".".into(), ":".into(), ">".into(), "@".into(), "(".into(), ",".into()]),
            ..CompletionOptions::default()
        }),
        signature_help_provider: Some(SignatureHelpOptions {
            trigger_characters: Some(vec!["(".into(), ",".into()]),
            ..SignatureHelpOptions::default()
        }),
        rename_provider: Some(OneOf::Right(RenameOptions {
            prepare_provider: Some(true),
            work_done_progress_options: WorkDoneProgressOptions::default(),
        })),
        code_action_provider: Some(CodeActionProviderCapability::Options(code_actions)),
        inlay_hint_provider: Some(OneOf::Left(true)),
        code_lens_provider: Some(CodeLensOptions { resolve_provider: Some(false) }),
        execute_command_provider: Some(ExecuteCommandOptions {
            commands: vec![features::INSERT_ATTRIBUTES.to_string()],
            work_done_progress_options: WorkDoneProgressOptions::default(),
        }),
        semantic_tokens_provider: Some(SemanticTokensServerCapabilities::SemanticTokensOptions(
            features::semantic_tokens_legend(),
        )),
        ..ServerCapabilities::default()
    }
}

/// The edit that the command `workspace/executeCommand` with the parameters `params` has the client apply: the
/// argument of [`features::INSERT_ATTRIBUTES`], the command of the code lenses of the inferred attributes.
pub fn command_edit(params: Value) -> Result<ApplyWorkspaceEditParams, RequestError> {
    let p: ExecuteCommandParams = request_params(params)?;
    if p.command != features::INSERT_ATTRIBUTES {
        return Err(RequestError::InvalidParams(format!("unknown command `{}`", p.command)));
    }
    let edit = p.arguments.into_iter().next().map(serde_json::from_value::<WorkspaceEdit>);
    let Some(Ok(edit)) = edit else {
        return Err(RequestError::InvalidParams(format!("`{}` takes the edit to apply", p.command)));
    };
    Ok(ApplyWorkspaceEditParams { label: Some("Insert inferred attributes".to_string()), edit })
}

/// The open documents with their analysis, as the subject of document requests.
pub struct Documents<'s> {
    pub analysis: &'s Analysis,
    /// the open documents, by path, with the URI the client opened them with
    pub open: &'s BTreeMap<PathBuf, VersionedTextDocumentIdentifier>,
    /// the contents of the open documents (and the files on disk)
    pub sources: &'s Overlay,
    /// the settings given by the client
    pub settings: Settings,
}

impl Documents<'_> {
    /// The result of the document request `method` (see [`is_document_request`]), or why there is none. Requests
    /// about files that no analysed program contains have the result `null`.
    pub fn answer(&self, method: &str, params: Value) -> Result<Value, RequestError> {
        let result = match method {
            "textDocument/hover" => {
                let p: HoverParams = request_params(params)?;
                let at = p.text_document_position_params;
                let has_links = self.settings.reference_links;
                to_value(self.with_file(&at.text_document.uri, |file| file.hover(at.position, has_links)).flatten())
            }
            "textDocument/definition" => {
                let p: GotoDefinitionParams = request_params(params)?;
                let at = p.text_document_position_params;
                let location = self.with_file(&at.text_document.uri, |file| file.definition(at.position)).flatten();
                to_value(location.map(|l| GotoDefinitionResponse::Scalar(self.client_location(l))))
            }
            "textDocument/references" => {
                let p: ReferenceParams = request_params(params)?;
                let at = p.text_document_position;
                let include_declaration = p.context.include_declaration;
                let locations =
                    self.with_file(&at.text_document.uri, |file| file.references(at.position, include_declaration));
                to_value(locations.map(|ls| ls.into_iter().map(|l| self.client_location(l)).collect::<Vec<_>>()))
            }
            "textDocument/documentSymbol" => {
                let p: DocumentSymbolParams = request_params(params)?;
                let symbols = |file: &FileView| DocumentSymbolResponse::Nested(file.document_symbols());
                to_value(self.with_file(&p.text_document.uri, symbols))
            }
            "textDocument/codeAction" => {
                let p: CodeActionParams = request_params(params)?;
                let uri = &p.text_document.uri;
                let actions = |file: &FileView| -> Vec<CodeActionOrCommand> {
                    file.code_actions(uri, p.range).into_iter().map(CodeActionOrCommand::CodeAction).collect()
                };
                to_value(self.with_file(uri, actions))
            }
            "textDocument/semanticTokens/full" => {
                let p: SemanticTokensParams = request_params(params)?;
                let tokens = |file: &FileView| SemanticTokensResult::Tokens(file.semantic_tokens());
                to_value(self.with_file(&p.text_document.uri, tokens))
            }
            "textDocument/completion" => {
                let p: CompletionParams = request_params(params)?;
                let at = p.text_document_position;
                let typed = p.context.and_then(|c| c.trigger_character);
                let items = self.with_file(&at.text_document.uri, |file| file.completion(at.position, typed.as_deref()));
                to_value(items.map(CompletionResponse::Array))
            }
            "textDocument/signatureHelp" => {
                let p: SignatureHelpParams = request_params(params)?;
                let at = p.text_document_position_params;
                to_value(self.with_file(&at.text_document.uri, |file| file.signature_help(at.position)).flatten())
            }
            "textDocument/prepareRename" => {
                let p: TextDocumentPositionParams = request_params(params)?;
                let range = self.with_file(&p.text_document.uri, |file| file.prepare_rename(p.position));
                to_value(range.transpose().map_err(RequestError::Failed)?)
            }
            "textDocument/rename" => {
                let p: RenameParams = request_params(params)?;
                let at = p.text_document_position;
                let edit = self.with_file(&at.text_document.uri, |file| file.rename(at.position, &p.new_name));
                to_value(edit.transpose().map_err(RequestError::Failed)?.map(|e| self.client_edit(e)))
            }
            "textDocument/inlayHint" => {
                let p: InlayHintParams = request_params(params)?;
                to_value(self.with_file(&p.text_document.uri, |file| file.inlay_hints(p.range, self.settings)))
            }
            "textDocument/codeLens" => {
                let p: CodeLensParams = request_params(params)?;
                let uri = &p.text_document.uri;
                to_value(self.with_file(uri, |file| file.code_lenses(uri, self.settings)))
            }
            _ => unreachable!("`{method}` is not a document request"),
        };
        Ok(result)
    }

    /// Runs `f` on the file `uri` of the program that owns it; `None` if no analysed program contains the file.
    fn with_file<T>(&self, uri: &Url, f: impl FnOnce(&FileView) -> T) -> Option<T> {
        let path = uri.to_file_path().ok()?;
        let (program, module) = self.analysis.file(&path)?;
        Some(f(&FileView::new(program, module, self.sources)))
    }

    /// `edit` with the URIs spelled as the client spelled them (see [`client_uri`]).
    fn client_edit(&self, edit: WorkspaceEdit) -> WorkspaceEdit {
        let client = |(uri, edits)| (client_uri(self.open, uri), edits);
        let changes = edit.changes.map(|changes| changes.into_iter().map(client).collect());
        WorkspaceEdit { changes, ..edit }
    }

    /// `location` with the URI spelled as the client spelled it (see [`client_uri`]).
    fn client_location(&self, location: Location) -> Location {
        Location { uri: client_uri(self.open, location.uri), range: location.range }
    }
}

/// The URI of a file as the client spelled it when it opened the file (clients may escape characters differently),
/// or `uri` itself for files that are not open.
pub fn client_uri(open: &BTreeMap<PathBuf, VersionedTextDocumentIdentifier>, uri: Url) -> Url {
    let opened = uri.to_file_path().ok().and_then(|path| open.get(&path));
    opened.map_or(uri, |document| document.uri.clone())
}

/// The parameters of a request, or the error response if they are malformed.
fn request_params<T: DeserializeOwned>(params: Value) -> Result<T, RequestError> {
    serde_json::from_value(params).map_err(|e| RequestError::InvalidParams(format!("invalid parameters: {e}")))
}

pub fn to_value(value: impl serde::Serialize) -> Value {
    serde_json::to_value(value).expect("LSP types serialize to JSON")
}
