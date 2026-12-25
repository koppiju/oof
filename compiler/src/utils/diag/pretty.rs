//! The human-readable form of diagnostics, printed by `oofc build` and `oofc check`: an [`ariadne`] report per
//! diagnostic with the severity and message as header, the file, line and column of the primary location, and source
//! excerpts with the labelled locations underlined. Notes follow the excerpt; notes starting with `hint: ` are shown
//! as help; a counterexample ([`Diag::counterexample`]) has a line of its own directly after the code. Diagnostics point into the modules of a program or into a [`SingleFile`] (such as `poof.toml`).
//!
//! ```text
//! Error: mismatched types: expected `u32`, found `u1`
//!    ╭─[ main.oof:2:13 ]
//!    │
//!  2 │     u32 x = true
//!    │             ──┬─
//!    │               ╰─── mismatched types: expected `u32`, found `u1`
//! ───╯
//! ```

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::io::IsTerminal;
use std::ops::Range;

use ariadne::{Cache, Color, Fmt, Config, IndexType, Label as AriadneLabel, Report, ReportKind, Source};

use super::{Diag, Label, Severity};
use crate::datastructures::span::Span;
use crate::datastructures::types::def::ModuleId;
use crate::passes::resolver::Program;
use crate::utils::items::file_name;

/// Whether output is coloured (`--color=auto|always|never`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum ColorChoice {
    /// colour if the output is a terminal and the environment variable `NO_COLOR` is not set (or empty)
    #[default]
    Auto,
    Always,
    Never,
}

impl ColorChoice {
    /// The choice named `auto`, `always` or `never`.
    pub fn from_name(name: &str) -> Option<ColorChoice> {
        match name {
            "auto" => Some(ColorChoice::Auto),
            "always" => Some(ColorChoice::Always),
            "never" => Some(ColorChoice::Never),
            _ => None,
        }
    }

    /// Whether output written to `stream` is coloured.
    pub fn colors(self, stream: &impl IsTerminal) -> bool {
        match self {
            ColorChoice::Auto => stream.is_terminal() && std::env::var_os("NO_COLOR").is_none_or(|v| v.is_empty()),
            ColorChoice::Always => true,
            ColorChoice::Never => false,
        }
    }
}

/// The files that diagnostics point into: the modules of a [`Program`], or a [`SingleFile`] outside any program.
pub trait SourceFiles {
    /// The name (path) and the text of the file of `module`.
    fn file(&self, module: ModuleId) -> Option<(String, &str)>;

    /// The one-line form of `d`: the fallback if the excerpt cannot be written.
    fn plain(&self, d: &Diag) -> String;
}

impl SourceFiles for Program {
    fn file(&self, module: ModuleId) -> Option<(String, &str)> {
        let m = self.modules.get(module.0 as usize)?;
        Some((file_name(self, module), m.source.as_str()))
    }

    fn plain(&self, d: &Diag) -> String {
        super::plain::render(self, d)
    }
}

/// A file that is no module of a program, such as the project file `poof.toml` of the build tool: diagnostics about
/// it use the module [`SingleFile::MODULE`].
#[derive(Debug, Clone, Copy)]
pub struct SingleFile<'a> {
    pub name: &'a str,
    pub text: &'a str,
}

impl SingleFile<'_> {
    /// The module of the diagnostics about a single file.
    pub const MODULE: ModuleId = ModuleId(0);
}

impl SourceFiles for SingleFile<'_> {
    fn file(&self, module: ModuleId) -> Option<(String, &str)> {
        (module == Self::MODULE).then(|| (self.name.to_string(), self.text))
    }

    fn plain(&self, d: &Diag) -> String {
        let notes: String = d.shown_notes().map(|n| format!("\n  note: {n}")).collect();
        format!("{}: {}: {}{notes}", self.name, d.severity.name(), d.msg)
    }
}

/// A source as ariadne sees it: a module, possibly in an excerpt of its own after the primary location (with
/// [`Diag::primary_first`]; ariadne heads only the excerpt of the primary source with the primary location, so the
/// later excerpts of its file need a source of their own to be headed by their first label).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
struct SourceKey {
    module: ModuleId,
    after_primary: bool,
}

/// A location as ariadne sees it: a byte range in a source.
type Site = (SourceKey, Range<usize>);

/// Renders diagnostics of one program.
pub struct Renderer<'p> {
    sources: Sources<'p>,
    config: Config,
    color: bool,
}

impl<'p> Renderer<'p> {
    /// A renderer for the diagnostics about `files` (usually a [`Program`]), with ANSI colours if `color`.
    pub fn new(files: &'p dyn SourceFiles, color: bool) -> Renderer<'p> {
        let config = Config::default().with_color(color).with_index_type(IndexType::Byte);
        Renderer { sources: Sources { files, loaded: HashMap::new() }, config, color }
    }

    /// The report of `d`, ending with a newline.
    pub fn render(&mut self, d: &Diag) -> String {
        let is_example = |n: &&str| n.starts_with(Diag::COUNTEREXAMPLE);
        let (examples, notes): (Vec<&str>, Vec<&str>) = d.shown_notes().partition(is_example);
        let written = match (examples.as_slice(), notes.is_empty()) {
            ([example], false) => self.write(d, &notes).zip(self.write(d, &[])).map(|(full, code)| {
                let words = example.trim_start_matches(Diag::COUNTEREXAMPLE);
                with_counterexample(&full, &code, words, self.color)
            }),
            _ => self.write(d, &[examples, notes].concat()),
        };
        // writing into a buffer only fails for a source that cannot be fetched, which every module of the program
        // can; the plain form is the fallback all the same
        written.unwrap_or_else(|| format!("{}\n", self.sources.files.plain(d)))
    }

    /// The report of `d` with the helps and notes `notes`.
    fn write(&mut self, d: &Diag, notes: &[&str]) -> Option<String> {
        let primary = SourceKey { module: d.module, after_primary: false };
        let mut report = Report::build(kind(d.severity), (primary, range(d.span)))
            .with_config(self.config)
            .with_message(&d.msg)
            .with_labels(labels(d));
        for n in notes {
            match n.strip_prefix("hint: ") {
                Some(hint) => report.add_help(hint),
                None => report.add_note(n),
            }
        }
        let mut out = Vec::new();
        report.finish().write(&mut self.sources, &mut out).ok()?;
        Some(String::from_utf8_lossy(&out).into_owned())
    }
}

/// The report `full` with the counterexample `words` on a line of its own directly after the code, before the helps and
/// the notes (ariadne writes words of its own before each of those). `code`: the same report without helps and notes.
fn with_counterexample(full: &str, code: &str, words: &str, color: bool) -> String {
    let mut lines: Vec<&str> = full.lines().collect();
    // (the last line of `code` closes the frame; the next part of `full` starts with an empty line of the frame)
    let at = code.lines().count().saturating_sub(1);
    let Some(empty) = lines.get(at).copied() else { return full.to_string() };
    let label = if color { "Counterexample".fg(Color::Red).to_string() } else { "Counterexample".to_string() };
    let line = format!("{} {label}: {words}", empty.trim_end());
    lines.splice(at..at, [empty, line.as_str()]);
    lines.join("\n") + "\n"
}

/// The ariadne labels of `d`: the primary location in the colour of the severity, labelled with the message unless
/// one of the labels of `d` sits exactly on it (then that label's text is used: a short label below a longer
/// message), and the other labels. Sorted by module (the primary one first) and position, so that ariadne shows the
/// labels of a module in one excerpt. With [`Diag::primary_first`], the primary location has an excerpt of its own
/// and the labels follow in excerpts below it (by module and position).
fn labels(d: &Diag) -> Vec<AriadneLabel<Site>> {
    let on_primary = |l: &&Label| (l.module, l.span) == (d.module, d.span);
    let primary_text = d.labels.iter().find(on_primary).map_or(&d.msg, |l| &l.msg);
    let primary = std::iter::once((d.module, d.span, primary_text, color(d.severity)));
    let secondary = d.labels.iter().filter(|l| !on_primary(l)).map(|l| (l.module, l.span, &l.msg, Color::Blue));
    let mut sites: Vec<_> = primary.chain(secondary).collect();
    // ariadne shows the labels in this order (its sort by label order is stable)
    let sorted = if d.primary_first { &mut sites[1..] } else { &mut sites[..] };
    sorted.sort_by_key(|(module, span, ..)| (*module != d.module, *module, span.lo));
    sites
        .into_iter()
        .enumerate()
        .map(|(i, (module, span, text, color))| {
            let key = SourceKey { module, after_primary: d.primary_first && i > 0 };
            AriadneLabel::new((key, range(span))).with_message(text).with_color(color)
        })
        .collect()
}

/// The byte range of `span`.
fn range(span: Span) -> Range<usize> {
    span.lo..span.hi.max(span.lo)
}

fn kind(severity: Severity) -> ReportKind<'static> {
    match severity {
        Severity::Error => ReportKind::Error,
        Severity::Warning => ReportKind::Warning,
        Severity::Note => ReportKind::Advice,
    }
}

/// The colour of the primary label (the colour ariadne gives the severity in the header).
fn color(severity: Severity) -> Color {
    match severity {
        Severity::Error => Color::Red,
        Severity::Warning => Color::Yellow,
        Severity::Note => Color::Fixed(147),
    }
}

/// The source files for ariadne, split into lines on first use.
struct Sources<'p> {
    files: &'p dyn SourceFiles,
    loaded: HashMap<ModuleId, Source<&'p str>>,
}

impl<'p> Cache<SourceKey> for Sources<'p> {
    type Storage = &'p str;

    fn fetch(&mut self, id: &SourceKey) -> Result<&Source<&'p str>, impl std::fmt::Debug> {
        let id = &id.module;
        match self.loaded.entry(*id) {
            Entry::Occupied(e) => Ok(e.into_mut()),
            Entry::Vacant(e) => match self.files.file(*id) {
                Some((_, text)) => Ok(e.insert(Source::from(text))),
                None => Err(format!("unknown module {}", id.0)),
            },
        }
    }

    fn display<'a>(&self, id: &'a SourceKey) -> Option<impl std::fmt::Display + 'a> {
        Some(self.files.file(id.module).map_or_else(|| "<unknown>".to_string(), |(name, _)| name))
    }
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};

    use super::*;
    use crate::passes::resolver::{Overlay, load_program_from};
    use crate::utils::diag::Diags;

    const SOURCE: &str = "u8 main() {\n    i32 x\n    x = 2\n    return 0\n}\n";

    /// The program of [`SOURCE`] (an in-memory root file `/virtual/main.oof`).
    fn program() -> Program {
        let path = PathBuf::from("/virtual/main.oof");
        let mut overlay = Overlay::default();
        overlay.set(path.clone(), SOURCE.into());
        let mut diags = Diags::default();
        let program = load_program_from(Path::new(&path), &overlay, &mut diags);
        assert!(!diags.has_errors(), "{diags:?}");
        program
    }

    /// The span of the first occurrence of `text` in [`SOURCE`].
    fn span_of(text: &str) -> Span {
        let lo = SOURCE.find(text).expect("text in the source");
        Span::new(lo, lo + text.len())
    }

    /// The counterexample has its own line between the code and the helps.
    #[test]
    fn a_counterexample_follows_the_code() {
        let program = program();
        let d = Diag::error(program.root, span_of("x = 2"), "wrong").hint("change it").note("why").counterexample("for `x = 1` it fails");
        let colored = Renderer::new(&program, true).render(&d);
        let of = |text: &str| colored.find(text).unwrap_or_else(|| panic!("{text}: {colored}"));
        assert!(of(" wrong\n") < of("Counterexample") && of("Counterexample") < of("Help"), "{colored}");
        let out = Renderer::new(&program, false).render(&d);
        assert!(out.contains("\n   │ \n   │ Counterexample: for `x = 1` it fails\n   │ \n   │ Help: change it\n"), "{out}");
    }

    #[test]
    fn renders_header_excerpts_labels_notes_and_help() {
        let program = program();
        let d = Diag::error(program.root, span_of("x = 2"), "cannot assign twice to `x`")
            .label(program.root, span_of("x\n"), "`x` declared here")
            .note("assignments need a `mut` variable")
            .note("hint: declare the variable `mut`");
        let out = Renderer::new(&program, false).render(&d);
        assert!(out.starts_with("Error: cannot assign twice to `x`\n"), "{out}");
        assert!(out.contains("/virtual/main.oof:3:5"), "{out}");
        assert!(out.contains(" 2 │     i32 x\n"), "{out}");
        assert!(out.contains(" 3 │     x = 2\n"), "{out}");
        assert!(out.contains("`x` declared here"), "{out}");
        assert!(out.contains("Note: assignments need a `mut` variable"), "{out}");
        assert!(out.contains("Help: declare the variable `mut`"), "{out}");
        assert!(!out.contains('\u{1b}'), "no colour codes: {out}");
    }

    #[test]
    fn a_label_on_the_primary_location_replaces_the_message_below_the_excerpt() {
        let program = program();
        let span = span_of("x = 2");
        let d = Diag::new(Severity::Note, program.root, span, "runtime check remains");
        let d = d.label(program.root, span, "check");
        let out = Renderer::new(&program, false).render(&d);
        assert!(out.starts_with("Advice: runtime check remains\n"), "{out}");
        assert_eq!(out.matches("runtime check remains").count(), 1, "{out}");
        assert!(out.contains("─ check"), "{out}");
    }

    #[test]
    fn primary_first_shows_the_labels_in_an_excerpt_below_the_primary_location() {
        let program = program();
        let d = Diag::new(Severity::Note, program.root, span_of("return"), "runtime check remains")
            .label(program.root, span_of("x\n"), "counts the link")
            .with_primary_first();
        let out = Renderer::new(&program, false).render(&d);
        let (primary, label) = (out.find(" 4 │     return 0").unwrap(), out.find(" 2 │     i32 x").unwrap());
        assert!(primary < label, "{out}");
        // the excerpt of the label is headed by its own location
        assert!(out.contains("╭─[ /virtual/main.oof:4:5 ]") && out.contains("├─[ /virtual/main.oof:2:9 ]"), "{out}");
    }

    #[test]
    fn renders_diagnostics_about_a_single_file() {
        let file = SingleFile { name: "poof.toml", text: "[settings]\nhcb = 1\n" };
        let d = Diag::error(SingleFile::MODULE, Span::new(11, 14), "unknown key `hcb`").hint("did you mean `hbc`?");
        let out = Renderer::new(&file, false).render(&d);
        assert!(out.starts_with("Error: unknown key `hcb`\n"), "{out}");
        assert!(out.contains("poof.toml:2:1") && out.contains(" 2 │ hcb = 1\n"), "{out}");
        assert!(out.contains("Help: did you mean `hbc`?"), "{out}");
    }

    #[test]
    fn colours_only_when_asked() {
        let program = program();
        let d = Diag::warning(program.root, span_of("return"), "unreachable");
        assert!(Renderer::new(&program, true).render(&d).contains('\u{1b}'));
        assert!(ColorChoice::Always.colors(&std::io::stderr()));
        assert!(!ColorChoice::Never.colors(&std::io::stderr()));
        assert_eq!(ColorChoice::from_name("never"), Some(ColorChoice::Never));
        assert_eq!(ColorChoice::from_name("sometimes"), None);
    }
}
