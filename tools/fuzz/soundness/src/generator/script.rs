//! The text of a scenario function being generated ([`super::graphs`], [`super::inserts`], [`super::lending`],
//! [`super::payloads`]): one statement per line, every block closing on a line of its own, indented by block depth,
//! with fresh names for the bindings.

/// The lines of one function body.
pub(super) struct Script {
    lines: Vec<String>,
    indent: usize,
    fresh: usize,
}

impl Script {
    /// An empty function body (one level deep).
    pub(super) fn body() -> Script {
        Script { lines: Vec::new(), indent: 1, fresh: 0 }
    }

    pub(super) fn line(&mut self, text: impl AsRef<str>) {
        self.lines.push(format!("{}{}", "    ".repeat(self.indent), text.as_ref()));
    }

    /// Opens a block; without a header a plain one.
    pub(super) fn open(&mut self, header: impl AsRef<str>) {
        match header.as_ref() {
            "" => self.line("{"),
            header => self.line(format!("{header} {{")),
        }
        self.indent += 1;
    }

    pub(super) fn close(&mut self) {
        self.indent -= 1;
        self.line("}");
    }

    /// A name `<prefix><n>` not used before in this body.
    pub(super) fn fresh(&mut self, prefix: &str) -> String {
        self.fresh += 1;
        format!("{prefix}{}", self.fresh)
    }

    /// The function with the `signature` (`i32 fg_run1()`) and this body.
    pub(super) fn function(self, signature: &str) -> Vec<String> {
        let mut out = vec![format!("{signature} {{")];
        out.extend(self.lines);
        out.push("}".to_string());
        out
    }
}

/// A scenario generator that writes a [`Script`], with its methods.
pub(super) trait Writes {
    fn script(&mut self) -> &mut Script;

    fn line(&mut self, text: impl AsRef<str>) {
        self.script().line(text)
    }

    /// Opens a block; without a header a plain one.
    fn open(&mut self, header: impl AsRef<str>) {
        self.script().open(header)
    }

    fn close(&mut self) {
        self.script().close()
    }

    /// A name `<prefix><n>` not used before in the scenario.
    fn fresh(&mut self, prefix: &str) -> String {
        self.script().fresh(prefix)
    }
}
