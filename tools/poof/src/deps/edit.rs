//! Edits of the `[dependencies]` table of a `poof.toml` for `poof add` and `poof remove`: the rest of the file —
//! comments, blank lines, the order and formatting of other keys — stays as it is. The entries are found through the
//! spans of the parsed file, so that an entry is recognised however it is written.

use std::ops::Range;

use toml::de::{DeTable, DeValue};

/// `text` with the dependency `name` set to the inline table `value` (`{ git = "...", path = "tui" }`): an entry of
/// that name is replaced where it is, a new one is added after the last entry of `[dependencies]`, which is created
/// at the end of the file if there is none. Fails if `text` is no valid TOML.
pub fn set_dependency(text: &str, name: &str, value: &str) -> Result<String, String> {
    let line = format!("{name} = {value}\n");
    if let Some(range) = entry_lines(text, name)? {
        return Ok(format!("{}{line}{}", &text[..range.start], &text[range.end..]));
    }
    let doc = DeTable::parse(text).map_err(|e| e.message().trim_end().to_string())?;
    let Some((header, table)) = doc.get_ref().get_key_value("dependencies") else {
        let separator = match text {
            "" => "",
            t if t.ends_with("\n\n") => "",
            t if t.ends_with('\n') => "\n",
            _ => "\n\n",
        };
        return Ok(format!("{text}{separator}[dependencies]\n{line}"));
    };
    let DeValue::Table(entries) = table.get_ref() else { return Err("`dependencies` is not a table".to_string()) };
    // after the last entry, or after the header of an empty table
    let after = entries.values().map(|v| v.span().end).max().unwrap_or(header.span().end);
    let at = line_end(text, after);
    let prefix = if text[..at].ends_with('\n') || at == 0 { "" } else { "\n" };
    Ok(format!("{}{prefix}{line}{}", &text[..at], &text[at..]))
}

/// `text` without the dependency `name`; `None` if `[dependencies]` has no such entry. Fails if `text` is no valid
/// TOML.
pub fn remove_dependency(text: &str, name: &str) -> Result<Option<String>, String> {
    let Some(range) = entry_lines(text, name)? else { return Ok(None) };
    Ok(Some(format!("{}{}", &text[..range.start], &text[range.end..])))
}

/// The byte range of the whole lines that hold the entry `name` of `[dependencies]` (from the start of the line of
/// its key to the end of the line of its value, or a whole table `[dependencies.<name>]`), if there is one.
fn entry_lines(text: &str, name: &str) -> Result<Option<Range<usize>>, String> {
    let doc = DeTable::parse(text).map_err(|e| e.message().trim_end().to_string())?;
    let Some(DeValue::Table(entries)) = doc.get_ref().get("dependencies").map(|t| t.get_ref()) else { return Ok(None) };
    let Some((key, value)) = entries.get_key_value(name) else { return Ok(None) };
    let start = text[..key.span().start].rfind('\n').map_or(0, |i| i + 1);
    if text[start..].starts_with('[') {
        // a table of its own (`[dependencies.tui]`): its header and its keys, up to the next table
        let end = text[start + 1..].find("\n[").map_or(text.len(), |i| start + 1 + i + 1);
        return Ok(Some(start..end));
    }
    Ok(Some(start..line_end(text, value.span().end)))
}

/// The position after the end of the line containing the byte `at` (after its newline).
fn line_end(text: &str, at: usize) -> usize {
    text[at..].find('\n').map_or(text.len(), |i| at + i + 1)
}

#[cfg(test)]
mod tests {
    use super::*;

    const MANIFEST: &str = "[package]\nname = \"app\" # the executable\n\n[dependencies]\n# the terminal library\ntui = { path = \"../tui\" }\n\n[settings]\nreport = \"text\"\n";

    #[test]
    fn entries_are_added_after_the_last_one_and_replaced_in_place() {
        let added = set_dependency(MANIFEST, "json", "{ git = \"u\" }").unwrap();
        assert_eq!(added, MANIFEST.replace("\"../tui\" }\n", "\"../tui\" }\njson = { git = \"u\" }\n"));
        let replaced = set_dependency(&added, "tui", "{ git = \"g\", path = \"tui\" }").unwrap();
        assert!(
            replaced.contains("# the terminal library\ntui = { git = \"g\", path = \"tui\" }\njson = "),
            "{replaced}"
        );
        assert!(replaced.contains("name = \"app\" # the executable\n") && replaced.ends_with("report = \"text\"\n"));
    }

    #[test]
    fn the_table_is_created_if_missing() {
        assert_eq!(
            set_dependency("[package]\nname = \"a\"\n", "x", "{ path = \"x\" }").unwrap(),
            "[package]\nname = \"a\"\n\n[dependencies]\nx = { path = \"x\" }\n"
        );
        assert_eq!(
            set_dependency("[package]\nname = \"a\"", "x", "{ path = \"x\" }").unwrap(),
            "[package]\nname = \"a\"\n\n[dependencies]\nx = { path = \"x\" }\n"
        );
        assert_eq!(
            set_dependency("[dependencies]\n[package]\nname = \"a\"\n", "x", "{}").unwrap(),
            "[dependencies]\nx = {}\n[package]\nname = \"a\"\n"
        );
    }

    #[test]
    fn entries_are_removed_with_their_lines() {
        let removed = remove_dependency(MANIFEST, "tui").unwrap().unwrap();
        assert_eq!(removed, MANIFEST.replace("tui = { path = \"../tui\" }\n", ""));
        assert_eq!(remove_dependency(MANIFEST, "json").unwrap(), None);
        let table = "[package]\nname = \"a\"\n[dependencies.tui]\npath = \"../tui\"\n";
        assert_eq!(remove_dependency(table, "tui").unwrap().unwrap(), "[package]\nname = \"a\"\n");
    }
}
