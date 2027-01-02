//! Parts of code that messages quote: short enough to be read in a sentence.

/// The longest piece of code that is quoted whole, in characters.
const LONGEST: usize = 60;

/// `text` on one line, and only the start of a long one.
pub fn start(text: &str) -> String {
    let line = text.split_whitespace().collect::<Vec<_>>().join(" ");
    match line.char_indices().nth(LONGEST) {
        Some((end, _)) => format!("{} ..", line[..end].trim_end()),
        None => line,
    }
}

/// The part of `line` around its byte offset `at`: the whole line if it is not long.
pub fn around(line: &str, at: usize) -> String {
    if line.chars().count() <= 2 * LONGEST {
        return line.to_string();
    }
    let at = line[..at.min(line.len())].chars().count();
    let from = at.saturating_sub(LONGEST);
    let shown: String = line.chars().skip(from).take(2 * LONGEST).collect();
    let before = if from > 0 { ".. " } else { "" };
    let after = if line.chars().count() > from + 2 * LONGEST { " .." } else { "" };
    format!("{before}{}{after}", shown.trim())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_texts_are_cut() {
        assert_eq!(start("a +\n   b"), "a + b");
        assert_eq!(start(&"ü ".repeat(40)), format!("{} ..", "ü ".repeat(30).trim_end()));
    }

    #[test]
    fn a_long_line_is_shown_around_the_place() {
        assert_eq!(around("x := 1", 3), "x := 1");
        let line = format!("{}HERE{}", "a".repeat(200), "b".repeat(200));
        assert_eq!(around(&line, 200), format!(".. {}HERE{} ..", "a".repeat(60), "b".repeat(56)));
        assert_eq!(around(&line, 0), format!("{} ..", "a".repeat(120)));
        assert!(around(&line, 404).ends_with(&"b".repeat(60)));
    }
}
