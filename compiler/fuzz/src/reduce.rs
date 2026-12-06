//! A line-based test-case reducer.
//!
//! Generated programs have one statement per line and every block opens at the end of a line (`... {`) and closes
//! at the start of one (`}`, `} else {`, `},`). The reducer repeatedly tries to delete blocks and lines, to unwrap
//! blocks (keeping their body), and to simplify conditions and literals, keeping each change for which the
//! violation persists, until no change applies any more.

/// A reduction pass: the candidates derived from the program `lines` at line `i` (most promising first).
type Pass = fn(&[String], usize) -> Vec<Vec<String>>;

/// Shrinks `source` while `still_fails` holds; `budget` bounds the number of candidates tried.
pub fn reduce(source: &str, budget: usize, mut still_fails: impl FnMut(&str) -> bool) -> String {
    let mut lines: Vec<String> = source.lines().map(str::to_string).collect();
    let mut tries = 0;
    let passes: [Pass; 4] = [delete_block, delete_line, unwrap_block, simplify];
    loop {
        let mut changed = false;
        for pass in passes {
            let mut i = 0;
            while i < lines.len() {
                let mut accepted = false;
                for candidate in pass(&lines, i) {
                    if tries >= budget {
                        return join(&lines);
                    }
                    tries += 1;
                    if still_fails(&join(&candidate)) {
                        lines = candidate;
                        accepted = true;
                        changed = true;
                        break;
                    }
                }
                // after a deletion, the next candidate is at the same index
                if !accepted {
                    i += 1;
                }
            }
        }
        if !changed {
            return join(&lines);
        }
    }
}

fn join(lines: &[String]) -> String {
    let mut s = lines.join("\n");
    s.push('\n');
    s
}

fn opens(line: &str) -> bool {
    line.trim_end().ends_with('{')
}

fn closes(line: &str) -> bool {
    line.trim_start().starts_with('}')
}

/// The index of the line closing the block opened at line `i`.
fn block_end(lines: &[String], i: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (k, l) in lines.iter().enumerate().skip(i) {
        if closes(l) && k > i {
            depth = depth.checked_sub(1)?;
        }
        if opens(l) {
            depth += 1;
        }
        if depth == 0 {
            return Some(k);
        }
    }
    None
}

/// The lines `k` strictly inside the block `i..=end` that continue it at its own level (`} else {`).
fn continuations(lines: &[String], i: usize, end: usize) -> Vec<usize> {
    let mut depth = 0usize;
    let mut out = Vec::new();
    for (k, l) in lines.iter().enumerate().take(end).skip(i + 1) {
        if closes(l) {
            if depth == 0 {
                out.push(k);
            } else {
                depth -= 1;
            }
        }
        if opens(l) && !(closes(l) && out.last() == Some(&k)) {
            depth += 1;
        }
    }
    out
}

fn without(lines: &[String], range: std::ops::RangeInclusive<usize>) -> Vec<String> {
    let mut out = lines[..*range.start()].to_vec();
    out.extend_from_slice(&lines[range.end() + 1..]);
    out
}

/// Deletes the block opened at line `i` (header to closing line).
fn delete_block(lines: &[String], i: usize) -> Vec<Vec<String>> {
    if !opens(&lines[i]) || closes(&lines[i]) || is_protected(&lines[i]) {
        return Vec::new();
    }
    block_end(lines, i).map(|end| vec![without(lines, i..=end)]).unwrap_or_default()
}

/// Deletes the single line `i` (not a block delimiter).
fn delete_line(lines: &[String], i: usize) -> Vec<Vec<String>> {
    let l = &lines[i];
    if opens(l) || closes(l) || l.trim().is_empty() || is_protected(l) {
        return Vec::new();
    }
    vec![without(lines, i..=i)]
}

/// Replaces the block opened at line `i` by its body; for `if .. else`, by either branch.
fn unwrap_block(lines: &[String], i: usize) -> Vec<Vec<String>> {
    let header = lines[i].trim();
    if !opens(header)
        || closes(header)
        || is_item_header(header)
        || header.starts_with("match ")
        || is_protected(header)
    {
        return Vec::new();
    }
    let Some(end) = block_end(lines, i) else { return Vec::new() };
    let mut bounds = vec![i];
    bounds.extend(continuations(lines, i, end));
    bounds.push(end);
    (0..bounds.len() - 1)
        .map(|b| {
            let mut out = lines[..i].to_vec();
            out.extend(lines[bounds[b] + 1..bounds[b + 1]].iter().map(|l| dedent(l)));
            out.extend_from_slice(&lines[end + 1..]);
            out
        })
        .collect()
}

fn dedent(line: &str) -> String {
    line.strip_prefix("    ").unwrap_or(line).to_string()
}

/// Simplifies line `i`: conditions of `if`/`while` become `true`/`false`, literals become `0`/`1`.
fn simplify(lines: &[String], i: usize) -> Vec<Vec<String>> {
    let line = &lines[i];
    if is_protected(line) {
        return Vec::new();
    }
    let indent = &line[..line.len() - line.trim_start().len()];
    let trimmed = line.trim_start();
    let mut variants = Vec::new();
    for kw in ["if ", "while "] {
        if let Some(rest) = trimmed.strip_prefix(kw)
            && let Some(brace) = rest.find(" {")
            && !rest.starts_with("some(")
            && !rest.starts_with("true {")
        {
            for c in ["true", "false"] {
                variants.push(format!("{indent}{kw}{c}{}", &rest[brace..]));
            }
        }
    }
    variants.extend(literal_variants(line));
    variants
        .into_iter()
        .filter(|v| v != line)
        .map(|v| {
            let mut out = lines.to_vec();
            out[i] = v;
            out
        })
        .collect()
}

/// The line with one standalone integer literal greater than 1 replaced by `1` (or `0`).
fn literal_variants(line: &str) -> Vec<String> {
    let bytes = line.as_bytes();
    let mut out = Vec::new();
    let mut k = 0;
    while k < bytes.len() {
        if bytes[k].is_ascii_digit() && (k == 0 || !(bytes[k - 1].is_ascii_alphanumeric() || bytes[k - 1] == b'_')) {
            let start = k;
            while k < bytes.len() && bytes[k].is_ascii_digit() {
                k += 1;
            }
            let lit = &line[start..k];
            let in_string = line[..start].matches('"').count() % 2 == 1;
            if !in_string && lit.parse::<u64>().is_ok_and(|v| v > 1) && !matches!(lit, "1000" | "100003") {
                for r in ["1", "0"] {
                    out.push(format!("{}{r}{}", &line[..start], &line[k..]));
                }
            }
        } else {
            k += 1;
        }
    }
    out
}

/// `main` and the declarations every program needs stay, and so do the hand-overs between a context and the code
/// that started it (calls and helpers): without them the program would not behave the same on every run.
fn is_protected(line: &str) -> bool {
    let t = line.trim();
    t.starts_with("u8 main(")
        || t == "use std.io"
        || t.starts_with("fz_wait(")
        || t.starts_with("fz_signal(")
        || crate::generator::SYNC_HELPERS.iter().any(|h| h.trim() == t && t != "}")
}

/// Function, method and `impl` headers: unwrapping them makes no sense.
fn is_item_header(t: &str) -> bool {
    t.starts_with("impl ")
        || t.contains(") {") && !t.starts_with("if ") && !t.starts_with("while ") && !t.starts_with("for ")
        || t.contains(") !Err {")
}

#[cfg(test)]
mod tests {
    use super::*;

    const PROGRAM: &str = "u8 main() {\n    a\n    if c {\n        b\n    } else {\n        d\n    }\n    0\n}\n";

    #[test]
    fn block_end_skips_else() {
        let lines: Vec<String> = PROGRAM.lines().map(str::to_string).collect();
        assert_eq!(block_end(&lines, 2), Some(6));
        assert_eq!(continuations(&lines, 2, 6), vec![4]);
        assert_eq!(block_end(&lines, 0), Some(8));
    }

    #[test]
    fn reduces_to_the_failing_line() {
        let reduced = reduce(PROGRAM, 1000, |s| s.contains('d'));
        assert_eq!(reduced, "u8 main() {\n    d\n}\n");
    }

    #[test]
    fn hand_overs_of_contexts_stay() {
        let program = "u8 main() {\n    fz_wait(&fz_f1)\n    d\n}\n";
        assert_eq!(reduce(program, 1000, |s| s.contains('d')), program);
    }

    #[test]
    fn literals_are_simplified() {
        assert_eq!(literal_variants("x = f(17) % 1000"), vec!["x = f(1) % 1000", "x = f(0) % 1000"]);
        assert!(literal_variants("io::println(\"t12 %\", x1)").is_empty());
    }
}
