//! Unified diffs of two texts ([`unified`]) for `poof fmt --diff`, from a shortest edit script of their lines
//! (Myers' algorithm).

/// The number of unchanged lines shown around each change.
const CONTEXT: usize = 3;

/// An edit turning the old lines into the new ones.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Edit {
    Keep,
    Delete,
    Insert,
}

/// The unified diff from `old` to `new`, both called `name` (empty if they are equal).
pub fn unified(name: &str, old: &str, new: &str) -> String {
    let (a, b): (Vec<&str>, Vec<&str>) = (old.lines().collect(), new.lines().collect());
    let edits = edit_script(&a, &b);
    let mut out = String::new();
    for hunk in hunks(&edits) {
        if out.is_empty() {
            out.push_str(&format!("--- a/{name}\n+++ b/{name}\n"));
        }
        write_hunk(&mut out, &a, &b, &edits, hunk);
    }
    out
}

/// A range of edits shown together, with the line indices in the old and the new text where it starts.
struct Hunk {
    edits: std::ops::Range<usize>,
    old_start: usize,
    new_start: usize,
}

/// Groups the changes of `edits` with their context into hunks; changes closer than twice the context share one.
fn hunks(edits: &[Edit]) -> Vec<Hunk> {
    let changes: Vec<usize> = (0..edits.len()).filter(|i| edits[*i] != Edit::Keep).collect();
    let mut hunks: Vec<std::ops::Range<usize>> = Vec::new();
    for &i in &changes {
        let range = i.saturating_sub(CONTEXT)..(i + 1 + CONTEXT).min(edits.len());
        match hunks.last_mut() {
            Some(last) if range.start <= last.end => last.end = range.end,
            _ => hunks.push(range),
        }
    }
    hunks
        .into_iter()
        .map(|edits_range| {
            let before = &edits[..edits_range.start];
            let old_start = before.iter().filter(|e| **e != Edit::Insert).count();
            let new_start = before.iter().filter(|e| **e != Edit::Delete).count();
            Hunk { edits: edits_range, old_start, new_start }
        })
        .collect()
}

/// Writes the header and the lines of `hunk`.
fn write_hunk(out: &mut String, a: &[&str], b: &[&str], edits: &[Edit], hunk: Hunk) {
    let edits = &edits[hunk.edits];
    let old_len = edits.iter().filter(|e| **e != Edit::Insert).count();
    let new_len = edits.iter().filter(|e| **e != Edit::Delete).count();
    // an empty range is named by the line before it
    let start = |start: usize, len: usize| if len == 0 { start } else { start + 1 };
    out.push_str(&format!(
        "@@ -{},{old_len} +{},{new_len} @@\n",
        start(hunk.old_start, old_len),
        start(hunk.new_start, new_len)
    ));
    let (mut i, mut j) = (hunk.old_start, hunk.new_start);
    for edit in edits {
        let (sign, line) = match edit {
            Edit::Keep => (' ', a[i]),
            Edit::Delete => ('-', a[i]),
            Edit::Insert => ('+', b[j]),
        };
        out.push(sign);
        out.push_str(line);
        out.push('\n');
        i += usize::from(*edit != Edit::Insert);
        j += usize::from(*edit != Edit::Delete);
    }
}

/// A shortest edit script from `a` to `b`. The common prefix and suffix are kept without search.
fn edit_script(a: &[&str], b: &[&str]) -> Vec<Edit> {
    let prefix = a.iter().zip(b).take_while(|(x, y)| x == y).count();
    let suffix = a[prefix..].iter().rev().zip(b[prefix..].iter().rev()).take_while(|(x, y)| x == y).count();
    let mut edits = vec![Edit::Keep; prefix];
    edits.extend(myers(&a[prefix..a.len() - suffix], &b[prefix..b.len() - suffix]));
    edits.extend(std::iter::repeat_n(Edit::Keep, suffix));
    edits
}

/// Myers' shortest edit script: the furthest reaching paths of each number of edits, then a walk back from the end.
fn myers(a: &[&str], b: &[&str]) -> Vec<Edit> {
    let (n, m) = (a.len() as isize, b.len() as isize);
    let offset = n + m + 1;
    let index = |k: isize| (k + offset) as usize;
    // v[index(k)]: the furthest x on diagonal k = x - y; trace[d]: v before the round of d edits
    let mut v = vec![0isize; 2 * offset as usize + 1];
    let mut trace = Vec::new();
    let down = |v: &[isize], k: isize, d: isize| k == -d || (k != d && v[index(k - 1)] < v[index(k + 1)]);
    'rounds: for d in 0..=n + m {
        trace.push(v.clone());
        for k in (-d..=d).step_by(2) {
            let mut x = if down(&v, k, d) { v[index(k + 1)] } else { v[index(k - 1)] + 1 };
            let mut y = x - k;
            while x < n && y < m && a[x as usize] == b[y as usize] {
                (x, y) = (x + 1, y + 1);
            }
            v[index(k)] = x;
            if x >= n && y >= m {
                break 'rounds;
            }
        }
    }
    let mut edits = Vec::new();
    let (mut x, mut y) = (n, m);
    for (d, v) in trace.iter().enumerate().rev() {
        let (d, k) = (d as isize, x - y);
        let prev_k = if down(v, k, d) { k + 1 } else { k - 1 };
        let prev_x = v[index(prev_k)];
        let prev_y = prev_x - prev_k;
        while x > prev_x && y > prev_y {
            edits.push(Edit::Keep);
            (x, y) = (x - 1, y - 1);
        }
        if d > 0 {
            edits.push(if x == prev_x { Edit::Insert } else { Edit::Delete });
        }
        (x, y) = (prev_x, prev_y);
    }
    edits.reverse();
    edits
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_texts_have_no_diff() {
        assert_eq!(unified("a.oof", "x\ny\n", "x\ny\n"), "");
    }

    #[test]
    fn changes_with_context_and_line_numbers() {
        let old = "1\n2\n3\n4\nold\n6\n7\n8\n9\n10\n11\n12\n13\n";
        let new = "1\n2\n3\n4\nnew\nmore\n6\n7\n8\n9\n10\n11\n12\n";
        let expected = "--- a/m.oof\n+++ b/m.oof\n@@ -2,7 +2,8 @@\n 2\n 3\n 4\n-old\n+new\n+more\n 6\n 7\n 8\n\
                        @@ -10,4 +11,3 @@\n 10\n 11\n 12\n-13\n";
        assert_eq!(unified("m.oof", old, new), expected);
    }

    #[test]
    fn edit_scripts_are_shortest() {
        let script = edit_script(&["a", "b", "c", "a", "b", "b", "a"], &["c", "b", "a", "b", "a", "c"]);
        assert_eq!(script.iter().filter(|e| **e != Edit::Keep).count(), 5);
        assert_eq!(edit_script(&[], &["x"]), [Edit::Insert]);
        assert_eq!(edit_script(&["x"], &[]), [Edit::Delete]);
    }
}
