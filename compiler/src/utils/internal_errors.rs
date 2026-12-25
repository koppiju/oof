//! What the compiler says when it stops at a bug of its own. A panic is the compiler's last line of defence: an
//! analysis that computes a value outside of the range it computes in (the release build keeps the overflow checks
//! of the arithmetic, see `Cargo.toml`) stops there instead of proving something with a wrong number.

/// What follows the message of a panic.
pub const REPORT_REQUEST: &str = "\
error: internal compiler error (the panic above): this is a bug of the compiler, not an error of the program
  note: nothing this run printed is a result: a check counts as proven only when the compiler finishes
  note: hint: please report it with the program and the message of the panic";

/// Makes every panic of the process end with [`REPORT_REQUEST`], after what the hook in place prints (the message
/// and the location of the panic).
pub fn ask_for_reports() {
    let message = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        message(info);
        eprintln!("{REPORT_REQUEST}");
    }));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_request_follows_the_form_of_a_diagnostic() {
        let lines: Vec<&str> = REPORT_REQUEST.lines().collect();
        assert!(lines[0].starts_with("error: internal compiler error"));
        assert!(lines[1..].iter().all(|l| l.starts_with("  note: ")));
        assert!(lines.last().is_some_and(|l| l.contains("hint: please report it")));
    }
}
