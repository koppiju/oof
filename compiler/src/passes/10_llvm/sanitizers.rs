//! Sanitizers in builds of the IR modules (`OOFC_CFLAGS=-fsanitize=thread` or `address`).
//!
//! The flags alone check the runtime and the C parts, but none of the memory accesses of the program itself, and
//! nothing says so: the program just runs without reports. There are two causes, and both are handled here:
//!
//! - **The functions need an attribute.** clang decides per function whether a sanitizer checks its accesses, by an
//!   attribute that it gives the functions of C sources. IR gets none from the flags ([`Sanitizers::mark`]).
//! - **The bridge must not be processed yet.** AddressSanitizer marks every module it has processed and skips a
//!   module with that mark. The bridge is linked into the IR module as bitcode and would bring the mark along
//!   ([`Sanitizers::bridge_flags`]).
//!
//! The programs in `tests/sanitizers` contain errors in generated code that must be reported. A build without these
//! flags gets the IR as it was generated.

use std::borrow::Cow;

/// The sanitizers that check a function only if its IR has their attribute, with that attribute.
const ATTRIBUTES: [(&str, &str); 2] = [("thread", "sanitize_thread"), ("address", "sanitize_address")];

/// clang compiles a source without its IR passes, among them those of the sanitizers.
const NO_PASSES: [&str; 2] = ["-Xclang", "-disable-llvm-passes"];

/// The sanitizers that a build turns on and that need an attribute on every function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Sanitizers {
    /// the attributes, each after a space; empty without sanitizers
    attributes: String,
}

impl Sanitizers {
    /// The sanitizers the clang flags `flags` turn on. As in clang, the last flag that names a sanitizer decides.
    pub fn of(flags: &[&str]) -> Self {
        let on = |sanitizer: &str| {
            let names = |list: &str| list.split(',').any(|name| name == sanitizer);
            flags.iter().fold(false, |on, flag| match (flag.strip_prefix("-fsanitize="), flag.strip_prefix("-fno-sanitize=")) {
                (Some(list), _) if names(list) => true,
                (_, Some(list)) if names(list) || list == "all" => false,
                _ => on,
            })
        };
        let attributes = ATTRIBUTES.iter().filter(|(name, _)| on(name)).map(|(_, attribute)| format!(" {attribute}")).collect();
        Sanitizers { attributes }
    }

    /// The module `ir` with the attributes of the sanitizers on every function it defines.
    pub fn mark<'a>(&self, ir: &'a str) -> Cow<'a, str> {
        if self.attributes.is_empty() {
            return Cow::Borrowed(ir);
        }
        let mark = |line: &str| match line.strip_suffix(" {\n") {
            Some(head) if line.starts_with("define ") => {
                // the attributes precede the metadata of the function
                let (signature, metadata) = head.split_at(head.find(" !dbg ").unwrap_or(head.len()));
                format!("{signature}{}{metadata} {{\n", self.attributes)
            }
            _ => line.to_string(),
        };
        Cow::Owned(ir.split_inclusive('\n').map(mark).collect())
    }

    /// The additional flags for compiling the C bridge to the bitcode that is linked into the module: it is left
    /// unprocessed, and processed together with the module.
    pub fn bridge_flags(&self) -> &'static [&'static str] {
        if self.attributes.is_empty() { &[] } else { &NO_PASSES }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const IR: &str = "; f\ndefine hidden void @f(ptr %a) nounwind {\nentry:\n  ret void\n}\n\
                      define hidden i8 @g() noinline nounwind !dbg !7 {\nentry:\n  ret i8 0\n}\ndeclare void @h()\n";

    #[test]
    fn without_a_sanitizer_the_ir_stays_as_it_is() {
        for flags in [&[][..], &["-O2", "-g"], &["-fsanitize=undefined"], &["-fsanitize=thread", "-fno-sanitize=all"]] {
            let sanitizers = Sanitizers::of(flags);
            assert!(matches!(sanitizers.mark(IR), Cow::Borrowed(IR)), "{flags:?}");
            assert!(sanitizers.bridge_flags().is_empty(), "{flags:?}");
        }
    }

    #[test]
    fn every_defined_function_gets_the_attribute() {
        let marked = Sanitizers::of(&["-g", "-fsanitize=address,undefined"]).mark(IR).into_owned();
        assert!(marked.contains("@f(ptr %a) nounwind sanitize_address {\n"), "{marked}");
        assert!(marked.contains("@g() noinline nounwind sanitize_address !dbg !7 {\n"), "{marked}");
        assert_eq!(marked.replace(" sanitize_address", ""), IR);
    }

    #[test]
    fn the_last_flag_decides() {
        let thread = Sanitizers::of(&["-fsanitize=thread"]);
        assert_ne!(thread, Sanitizers::of(&["-fsanitize=address"]));
        assert_eq!(Sanitizers::of(&["-fsanitize=address", "-fno-sanitize=address", "-fsanitize=thread"]), thread);
    }
}
