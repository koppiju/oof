//! The flags for clang and the linker that a user may give.
//!
//! Pure functions return the same result for the same arguments: a condition is checked at the call and holds in the
//! function, which saves the check there. Every floating point operation therefore has one result, whether the optimizer
//! computes it or the processor, and however the code around it looks. Many flags of clang break this (`-ffast-math`,
//! `-Ofast`, `-mrecip`, ..), some of them through others (`-Xclang`, `-Wp,`, `-include`, `@file`), and new versions add more.
//! So only the flags listed here are passed on.

/// The allowed flags without a value.
const FLAGS: &[&str] = &[
    // optimization, but not `-Ofast`
    "-O", "-O0", "-O1", "-O2", "-O3", "-Og", "-Os", "-Oz",
    // debug information
    "-g", "-g0", "-g1", "-g2", "-g3", "-ggdb", "-glldb", "-gline-tables-only", "-gz",
    "-fno-omit-frame-pointer", "-fomit-frame-pointer", "-fno-optimize-sibling-calls",
    // warnings (with `-W<warning>`, see `is_warning`)
    "-w",
    // sanitizers and protection against attacks
    "-fno-sanitize-recover", "-fsanitize-recover", "-fstack-protector", "-fstack-protector-all", "-fstack-protector-strong",
    "-fstack-clash-protection", "-fcf-protection",
    // the kind of code and of executable
    "-fPIC", "-fpic", "-fPIE", "-fpie", "-fno-plt", "-pie", "-no-pie", "-static", "-static-pie", "-static-libgcc",
    "-fcoverage-mapping", "-ffunction-sections", "-fdata-sections", "-rdynamic", "-s", "-pthread", "-pipe",
    // Windows
    "-mconsole", "-mwindows",
];

/// The features of a processor that `-m<feature>` allows and `-mno-<feature>` forbids to use. (Without SSE, x86 computes
/// with 80 bits.)
const FEATURES: &[&str] = &[
    "adx", "aes", "avx", "avx2", "avx512bw", "avx512cd", "avx512dq", "avx512f", "avx512vl", "bmi", "bmi2", "cx16", "f16c", "fma",
    "lzcnt", "movbe", "pclmul", "popcnt", "rdrnd", "rdseed", "sha", "sse3", "sse4.1", "sse4.2", "ssse3",
];

/// The allowed flags that end in a value.
const PREFIXES: &[&str] = &[
    "-march=", "-mcpu=", "-mtune=", "-mcmodel=", "-mprefer-vector-width=", "-mmacosx-version-min=",
    "-gdwarf-", "-gz=",
    "-fsanitize=", "-fno-sanitize=", "-fsanitize-recover=", "-fno-sanitize-recover=", "-fcf-protection=", "-mbranch-protection=",
    "-fvisibility=",
    // coverage and optimization by a profile: these decide what is inlined and where code is placed, not how it computes
    "-fprofile-",
    "-I", "-isystem", "-isysroot", "--sysroot=", "--gcc-toolchain=", "-L", "-l", "-F", "-fuse-ld=",
];

/// The allowed flags whose value is the next argument.
const WITH_VALUE: &[&str] = &["-I", "-isystem", "-isysroot", "--sysroot", "-L", "-l", "-F", "-framework"];

/// The processors of `--target=<processor>-<system>`: those that compute `f32` and `f64` with their own precision (32-bit
/// x86 may use 80 bits).
const PROCESSORS: &[&str] = &["x86_64", "aarch64", "arm64", "riscv64", "wasm32"];

/// The allowed parts of `-Wl,<part>,..`, the flags for the linker; a part after [`LINKER_PATHS`] is a path.
const LINKER_FLAGS: &[&str] = &[
    "--as-needed", "--no-as-needed", "--export-dynamic", "-export_dynamic", "-E", "--gc-sections", "-dead_strip", "--enable-new-dtags",
    "--build-id", "-O1", "-s", "-z", "relro", "now", "noexecstack",
];

/// The parts of `-Wl,` that a path follows.
const LINKER_PATHS: &[&str] = &["-rpath", "-rpath-link", "-Map", "-map"];

/// The ends of the names of files for the linker.
const LINKED_FILES: &[&str] = &[".o", ".a", ".so", ".dylib", ".obj", ".lib"];

/// Where a user gives flags for clang.
const PLACES: &str = "`cflags` in `poof.toml` or the environment variable `OOFC_CFLAGS`";

/// Whether `flag` is `-W<warning>`; `-Wl,`, `-Wa,` and `-Wp,` carry flags for another program.
fn is_warning(flag: &str) -> bool {
    flag.strip_prefix("-W").is_some_and(|name| !name.contains(','))
}

fn is_feature(flag: &str) -> bool {
    flag.strip_prefix("-m").is_some_and(|name| FEATURES.contains(&name.strip_prefix("no-").unwrap_or(name)))
}

fn is_target(flag: &str) -> bool {
    let processor = flag.strip_prefix("--target=").and_then(|triple| triple.split('-').next());
    processor.is_some_and(|processor| PROCESSORS.contains(&processor))
}

/// Whether `-D<definition>` or `-U<name>` is allowed. The runtime and the C library are compiled with it as well, so it must not replace
/// their functions (`sin`), keywords (`double`) or macros (`OOFRT_..`, `__..`): only names of capital letters are allowed.
fn is_definition(definition: &str) -> bool {
    let name = definition.split_once('=').map_or(definition, |(name, _)| name);
    let constant = name.bytes().all(|b| b.is_ascii_uppercase() || b.is_ascii_digit() || b == b'_');
    constant && !name.is_empty() && !name.starts_with("OOFRT") && (!name.starts_with("__") || name.starts_with("__STDC_"))
}

fn is_linker_flag(flag: &str) -> bool {
    let Some(parts) = flag.strip_prefix("-Wl,") else { return false };
    let mut parts = parts.split(',');
    while let Some(part) = parts.next() {
        let path = part.split_once('=').is_some_and(|(name, _)| LINKER_PATHS.contains(&name));
        let followed_by_path = LINKER_PATHS.contains(&part) && parts.next().is_some_and(|path| !path.starts_with(['-', '@']));
        if !(path || followed_by_path || LINKER_FLAGS.contains(&part)) {
            return false;
        }
    }
    true
}

/// Whether `argument` is an object file or a library.
fn is_linked_file(argument: &str) -> bool {
    let name = argument.split_once(".so.").map_or(argument, |(name, _version)| name);
    let known = name.len() < argument.len() || LINKED_FILES.iter().any(|end| name.ends_with(end));
    known && !argument.starts_with(['-', '@'])
}

/// Whether `flag`, which contains its value if it has one, is allowed.
fn is_allowed(flag: &str) -> bool {
    FLAGS.contains(&flag)
        || PREFIXES.iter().any(|prefix| flag.strip_prefix(prefix).is_some_and(|value| !value.is_empty()))
        || ["-D", "-U"].iter().any(|prefix| flag.strip_prefix(prefix).is_some_and(is_definition))
        || is_warning(flag)
        || is_feature(flag)
        || is_target(flag)
        || is_linker_flag(flag)
        || is_linked_file(flag)
}

/// The error of a build whose flags from the user, `flags`, contain one that is not known to keep the results of floating
/// point operations.
pub fn check<'a>(mut flags: impl Iterator<Item = &'a str>) -> Result<(), String> {
    while let Some(flag) = flags.next() {
        let allowed = if WITH_VALUE.contains(&flag) {
            // clang replaces an argument `@file` by the contents of the file wherever it stands
            flags.next().is_some_and(|value| !value.starts_with(['-', '@']))
        } else if matches!(flag, "-D" | "-U") {
            flags.next().is_some_and(is_definition)
        } else {
            is_allowed(flag)
        };
        if !allowed {
            return Err(error(flag));
        }
    }
    Ok(())
}

fn error(flag: &str) -> String {
    if flag.starts_with("-flto") {
        return format!(
            "error: the flag `{flag}` for clang is not supported: with it, the linker generates the code, and the compiler cannot \
             read how much stack each function needs, which the stack checks rely on\n  hint: remove the flag (in {PLACES}); \
             `-O2` and `-O3` already optimize the whole program"
        );
    }
    let instead = match flag {
        "-Ofast" => "use `-O3`",
        _ if flag.starts_with("-D") || flag.starts_with("-U") => "define only names of capital letters that do not start with `OOFRT` or `__`",
        _ if WITH_VALUE.contains(&flag) => "write the value of the flag after it",
        _ if flag.starts_with('@') || flag.starts_with("--config") => "write the flags in the file themselves",
        _ => "remove the flag",
    };
    format!(
        "error: the flag `{flag}` for clang is not supported: only flags that are known to keep the exact results of floating \
         point operations are passed on. The compiler relies on equal results for equal arguments when it checks a condition \
         once at the call of a function and leaves out the check in the function\n  hint: {instead} (in {PLACES}). The \
         compiler reference lists the supported flags under `OOFC_CFLAGS`"
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn check_line(flags: &str) -> Result<(), String> {
        check(flags.split_whitespace())
    }

    #[test]
    fn flags_that_change_results_are_errors() {
        for flag in [
            "-ffast-math", "-Ofast", "-O4", "-Wp,-ffast-math", "-Wa,-x", "-cl-fast-relaxed-math", "-cl-finite-math-only",
            "-ffp-contract=fast", "-ffp-model=fast", "-fdenormal-fp-math=preserve-sign", "-fveclib=SVML", "-mrecip", "-mrecip=all",
            "-mfpmath=387", "-mno-sse", "-mno-sse2", "-m80387", "-m32", "-msoft-float", "-mdaz-ftz", "-mllvm", "-flto",
            "--target=i686-w64-mingw32", "--target=i386-pc-linux-gnu", "-Xclang=-menable-no-nans", "--config=fast.cfg", "@flags.txt",
            "-DOOFRT_ASSERTS", "-U__SSE2__", "-Dsin=cos", "-D__asm__(x)=", "-Wl,-mllvm,-x", "-Wl,@flags", "fast.c", "@flags.o",
        ] {
            let error = check(["-O2", flag].into_iter()).unwrap_err();
            assert!(error.contains(&format!("`{flag}`")) && error.contains("hint: "), "{error}");
        }
    }

    #[test]
    fn flags_with_a_separate_value_are_checked_as_a_whole() {
        for flags in ["-Xclang -menable-no-nans", "-mllvm -x", "-include fast.h", "-I @flags", "-I -ffast-math", "-D sin=cos", "-L"] {
            assert!(check_line(flags).is_err(), "{flags}");
        }
        assert_eq!(check_line("-I include -isystem /opt/include -L lib -l z -D NAME=1 --sysroot /opt/root"), Ok(()));
    }

    #[test]
    fn usual_flags_are_allowed() {
        for flags in [
            "-O0", "-O3 -march=native", "-Os -g -gdwarf-4", "-fsanitize=address,undefined -fno-sanitize-recover=undefined -g",
            "-fsanitize=thread -fno-omit-frame-pointer", "--target=x86_64-w64-mingw32 -static -mwindows", "--target=aarch64-linux-gnu",
            "-mavx2 -mfma -mno-avx512f -mtune=generic", "-Wall -Wno-unused -Werror=format", "-I/opt/ssl/include -pthread",
            "-D_GNU_SOURCE -D_FORTIFY_SOURCE=2 -DNAME", "-L/opt/lib -lssl -Wl,-rpath,/opt/lib -Wl,-rpath=/opt/lib -Wl,-z,relro,-z,now",
            "-framework CoreFoundation", "-ffunction-sections -fdata-sections -Wl,--gc-sections,-Map=out.map -Wl,-dead_strip -UNDEBUG -U NDEBUG",
            "-fprofile-instr-generate -fcoverage-mapping -fprofile-use=p.profdata -mbranch-protection=standard", "exlib/hand_back.o /usr/lib/libz.so.1 libz.a",
        ] {
            assert_eq!(check_line(flags), Ok(()), "{flags}");
        }
    }
}
