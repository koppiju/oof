//! The translation units of the generated C code.
//!
//! Code generation produces a [`CProgram`]: the declarations every unit needs (prelude, types, prototypes), the
//! global data, the functions (glue and bodies, in emission order) and the entry part (initialization of the
//! globals, the C `main`, the table of error trace sites). A build turns it into [`CSources`]:
//!
//! - **one unit** ([`CProgram::single_unit`]): everything in one file, all program symbols with internal linkage
//!   ([`INTERNAL`] is `static`), so that the C compiler may inline any function and drop the ones it inlined
//!   everywhere;
//! - **several units** ([`CProgram::split`]): the declarations go into a shared header ([`HEADER_FILE`]) that every
//!   unit includes; unit 0 holds the definitions of the data and the entry part; the functions are distributed
//!   over all units in emission order, in contiguous runs of about equal size ([`partition`]). The program symbols
//!   are external but hidden ([`INTERNAL`] is `visibility("hidden")`): they link across the units, never with a
//!   library. The units are compiled at the same time.
//!
//! The text of a function does not depend on the choice: its linkage is the macro [`INTERNAL`], defined at the top
//! of the (shared) declarations. Splitting costs only the inlining across units, so a build splits only when the C
//! code is large and the build does not optimize for speed (`release`, [`unit_count`]).

use std::fmt::Write as _;

use crate::datastructures::types::def::DefId;

/// The macro that gives a program symbol its linkage: internal (`static`) in one unit, hidden in several.
pub(crate) const INTERNAL: &str = "OOF_INTERNAL";

/// The file name of the header shared by the units of a split program.
pub const HEADER_FILE: &str = "oof_program.h";

/// The environment variable that sets the number of units of the program's C code (`1`: one unit).
pub const UNITS_VAR: &str = "OOFC_C_UNITS";

/// Below this size (in bytes of C) the program stays one unit: compiling it takes a fraction of a second, and the
/// header every unit parses would eat most of the gain.
pub const SPLIT_THRESHOLD: usize = 200 * 1024;

/// The size of C (in bytes) a unit gets at least when a program is split: fewer, larger units where the cores
/// would not be busy long enough to pay for parsing the shared header again.
pub const UNIT_BYTES: usize = 128 * 1024;

/// How a global object of the generated code is linked.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum DataLinkage {
    /// a program symbol ([`INTERNAL`])
    Internal,
    /// a weak definition that a unit linked after the program may replace (the stack bounds, `stack_usage.rs`)
    Weak,
}

/// The definition of a global object of the generated code.
#[derive(Debug, Clone)]
pub(crate) struct DataDef {
    /// the declarator with its type, without linkage: `const oofrt_site oof_site_3`, `uint8_t oof_str_0[]`
    pub(crate) decl: String,
    /// the initializer, if not zero
    pub(crate) init: Option<String>,
    pub(crate) linkage: DataLinkage,
}

impl DataDef {
    /// A program symbol declared by `decl`, initialized with `init` (zero if `None`).
    pub(crate) fn internal(decl: String, init: Option<String>) -> DataDef {
        DataDef { decl, init, linkage: DataLinkage::Internal }
    }

    /// The C definition.
    fn definition(&self) -> String {
        let linkage = match self.linkage {
            DataLinkage::Internal => INTERNAL,
            DataLinkage::Weak => "__attribute__((weak))",
        };
        match &self.init {
            Some(init) => format!("{linkage} {} = {init};\n", self.decl),
            None => format!("{linkage} {};\n", self.decl),
        }
    }

    /// The C declaration that names the object in the units that do not define it.
    fn declaration(&self) -> String {
        match self.linkage {
            DataLinkage::Internal => format!("extern {INTERNAL} {};\n", self.decl),
            DataLinkage::Weak => format!("extern {};\n", self.decl),
        }
    }
}

/// The definition of a function of the generated code: a glue function (or another function the generated code
/// needs), or the function of a MIR body.
#[derive(Debug, Clone)]
pub(crate) struct CFunction {
    /// the function whose MIR body this is the C code of (`None` for glue)
    pub(crate) body: Option<DefId>,
    pub(crate) text: String,
}

impl CFunction {
    /// A glue function (or another function the generated code needs) with the definition `text`.
    pub(crate) fn glue(text: String) -> CFunction {
        CFunction { body: None, text }
    }
}

/// The C code of a program, in the parts a build distributes over translation units.
#[derive(Debug, Clone, Default)]
pub struct CProgram {
    /// the configuration of the runtime's header and the `#include` of it
    pub(crate) runtime: String,
    /// helpers every unit may use (`static inline`)
    pub(crate) helpers: String,
    /// forward declarations, type definitions and the prototypes of glue and functions
    pub(crate) declarations: String,
    /// the global data: globals, instrumentation sites, string literals, tables
    pub(crate) data: Vec<DataDef>,
    /// the definitions of the glue and of the functions, in emission order
    pub(crate) functions: Vec<CFunction>,
    /// what only the entry of the program uses: the initialization and destruction of the globals, the C `main`, the
    /// table of error trace sites
    pub(crate) entry: String,
}

/// The C sources of a program: a header shared by the units if there are several, and the units, unit 0 first.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CSources {
    /// the text of [`HEADER_FILE`] (`None` for one unit)
    pub header: Option<String>,
    pub units: Vec<String>,
}

impl CSources {
    /// The program in the one unit `c_source`.
    pub fn single(c_source: String) -> CSources {
        CSources { header: None, units: vec![c_source] }
    }

    /// Whether any of the files contains `text`.
    pub fn contains(&self, text: &str) -> bool {
        self.header.iter().chain(&self.units).any(|s| s.contains(text))
    }
}

impl CProgram {
    /// The size of the C code in bytes (in one unit, about).
    pub fn size(&self) -> usize {
        let data: usize = self.data.iter().map(|d| d.definition().len()).sum();
        let functions: usize = self.functions.iter().map(|f| f.text.len()).sum();
        self.runtime.len() + self.helpers.len() + self.declarations.len() + data + functions + self.entry.len()
    }

    /// The sources of the program in `count` units (one unit if `count` is at most 1).
    pub fn sources(&self, count: usize) -> CSources {
        match count {
            0 | 1 => CSources::single(self.single_unit()),
            _ => self.split(count),
        }
    }

    /// The program in one translation unit.
    pub fn single_unit(&self) -> String {
        let mut out = self.shared_part("static");
        out.push_str("\n/* data */\n");
        out.extend(self.data.iter().map(DataDef::definition));
        out.push('\n');
        for function in &self.functions {
            out.push_str(&function.text);
        }
        out.push_str(&self.entry);
        out
    }

    /// The sources of the program without the functions of the MIR bodies, which another backend defines (the
    /// LLVM backend, `passes::llvm`): the shared header and `count` units (at least one), with the program's symbols
    /// linked as in a split program (hidden, not `static`), so that the other backend's object links with them.
    pub fn without_bodies(&self, count: usize) -> CSources {
        let glue = self.functions.iter().filter(|f| f.body.is_none()).cloned().collect();
        CProgram { functions: glue, ..self.clone() }.split(count.max(1))
    }

    /// The program in `count` units and the header they share.
    fn split(&self, count: usize) -> CSources {
        let mut header = self.shared_part("__attribute__((visibility(\"hidden\")))");
        header.push_str("\n/* data */\n");
        header.extend(self.data.iter().map(DataDef::declaration));
        let mut units: Vec<String> =
            (0..count).map(|k| format!("/* generated by oofc: unit {k} of {count} */\n#include \"{HEADER_FILE}\"\n\n")).collect();
        units[0].extend(self.data.iter().map(DataDef::definition));
        let data_size = units[0].len();
        let sizes: Vec<usize> = self.functions.iter().map(|f| f.text.len()).collect();
        for (function, unit) in self.functions.iter().zip(partition(&sizes, data_size + self.entry.len(), count)) {
            units[unit].push_str(&function.text);
        }
        units[0].push_str(&self.entry);
        CSources { header: Some(header), units }
    }

    /// The part every unit starts with, with program symbols linked by `linkage` ([`INTERNAL`]).
    fn shared_part(&self, linkage: &str) -> String {
        let mut out = String::from("/* generated by oofc */\n");
        out.push_str(&self.runtime);
        let _ = writeln!(out, "/* the linkage of the program's functions and data */");
        let _ = writeln!(out, "#define {INTERNAL} {linkage}\n");
        out.push_str(&self.helpers);
        out.push_str(&self.declarations);
        out
    }
}

/// The unit of each of the items of sizes `sizes` (in order) when they are distributed over `count` units, unit 0
/// already holding `fixed` bytes: contiguous runs, so that the units are about the same size and functions emitted
/// together (those of one module, a function and the ones it names) stay together. Deterministic: it depends only
/// on the sizes.
pub(crate) fn partition(sizes: &[usize], fixed: usize, count: usize) -> Vec<usize> {
    let total = fixed + sizes.iter().sum::<usize>();
    let count = count.max(1);
    let mut before = fixed;
    sizes
        .iter()
        .map(|&size| {
            // the unit whose share of the total contains the middle of the item
            let middle = before + size / 2;
            before += size;
            (middle * count / total.max(1)).min(count - 1)
        })
        .collect()
}

/// The number of units for a program with `size` bytes of C on a machine with `cores` cores, unless the
/// environment variable [`UNITS_VAR`] sets one (`units_var`, its value): one unit below [`SPLIT_THRESHOLD`] and for
/// a build that optimizes across functions (`release`, [`optimizes_across_functions`]), otherwise one per
/// [`UNIT_BYTES`], at most one per core.
///
/// Splitting costs the inlining of calls between units: the research benchmarks forced into 4 units run 4 % longer
/// at `-O1` (geometric mean; up to 35 % where hot helpers of liboof land in another unit than their callers) and 6 %
/// longer at `-O2` (up to 16 %), while the C compile of a 6.7 MB program gets about 8 times faster. So a release
/// build keeps one unit. Link-time optimization would win the inlining back, but it generates the code at link
/// time, without the frame reports the stack bounds are computed from.
pub fn unit_count(size: usize, release: bool, cores: usize, units_var: Option<&str>) -> usize {
    if let Some(units) = units_var.and_then(|v| v.trim().parse::<usize>().ok()) {
        return units.max(1);
    }
    if size < SPLIT_THRESHOLD || release {
        return 1;
    }
    size.div_ceil(UNIT_BYTES).clamp(1, cores.max(1))
}

/// Whether the C compiler flags `flags` (after the default `-O1`) ask for an optimization level above 1 (`-O2`,
/// `-O3`, `-Os`, `-Oz`, `-Ofast`): the last `-O` flag counts, as it does for the C compiler.
pub fn optimizes_across_functions(flags: &[&str]) -> bool {
    let level = flags.iter().rev().find_map(|f| f.strip_prefix("-O")).unwrap_or("1");
    !matches!(level, "" | "0" | "1" | "g")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn program() -> CProgram {
        CProgram {
            runtime: "#include \"oofrt.h\"\n".into(),
            helpers: "static inline int oof_h(void) { return 1; }\n".into(),
            declarations: "OOF_INTERNAL void oof_f_1(void);\nOOF_INTERNAL void oof_f_2(void);\n".into(),
            data: vec![
                DataDef::internal("const oofrt_site oof_site_0".into(), Some("{0}".into())),
                DataDef { decl: "const size_t oof_stack_ctx_1".into(), init: Some("0".into()), linkage: DataLinkage::Weak },
            ],
            functions: vec![
                CFunction { body: Some(DefId(1)), text: "OOF_INTERNAL void oof_f_1(void) {}\n".into() },
                CFunction::glue("OOF_INTERNAL void oof_f_2(void) {}\n".into()),
            ],
            entry: "int main(void) { oof_f_1(); return 0; }\n".into(),
        }
    }

    #[test]
    fn one_unit_links_the_program_symbols_internally() {
        let c = program().single_unit();
        assert!(c.contains("#define OOF_INTERNAL static\n"), "{c}");
        assert!(c.contains("OOF_INTERNAL const oofrt_site oof_site_0 = {0};\n"), "{c}");
        assert!(c.contains("__attribute__((weak)) const size_t oof_stack_ctx_1 = 0;\n"), "{c}");
        assert!(c.find("oof_site_0 = ").unwrap() < c.find("void oof_f_1(void) {}").unwrap(), "data before the code: {c}");
        assert!(c.ends_with("int main(void) { oof_f_1(); return 0; }\n"), "{c}");
        assert_eq!(program().sources(1), CSources::single(c));
    }

    #[test]
    fn split_units_share_a_header_with_the_declarations() {
        let sources = program().sources(2);
        let header = sources.header.as_deref().expect("a header");
        assert!(header.contains("#define OOF_INTERNAL __attribute__((visibility(\"hidden\")))\n"), "{header}");
        assert!(header.contains("extern OOF_INTERNAL const oofrt_site oof_site_0;\n"), "{header}");
        assert!(header.contains("extern const size_t oof_stack_ctx_1;\n"), "{header}");
        assert!(header.contains("OOF_INTERNAL void oof_f_2(void);\n"), "{header}");
        assert_eq!(sources.units.len(), 2);
        for unit in &sources.units {
            assert!(unit.contains(&format!("#include \"{HEADER_FILE}\"")), "{unit}");
        }
        let (first, second) = (&sources.units[0], &sources.units[1]);
        assert!(first.contains("oof_site_0 = {0};") && first.contains("int main(void)"), "{first}");
        assert!(!second.contains("oof_site_0 =") && !second.contains("main"), "{second}");
        let defined = |f: &str| sources.units.iter().filter(|u| u.contains(&format!("void {f}(void) {{}}"))).count();
        assert_eq!((defined("oof_f_1"), defined("oof_f_2")), (1, 1), "each function is defined once");
    }

    #[test]
    fn without_bodies_keeps_the_glue_and_links_like_a_split_program() {
        let sources = program().without_bodies(1);
        let header = sources.header.as_deref().expect("a header");
        assert!(header.contains("#define OOF_INTERNAL __attribute__((visibility(\"hidden\")))\n"), "{header}");
        assert_eq!(sources.units.len(), 1);
        let unit = &sources.units[0];
        assert!(!unit.contains("void oof_f_1(void) {}"), "the body is left to the other backend: {unit}");
        assert!(unit.contains("void oof_f_2(void) {}") && unit.contains("int main(void)"), "{unit}");
    }

    #[test]
    fn the_partition_is_contiguous_and_balanced() {
        assert_eq!(partition(&[10, 10, 10, 10], 0, 2), [0, 0, 1, 1]);
        assert_eq!(partition(&[10, 10, 10, 10], 20, 2), [0, 1, 1, 1], "unit 0 holds the fixed part");
        assert_eq!(partition(&[100, 1, 1, 1], 0, 2), [0, 1, 1, 1]);
        assert_eq!(partition(&[5; 6], 0, 3), [0, 0, 1, 1, 2, 2]);
        assert_eq!(partition(&[], 0, 4), Vec::<usize>::new());
        let units = partition(&[7, 3, 9, 1, 4, 4, 8, 2, 6, 5], 11, 4);
        assert!(units.windows(2).all(|w| w[0] <= w[1]), "contiguous runs: {units:?}");
        assert_eq!(units.iter().copied().max(), Some(3));
    }

    #[test]
    fn large_programs_get_a_unit_per_core_at_most() {
        assert_eq!(unit_count(SPLIT_THRESHOLD - 1, false, 32, None), 1);
        assert_eq!(unit_count(SPLIT_THRESHOLD, false, 32, None), SPLIT_THRESHOLD.div_ceil(UNIT_BYTES));
        assert_eq!(unit_count(100 * UNIT_BYTES, false, 8, None), 8);
        assert_eq!(unit_count(100 * UNIT_BYTES, false, 1, None), 1);
        assert_eq!(unit_count(100 * UNIT_BYTES, true, 8, None), 1, "a release build keeps one unit");
        assert_eq!(unit_count(10, false, 32, Some("4")), 4, "the variable forces the number");
        assert_eq!(unit_count(10, true, 32, Some("4")), 4);
        assert_eq!(unit_count(100 * UNIT_BYTES, false, 32, Some("1")), 1);
        assert_eq!(unit_count(100 * UNIT_BYTES, false, 32, Some("0")), 1);
        assert_eq!(unit_count(10, false, 32, Some("many")), 1, "an unreadable value is ignored");
    }

    #[test]
    fn the_last_optimization_flag_decides_the_level() {
        assert!(!optimizes_across_functions(&[]), "the default is -O1");
        assert!(!optimizes_across_functions(&["-O0", "-g"]));
        assert!(optimizes_across_functions(&["-O2"]));
        assert!(optimizes_across_functions(&["-O0", "-Os"]));
        assert!(!optimizes_across_functions(&["-O3", "-Og"]));
        assert!(!optimizes_across_functions(&["-O3", "-O"]));
        assert!(optimizes_across_functions(&["-DOOFRT_ASSERTS", "-Ofast", "-march=native"]));
    }
}
