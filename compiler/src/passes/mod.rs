//! Compiler passes of the oof pipeline, in pipeline order.

#[path = "01_lexer/lexer.rs"]
pub mod lexer;

#[path = "02_parser/parser.rs"]
pub mod parser;

#[path = "03_resolver/resolver.rs"]
pub mod resolver;

/// Compile-time evaluation (D238): the values of constant expressions that call functions, computed in stages
/// before type checking.
#[path = "03_const_stages/const_stages.rs"]
pub mod const_stages;

/// Expansion of library annotations (D239): runs the generators of `@impl(Trait)` requests at compile time and adds
/// the code they return to the program.
#[path = "03_expand/expand.rs"]
pub mod expand;

#[path = "04_type_checker/type_checker.rs"]
pub mod type_checker;

/// Instantiation of generic items: generic HIR → concrete HIR (one body per instance).
#[path = "05_monomorphization/monomorphization.rs"]
pub mod monomorphization;

/// HIR → MIR lowering; drop elaboration runs inside this pass (`mir_build::elaborate`), per body, between
/// lowering and finalization.
#[path = "06_mir_build/mir_build.rs"]
pub mod mir_build;

/// Hybrid borrow checking: static elimination of runtime checks on MIR.
#[path = "07_hbc/hbc.rs"]
pub mod hbc;

/// The instrumentation report.
#[path = "08_report/report.rs"]
pub mod report;

/// The C parts of a program: types, glue, global data and the entry, around the IR of `llvm`; the C runtime's
/// build and the stack bounds.
#[path = "09_c_parts/c_parts.rs"]
pub mod c_parts;


/// LLVM code generation (D72): MIR bodies → textual LLVM IR, built with the C parts (`c_parts`).
#[path = "10_llvm/llvm.rs"]
pub mod llvm;
