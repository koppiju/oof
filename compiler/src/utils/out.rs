use crate::datastructures::context::context::{Context, ModuleState};
use crate::utils::configuration::Verbosity;
use std::fs;
use std::fs::File;
use std::io::prelude::*;
use std::ops::Add;

/**
 * Everything the compiler outputs ( diagnostics, configuration, irs, .. )
 * should run through utilitiy functions of this module.
 *  
 * All functions of this module are driven by crate::utils::configuration::Verbosity,
 * i.e. the compilers '--verbosity' / '-v' flag, that defines what is written where and how.
 *
 * Each output function than uses the 3 utility functions { filter, location, format }
 * to answer 3 questions:
 *   - should the output be written?
 *   - in which format should the output be written?
 *   - where should the output be written to?
 */

// -------------------------------------------------------------------------------------------------
// should the output be written?

struct OutputFilter {
    errors: bool,
    warnings: bool,
    info: bool,
    configuration: bool,
    ast: bool,
    oir: bool,
}

fn output_filter(ctx: &Context) -> OutputFilter {
    match ctx.configuration.verbosity {
        Verbosity::E => OutputFilter {
            errors: true,
            warnings: false,
            info: false,
            configuration: false,
            ast: false,
            oir: false,
        },
        Verbosity::WE => OutputFilter {
            errors: true,
            warnings: true,
            info: false,
            configuration: false,
            ast: false,
            oir: false,
        },
        Verbosity::D => OutputFilter {
            errors: true,
            warnings: true,
            info: true,
            configuration: false,
            ast: false,
            oir: false,
        },
        Verbosity::DJ => OutputFilter {
            errors: true,
            warnings: true,
            info: true,
            configuration: false,
            ast: false,
            oir: false,
        },
        Verbosity::C => OutputFilter {
            errors: false,
            warnings: false,
            info: false,
            configuration: true,
            ast: false,
            oir: false,
        },
        Verbosity::DC => OutputFilter {
            errors: true,
            warnings: true,
            info: true,
            configuration: true,
            ast: false,
            oir: false,
        },
        Verbosity::DA => OutputFilter {
            errors: true,
            warnings: true,
            info: true,
            configuration: false,
            ast: true,
            oir: false,
        },
        Verbosity::DO => OutputFilter {
            errors: true,
            warnings: true,
            info: true,
            configuration: false,
            ast: false,
            oir: true,
        },
        Verbosity::DAO => OutputFilter {
            errors: true,
            warnings: true,
            info: true,
            configuration: false,
            ast: true,
            oir: true,
        },
        Verbosity::DAOC => OutputFilter {
            errors: true,
            warnings: true,
            info: true,
            configuration: true,
            ast: true,
            oir: true,
        },
        Verbosity::DBG => OutputFilter {
            errors: true,
            warnings: true,
            info: true,
            configuration: true,
            ast: true,
            oir: true,
        },
        Verbosity::DBGP => OutputFilter {
            errors: true,
            warnings: true,
            info: true,
            configuration: true,
            ast: true,
            oir: true,
        },
    }
}

// -------------------------------------------------------------------------------------------------
// where should the output be written to?

enum Location {
    File,
    Stderr,
    Stdout,
}

struct OutputLocation {
    diagnostics: Location,
    configuration: Location,
    ast: Location,
    oir: Location,
}

fn output_location(ctx: &Context) -> OutputLocation {
    match ctx.configuration.verbosity {
        Verbosity::E
        | Verbosity::WE
        | Verbosity::D
        | Verbosity::DJ
        | Verbosity::C
        | Verbosity::DC
        | Verbosity::DA
        | Verbosity::DO
        | Verbosity::DAO
        | Verbosity::DAOC
        | Verbosity::DBG => OutputLocation {
            diagnostics: Location::Stderr,
            configuration: Location::Stdout,
            ast: Location::File,
            oir: Location::File,
        },
        Verbosity::DBGP => OutputLocation {
            diagnostics: Location::File,
            configuration: Location::File,
            ast: Location::File,
            oir: Location::File,
        },
    }
}

// -------------------------------------------------------------------------------------------------
// in which format should the output be written?

#[derive(Debug, Clone)]
enum OutFmt {
    HumanReadable,
    Json,
}

#[derive(Debug, Clone)]
struct OutputFormat {
    diagnostics: OutFmt,
    configuration: OutFmt,
    ast: OutFmt,
    oir: OutFmt,
}

fn output_format(ctx: &Context) -> OutputFormat {
    match ctx.configuration.verbosity {
        Verbosity::E
        | Verbosity::WE
        | Verbosity::D
        | Verbosity::C
        | Verbosity::DC
        | Verbosity::DA
        | Verbosity::DO
        | Verbosity::DAO
        | Verbosity::DAOC
        | Verbosity::DBG
        | Verbosity::DBGP => OutputFormat {
            diagnostics: OutFmt::HumanReadable,
            configuration: OutFmt::HumanReadable,
            ast: OutFmt::HumanReadable,
            oir: OutFmt::HumanReadable,
        },
        Verbosity::DJ => OutputFormat {
            diagnostics: OutFmt::Json,
            configuration: OutFmt::HumanReadable,
            ast: OutFmt::HumanReadable,
            oir: OutFmt::HumanReadable,
        },
    }
}

// -------------------------------------------------------------------------------------------------

fn output_matrix(ctx: &Context) -> (OutputFilter, OutputLocation, OutputFormat) {
    (output_filter(ctx), output_location(ctx), output_format(ctx))
}

// -------------------------------------------------------------------------------------------------

pub fn dbg(ctx: &Context, msg: &str) {
    if !matches!(
        ctx.configuration.verbosity,
        Verbosity::DBG | Verbosity::DBGP
    ) {
        return;
    }
}

pub fn configuration(ctx: &Context) {
    let (output, location, _) = output_matrix(ctx);
    if !output.configuration {
        return;
    }

    let data = serde_json::to_string_pretty(&ctx.configuration).unwrap();
    if let Location::File = location.configuration {
        let project_root = ctx.modules[ctx.root_module.0].source_path.parent().unwrap();
        let project_outd = project_root.join("out/");
        let filename = project_outd.join("configuration.json");
        fs::create_dir_all(filename.clone().parent().unwrap()).unwrap();

        let mut file = File::create(filename).unwrap();
        file.write_all(format!("{}", data).as_bytes()).unwrap();
    } else {
        println!("configurations: {data}");
    }
}

pub fn diagnostics(ctx: &Context) {
    let (output, location, fmt) = output_matrix(ctx);

    let diagnostics = if output.errors && !output.warnings && !output.info {
        ctx.collect_errors()
    } else if output.errors && output.warnings && !output.info {
        ctx.collect_warnings_and_errors()
    } else if output.errors && output.warnings && output.info {
        ctx.collect_diagnostics()
    } else {
        vec![]
    };

    let data = if let OutFmt::Json = &fmt.diagnostics {
        serde_json::to_string_pretty(&diagnostics).unwrap()
    } else {
        let mut human_readable: String = String::new();
        for diagnostic in &diagnostics {
            human_readable = human_readable.add(&format!("{diagnostic}\n"));
        }

        human_readable
    };

    if let Location::File = location.diagnostics {
        let project_root = ctx.modules[ctx.root_module.0].source_path.parent().unwrap();
        let project_outd = project_root.join("out/");
        let filename = project_outd.join("diagnostics.txt");
        fs::create_dir_all(filename.clone().parent().unwrap()).unwrap();

        let mut file = File::create(filename).unwrap();
        file.write_all(format!("{}", data).as_bytes()).unwrap();
    } else {
        eprintln!("{data}");
    }
}

pub fn ast(ctx: &Context) {
    let (output, location, fmt) = output_matrix(ctx);
    if !output.ast {
        return;
    }

    // only available as human readable
    assert!(matches!(fmt.ast, OutFmt::HumanReadable));
    let project_root = ctx.modules[ctx.root_module.0].source_path.parent().unwrap();
    let project_outd = project_root.join("out/");

    for module in &ctx.modules {
        let relative_path = module
            .source_path
            .strip_prefix(project_root)
            .expect("module path must be inside the project root");

        let output_path = project_outd
            .join(relative_path)
            .join(relative_path.file_name().unwrap());

        if let ModuleState::Parsed(ast) = &module.state {
            if let Location::File = location.ast {
                fs::create_dir_all(output_path.clone().parent().unwrap()).unwrap();

                let mut file = File::create(output_path.with_extension("ast")).unwrap();

                file.write_all(format!("{:#?}", ast).as_bytes()).unwrap();
            } else {
                println!(
                    "----------------------- {} ------------------------",
                    output_path.to_str().unwrap()
                );
                println!("{:#?}", ast);
            }
        }
    }
}

pub fn oir(ctx: &Context) {
    let (output, location, fmt) = output_matrix(ctx);
    if !output.oir {
        return;
    }

    // only available as human readable
    assert!(matches!(fmt.ast, OutFmt::HumanReadable));
    let project_root = ctx.modules[ctx.root_module.0].source_path.parent().unwrap();
    let project_outd = project_root.join("out/");

    for module in &ctx.modules {
        let relative_path = module
            .source_path
            .strip_prefix(project_root)
            .expect("module path must be inside the project root");

        let output_path = project_outd
            .join(relative_path)
            .join(relative_path.file_name().unwrap());

        if let ModuleState::AstAndOir(_, oir) = &module.state {
            if let Location::File = location.ast {
                fs::create_dir_all(output_path.clone().parent().unwrap()).unwrap();

                for function in &oir.functions {
                    let mut file = File::create(
                        output_path
                            .with_file_name(function.name.clone())
                            .with_extension("oir"),
                    )
                    .unwrap();

                    file.write_all(format!("{}", function).as_bytes()).unwrap();
                }
            } else {
                for function in &oir.functions {
                    println!(
                        "----------------------- {} ------------------------",
                        output_path.to_str().unwrap()
                    );
                    println!("{}", function)
                }
            }
        }
    }
}
