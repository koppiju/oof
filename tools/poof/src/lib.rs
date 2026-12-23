//! `poof`, the build tool of oof: reads the project description `poof.toml` ([`manifest`]) with its compiler
//! [`settings`], modes and [`native`] libraries, and builds, runs and checks the project with the compiler (the `oof` library):
//! [`cli`] parses the command line, [`commands`] carries out the commands on a [`project`] ([`build_report`]: what
//! builds print about its runtime checks), [`deps`] manages its dependencies, [`scaffold`] creates projects, [`fmt`]
//! formats their sources.

pub mod build_report;
pub mod cli;
pub mod commands;
pub mod deps;
pub mod diag;
pub mod fmt;
pub mod manifest;
pub mod native;
pub mod project;
pub mod scaffold;
pub mod settings;
