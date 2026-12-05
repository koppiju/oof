//! `poof`, the build tool of oof: reads the project description `poof.toml` ([`manifest`]) with its compiler
//! [`settings`] and modes, and builds, runs and checks the project with the compiler (the `oof` library).

pub mod diag;
pub mod manifest;
pub mod settings;
