//! The dependencies of a project (D237): libraries in git repositories or local directories, declared in the
//! `[dependencies]` table of `poof.toml` ([`source`]), with the commits of the git ones pinned in `poof.lock`
//! ([`lock`]) and fetched into the user's cache ([`git`]); [`edit`] changes the `[dependencies]` of a `poof.toml`.

pub mod edit;
pub mod git;
pub mod lock;
pub mod source;
