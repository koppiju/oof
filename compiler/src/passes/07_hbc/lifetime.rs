//! Lifetime analyses: the link-flow analysis ([`LinkFlow`], `link_flow.rs`), which computes which link values
//! each holder local may contain; the function summaries are built on it.

mod link_flow;

pub(crate) use self::link_flow::{Escape, Event, LinkFlow, Tgt};
