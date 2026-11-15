//! Functions, overloading and methods.

use super::*;

#[test]
fn main_signature() {
    err("i32 main() { 0 }", "invalid signature of `main`");
    err("u8 main(u8 x) { 0 }", "invalid signature of `main`");
}
