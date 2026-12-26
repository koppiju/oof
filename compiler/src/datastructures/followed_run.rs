//! What an analysis that follows a run of the interpreter step by step sees of it (`OOFC_FOLLOW`, a testing mode of
//! the compiler: [`Follower`]).

use super::ir::mir::{Body, Local};
use super::types::ty::TyId;

/// The memory of a running program as the frame being executed sees it. Addresses are those of the interpreter:
/// an address in the heap is never used twice.
pub trait RealHeap {
    /// The address of the local of the frame; `None` for one without storage.
    fn local(&self, l: Local) -> Option<u64>;
    /// The address of the field `i` of the struct of type `strukt` at `at`.
    fn field(&mut self, strukt: TyId, at: u64, i: u32) -> u64;
    /// Whether the optional value of type `ty` at `at` holds something.
    fn is_some(&mut self, at: u64, ty: TyId) -> Option<bool>;
    /// The address and the type of what the optional value of type `ty` at `at` holds.
    fn payload(&mut self, at: u64, ty: TyId) -> (u64, TyId);
    /// The target of the thin pointer (or the optional one) of type `ty` at `at`: `Some(None)` for `none`, `None` if
    /// it is no such pointer or dangles.
    fn pointer(&mut self, at: u64, ty: TyId) -> Option<Option<u64>>;
    /// The integer of type `ty` at `at`, a negative one in two's complement.
    fn scalar(&mut self, at: u64, ty: TyId) -> Option<u128>;
    /// The addresses of the elements of type `elem` of the growable array of type `ty` at `at`.
    fn elements(&mut self, at: u64, ty: TyId, elem: TyId) -> Vec<u64>;
    /// Whether the storage at `at` is still allocated.
    fn is_live(&self, at: u64) -> bool;
}

/// Follows a run of the interpreter. The calls come in the order of the execution.
pub trait Follower {
    /// A frame for `body` is entered; its arguments are not stored yet. `called`: by a call of the program, not by
    /// the runtime (a destruction, an initializer).
    fn entered(&mut self, body: &Body, called: bool);
    /// The innermost frame is left.
    fn left(&mut self);
    /// The innermost frame is about to execute the statement `statement` of `block`, or its terminator. (Statements
    /// without effect are passed over.) `Err` with the reason if the analysis is wrong about the run.
    fn executes(&mut self, heap: &mut dyn RealHeap, block: usize, statement: usize) -> Result<(), String>;
}
