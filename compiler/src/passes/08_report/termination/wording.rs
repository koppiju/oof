//! The words of the termination report and its diagnostics: what a site is, why it is not proven and how to prove
//! it (D87).

use super::descent::NoDescent;
use super::{Kind, loops};

/// The name of a measure, for the counts.
pub(super) fn measure_name(measure: loops::Measure) -> &'static str {
    match measure {
        loops::Measure::Counting => "counting",
        loops::Measure::Draining => "draining",
        loops::Measure::Descending => "descending",
        loops::Measure::Declared => "declared",
    }
}

/// The short name of a kind of site, for the counts.
pub(super) fn kind_name(kind: Kind) -> &'static str {
    match kind {
        Kind::Loop(loops::Unproven::NoExit) => "loop without an exit",
        Kind::Loop(loops::Unproven::CallDecides) => "loop that a call ends",
        Kind::Loop(loops::Unproven::Walk) => "loop that walks a structure",
        Kind::Loop(loops::Unproven::NoCounter) => "loop with a comparison that does not count",
        Kind::Loop(loops::Unproven::Other) => "other loop",
        Kind::Recursion(NoDescent::NoStructure) => "recursion without a structure",
        Kind::Recursion(NoDescent::NotBelow) => "recursion that does not descend",
        Kind::Recursion(NoDescent::MayGrow) => "recursion whose structure may grow",
        Kind::Recursion(NoDescent::MeasureBypassed) => "recursion that bypasses its measure",
        Kind::MutualRecursion => "call in a cycle of several functions",
        Kind::PointerCall => "call through a function pointer",
        Kind::PointerCycle => "pointer call that may close a cycle",
        Kind::ForeignJoin => "wait for a task started elsewhere",
        Kind::DivergingCall => "call of a function declared `@diverges`",
        Kind::LockWait => "wait for a lock whose holders are not proven",
        Kind::InputWait => "wait for input or another process",
        Kind::InputLoop => "loop that input ends",
        Kind::ForeignCallback => "foreign call that may call back",
    }
}

/// The name of a kind of site in the JSON report: snake case, stable across versions of the wording.
pub(super) fn kind_id(kind: Kind) -> &'static str {
    match kind {
        Kind::Loop(loops::Unproven::NoExit) => "loop_no_exit",
        Kind::Loop(loops::Unproven::CallDecides) => "loop_call_decides",
        Kind::Loop(loops::Unproven::Walk) => "loop_walk",
        Kind::Loop(loops::Unproven::NoCounter) => "loop_no_counter",
        Kind::Loop(loops::Unproven::Other) => "loop_other",
        Kind::Recursion(NoDescent::NoStructure) => "recursion_no_structure",
        Kind::Recursion(NoDescent::NotBelow) => "recursion_not_below",
        Kind::Recursion(NoDescent::MayGrow) => "recursion_may_grow",
        Kind::Recursion(NoDescent::MeasureBypassed) => "recursion_measure_bypassed",
        Kind::MutualRecursion => "mutual_recursion",
        Kind::PointerCall => "pointer_call",
        Kind::PointerCycle => "pointer_cycle",
        Kind::ForeignJoin => "foreign_join",
        Kind::DivergingCall => "diverging_call",
        Kind::LockWait => "lock_wait",
        Kind::InputWait => "input_wait",
        Kind::InputLoop => "input_loop",
        Kind::ForeignCallback => "foreign_callback",
    }
}

/// What a site is, why it is not proven, and how to prove it (D87). `callee` is the function a call site calls.
pub(super) fn of(kind: Kind, callee: Option<&str>) -> (String, &'static str, &'static str) {
    let callee = callee.unwrap_or("the function");
    match kind {
        Kind::Loop(loops::Unproven::NoExit) => (
            "this loop has no exit".into(),
            "no condition, `break` or `return` leaves it, so it ends only if the program panics or exits",
            "if the function is meant to run forever, give it the return type `never`; if it may run forever, \
             declare it `@diverges`; otherwise add the condition that ends the loop",
        ),
        Kind::Loop(loops::Unproven::CallDecides) => (
            "this loop is not proven to end: a call decides when it ends".into(),
            "the loop continues until a call returns a certain result (an iterator, an input, a search), and \
             nothing bounds the number of calls before that",
            "iterate over the collection itself (`for x in items`), or count the rounds against a bound \
             (`for _ in 0..limit`); a loop that reads input ends when the input does, which the compiler cannot know",
        ),
        Kind::Loop(loops::Unproven::Walk) => (
            "this loop is not proven to end: it follows a structure".into(),
            "the loop continues while a value read from a structure or through a link is present, and the compiler \
             does not see that every round moves further down the structure",
            "write the walk as a recursion over the owned children, or count the rounds against a bound such as \
             the number of elements",
        ),
        Kind::Loop(loops::Unproven::NoCounter) => (
            "this loop is not proven to end: its condition compares values that do not count".into(),
            "a loop is proven if one side of its condition moves towards the other in every round while the other \
             side stays the same; here a side is changed by a step that is not known to be at least 1, is read \
             through a link, or the length it is compared with may change in the loop",
            "count with a local variable (`i += 1`) against a value that the loop does not change, for example a \
             length read before the loop; leave the loop where a step may be 0 (`if n == 0 { break }`)",
        ),
        Kind::Loop(loops::Unproven::Other) => (
            "this loop is not proven to end".into(),
            "the compiler finds no value that every round moves towards a bound",
            "count the rounds with a local variable against a bound that the loop does not change",
        ),
        Kind::Recursion(NoDescent::NoStructure) => (
            format!("this recursive call of `{callee}` is not proven to end"),
            "no unsigned parameter decreases in every recursive call, no cursor (a position into a sequence, \
             passed on through a `mut` link) advances before it, and the function has no link or owner parameter \
             along which it could descend",
            "decrease an unsigned parameter in every recursive call (`n - 1`; a precondition `n <= max` also bounds \
             the stack), or advance a cursor before the call (`ts.pointer += 1` with `ts.pointer < ts.tokens.len`)",
        ),
        Kind::Recursion(NoDescent::NotBelow) => (
            format!("this recursive call of `{callee}` is not proven to end"),
            "a recursion over a structure is proven if every recursive call gets a link or owner to storage that \
             the storage of its own parameter owns; here an argument comes from a call, from a stored link, or \
             points to the same object",
            "pass a link to an owned part of the parameter (`&node.left`, an element of an owned array), or \
             decrease an unsigned parameter in every recursive call",
        ),
        Kind::Recursion(NoDescent::MayGrow) => (
            format!("this recursive call of `{callee}` is not proven to end: the structure may grow before it"),
            "the arguments descend along owners, but the function may store an owner into existing storage before \
             a recursive call (or it makes several recursive calls and stores one somewhere): the structure it \
             descends could grow as fast as it descends",
            "make the recursive call first and change the structure afterwards, or build the new part in a local \
             variable and attach it after the last recursive call",
        ),
        Kind::Recursion(NoDescent::MeasureBypassed) => (
            format!(
                "this recursive call of `{callee}` is not proven to end: a call through a function pointer bypasses \
                 its measure"
            ),
            "the measure the function declares (`decreases e`) is checked before every call of the function by its \
             name; a call of it through a function pointer checks nothing, so a chain of such calls could go on \
             forever",
            "call the function by its name in the recursive call, so that its measure is checked there",
        ),
        Kind::MutualRecursion => (
            format!("this call of `{callee}` is part of a cycle of several functions that is not proven to end"),
            "a cycle of functions is proven if a measure shrinks on every round of calls: a cursor, a position and \
             a sequence in a struct that every function of the cycle receives through the same `mut` link and that \
             only moves forward (`pos += 1`), compared with the sequence's length before each call that closes the \
             cycle",
            "pass the cursor on (`ts.pointer`, `ts.tokens` behind `mut TokenStream ts`) and advance it before the \
             call that closes the cycle, as a recursive descent parser consumes a token; or merge the cycle into one \
             recursive function that decreases an unsigned parameter or descends along owners",
        ),
        Kind::PointerCall => (
            "this call goes through a function pointer whose type does not say `@halts`".into(),
            "the function behind the pointer is not known here, and its type does not promise that it halts",
            "give the function type the qualifier `@halts` (`@halts fn u0 (u8)`), or call the function by name",
        ),
        Kind::PointerCycle => (
            "this call through a function pointer may come back to this function".into(),
            "the type of the pointer says `@halts`, but this function is reached from a function whose address is \
             taken: if the pointer holds that function, the calls form a cycle that nothing bounds",
            "call the function by name where it is known, or keep functions that are used as values from calling \
             back into code that calls through pointers",
        ),
        Kind::ForeignJoin => (
            "this waits for a task that this function did not start".into(),
            "the future may come from a parameter or a global: the task behind it was started elsewhere, and \
             nothing here says that it ends",
            "start the task in the function that waits for it (or in a function it calls), so that the task is \
             checked with it",
        ),
        Kind::DivergingCall => (
            format!("this calls `{callee}`, which may run forever"),
            "the function is declared `@diverges`: a call of it may never come back",
            "if that is intended here too, declare this function `@diverges` as well; otherwise call a function \
             that halts",
        ),
        Kind::LockWait => (
            format!("this waits for a lock that `{callee}` may hold, which is not proven to halt"),
            "a `lock` block waits until the other holders of its storage leave their critical sections; that \
             happens if every function that may hold the storage is proven to halt (nothing blocks inside a \
             critical section)",
            "prove the functions that lock the same storage, or declare this function `@diverges` if it may wait \
             forever",
        ),
        Kind::InputWait => (
            format!("this calls `{callee}`, which waits for input or for another process"),
            "the function is declared `@halts(input)`: it ends once its inputs arrive or another process or thread \
             acts (a read of the console, a pipe or a socket, the end of a child process), and the compiler cannot \
             know whether they do",
            "declare this function `@halts(input)` instead of `@halts` if it may wait for input; otherwise do not \
             read input here",
        ),
        Kind::InputLoop => (
            format!("this loop ends by what `{callee}` returns, which waits for input"),
            "the loop goes on until its input says otherwise (a read returns the end of the input, a line, a \
             message): it ends once its inputs arrive, and the compiler cannot know whether they do",
            "declare this function `@halts(input)` instead of `@halts` if it may wait for input; otherwise count \
             the rounds against a bound (`for _ in 0..limit`)",
        ),
        Kind::ForeignCallback => (
            format!("this calls the foreign function `{callee}`, which may call back into this function"),
            "foreign code may get the address of a function that reaches this function (through a raw pointer or a \
             variable of the C library), so a foreign call may call it, and the calls may form a cycle that nothing \
             bounds",
            "declare the foreign function `@noescape` if it calls no function of the program, keep functions handed \
             to foreign code from calling back into code that calls foreign functions, or declare this function \
             `@diverges`",
        ),
    }
}
