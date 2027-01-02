//! The attributes of the language (`docs/language-reference/src/items/index.md#attributes`): where each may be
//! written, its arguments and what it does. The type checker validates attributes against this table and the
//! language server offers completions from it, so both always agree.

/// Where an attribute may be written.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AttrTarget {
    Struct,
    Enum,
    /// a function, method, constructor or destructor
    Fn,
    /// a global variable
    Global,
    /// an `impl` block
    Impl,
    /// an entry of an `ext` item
    ExtEntry,
    /// the whole module, as an inner attribute `@!name` at its start
    Module,
}

impl AttrTarget {
    /// "structs", "functions", ..., for messages.
    pub fn describe(self) -> &'static str {
        match self {
            AttrTarget::Struct => "structs",
            AttrTarget::Enum => "enums",
            AttrTarget::Fn => "functions",
            AttrTarget::Global => "global variables",
            AttrTarget::Impl => "`impl` blocks",
            AttrTarget::ExtEntry => "`ext` entries",
            AttrTarget::Module => "modules (as `@!name`)",
        }
    }
}

/// An attribute of the language.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AttrSpec {
    pub name: &'static str,
    pub targets: &'static [AttrTarget],
    /// the arguments it accepts (empty: none); `optional`: it may also be written without them
    pub args: &'static [&'static str],
    pub optional_args: bool,
    /// what it does, in one sentence
    pub doc: &'static str,
}

impl AttrSpec {
    /// Whether the attribute may be written on `target`.
    pub fn applies_to(&self, target: AttrTarget) -> bool {
        self.targets.contains(&target)
    }

    /// The places it may be written, for messages: "functions, `impl` blocks and modules (as `@!name`)".
    pub fn targets_text(&self) -> String {
        let names: Vec<&str> = self.targets.iter().map(|t| t.describe()).collect();
        match names.split_last() {
            Some((last, [])) => last.to_string(),
            Some((last, rest)) => format!("{} and {last}", rest.join(", ")),
            None => String::new(),
        }
    }
}

/// The arguments of `@static` and `@strict`: the categories of checks they cover.
const CATEGORIES: &[&str] = &["all", "memory", "bounds", "arith", "stack", "contract"];

/// Every attribute of the language.
pub const ATTRIBUTES: &[AttrSpec] = &[
    AttrSpec {
        name: "copy",
        targets: &[AttrTarget::Struct, AttrTarget::Enum],
        args: &[],
        optional_args: false,
        doc: "a copy type: values are duplicated on every transfer; it holds copy types only and has no destructor (without \
              an attribute, a type that can be a copy type is one; `@copy` makes sure that it stays one)",
    },
    AttrSpec {
        name: "affine",
        targets: &[AttrTarget::Struct, AttrTarget::Enum],
        args: &[],
        optional_args: false,
        doc: "a type whose values are moved, never copied, even if all its fields could be copied; they are destroyed \
              implicitly",
    },
    AttrSpec {
        name: "linear",
        targets: &[AttrTarget::Struct, AttrTarget::Enum],
        args: &[],
        optional_args: true,
        doc: "a linear type: values are never destroyed implicitly but must be consumed explicitly (`T::drop(x)`, a \
              consuming function, a move); with type parameters as arguments (`@linear(R)`): linear exactly for the \
              instances whose arguments for them are linear, affine for the others",
    },
    AttrSpec {
        name: "impl",
        targets: &[AttrTarget::Struct, AttrTarget::Enum],
        args: &["Clone", "Fmt", "Eq", "Hash", "Ord"],
        optional_args: false,
        doc: "lets the compiler implement the listed traits field by field: `Clone` (a deep copy), `Fmt` (formatting \
              as `Point(x: 1, y: 2)` or `Some(1)`), `Eq` (`==`: the variant, then every field), `Hash` (`std.hash`: \
              the variant, then every field) and `Ord` (`<`: the variant, then every field, lexicographic); a trait \
              with a generator (`@implements`) is implemented by its generator, which may take settings \
              (`Trait(name = value)`)",
    },
    AttrSpec {
        name: "implements",
        targets: &[AttrTarget::Fn],
        args: &["Trait", "unsafe Trait"],
        optional_args: false,
        doc: "declares the function the generator of the trait: it writes the impl for every struct or enum declared \
              `@impl(Trait)`; with `unsafe`, the generated code may contain `unsafe` code; its parameters after the \
              first are settings, which `@impl(Trait(name = value))` gives",
    },
    AttrSpec {
        name: "implicit",
        targets: &[AttrTarget::Fn, AttrTarget::ExtEntry],
        args: &["on_error"],
        optional_args: true,
        doc: "on a destructor `u0 drop(Self self)`: it runs implicitly where a value goes out of scope (destructors \
              are explicit otherwise); with `on_error`, on the destructor or another consuming method \
              `u0 name(Self self)` of a linear type (at most one per type): it runs only where an error exit (`!`, \
              `oof`) gives a value up, the type stays linear on every other path; on a constructor `Self init(P p)`: a `P` converts implicitly \
              where a `Self` is expected (`Celsius c = 21.5`); on an `ext` entry: the conversion is implicit",
    },
    AttrSpec {
        name: "implicit_discardable",
        targets: &[AttrTarget::Fn],
        args: &[],
        optional_args: false,
        doc: "the result of the function may be ignored without `discard`",
    },
    AttrSpec {
        name: "explicit",
        targets: &[AttrTarget::ExtEntry],
        args: &[],
        optional_args: false,
        doc: "the conversion of the `ext` entry needs `as`",
    },
    AttrSpec {
        name: "entry_hook",
        targets: &[AttrTarget::Fn],
        args: &[],
        optional_args: false,
        doc: "on a function of a SAL port module: it runs before `main` (with `argc` and `argv` if it takes them) in \
              every program that uses the module, and not at all in the others",
    },
    AttrSpec {
        name: "export",
        targets: &[AttrTarget::Fn],
        args: &["\"symbol\""],
        optional_args: false,
        doc: "on a function of the runtime written in oof (a module of `rt`): C calls it by the symbol named by the \
              string argument (`@export(\"oofrt_text_new\")`), and a program using its module compiles it",
    },
    AttrSpec {
        name: "noescape",
        targets: &[AttrTarget::Fn],
        args: &[],
        optional_args: false,
        doc: "on a function of an `extern` block: it uses its raw pointer arguments only during the call (it neither \
              keeps nor returns them) and does not call back into oof code, so a link converted to a pointer for it \
              does not escape and a call of it destroys nothing",
    },
    AttrSpec {
        name: "stack_size",
        targets: &[AttrTarget::Fn],
        args: &["256_000"],
        optional_args: false,
        doc: "on a function of an `extern` block: the most stack that a call of it needs, in bytes, with everything it \
              calls; the stack of tasks is made large enough for it (without the attribute, a C function counts with \
              16 KiB)",
    },
    AttrSpec {
        name: "readonly",
        targets: &[AttrTarget::Fn],
        args: &[],
        optional_args: false,
        doc: "on a function of an `extern` block of the standard library (its runtime or a SAL port): it only reads \
              through its `#T` arguments, during the call, and neither keeps them nor hands them back, so a `#T` \
              made of a shared link for it does not expose the link (a contract of the compiler with its own \
              library, not available to programs)",
    },
    AttrSpec {
        name: "tls",
        targets: &[AttrTarget::Global],
        args: &[],
        optional_args: false,
        doc: "the global variable has one instance per thread",
    },
    AttrSpec {
        name: "const",
        targets: &[AttrTarget::Global],
        args: &[],
        optional_args: false,
        doc: "the global's value is computed at compile time (D238): an error, with the reason, if it cannot be",
    },
    AttrSpec {
        name: "intrinsic",
        targets: &[AttrTarget::Fn],
        args: &["\"symbol\""],
        optional_args: false,
        doc: "in a module of `cix`: the body-less function is implemented by the compiler as the intrinsic named by the \
              string argument (`@intrinsic(\"llvm.ctpop\")`)",
    },
    AttrSpec {
        name: "static",
        targets: &[AttrTarget::Fn, AttrTarget::Impl, AttrTarget::Module],
        args: CATEGORIES,
        optional_args: true,
        doc: "static mode: every remaining runtime check is a compile error, also that of an `assume`; the arguments \
              name the checks it covers: `memory` (memory safety), `bounds` (bounds checks), `arith` (integer \
              operations that may panic), `stack` (stack checks of unbounded recursion), `contract` (unproven \
              preconditions, measures and `unreachable`), `all` (every category, as without arguments)",
    },
    AttrSpec {
        name: "strict",
        targets: &[AttrTarget::Fn, AttrTarget::Impl, AttrTarget::Module],
        args: CATEGORIES,
        optional_args: true,
        doc: "strict mode: every runtime check the compiler would insert is a compile error; checks written as \
              `assume` are allowed; the arguments name the checks it covers: `memory` (memory safety), `bounds` \
              (bounds checks), `arith` (integer operations that may panic), `stack` (stack checks of unbounded \
              recursion), `contract` (unproven preconditions, measures and `unreachable`), `all` (every category, as \
              without arguments)",
    },
    AttrSpec {
        name: "nowait",
        targets: &[AttrTarget::Fn],
        args: &[],
        optional_args: false,
        doc: "the function never blocks, nor does anything it calls: no `lock` that may wait, no join, no blocking \
              system call (checked; promised by an `extern` function)",
    },
    AttrSpec {
        name: "nopanic",
        targets: &[AttrTarget::Fn],
        args: &[],
        optional_args: false,
        doc: "the function never panics, nor does anything it calls: no runtime check that may fail, no overflow, \
              no `!!`, no allocation (checked; promised by an `extern` function)",
    },
    AttrSpec {
        name: "noalloc",
        targets: &[AttrTarget::Fn],
        args: &[],
        optional_args: false,
        doc: "the function never allocates heap memory, nor does anything it calls (checked; promised by an \
              `extern` function)",
    },
    AttrSpec {
        name: "pure",
        targets: &[AttrTarget::Fn],
        args: &[],
        optional_args: false,
        doc: "the function has no side effects: no writes the caller can see, no reads of mutable globals, no I/O, \
              no waiting, only calls of `@pure` functions; conditions and `assume` may call it (checked; promised \
              by an `extern` function)",
    },
    AttrSpec {
        name: "halts",
        targets: &[AttrTarget::Fn],
        args: &["input"],
        optional_args: true,
        doc: "every call of the function ends (it returns, raises its error or panics after finitely many steps), \
              and so does everything it calls: each loop and recursion must be proven to end (checked; promised by \
              an `extern` function); `@halts(input)`: every call ends once its inputs arrive (it may wait for input, \
              such as a read of the console)",
    },
    AttrSpec {
        name: "diverges",
        targets: &[AttrTarget::Fn],
        args: &[],
        optional_args: false,
        doc: "the function may run forever (it may also return, unlike a function of type `never`): the compiler \
              gives no advice on its loops and recursions, and code declared `@halts` cannot call it",
    },
    AttrSpec {
        name: "test",
        targets: &[AttrTarget::Fn],
        args: &["exhaustive", "sample = 1000", "sample = 1000, seed = 1"],
        optional_args: true,
        doc: "a test: a function `u0 name(..)` that the test runner (`oofc test`) calls, once per case of inputs it \
              chooses for the parameters; it fails if it panics. `sut = path` names what it tests (a function, type \
              or module, or a list of them), whose private items the test then sees",
    },
    AttrSpec {
        name: "allow",
        targets: &[
            AttrTarget::Fn,
            AttrTarget::Struct,
            AttrTarget::Enum,
            AttrTarget::Global,
            AttrTarget::Impl,
            AttrTarget::Module,
        ],
        args: &[
            "unused_variable",
            "unused_mut",
            "unused_import",
            "unused_item",
            "unreachable_code",
            "duplicate_key",
            "cancel_without_check",
            "inferred_error_set",
            "unchanged_condition",
            "type_dependent_move",
            "inferred_copy",
        ],
        optional_args: false,
        doc: "silences the named warnings in the item",
    },
];

/// The attribute named `name`, if the language has one.
pub fn attribute(name: &str) -> Option<&'static AttrSpec> {
    ATTRIBUTES.iter().find(|a| a.name == name)
}

/// The attributes that only modules of liboof may write (`@intrinsic` in `cix`, `@readonly` on the foreign functions
/// of the runtime and the SAL ports): programs are not offered them.
const LIBRARY_ONLY: [&str; 2] = ["intrinsic", "readonly"];

/// The attributes that a program may write on `target` (without the ones reserved for liboof).
pub fn attributes_for(target: AttrTarget) -> impl Iterator<Item = &'static AttrSpec> {
    ATTRIBUTES.iter().filter(move |a| a.applies_to(target) && !LIBRARY_ONLY.contains(&a.name))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inner_attributes_are_the_module_ones() {
        let inner: Vec<&str> = attributes_for(AttrTarget::Module).map(|a| a.name).collect();
        assert_eq!(inner, ["static", "strict", "allow"]);
        assert_eq!(attribute("static").unwrap().targets_text(), "functions, `impl` blocks and modules (as `@!name`)");
        assert_eq!(attribute("affine").unwrap().targets_text(), "structs and enums");
    }
}
