//! The functions, methods and fields that the compiler provides itself: the library has no declaration of them that
//! an editor could show (`io::println`, `replace`, `v.push(x)`, `a.len`). Each entry is the declaration as a caller
//! sees it and what it does, in the words of the books; the language server shows it on hover, in completion and in
//! the signature help. The tests compare the declarations with those of the standard library reference.

/// What a built-in belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Owner {
    /// a function of the library module with this name
    Module(&'static str),
    /// arrays, slices and growable arrays
    Sequence,
    /// growable arrays `[T]`
    Buffer,
    /// `std.fmt::Formatter`
    Formatter,
    /// `Future[T]`
    Future,
    /// a caught error
    Error,
}

impl Owner {
    /// What the built-in named `name` is, for people: "method of `[T]`".
    fn describe(self, name: &str) -> String {
        match self {
            Owner::Module(m) => format!("*function* in `{m}`"),
            Owner::Sequence if name == "len" => "*field* of arrays, slices and growable arrays".into(),
            Owner::Sequence => "*method* of arrays, slices and growable arrays".into(),
            Owner::Buffer => "*method* of growable arrays `[T]`".into(),
            Owner::Formatter => "*method* of `Formatter`".into(),
            Owner::Future => "*associated function* of `Future[T]`".into(),
            Owner::Error => "*method* of a caught error".into(),
        }
    }
}

/// A function, method or field that the compiler provides.
#[derive(Debug, PartialEq, Eq)]
pub struct Builtin {
    pub name: &'static str,
    pub owner: Owner,
    /// the declaration as the standard library reference shows it: `u0 println[T: Fmt](T x)`
    pub declaration: &'static str,
    /// what it does, with its errors and panics (Markdown)
    pub text: &'static str,
    /// a short example in oof (empty: none)
    pub example: &'static str,
    /// the section of the books, relative to `docs/`: `stdlib-reference/src/io.md#println`
    pub book: &'static str,
}

impl Builtin {
    /// What it is and what it belongs to (Markdown): "*method* of growable arrays `[T]`".
    pub fn kind_text(&self) -> String {
        self.owner.describe(self.name)
    }
}

/// The function named `name` of the library module `module` that the compiler provides.
pub fn function(module: &str, name: &str) -> Option<&'static Builtin> {
    BUILTINS.iter().copied().find(|b| b.name == name && matches!(b.owner, Owner::Module(m) if m == module))
}

/// The members that the compiler provides for values of `owner`.
pub fn members(owner: Owner) -> impl Iterator<Item = &'static Builtin> {
    BUILTINS.iter().copied().filter(move |b| b.owner == owner)
}

/// The method or field named `name` that the compiler provides for some type; the names are distinct.
pub fn member(name: &str) -> Option<&'static Builtin> {
    BUILTINS.iter().copied().find(|b| b.name == name && !matches!(b.owner, Owner::Module(_)))
}

const IO: Owner = Owner::Module("std.io");
const PRELUDE: Owner = Owner::Module("std.prelude");

const PREDICATES: &str = "language-reference/src/hbc/assume.md#memory-predicates";

/// The length of a sequence.
pub const LEN: &Builtin = &Builtin {
    name: "len",
    owner: Owner::Sequence,
    declaration: "usize len",
    text: "The number of elements; for text, the number of bytes. It is a field, so there are no parentheses.",
    example: "if i < a.len { a[i] } else { 0 }",
    book: "stdlib-reference/src/builtin-types.md#arrays-and-slices",
};

/// Every function, method and field that the compiler provides.
pub const BUILTINS: &[&Builtin] = &[
    &Builtin {
        name: "println",
        owner: IO,
        declaration: "u0 println[T: Fmt](T x)",
        text: "Writes `x` and a line break to standard output. `x` is an f-string, which is written without making a \
               text first, or any value that can be formatted: text, numbers, arrays, and types that implement `Fmt` \
               (`@impl(Fmt)`). An error while writing is ignored; `try_println` returns it.",
        example: "io::println(\"ready\")\nio::println(f\"{name} is {age}\")",
        book: "stdlib-reference/src/io.md#println",
    },
    &Builtin {
        name: "print",
        owner: IO,
        declaration: "u0 print[T: Fmt](T x)",
        text: "Writes `x`, an f-string or a value that can be formatted (`Fmt`), to standard output, without a line \
               break. An error while writing is ignored; `try_print` returns it.",
        example: "io::print(f\"{done} of {total}\")",
        book: "stdlib-reference/src/io.md#println",
    },
    &Builtin {
        name: "eprintln",
        owner: IO,
        declaration: "u0 eprintln[T: Fmt](T x)",
        text: "Writes `x`, an f-string or a value that can be formatted (`Fmt`), and a line break to standard error. \
               An error while writing is ignored; `try_eprintln` returns it.",
        example: "io::eprintln(f\"cannot open {path}\")",
        book: "stdlib-reference/src/io.md#eprintln",
    },
    &Builtin {
        name: "eprint",
        owner: IO,
        declaration: "u0 eprint[T: Fmt](T x)",
        text: "Writes `x`, an f-string or a value that can be formatted (`Fmt`), to standard error, without a line \
               break. An error while writing is ignored; `try_eprint` returns it.",
        example: "",
        book: "stdlib-reference/src/io.md#eprintln",
    },
    &Builtin {
        name: "try_println",
        owner: IO,
        declaration: "u0 try_println[T: Fmt](T x) !IoErr",
        text: "Like `println`, but fails with the first error while writing, for example when the program that reads \
               the output has ended.",
        example: "io::try_println(line)!",
        book: "stdlib-reference/src/io.md#try_println",
    },
    &Builtin {
        name: "try_print",
        owner: IO,
        declaration: "u0 try_print[T: Fmt](T x) !IoErr",
        text: "Like `print`, but fails with the first error while writing.",
        example: "",
        book: "stdlib-reference/src/io.md#try_println",
    },
    &Builtin {
        name: "try_eprintln",
        owner: IO,
        declaration: "u0 try_eprintln[T: Fmt](T x) !IoErr",
        text: "Like `eprintln`, but fails with the first error while writing.",
        example: "",
        book: "stdlib-reference/src/io.md#try_println",
    },
    &Builtin {
        name: "try_eprint",
        owner: IO,
        declaration: "u0 try_eprint[T: Fmt](T x) !IoErr",
        text: "Like `eprint`, but fails with the first error while writing.",
        example: "",
        book: "stdlib-reference/src/io.md#try_println",
    },
    &Builtin {
        name: "replace",
        owner: PRELUDE,
        declaration: "T replace[T](&mut T place, T value)",
        text: "Stores `value` in `place` and returns the previous value. This takes a value out of a place that must \
               not be left empty, such as the target of a link.",
        example: "rest := replace(&mut node.next, none)",
        book: "stdlib-reference/src/prelude.md#replace",
    },
    &Builtin {
        name: "swap",
        owner: PRELUDE,
        declaration: "u0 swap[T](&mut T a, &mut T b)",
        text: "Exchanges the values of `a` and `b`.",
        example: "swap(&mut a, &mut b)",
        book: "stdlib-reference/src/prelude.md#swap",
    },
    &Builtin {
        name: "ignore",
        owner: PRELUDE,
        declaration: "u0 ignore[T](#own T p)",
        text: "Gives up the owning raw pointer `p` without freeing its memory, a deliberate leak. Also written \
               `p->ignore()`.",
        example: "",
        book: "stdlib-reference/src/prelude.md#ignore",
    },
    &Builtin {
        name: "unlinked",
        owner: PRELUDE,
        declaration: "u1 unlinked[T](T p)",
        text: "Whether no counted link points into what would be freed if the value at the place `p` were destroyed. \
               The value is only looked at, not moved. As the whole condition of an `if` or in an `assume`, it proves \
               the lifetime check of destroying `p`.",
        example: "if unlinked(image) { discard image }",
        book: PREDICATES,
    },
    &Builtin {
        name: "owns",
        owner: PRELUDE,
        declaration: "u1 owns[T, U](T p, U q)",
        text: "Whether the value at the place `p` owns the object that contains the place `q`, directly or through \
               other objects. The values are only looked at, not moved. If it does not, the ownership check of moving \
               `p` into `q` succeeds.",
        example: "assume !owns(node, *parent)",
        book: PREDICATES,
    },
    &Builtin {
        name: "unviewed",
        owner: PRELUDE,
        declaration: "u1 unviewed[T](T p)",
        text: "Whether no `lock` block, pattern match or task holds a view that conflicts with writing the place `p`. \
               It proves the access check of a write to `p`.",
        example: "",
        book: PREDICATES,
    },
    &Builtin {
        name: "unlocked",
        owner: PRELUDE,
        declaration: "u1 unlocked",
        text: "Whether the thread holds no lock on `sync` storage. Written without parentheses. It proves the deadlock \
               check of the next wait: a `lock`, `join` or `cancel`.",
        example: "assume unlocked",
        book: PREDICATES,
    },
    LEN,
    &Builtin {
        name: "push",
        owner: Owner::Buffer,
        declaration: "u0 mut.push(T x)",
        text: "Adds `x` at the end. When there is no room left, the elements move to a larger block of memory, so \
               there must be no link to an element at that time; the compiler proves this or adds a check. Panics if \
               no memory is left; `try_push` returns an error instead.",
        example: "mut v := new [10, 20]\nv.push(30)",
        book: "stdlib-reference/src/builtin-types.md#push",
    },
    &Builtin {
        name: "pop",
        owner: Owner::Buffer,
        declaration: "?T mut.pop()",
        text: "Removes the last element and returns it, or `none` if the array is empty.",
        example: "while some(x) = v.pop() { io::println(x) }",
        book: "stdlib-reference/src/builtin-types.md#pop",
    },
    &Builtin {
        name: "swap_remove",
        owner: Owner::Buffer,
        declaration: "?T mut.swap_remove(usize i)",
        text: "Removes the element at index `i` and returns it, or `none` if there is no such element. The last \
               element takes its place, so the order changes, but no other element has to move.",
        example: "",
        book: "stdlib-reference/src/builtin-types.md#swap_remove",
    },
    &Builtin {
        name: "write",
        owner: Owner::Formatter,
        declaration: "u0 mut.write[T: Fmt](T x)",
        text: "Writes `x`, an f-string or a value that can be formatted (`Fmt`), to where the text of an \
               implementation of `Fmt` goes. No memory is allocated.",
        example: "u0 .fmt(&mut Formatter out) { out.write(f\"{this.degrees:.1} °C\") }",
        book: "stdlib-reference/src/fmt.md#Formatter",
    },
    &Builtin {
        name: "alternate",
        owner: Owner::Formatter,
        declaration: "u1 .alternate()",
        text: "Whether the value is written in the alternate form, `{x:#}`.",
        example: "",
        book: "stdlib-reference/src/fmt.md#Formatter",
    },
    &Builtin {
        name: "join",
        owner: Owner::Future,
        declaration: "T join(Future[T] f)",
        text: "Waits until the task has ended and returns its value. It uses up the future, so it is called with `->`.",
        example: "f := thread::spawn { 6 * 7 }\nio::println(f->join())",
        book: "stdlib-reference/src/builtin-types.md#future-join",
    },
    &Builtin {
        name: "cancel",
        owner: Owner::Future,
        declaration: "u0 cancel(Future[T] f)",
        text: "Asks the task to stop, waits until it has ended and throws its value away. The task finds out with \
               `thread::cancelled()`. It uses up the future, so it is called with `->`.",
        example: "f->cancel()",
        book: "stdlib-reference/src/builtin-types.md#future-cancel",
    },
    &Builtin {
        name: "trace",
        owner: Owner::Error,
        declaration: "ErrorTrace .trace()",
        text: "The path of the error through the program: where it was raised, and every function that passed it on. \
               `{e:trace}` writes it into a text, one place per line. Programs built without error traces only say \
               that there is none.",
        example: "",
        book: "language-reference/src/errors.md#error-traces",
    },
];
