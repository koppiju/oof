# Formatting

`poof fmt` gives source files a uniform layout: indentation, spaces and line breaks. It never changes what a program does.

```console
$ poof fmt --diff
--- a/main.oof
+++ b/main.oof
@@ -1,4 +1,5 @@
-u8 total(u32 first,u32 second){
-x:=first+second; io::println(f"{x}")
-  0
+u8 total(u32 first, u32 second) {
+    x := first + second;
+    io::println(f"{x}")
+    0
 }
1 of 1 files would be reformatted; `poof fmt` formats them
$ poof fmt
formatted main.oof
```

| Command | Effect |
|---|---|
| `poof fmt` | formats all `.oof` files of the project, except those in `target` and in hidden directories |
| `poof fmt src/net.oof lib` | formats these files and directories; this works outside of a project too |
| `poof fmt --check` | names the files that are not formatted, and changes nothing |
| `poof fmt --diff` | shows what would change, and changes nothing |
| `poof fmt --stdin` | reads a text from the standard input and prints it formatted; for editors |

With `--check` and `--diff`, the exit code is 1 if a file is not formatted. This is useful for automatic tests. A file with a syntax
error is not formatted, and the exit code is 1 as well.

## Formatting on save

In VS Code, the oof extension formats an `.oof` file with `poof fmt` whenever you save it. To switch this off, put
`"[oof]": { "editor.formatOnSave": false }` into the settings of VS Code. A file with a syntax error is saved unchanged.

## What the formatter does

It keeps the lines as you have written them wherever possible: comments and blank lines stay, and a short value such as
`x := if a > b { a } else { b }` stays on one line. These rules always apply:

- **Indentation** follows the brackets. A line that continues an expression is indented by one more level.
- **Spaces** stand around operators and after commas, but not inside parentheses: `f(a + b, -x)`.
- **Statements** each get a line of their own.
- **Braces**: the content of a block with several lines starts below the `{`, and the `}` stands on a line of its own. Where the `{`
  itself stands is a [setting](#brace-style).
- **Blank lines**: at most one in a row, and none at the start or end of a block.
- **Long lines** are broken: a list gets one item per line, and an expression in parentheses is broken before an operator. A line
  that cannot be broken, for example because of a long text, stays long.
- **Texts over several lines** (`""" .. """`) stay exactly as they are, also if the code around them moves to another indentation.

## Settings

The table `[fmt]` in `poof.toml` changes the layout:

```toml
[fmt]
line-length = 100
indent = 2
select = ["trailing-comma", "sort-uses"]

[fmt.rules.sort-uses]
groups = true
```

### `line-length` {#line-length}

The length above which lines are broken, from 20 to 1000. The default is 120.

### `indent` {#indent}

The number of spaces for each level, from 1 to 16. The default is 4.

### `brace-style` {#brace-style}

Where the `{` of a body with several lines stands. With `"same-line"`, the default, it stands at the end of the line above the
body:

```oof
u32 smaller(u32 a, u32 b) {
    if a < b {
        return a
    }

    b
}
```

With `"next-line"`, it stands on a line of its own, and so does an `else`:

```oof
u32 smaller(u32 a, u32 b)
{
    if a < b
    {
        return a
    }

    b
}
```

The setting applies to functions, `impl` blocks, traits, `if`, `else`, loops, `lock` and `match`. A block on one line stays as it is.
The blocks of lambdas, `catch`, `unsafe` and `thread::spawn` keep their `{` on the same line, because it would start a new
statement on the next one. The same holds for an `if` or a `match` inside parentheses.

### `select` {#select}

The [optional rules](#optional-rules) to apply, or `["all"]`. By default, all of them apply except `sort-uses` and
`blank-lines`.

### `ignore` {#ignore}

Rules that are not applied: `ignore = ["block-lines"]` switches off one of the default rules, and `select = ["all"]` with
`ignore = ["blank-lines"]` applies all but one.

## Optional rules

### `trailing-comma` {#trailing-comma}

Puts a comma after the last item of a list if the closing bracket stands on a line of its own. Adding an item then changes only one
line. This rule applies by default.

### `sort-uses` {#sort-uses}

Sorts `use` lines that directly follow each other. With `groups = true` in `[fmt.rules.sort-uses]`, blank lines separate the
library of the compiler, the dependencies and the modules of the project.

### `blank-lines` {#blank-lines}

Puts one blank line between functions, types and `impl` blocks. `count` in `[fmt.rules.blank-lines]` sets another number, from 0
to 3. Items that take only one line can stand together.

### `block-spacing` {#block-spacing}

Puts a blank line above and below every function, type and other item of several lines, and below every statement that ends with a
block of several lines. Items on one line stay together, and so do a statement and the `if` below it. This rule applies by default.

```oof
# use std.io
# u8 main() {
# xs := "17"
# ys := "4"
x := u32::parse(xs) catch {
    io::eprintln(f"'{xs}' is not a number")
    return 1
}

y := u32::parse(ys) catch 0
# io::println(f"{x} {y}")
# 0
# }
```

### `f-string-spacing` {#f-string-spacing}

Removes the spaces inside the braces of f-strings: `f"{ name } is { n + 1 }"` becomes `f"{name} is {n + 1}"`. This rule applies by
default. With `spaces = true` in `[fmt.rules.f-string-spacing]`, it puts one space on each side instead; braces with a format, such
as `{n:>6}`, then stay as they are.

### `attribute-lines` {#attribute-lines}

Puts the attributes of a function, a type, an `impl` block or a global variable on the line above it, all on one line. If they do
not fit, they continue on the next line. Attributes of parameters, fields and variants stay where they are. This rule applies by
default.

```oof
@pure @nopanic
pub u32 smaller(u32 a, u32 b) {
    if a < b { a } else { b }
}
```

### `struct-fields` {#struct-fields}

Puts every field of a struct on a line of its own if there is more than one. A `//` comment after a struct that was on one line
moves to the line above it, unless the struct has attributes or a doc comment. This rule applies by default.

```oof
@copy
struct Id(u32 number)

@copy
struct Point(
    i32 x,
    i32 y,
)
```

### `block-lines` {#block-lines}

Puts the bodies of `if`, `else`, `for`, `while`, `loop` and `lock` on lines of their own: `if n == 0 { return 1 }` becomes

```oof
# u32 factorial(u32 n: n <= 12) {
if n == 0 {
    return 1
}

# mut product := 1u32
# for i in 1..=n { product *%= i }
# product
# }
```

An `if` or a `for` whose value is used stays on one line if you have written it so: `x := if a > b { a } else { b }`, or as the last
expression of a function with a result. The blocks of `catch`, `unsafe`, lambdas and the arms of a `match` stay as they are as well.
A `//` comment after a statement that was on one line moves to the line above it. This rule applies by default.

### `short-functions` {#short-functions}

Changes functions whose body stands on one line in braces, such as `u32 double(u32 n) { n * 2 }`. This rule applies by default.
`style` in `[fmt.rules.short-functions]` chooses the result:

- `"block"`, the default, puts the body on lines of its own. A function that you have written with `=>` stays as it is.
- `"arrow"` writes `u32 double(u32 n) => n * 2`, also for a block of several lines that has only this expression. The function
  gets a block of several lines if the line would be too long, if the body has a comment, or if it is a statement such as
  `return n`, `count = n` or `if ready { start() }`. A function without a value (`u0`) always gets a block, also if it was written
  with `=>`.

```toml
[fmt.rules.short-functions]
style = "arrow"
```

An empty body `{ }` stays on the line of the function. A `//` comment after a function that was on one line moves to the line above
it, unless the function has attributes or a doc comment.
