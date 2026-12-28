# Formatting

*(preview)*

`poof fmt` formats oof source files in place:

```text
poof fmt                  format every .oof file of the package (below the directory of poof.toml)
poof fmt src/net.oof lib  format the files and the .oof files below the directories given
poof fmt --check          name the files that are not formatted; change nothing
poof fmt --diff           print the changes as a unified diff; change nothing
```

Without paths, `poof fmt` formats the `.oof` files below the project directory, except in `target/` and in hidden
directories. With paths, it formats those; outside of a project it then uses the default settings. It exits with 1
if a file cannot be formatted (it has a syntax error) and, with `--check` or `--diff`, if a file is not formatted,
so that a CI job can run `poof fmt --check`.

## What the formatter does

The formatter keeps the line structure of the code: a block written on one line, such as
`if a > b { a } else { b }`, stays on one line, and comments and blank lines stay where they are. It always

- indents by brackets: one level (`indent` spaces) per line that opens a bracket, closing brackets at the level of
  the line that opened them, and one more level for a line that continues an expression (`x :=` at the end of the
  previous line, `.method()` or `&&` at the start of the line);
- spaces operators: one space around binary and assignment operators (`x := a + b`) and after commas, none inside
  parentheses and square brackets and after prefix operators (`-x`, `&mut v`, `!done`); where the tokens alone do
  not tell, as in `u1 .eq(&Self other)` (a method declaration) or `f()!` (error propagation), the source's spacing
  is kept;
- puts one statement on each line: `a := 1; b := 2` becomes two lines;
- puts the braces of a block that spans several lines on lines of their own;
- keeps at most one blank line in a row, and none right after an opening or before a closing bracket;
- breaks a line longer than `line-length`: a block is spread over lines, a list in parentheses or square brackets
  (arguments, parameters, fields) is written one item per line, an expression in parentheses is broken before
  its operators of the lowest precedence (`||`, then `&&`, then `+` and `-`). Line breaks are inserted only where
  they cannot change the meaning; a line that cannot be broken there (a long string, a long expression outside
  of parentheses) stays long.

```oof
// before
u8 total(u32 first,u32 second){
x:=first+second; io::println(f"{x}")
  0
}

// after
u8 total(u32 first, u32 second) {
    x := first + second;
    io::println(f"{x}")
    0
}
```

Formatting never changes a program: the formatter checks that the formatted text has the same tokens as the
original (up to the rewrites of the rules below) and parses, and leaves the file unchanged otherwise (reporting an
internal error). Formatting a formatted file changes nothing.

## Settings

The `[fmt]` table of `poof.toml` configures the formatter:

```toml
[fmt]
line-length = 100           # where lines are broken (default 120)
indent = 2                  # spaces per indentation level (default 4)
select = ["all"]            # the optional rules that apply (default: trailing-comma)
ignore = ["blank-lines"]    # rules that do not apply

[fmt.rules.sort-uses]       # options of a rule
groups = true
```

| Key | Values | Default |
|---|---|---|
| `line-length` | an integer from 20 to 1000 | `120` |
| `indent` | an integer from 1 to 16 | `4` |
| `select` | an array of rule names, or `["all"]`: the rules that apply instead of the default ones | `["trailing-comma"]` |
| `ignore` | an array of rule names: rules that do not apply, even if selected | `[]` |
| `rules.<name>` | a table with the options of the rule `<name>` | |

Unknown keys, rules and options are errors that name the intended one (`did you mean sort-uses?`).

## Rules

The core layout above always applies; these rules are optional:

| Rule | What it does | Options | Default |
|---|---|---|---|
| `trailing-comma` | adds a comma after the last item of a list in parentheses or square brackets whose closing bracket is on a line of its own, so that adding an item changes one line | | on |
| `sort-uses` | sorts each block of consecutive top-level `use` statements (a blank line or a comment ends a block) by path | `groups` (`false`): the standard libraries (`std`, `sal`, `cix`), dependencies (`dep`) and the package's own modules form groups separated by a blank line | off |
| `blank-lines` | puts `count` blank lines between top-level items of which one spans several lines (functions, types, impls) and at most `count` between single-line items; an item starts with its comments and attributes | `count` (`1`): from 0 to 3 | off |
