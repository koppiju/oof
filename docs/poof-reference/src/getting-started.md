# Getting started

`tools/install/install.sh` installs `poof` together with the compiler. From the repository, build it with
`cargo build -p poof` in `compiler/` (or run it with `cargo run -p poof -- <command>`).

```sh
poof new hello      # creates hello/poof.toml, hello/main.oof and hello/.gitignore
cd hello
poof run            # Hello, world!
poof run -- oof     # Hello, oof! (the arguments after `--` reach the program, see `std.env`)
poof check          # every runtime check, with its reason and how to remove it
poof build --release
```

`poof run` and `poof build` print a line with the number of runtime checks the program has and, from the second
build on, the checks that are new since the last one ([Runtime checks after a build](commands.md#runtime-checks-after-a-build));
`poof check` lists them all.

`poof new` writes a `poof.toml` that names the package after the directory, a `main.oof` that greets its first
argument and a `.gitignore` for the build output `target/`. Every command looks for the nearest `poof.toml`, in the
current directory or a parent directory, so it works anywhere inside the project.
