# Installing the toolchain

`install.sh` installs the oof compiler `oofc`, the build tool `poof` and the VS Code extension from this checkout,
on macOS and Linux:

```sh
tools/install/install.sh              # everything
tools/install/install.sh --no-vscode  # compiler and poof only
```

It needs a C compiler (on macOS the Xcode command line tools: `xcode-select --install`), Rust (offered through
rustup if missing), the z3 solver library (`brew install z3`, `pacman -S z3`, `apt install libz3-dev`,
`dnf install z3-devel`) and, for the extension, Node.js and VS Code's `code` command. The programs are installed into
`~/.cargo/bin`. After `git pull`, run the script again to update. Debugging (`poof debug`, VS Code) needs clang and
LLDB (or gdb); the installer writes the compiler's debugger support (`oofc debug-support --print-path`) and reports
whether a debugger works. How to use `poof` is described in the poof reference (`docs/poof-reference`,
`mdbook serve docs/poof-reference`).
