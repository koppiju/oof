# Installing the toolchain

`install.sh` installs the oof compiler `oofc`, the build tool `poof` and the VS Code extension from this checkout,
on macOS and Linux:

```sh
tools/install/install.sh              # everything
tools/install/install.sh --no-vscode  # compiler and poof only
```

It needs a C compiler (on macOS the Xcode command line tools: `xcode-select --install`), Rust (offered through
rustup if missing) and, for the extension, Node.js and VS Code's `code` command. The programs are installed into
`~/.cargo/bin`. After `git pull`, run the script again to update. How to use `poof` is described in the poof
reference (`docs/poof-reference`, `mdbook serve docs/poof-reference`).
