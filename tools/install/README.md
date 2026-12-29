# Installing the toolchain

These scripts install the oof compiler `oofc`, the build tool `poof` and the VS Code extension from this checkout.

## Linux and macOS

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

## Windows

In PowerShell, on a 64-bit Windows 10 or 11:

```powershell
powershell -ExecutionPolicy Bypass -File tools\install\install.ps1            # everything
powershell -ExecutionPolicy Bypass -File tools\install\install.ps1 -NoVSCode  # compiler and poof only
```

The script offers to install clang (the winget package `MartinStorsjo.LLVM-MinGW.UCRT`, which contains the libraries of
Windows and LLDB) and Rust if they are missing; `-Yes` installs them without asking. It downloads the z3 release from the z3
project into `%LOCALAPPDATA%\oof` and checks it against a known checksum. Visual Studio is not needed. The programs are
installed into `%USERPROFILE%\.cargo\bin`, together with the libraries they need.
