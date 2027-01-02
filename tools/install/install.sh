#!/usr/bin/env bash
# Installs the oof toolchain from this checkout: the compiler `oofc`, the build tool `poof` and the VS Code
# extension. Works on macOS and Linux. Run it again after `git pull` to update.
#
#   tools/install/install.sh              everything
#   tools/install/install.sh --no-vscode  compiler and poof only
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
WITH_VSCODE=1
for arg in "$@"; do
    case "$arg" in
        --no-vscode) WITH_VSCODE=0 ;;
        -h|--help) sed -n '2,8p' "$0"; exit 0 ;;
        *) echo "unknown option: $arg" >&2; exit 2 ;;
    esac
done

step() { printf '\n\033[1;34m==>\033[0m %s\n' "$*"; }
fail() { printf '\033[1;31merror:\033[0m %s\n' "$*" >&2; exit 1; }

# --- prerequisites ---------------------------------------------------------------------------------------------
step "checking prerequisites"
OS="$(uname -s)"
if ! command -v cc >/dev/null 2>&1; then
    if [ "$OS" = "Darwin" ]; then
        fail "no C compiler found. Install the Xcode command line tools: xcode-select --install"
    else
        fail "no C compiler found (cc). Install gcc or clang with your package manager."
    fi
fi
echo "C compiler: $(cc --version 2>/dev/null | head -1)"
# the default backend compiles the generated LLVM IR with clang (D72; `OOFC_CLANG` names another one)
if ! command -v "${OOFC_CLANG:-clang}" >/dev/null 2>&1; then
    if [ "$OS" = "Darwin" ]; then
        fail "clang not found. Install the Xcode command line tools: xcode-select --install"
    else
        fail "clang not found. Install it with your package manager (pacman -S clang, apt install clang, dnf install clang)."
    fi
fi
echo "clang: $("${OOFC_CLANG:-clang}" --version 2>/dev/null | head -1)"

# the compiler proves conditions with z3 and links the system's libz3 (D216)
if ! pkg-config --exists z3 2>/dev/null && ! ls /usr/lib/libz3.* /usr/lib64/libz3.* /usr/local/lib/libz3.* \
        /opt/homebrew/lib/libz3.* /usr/lib/*-linux-gnu/libz3.* >/dev/null 2>&1; then
    if [ "$OS" = "Darwin" ]; then
        fail "the z3 solver library was not found. Install it: brew install z3"
    else
        fail "the z3 solver library was not found. Install it with your package manager (pacman -S z3, apt install libz3-dev, dnf install z3-devel)."
    fi
fi

if ! command -v cargo >/dev/null 2>&1; then
    [ -x "$HOME/.cargo/bin/cargo" ] && export PATH="$HOME/.cargo/bin:$PATH"
fi
if ! command -v cargo >/dev/null 2>&1; then
    echo "Rust (cargo) is not installed."
    read -r -p "Install it now with rustup (https://rustup.rs)? [y/N] " answer
    case "$answer" in
        y|Y) curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y
             export PATH="$HOME/.cargo/bin:$PATH" ;;
        *) fail "cargo is required" ;;
    esac
fi
echo "Rust: $(cargo --version)"

# --- compiler and poof -----------------------------------------------------------------------------------------
step "building and installing oofc"
cargo install --locked --path "$ROOT/compiler" --force 2>/dev/null || cargo install --path "$ROOT/compiler" --force
if [ -d "$ROOT/tools/poof" ]; then
    step "building and installing poof"
    cargo install --locked --path "$ROOT/tools/poof" --force 2>/dev/null || cargo install --path "$ROOT/tools/poof" --force
fi

case ":$PATH:" in
    *":$HOME/.cargo/bin:"*) ;;
    *) echo "note: add ~/.cargo/bin to your PATH (e.g. in ~/.zshrc: export PATH=\"\$HOME/.cargo/bin:\$PATH\")" ;;
esac
OOFC="$HOME/.cargo/bin/oofc"

# --- smoke test ------------------------------------------------------------------------------------------------
step "smoke test: compile and run a program"
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cat > "$TMP/hello.oof" <<'OOF'
use std.io

u8 main() {
    io::println(f"hello from oof, {6 * 7}")
    0
}
OOF
if ! "$OOFC" build "$TMP/hello.oof" -o "$TMP/hello" > "$TMP/build.log" 2>&1; then
    cat "$TMP/build.log"
    fail "the smoke test did not compile (see above). Please send this output."
fi
"$TMP/hello" || fail "the smoke test compiled but did not run. Please send this output."

# --- debugger support ------------------------------------------------------------------------------------------
step "debugger support (formatters for lldb and gdb)"
echo "scripts: $("$OOFC" debug-support --print-path)"
if command -v lldb >/dev/null 2>&1 && lldb --version >/dev/null 2>&1; then
    echo "lldb: $(lldb --version | head -1)   (try: poof debug)"
elif command -v gdb >/dev/null 2>&1 && gdb --version >/dev/null 2>&1; then
    echo "gdb: $(gdb --version | head -1)   (try: poof debug --gdb)"
else
    echo "no working lldb or gdb found: install LLDB (with lldb-dap for VS Code) to debug oof programs."
fi

# --- VS Code extension -----------------------------------------------------------------------------------------
if [ "$WITH_VSCODE" = 1 ]; then
    step "building the VS Code extension"
    CODE="$(command -v code || true)"
    if [ -z "$CODE" ] && [ "$OS" = "Darwin" ]; then
        MAC_CODE="/Applications/Visual Studio Code.app/Contents/Resources/app/bin/code"
        [ -x "$MAC_CODE" ] && CODE="$MAC_CODE"
    fi
    if [ -z "$CODE" ]; then
        echo "VS Code's 'code' command was not found; skipping the extension."
        echo "(In VS Code: Command Palette > 'Shell Command: Install code command in PATH', then run this again.)"
    elif ! command -v npm >/dev/null 2>&1; then
        echo "npm (Node.js) was not found; skipping the extension. Install Node.js (e.g. brew install node) and run this again."
    else
        EXT="$ROOT/tools/vsc-extension"
        # vsce asks before packaging without a LICENSE file (its --skip-license flag is gone in current releases)
        (cd "$EXT" && npm install --no-audit --no-fund >/dev/null && { yes || true; } | npx --yes @vscode/vsce@3 package --out "$TMP/oof.vsix" >/dev/null)
        # remove older builds of the extension (earlier ids: moof, undefined_publisher.oof)
        "$CODE" --list-extensions 2>/dev/null | grep -iE '(^|\.)(m?oof)$' | while read -r id; do
            "$CODE" --uninstall-extension "$id" >/dev/null 2>&1 || true
        done
        "$CODE" --install-extension "$TMP/oof.vsix" --force >/dev/null
        echo "installed; reload VS Code (Command Palette > 'Developer: Reload Window')."
        echo "If you set \"oof.server.path\" in your settings, remove it: the default finds ~/.cargo/bin/oofc."
    fi
fi

step "done"
echo "oofc: $OOFC"
[ -x "$HOME/.cargo/bin/poof" ] && echo "poof: $HOME/.cargo/bin/poof   (try: poof new hello && cd hello && poof run)"
