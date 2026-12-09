# oof for Vim and Neovim

Language support for oof (`.oof`) files:

- filetype detection, syntax colouring (keywords, primitive and user types, the modifiers `mut` / `smu` / `copy` / `linear`,
  attributes `@impl(Clone)` / `@!strict`, function definitions and calls, the intrinsics `unlinked` / `unlocked` / ...,
  error ids and constants in capitals, literals with escapes, f-strings with their holes, `//`, `///` doc and nested
  `/* */` comments, operators such as `->` and `?!`; `class`, `static`, invalid escapes and loop labels are shown as
  errors), works without the compiler; it follows the VS Code grammar;
- comment settings (`commentstring`, continuation of `//` and `///` comments) and four-space indentation that
  follows `{}`, `()` and `[]`;
- the oof language server `oofc lsp` (diagnostics incl. the remaining runtime checks, hover, go to definition,
  references, completion, rename, ...), started by Neovim's built-in LSP client or by
  [vim-lsp](https://github.com/prabirshrestha/vim-lsp).

The plugin is a standard package (`ftdetect/`, `syntax/`, `ftplugin/`, `indent/`, `plugin/`, `lua/`) in the
directory `tools/vim-extension` of the compiler repository.

## Installation

The language server needs the compiler executable `oofc` (`cargo build --release` in `compiler/`, then put
`target/release/oofc` on the `PATH` or configure its path, see below).

### Native packages (Vim 8+, Neovim)

```sh
mkdir -p ~/.vim/pack/oof/start          # Neovim: ~/.local/share/nvim/site/pack/oof/start
ln -s /path/to/oof-cc-compiler/tools/vim-extension ~/.vim/pack/oof/start/oof
```

### vim-plug

```vim
Plug '/path/to/oof-cc-compiler/tools/vim-extension'
```

### lazy.nvim

```lua
{
  dir = "/path/to/oof-cc-compiler/tools/vim-extension",
  ft = "oof",
  config = function() require("oof").setup() end,
}
```

## Configuration

### Neovim (built-in LSP client)

Call `setup` once, e.g. in `init.lua`; it starts the server for every `oof` buffer:

```lua
require("oof").setup({
  server_path = "oofc",          -- the compiler executable (default: vim.g.oof_server_path, else "oofc")
  args = {},                     -- extra arguments after `lsp`
  root_markers = { ".git" },     -- the workspace root is the nearest directory above the file containing one
  client = {                     -- merged into the configuration passed to vim.lsp.start
    on_attach = function(client, bufnr) end,
  },
})
```

Without `setup` the plugin only provides the colouring, indentation and comment settings.

### Vim with vim-lsp

If vim-lsp is installed, `plugin/oof_lsp.vim` registers the server for the filetype `oof`. Options (set them
before vim-lsp starts, e.g. in `vimrc`):

```vim
let g:oof_server_path = '/path/to/oofc'   " default 'oofc'
let g:oof_lsp_vim_lsp = 0                 " do not register the server with vim-lsp
```

If the executable cannot be found, a warning is shown once and the server is not started.
