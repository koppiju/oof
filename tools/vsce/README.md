# oof for VS Code

Language support for oof (`.oof`) and mini-oof (`.moof`) files:

- syntax colouring (TextMate grammar, works without the compiler),
- diagnostics from the oof language server `oofc lsp`: compiler errors and warnings while you type, and every
  runtime check that hybrid borrow checking could not remove, shown as an information diagnostic (source
  `oof-hbc`) with its reason and a hint how to make it static.

## Settings

- `oof.server.path` (default `oofc`): the compiler executable, started as `oofc lsp`. Set it to the full path if
  `oofc` is not on the `PATH`; leave it empty to disable the language server.

## Packaging

```sh
npm install
vsce package
```
