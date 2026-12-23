" Registers the oof language server (`oofc lsp`) with vim-lsp (https://github.com/prabirshrestha/vim-lsp).
" Does nothing if vim-lsp is not installed. Options:
"   g:oof_server_path   the compiler executable (default 'oofc')
"   g:oof_lsp_vim_lsp   set to 0 to keep this plugin from registering the server
"   g:oof_inferred_attributes   where the attributes inferred for a function show: 'codelens' (default, listed by
"                               :LspCodeLens, which writes the chosen one), 'inlay' (inlay hints) or 'off'

if exists('g:loaded_oof_lsp')
  finish
endif
let g:loaded_oof_lsp = 1

function! s:RegisterServer() abort
  if !get(g:, 'oof_lsp_vim_lsp', 1)
    return
  endif
  let l:path = get(g:, 'oof_server_path', 'oofc')
  if !executable(l:path)
    echohl WarningMsg
    echomsg 'oof: language server not started: `' . l:path . '` is not executable (set g:oof_server_path)'
    echohl None
    return
  endif
  call lsp#register_server({
        \ 'name': 'oofc',
        \ 'cmd': {server_info -> [l:path, 'lsp']},
        \ 'allowlist': ['oof'],
        \ 'initialization_options': {'inferredAttributes': get(g:, 'oof_inferred_attributes', 'codelens')},
        \ })
endfunction

augroup oof_lsp
  autocmd!
  autocmd User lsp_setup call s:RegisterServer()
augroup END
