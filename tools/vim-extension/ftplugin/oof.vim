" Vim filetype plugin for oof: comments, indentation settings, matching brackets.

if exists('b:did_ftplugin')
  finish
endif
let b:did_ftplugin = 1

let s:cpo_save = &cpo
set cpo&vim

setlocal commentstring=//\ %s
" `///` doc comments and `//` line comments continue on the next line; `/* */` with leading `*`
setlocal comments=s1:/*,mb:*,ex:*/,:///,://
setlocal formatoptions-=t formatoptions+=croql
" The compiler sources and the reference use four spaces.
setlocal expandtab shiftwidth=4 softtabstop=4
setlocal matchpairs=(:),{:},[:]
setlocal suffixesadd=.oof

let b:undo_ftplugin = 'setlocal commentstring< comments< formatoptions< expandtab< shiftwidth< softtabstop<'
      \ . ' matchpairs< suffixesadd<'

let &cpo = s:cpo_save
unlet s:cpo_save
