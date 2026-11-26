" Vim indent file for oof: indentation follows the nesting of `{}`, `()` and `[]`.

if exists('b:did_indent')
  finish
endif
let b:did_indent = 1

setlocal autoindent
setlocal indentexpr=GetOofIndent(v:lnum)
setlocal indentkeys=0{,0},0),0],!^F,o,O

let b:undo_indent = 'setlocal autoindent< indentexpr< indentkeys<'

if exists('*GetOofIndent')
  finish
endif

" Removes string and character literals and line comments, so that brackets inside them are not counted.
function! s:Code(line) abort
  let l:code = substitute(a:line, '"\%([^"\\]\|\\.\)*"', '""', 'g')
  let l:code = substitute(l:code, "'\\%([^'\\\\]\\|\\\\.\\)*'", "''", 'g')
  return substitute(l:code, '//.*$', '', '')
endfunction

" The change of nesting a line causes for the lines after it, as -1, 0 or 1. Closing brackets at the start of the
" line are not counted: they already moved the line itself out (see GetOofIndent). Clamping to one level keeps
" `f({` ... `})` and `g(h(a,` ... `b))` balanced.
function! s:NestingChange(line) abort
  let l:code = substitute(s:Code(a:line), '^\s*[}\])]\+', '', '')
  let l:opened = len(substitute(l:code, '[^{(\[]', '', 'g'))
  let l:closed = len(substitute(l:code, '[^})\]]', '', 'g'))
  return max([-1, min([1, l:opened - l:closed])])
endfunction

" The indentation of line `lnum`: that of the previous non-blank line, one level deeper after an opening bracket,
" one level less for a line that starts with a closing bracket. Lines inside block comments keep their indentation.
function! GetOofIndent(lnum) abort
  let l:prev = prevnonblank(a:lnum - 1)
  if l:prev == 0
    return 0
  endif
  if synIDattr(synID(a:lnum, 1, 1), 'name') ==# 'oofBlockComment'
    return -1
  endif
  let l:indent = indent(l:prev) + shiftwidth() * s:NestingChange(getline(l:prev))
  if getline(a:lnum) =~# '^\s*[}\])]'
    let l:indent -= shiftwidth()
  endif
  return max([l:indent, 0])
endfunction
