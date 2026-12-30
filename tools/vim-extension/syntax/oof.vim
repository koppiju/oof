" Vim syntax file
" Language: oof
" The keyword lists follow the lexer (compiler/src/passes/01_lexer) and the contextual keywords of the parser; the
" scopes mirror the TextMate grammar of the VS Code extension (tools/vsc-extension/scripts/build-grammar.js).

if exists('b:current_syntax')
  finish
endif

let s:cpo_save = &cpo
set cpo&vim

syn case match

" Operators come first: a comment starting at the same column (`//`, `/*`) is defined later and wins.
syn match oofOperator display '[-+*/%&|^~!=<>?.:#]'
syn match oofArrow    display '->\|=>'
syn match oofOperator display '?->\|?\.\|?!\|!!\|:=\|::\|\.\.=\|\.\.'

" Keywords
syn keyword oofConditional if else match
syn keyword oofRepeat      while for loop
syn keyword oofStatement   return break continue discard assume ensure unsafe
syn keyword oofKeyword     lock in new use fn typeof sizeof
" `catch` and `oof` handle and raise errors (as in the VS Code extension); `catch e {` binds the error to `e`, while
" `catch x` without a block is a value (D241)
syn keyword oofException   catch oof
syn match   oofCatchBinding display '\%(\<catch\s\+\)\@<=\h\w*\ze\s*{'
syn keyword oofStructure   struct enum trait impl ext extern
" `class` (replaced by `struct`, 0.0.5), `static` (0.0.2) and `context` (replaced by `thread::spawn`, D232) are
" reserved without meaning: shown as errors.
syn keyword oofObsolete    class static context
" Contextual keyword: `spawn` after `thread::` or `.`, before a block or a call (D232).
syn match   oofKeyword     '\%(::\|\.\)\@<=spawn\ze\s*[{[:alpha:]_]'
" `as` and `mut` share the colour of modifiers (0.0.7), `unsafe` that of control flow (D126)
syn keyword oofModifier    mut pub override as
" Contextual modifier: `sync` before a declared type or name (`sync i64 x`, `&sync T`, `&mut sync T`).
syn match   oofModifier    '\<sync\ze\s\+[[:alpha:]_?*&#[]'
" `own` after `#`: the owning raw pointer `#own T` (0.0.7)
syn match   oofModifier    '\%(#\s*\)\@<=own\ze\s\+[[:alpha:]_?*&#[]'
syn keyword oofSelf        this
syn keyword oofSelfType    Self
syn keyword oofBoolean     true false
syn keyword oofConstant    none some
" The prelude's error handling (D228): `Result` and its traits like built-in types, its variants `Ok` / `Err` like `some`
syn keyword oofResultType  Result Fallible FromError
syn keyword oofConstant    Ok Err
" The intrinsics of the prelude, incl. the memory predicates of `assume`
syn keyword oofBuiltin     replace swap unlinked owns unviewed unlocked

" Types: the primitive types and capitalized names (structs, enums, traits by convention)
syn keyword oofPrimitive u0 u1 char u8 u16 u32 u64 usize i8 i16 i32 i64 isize f32 f64
syn match   oofTypeName  display '\<\u\w*\>'
" Constants (and the variants of some error enums) are written in capitals: `EMPTY`, `BAD_DIGIT`
syn match   oofConstName display '\<\%(\u\u\|\u[[:upper:][:digit:]]*_\)[[:upper:][:digit:]_]*\>'

" Attributes: `@static`, `@tls`, `@impl(Clone, Fmt)`, ..., and inner attributes such as `@!strict`
" The attribute with its arguments is one item (also `impl` in `@impl` is no keyword there).
syn match oofAttribute display '@!\=\h\w*\%(([^)]*)\)\='

" Function calls `f(..)`, `f[T](..)`, methods `x.f(..)` and move calls `p->join()`
syn match oofFunction display '\<[[:lower:]_]\w*\ze\s*\%(\[[^]]*\]\)\=\s*('
" Function definitions: `[attributes] [pub] [override] [unsafe] T name(`, methods `T .name(` and `T mut.name(`.
" The type before the name is a named type (with type arguments), `[]T`, `[T]`, a function pointer, a tuple, or any of them
" behind the prefixes `?`, `*`, `&`, `#` (optionally `mut`/`sync`); statements starting with a keyword never match.
let s:type = '\%([?*&#]\s*\%(\%(mut\|sync\)\>\s*\)\=\|\[\s*\]\s*\%(mut\>\s*\)\=\|sync\s\+\)*'
      \ . '\%(\[[^]]*\]\|\%(unsafe\s\+\)\=fn\>[^(]*([^)]*)\%(\s*!\s*\h\w*\%(\s*|\s*\h\w*\)*\)\='
      \ . '\|\h\w*\%(::\h\w*\)*\%(\[[^]]*\]\)\=\|(\%([^()]\|([^()]*)\)*,\%([^()]\|([^()]*)\)*)\)'
let s:not_type = '\%(\<\%(return\|break\|continue\|discard\|assume\|ensure\|oof\|new\|unsafe\|if\|else\|while\|for\|loop'
      \ . '\|match\|lock\|context\|use\|ext\|struct\|enum\|trait\|impl\|extern\|mut\|sync\|pub\|as\|in'
      \ . '\|catch\|some\|none\|true\|false\|this\|typeof\|sizeof\)\>\)\@!'
let s:prefix = '\%(@!\=\h\w*\%(([^)]*)\)\=\s\+\|\%(pub\|override\|unsafe\)\s\+\)*'
execute 'syn match oofFunctionDef display ''\%(^\s*' . s:prefix . s:not_type . s:type
      \ . '\s\+\%(mut\s*\)\=\.\=\)\@<=\h\w*\ze\s*\%(\[[^]]*\]\)\=\s*('''
unlet s:type s:not_type s:prefix

" Numbers: decimal with `_` separators, `0x`/`0o`/`0b`, floats with exponent, optional type suffix
syn match oofNumber display '\<\d[0-9_]*\%([iu]\%(8\|16\|32\|64\|size\)\)\=\>'
syn match oofNumber display '\<0x[0-9a-fA-F_]\+\%([iu]\%(8\|16\|32\|64\|size\)\)\=\>'
syn match oofNumber display '\<0o[0-7_]\+\%([iu]\%(8\|16\|32\|64\|size\)\)\=\>'
syn match oofNumber display '\<0b[01_]\+\%([iu]\%(8\|16\|32\|64\|size\)\)\=\>'
syn match oofFloat  display '\<\d[0-9_]*\.\d[0-9_]*\%([eE][+-]\=\d[0-9_]*\)\=\%(f32\|f64\)\=\>'
syn match oofFloat  display '\<\d[0-9_]*[eE][+-]\=\d[0-9_]*\%(f32\|f64\)\=\>'
syn match oofFloat  display '\<\d[0-9_]*\%(f32\|f64\)\>'
" The elements of tuples (0.0.9): `t.0.1` is two element indexes, not the float `0.1`; left unhighlighted like fields
syn match oofTupleIndex display '\%(\h\w*\|[)\]]\)\@<=\%(\.\d\+\>\)\+'

" Characters and strings with the escapes `\n \r \t \0 \\ \' \" \xHH`
syn match  oofEscape    display contained '\\\%([nrt0\\'"]\|x\x\x\)'
syn match  oofBadEscape display contained '\\\%([nrt0\\'"]\|x\x\x\)\@!.'
syn match  oofCharacter display "'\%([^\\']\|\\\%([nrt0\\'\"]\|x\x\x\)\)'" contains=oofEscape
syn region oofString    start='"' skip='\\\\\|\\"' end='"\|$' contains=oofEscape,oofBadEscape,@Spell
syn region oofString    start='"""' skip='\\\\\|\\"' end='"""' contains=oofEscape,oofBadEscape,@Spell
" raw strings: no escapes; `r#"""` starts a text over several lines only at the end of its line
syn region oofString    start='\<r\z(#*\)"' end='"\z1\|$' contains=@Spell
syn region oofString    start='\<r"""' end='"""' contains=@Spell
syn region oofString    start='\<r\z(#\+\)"""\s*$' end='"""\z1' contains=@Spell
" f-strings (0.0.7): `{{`/`}}` escape braces, holes `{expr}` / `{expr:spec}` are code
syn region oofFString   matchgroup=oofString start='\<f"' skip='\\\\\|\\"' end='"\|$' contains=oofEscape,oofBadEscape,oofFBrace,oofFHole,@Spell
syn region oofFString   matchgroup=oofString start='\<f"""' skip='\\\\\|\\"' end='"""' contains=oofEscape,oofBadEscape,oofFBrace,oofFHole,@Spell
syn match  oofFBrace    display contained '{{\|}}'
" the format specification after `:` ends the hole together with the `}`
syn region oofFHole     matchgroup=oofFormat start='{\%({\)\@!' end=':\%(:\)\@![^}"]*}\|}' contained contains=TOP
" in a hole, a string literal may be written with escaped quotes `\"..\"`; a plain `"` ends the f-string
" (`\"` inside it ends it, so its escapes are those of strings without `\"`)
syn region oofFHoleString matchgroup=oofFHoleString start='\\"' end='\\"\|"\@=\|$' contained containedin=oofFHole contains=oofFHoleEscape,oofBadEscape
syn match  oofFHoleEscape display contained '\\\%([nrt0\\']\|x\x\x\)'
" oof has no loop labels: `'outer` is an error
syn match  oofLabel     display "'\h\w*\>'\@!"

" Comments: `//`, doc comments `///`, nested block comments
syn keyword oofTodo         contained TODO FIXME XXX NOTE
syn region  oofLineComment  start='//' end='$' contains=oofTodo,@Spell
syn region  oofDocComment   start='///' end='$' contains=oofTodo,@Spell
syn region  oofBlockComment start='/\*' end='\*/' contains=oofBlockComment,oofTodo,@Spell
" from 200 lines above on, which also finds the start of a text over several lines
syn sync ccomment oofBlockComment minlines=200

hi def link oofConditional  Conditional
hi def link oofRepeat       Repeat
hi def link oofStatement    Statement
hi def link oofKeyword      Keyword
hi def link oofException    Exception
hi def link oofCatchBinding Identifier
hi def link oofStructure    Structure
hi def link oofObsolete     Error
hi def link oofResultType   Type
hi def link oofFunction     Function
hi def link oofFunctionDef  Function
hi def link oofBadEscape    Error
hi def link oofLabel        Error
hi def link oofModifier     StorageClass
hi def link oofSelf         Special
hi def link oofSelfType     Type
hi def link oofBoolean      Boolean
hi def link oofConstant     Constant
hi def link oofBuiltin      Function
hi def link oofPrimitive    Type
hi def link oofTypeName     Type
hi def link oofConstName    Constant
" attributes are violet and bold (as in the VS Code extension)
hi def oofAttribute ctermfg=140 guifg=#B180D7 cterm=bold gui=bold
hi def link oofNumber       Number
hi def link oofFloat        Float
hi def link oofEscape       SpecialChar
hi def link oofFormat       SpecialChar
hi def link oofFBrace       SpecialChar
hi def link oofFString      String
hi def link oofCharacter    Character
hi def link oofString       String
hi def link oofFHoleString  String
hi def link oofFHoleEscape  SpecialChar
hi def link oofTodo         Todo
hi def link oofLineComment  Comment
hi def link oofDocComment   SpecialComment
hi def link oofBlockComment Comment
hi def link oofOperator     Operator
hi def link oofArrow        Operator

let b:current_syntax = 'oof'

let &cpo = s:cpo_save
unlet s:cpo_save
