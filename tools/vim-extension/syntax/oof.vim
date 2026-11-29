" Vim syntax file
" Language: oof
" The keyword lists follow the lexer (compiler/src/passes/01_lexer) and the contextual keywords of the parser.

if exists('b:current_syntax')
  finish
endif

let s:cpo_save = &cpo
set cpo&vim

syn case match

" Operators come first: a comment starting at the same column (`//`, `/*`) is defined later and wins.
syn match oofOperator display '[-+*/%&|^~!=<>?.:]'
syn match oofArrow    display '->\|=>'
syn match oofOperator display '?!\|??\|!!\|:=\|::\|\.\.=\|\.\.'

" Keywords
syn keyword oofConditional if else match
syn keyword oofRepeat      while for loop
syn keyword oofStatement   return break continue discard assume
syn keyword oofKeyword     as catch context lock in new oof unsafe use fn typeof sizeof
syn keyword oofStructure   struct enum errset trait impl extend extern
" `class` is gone (replaced by `struct`); the compiler rejects it, so it is shown as an error.
syn keyword oofObsolete    class
syn keyword oofModifier    mut smu pub static override
" `copy` is contextual: a modifier only before `struct` and `enum`.
syn match   oofModifier    '\<copy\ze\_s\+\%(struct\|enum\)\>'
syn keyword oofSelf        this
syn keyword oofSelfType    Self
syn keyword oofBoolean     true false
syn keyword oofConstant    none some
syn keyword oofBuiltin     replace swap

" Types: the primitive types and capitalized names (structs, enums, traits by convention)
syn keyword oofPrimitive u0 bool char u8 u16 u32 u64 usize i8 i16 i32 i64 isize f32 f64
syn match   oofTypeName  display '\<\u\w*\>'

" Attributes: `@affine`, `@static`, `@tls`, `@impl(Clone, Fmt)`, ...
syn match oofAttribute display '@\h\w*'

" Numbers: decimal with `_` separators, `0x`/`0o`/`0b`, floats with exponent, optional type suffix
syn match oofNumber display '\<\d[0-9_]*\%([iu]\%(8\|16\|32\|64\|size\)\)\=\>'
syn match oofNumber display '\<0x[0-9a-fA-F_]\+\%([iu]\%(8\|16\|32\|64\|size\)\)\=\>'
syn match oofNumber display '\<0o[0-7_]\+\%([iu]\%(8\|16\|32\|64\|size\)\)\=\>'
syn match oofNumber display '\<0b[01_]\+\%([iu]\%(8\|16\|32\|64\|size\)\)\=\>'
syn match oofFloat  display '\<\d[0-9_]*\.\d[0-9_]*\%([eE][+-]\=\d[0-9_]*\)\=\%(f32\|f64\)\=\>'
syn match oofFloat  display '\<\d[0-9_]*[eE][+-]\=\d[0-9_]*\%(f32\|f64\)\=\>'
syn match oofFloat  display '\<\d[0-9_]*\%(f32\|f64\)\>'

" Characters and strings with the escapes `\n \r \t \0 \\ \' \" \xHH`
syn match  oofEscape    display contained '\\\%([nrt0\\'"]\|x\x\x\)'
syn match  oofCharacter display "'\%([^\\']\|\\\%([nrt0\\'\"]\|x\x\x\)\)'" contains=oofEscape
syn region oofString    start='"' skip='\\\\\|\\"' end='"' contains=oofEscape,oofFormat,@Spell
" `%` in a format string is replaced by the next argument of `print`/`println`
syn match  oofFormat    display contained '%'

" Comments: `//`, doc comments `///`, nested block comments
syn keyword oofTodo         contained TODO FIXME XXX NOTE
syn region  oofLineComment  start='//' end='$' contains=oofTodo,@Spell
syn region  oofDocComment   start='///' end='$' contains=oofTodo,@Spell
syn region  oofBlockComment start='/\*' end='\*/' contains=oofBlockComment,oofTodo,@Spell
syn sync ccomment oofBlockComment

hi def link oofConditional  Conditional
hi def link oofRepeat       Repeat
hi def link oofStatement    Statement
hi def link oofKeyword      Keyword
hi def link oofStructure    Structure
hi def link oofObsolete     Error
hi def link oofModifier     StorageClass
hi def link oofSelf         Special
hi def link oofSelfType     Type
hi def link oofBoolean      Boolean
hi def link oofConstant     Constant
hi def link oofBuiltin      Function
hi def link oofPrimitive    Type
hi def link oofTypeName     Type
hi def link oofAttribute    PreProc
hi def link oofNumber       Number
hi def link oofFloat        Float
hi def link oofEscape       SpecialChar
hi def link oofFormat       SpecialChar
hi def link oofCharacter    Character
hi def link oofString       String
hi def link oofTodo         Todo
hi def link oofLineComment  Comment
hi def link oofDocComment   SpecialComment
hi def link oofBlockComment Comment
hi def link oofOperator     Operator
hi def link oofArrow        Operator

let b:current_syntax = 'oof'

let &cpo = s:cpo_save
unlet s:cpo_save
