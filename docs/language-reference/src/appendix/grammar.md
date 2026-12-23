# Appendix: Grammar

*This appendix is informative.* It collects the grammar productions of all chapters in one place, in the notation
described in [Notation](../notation.md). The chapters named in the comments are normative; they also state the
restrictions that the grammar does not express (for example which members an `extern` block may contain).

## Lexical structure

See [Lexical structure](../lexical/index.md).

```text
identifier     = ( letter | "_" ) { letter | digit | "_" } ;       // not a keyword
letter         = "a" .. "z" | "A" .. "Z" ;
digit          = "0" .. "9" ;

keyword        = "as" | "assume" | "break" | "catch" | "class" | "context" | "continue" | "discard" | "else" | "enum"
               | "ext" | "extern" | "false" | "fn" | "for" | "if" | "impl"
               | "in" | "lock" | "loop" | "match" | "mut" | "new" | "none" | "oof"
               | "override" | "pub" | "return" | "Self" | "sizeof" | "some" | "static" | "struct"
               | "this" | "trait" | "true" | "typeof" | "unsafe" | "use" | "while" ;
               // contextual: "sync", "own" (after "#"), "spawn" (after "thread::" or "." before a block or a call);
               // "context" is reserved: `context { .. }` is an error with the fix `thread::spawn { .. }` (D232)
               // "class" is reserved: it is no longer part of the language (0.0.5)

line_comment   = "//" { any character except line feed } ;
block_comment  = "/*" { any character } "*/" ;                    // nests

literal        = int_literal | float_literal | char_literal | string_literal | f_string | "true" | "false" ;
int_literal    = ( dec_digits | "0x" hex_digits | "0b" bin_digits | "0o" oct_digits ) [ int_suffix ] ;
dec_digits     = digit { digit | "_" } ;
hex_digits     = hex_digit { hex_digit | "_" } ;
bin_digits     = ( "0" | "1" ) { "0" | "1" | "_" } ;
oct_digits     = ( "0" .. "7" ) { "0" .. "7" | "_" } ;
int_suffix     = "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize" ;
float_literal  = dec_digits "." dec_digits [ exponent ] [ float_suffix ]
               | dec_digits exponent [ float_suffix ]
               | dec_digits float_suffix ;
exponent       = ( "e" | "E" ) [ "+" | "-" ] dec_digits ;
float_suffix   = "f32" | "f64" ;
char_literal   = "'" ( ascii character except "'", "\" and line feed | escape ) "'" ;
string_literal = '"' { utf-8 character except '"', "\" and line feed | escape } '"' ;
f_string       = 'f"' { utf-8 character except '"', "\", "{", "}" and line feed | escape | "{{" | "}}"
                 | "{" expression [ ":" format_spec ] "}" } '"' ;      // since 0.0.7, see Formatting;
                                                                         // in a hole, `\"` stands for `"` (0.0.9)
format_spec    = [ [ ascii character ] ( "<" | ">" | "^" ) ] [ "#" ] [ "0" ] [ dec_digits ] [ "." dec_digits ]
                 [ "x" | "X" | "o" | "b" ] ;
escape         = "\n" | "\r" | "\t" | "\0" | "\\" | "\'" | "\"" | "\x" hex_digit hex_digit ;

terminator     = ";" | line break ;
```

Punctuation tokens (longest match):

```text
+   -   *   /   %   &   |   ^   ~   !   =   <   >   .   ,   ;   :   @   #   ?
(   )   [   ]   {   }
==  !=  <=  >=  &&  ||  <<  >>  +=  -=  *=  /=  %=  &=  |=  ^=  <<= >>=
::  :=  ..  ..= =>  !!  ??  ?!  ?.  ?->        // `??` only to report the removed operator
```

A `terminator` that is a line break is subject to the rules in
[Statement termination](../expr/blocks.md#statement-termination). Before a closing `}` and at the end of the input
the terminator may be omitted.

## Modules and items

See [Modules and items](../items/index.md) and its sections.

```text
module          = { inner_attribute } { item | static_assert } ;
static_assert   = "assert" "(" expr ")" ;                    // since 0.0.17: checked at compile time
item            = { attribute } [ "pub" ] item_kind ;
item_kind       = use_decl | ext_decl | struct_decl | enum_decl | union_enum_decl
                | function_decl | global_decl | trait_decl | impl_decl | extern_block ;

attribute       = "@" attr_name [ attr_args ] ;
inner_attribute = "@" "!" attr_name [ attr_args ] ;
attr_name       = identifier | keyword ;
attr_args       = "(" [ expression { "," expression } [ "," ] ] ")" ;

path            = ( identifier | "Self" ) { "::" identifier } ;

// use and ext                                             (Modules and use, ext)
use_decl        = "use" module_path [ "as" identifier ] terminator
                | "use" module_path "::" import_tail terminator
                | "use" named_type terminator ;
named_type      = type "as" identifier [ generic_params ] ;      // type: not a module path
module_path     = root "." identifier { "." identifier }
                | "." identifier { "." identifier } ;
root            = "src" | "std" | "sal" | "cix" | "dep" ;
import_tail     = import_entry
                | "{" import_entry { "," import_entry } [ "," ] "}"
                | "*" ;
import_entry    = identifier [ "as" identifier ] ;
ext_decl        = "ext" module_path "::" ext_tail terminator
                | "ext" named_type terminator ;
ext_tail        = ext_entry
                | "{" ext_entry { "," ext_entry } [ "," ] "}" ;
ext_entry       = { attribute } identifier [ "as" identifier ] ;

// type declarations                                          (Structs, Enums)
struct_decl     = "struct" identifier [ generic_params ] "(" [ field { "," field } [ "," ] ] ")" ;
field           = [ "pub" ] type identifier [ condition ] ;        // condition: since 0.2.0, preview
enum_decl       = "enum" identifier [ generic_params ] "(" variant { "," variant } [ "," ] ")" ;
variant         = identifier [ "=" const_expr ]                       // unit variant
                | identifier "(" type { "," type } [ "," ] ")"         // tuple variant
                | identifier "(" field { "," field } [ "," ] ")" ;     // record variant
union_enum_decl = "enum" identifier "=" path { "|" path } terminator ;   // since 0.0.9-preview (D234)

// functions                                                  (Functions, Traits, extern)
function_decl   = [ "unsafe" ] type identifier [ generic_params ]
                  "(" [ params ] ")" [ error_clause ] [ ensure_clause ] [ decreases_clause ] body ;
body            = block | "=>" expression ;   // `=> e` is the block `{ e }`; since 0.0.22, preview (D-2026-12-22c)
ensure_clause   = "ensure" expression ;     // postcondition (0.2.4, D214) or loop invariant (0.2.5, D215); preview
decreases_clause = "decreases" expression ; // measure (0.2.8, preview); `decreases` is not a keyword
params          = param { "," param } [ "," ] ;
param           = [ "mut" ] type identifier [ condition ] ;
condition       = ":" expression ;                                // no assignment; since 0.0.8, see Conditions
                                                                  // (calls of @pure functions since 0.2.1)
error_clause    = "!" type ;                                          // error type (D228)
generic_params  = "[" generic_param { "," generic_param } [ "," ] "]" ;
generic_param   = identifier [ ":" path { "+" path } ] ;

// globals                                                    (Global variables)
global_decl     = [ "mut" | "sync" ] type identifier [ condition ] "=" const_expr terminator  // since 0.0.2
                | [ "mut" | "sync" ] type identifier ":=" const_expr terminator ;         // since 0.0.9
const_expr      = expression ;                                        // restricted, see Constant expressions

// traits and impls                                           (Traits and implementations)
trait_decl      = "trait" identifier [ generic_params ] "{" { trait_member } "}" ;
trait_member    = { attribute } [ "unsafe" ] type fn_name [ generic_params ]
                  "(" [ params ] ")" [ error_clause ] ( terminator | body ) ;
impl_decl       = "impl" [ path [ type_args ] "for" ] type [ ":" path { "+" path } ] "{" { impl_member } "}" ;   // parameters: see Generic impls
impl_member     = { attribute } [ "pub" ] [ "override" ] [ "unsafe" ] type fn_name [ generic_params ]
                  "(" [ params ] ")" [ error_clause ] body
                | { attribute } [ "pub" ] type identifier "=" const_expr terminator ;   // associated constant, since 0.0.9
fn_name         = identifier                                          // associated function
                | "." identifier                                      // method
                | "mut" "." identifier ;                              // mutating method

// foreign functions                                          (extern)
extern_block    = "extern" string_literal "{" { extern_member } "}" ;
extern_member   = { attribute } [ "pub" ] type identifier "(" [ params ] ")" terminator ;
```

## Statements and blocks

See [Blocks and declarations](../expr/blocks.md) and [Statements](../expr/index.md#statements).

```text
block           = "{" { statement terminator } [ statement ] "}" ;   // a block-like statement needs no terminator
statement       = declaration
                | unpacking
                | joint_assign
                | expression ;
declaration     = [ modifier ] type identifier [ condition ] [ "=" expression ]    // explicit type
                | [ modifier ] type identifier ":=" expression        // explicit type, = `T x = e` (since 0.0.9)
                | [ modifier ] identifier ":=" expression             // shorthand, inferred type
                | [ modifier ] identifier condition "=" expression ;  // inferred type, condition (since 0.0.8)
modifier        = "mut" | "sync" ;                // "sync": D244, formerly "smu"
unpacking       = unpack_target "," unpack_target { "," unpack_target } ":=" expression ;
unpack_target   = [ modifier ] identifier | "_" | ".." ;
joint_assign    = range_expr "," range_expr { "," range_expr } "="       // since 0.2.0, preview: places, then
                  range_expr "," range_expr { "," range_expr } ;         // one value per place
```

## Expressions

See [Expressions and statements](../expr/index.md) and [Operators](../expr/operators.md) for the precedence table.

```text
expression      = assign_expr ;
assign_expr     = range_expr [ assign_op assign_expr ] ;              // non-associative
assign_op       = "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
                | "+%=" | "-%=" | "*%=" | "+|=" | "-|=" ;
range_expr      = [ coalesce ] ( ".." | "..=" ) [ coalesce ] | coalesce ;
coalesce        = or_expr { "else" or_expr | "catch" catch_handler } ; // fallback of an optional (since 0.0.9; was `??`),
                                                                 // error handler (a binary operator since 0.0.9-preview);
                                                                 // left-associative, except that a `catch` after a
                                                                 // `catch` handles the handler before it; an `as` that
                                                                 // ends a right operand converts the whole expression
catch_handler   = identifier block                               // the error bound to the name
                | block { postfix_op }                           // postfix operators after it apply to the whole expression
                | or_expr ;                                      // the value on failure (since 0.0.9-preview)
or_expr         = and_expr { "||" and_expr } ;
and_expr        = eq_expr { "&&" eq_expr } ;
eq_expr         = ord_expr [ ( "==" | "!=" ) ord_expr ] ;
ord_expr        = bitor [ ( "<" | "<=" | ">" | ">=" ) bitor | ( "in" | "!" "in" ) in_operand ] ;
in_operand      = bitor | [ bitor ] ( ".." | "..=" ) [ bitor ] ;
bitor           = bitxor { "|" bitxor } ;
bitxor          = bitand { "^" bitand } ;
bitand          = shift { "&" shift } ;
shift           = additive { ( "<<" | ">>" ) additive } ;
additive        = mult { ( "+" | "-" | "+%" | "-%" | "+|" | "-|" ) mult } ;
mult            = cast { ( "*" | "/" | "%" | "*%" ) cast } ;
cast            = prefix { "as" unary_type } ;
prefix          = ( "-" | "!" | "~" | "&" [ "mut" ] | "*" | "new" ) prefix
                | "discard" coalesce                                  // covers the binary operators down to `else`, `catch`
                | "unsafe" expression
                | "new" "[" type "]"                                  // empty growable array
                | postfix ;
postfix         = primary_expr { postfix_op } ;
postfix_op      = call_args
                | "[" bracket_arg { "," bracket_arg } [ "," ] "]"   // index or type arguments
                | "." int_literal                       // tuple element (since 0.0.9)
                | "." identifier [ "[" bracket_arg { "," bracket_arg } [ "," ] "]" ] [ call_args ]
                | "->" identifier [ "[" bracket_arg { "," bracket_arg } [ "," ] "]" ] call_args  // move call (since 0.0.6)
                | "?." identifier [ "[" bracket_arg { "," bracket_arg } [ "," ] "]" ] [ call_args ]  // optional chaining (since 0.0.9)
                | "?->" identifier [ "[" bracket_arg { "," bracket_arg } [ "," ] "]" ] call_args  // optional chaining (since 0.0.9)
                | "!"                                  // forward error
                | "!!"                                 // panic on error
                | "?!"                                 // unwrap or panic (since 0.0.2)
                | "." "spawn" spawn_body ;             // a task of an executor (D232, preview)
call_args       = "(" [ argument { "," argument } [ "," ] ] ")" ;
argument        = [ identifier ":" ] expression ;

primary_expr    = literal
                | "none" | "some" "(" expression ")"
                | path_expr
                | "this"
                | "(" expression ")"                  // a lambda if the matching ")" is followed by "=>"
                | "(" expression "," expression { "," expression } [ "," ] ")"   // tuple (since 0.0.9)
                | list_literal
                | "typeof" "(" expression ")" | "sizeof" "(" type ")"
                | lambda
                | oof_expr
                | spawn_expr
                | block_like
                | jump_expr ;
spawn_expr      = "thread" "::" "spawn" spawn_body ;  // a thread of its own (D232, preview)
spawn_body      = block | postfix ;                   // the postfix expression must be a call
path_expr       = path ;
bracket_arg     = expression | type ;                 // decided by what the name before the brackets denotes
list_literal    = "[" [ expression { "," expression } [ "," ] ] "]"
                | "[" expression ";" const_expr "]" ;
lambda          = "(" [ lambda_param { "," lambda_param } [ "," ] ] ")" "=>" expression   // since 0.0.2
                | identifier "=>" expression ;  // one untyped parameter, 0.0.22 preview; not before the body of a head
lambda_param    = [ "mut" ] [ type ] identifier ;
oof_expr        = "oof" "::" path [ "(" arguments ")" ] [ "!!" ]
                | "oof" expression [ "!!" ] ;
jump_expr       = "assume" expression                // since 0.0.6
                | "ensure" expression                // proven statically; since 0.2.5 (preview), D215
                | "return" [ expression ]
                | "break" [ expression ]
                | "continue" ;

block_like      = block
                | unsafe_block
                | if_expr | loop_expr | while_expr | for_expr
                | match_expr
                | lock_block ;
unsafe_block    = "unsafe" block ;
if_expr         = "if" condition body { "else" "if" condition body } [ "else" ( body | expression ) ] ;
                                       // in the body `=> e` of a branch, an `else` ends `e` and belongs to the `if`
condition       = expression
                | pattern "=" expression ;
loop_expr       = "loop" [ ensure_clause ] [ decreases_clause ] body ;   // invariants since 0.2.5, measures 0.2.8
while_expr      = "while" condition [ ensure_clause ] [ decreases_clause ] body ;
for_expr        = "for" [ "mut" | "&" [ "mut" ] ] [ type ] identifier "in" expression [ ensure_clause ] body
                                                                     // "&" binders since 0.0.6
                | "for" [ "&" [ "mut" ] ] "(" unpack_target { "," unpack_target } ")" "in" expression
                  [ ensure_clause ] body ;                           // unpacking tuples, since 0.0.9
match_expr      = "match" expression "{" { match_arm } "}" ;
match_arm       = pattern [ "if" expression ] "=>" ( expression "," | block_like [ "," ] ) ;  // last "," optional
lock_block      = "lock" lock_target { "," lock_target } block ;
lock_target     = place "as" [ "mut" ] identifier ;
place           = prefix ;                                            // must denote a place
```

The operand of `return`, `break` and `oof e` extends as far to the right as possible; a `!!` directly after the
operand of `oof` belongs to the `oof` expression. The array length in a list literal is a `const_expr` except
directly after `new` ([Operators](../expr/operators.md#prefix-operators)).

## Patterns

See [Pattern matching](../expr/match.md).

```text
pattern         = alternative { "|" alternative } ;
alternative     = "_"
                | [ "mut" ] identifier                                // binding
                | literal_pat [ ( ".." | "..=" ) literal_pat ]        // constant or range
                | "none"
                | "some" "(" pattern ")"
                | path [ "(" [ pattern { "," pattern } [ "," ] ] ")" ]   // variant (a single name: of the matched enum)
                | "(" pattern "," pattern { "," pattern } [ "," ] ")"  // tuple (since 0.0.9)
                | "(" pattern ")" ;
literal_pat     = [ "-" ] int_literal | char_literal | "true" | "false" ;
```

## Types

See [Types](../types/index.md).

```text
type            = intersection_ty { "|" intersection_ty } ; // enum set types (since 0.0.9-preview)
intersection_ty = unary_type { "&" unary_type } ;
unary_type      = path [ type_args ]                       // named type, incl. primitive types
                | "Self"
                | "[" type ";" const_expr "]"              // array
                | "?" unary_type                           // optional
                | "[" type "]"                             // growable array
                | "[" "]" [ "mut" ] type                   // slice
                | "*" [ "mut" ] unary_type                 // owner
                | "&" [ "mut" ] unary_type                 // link
                | "#" [ "mut" | "own" ] unary_type         // raw pointer, owning raw pointer (since 0.0.7)
                | [ "unsafe" ] "fn" [ type ] "(" [ fn_type_param { "," fn_type_param } [ "," ] ] ")" [ error_clause ]
                                                           // function pointer
                | "(" type "," type { "," type } [ "," ] ")"   // tuple (since 0.0.9); "(" type ")" is the type
                | "sync" unary_type ;                      // shared storage (Concurrency, D244): &sync T, &mut sync T
                                                           // the type after `as` is a unary type
fn_type_param   = type [ identifier [ condition ] ] ;           // named, with a precondition (since 0.0.8)
type_args       = "[" type { "," type } [ "," ] "]" ;
primitive_type  = "u0" | "u1" | "char" | "u8" | "u16" | "u32" | "u64" | "usize"
                | "i8" | "i16" | "i32" | "i64" | "isize" | "f32" | "f64" | "never" ;
```
