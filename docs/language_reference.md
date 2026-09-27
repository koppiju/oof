# Table of Contents

1. [Introduction](#1-introduction)
2. [Modules](#2-modules)
3. [Items](#3-items)
    1. [`use`](#31-use)
    2. [`class`](#33-class)
    3. [global variables](#34-global-variables)
    4. [global functions](#35-global-functions)
    5. [`extern`](#36-extern)
4. [Statements](#4-statements)
    1. [local variables](#41-local-variables)
    2. [`if`, `else`](#43-if-else)  
    3. [`while`](#42-while)
    4. [`return`](#44-return)
5. [Expressions](#5-expressions)
    1. [literals](#51-literals)
    2. [identifiers](#52-identifiers)
    3. [brackets](#53-brackets)
    4. [lists](#54-lists)
    5. [blocks](#55-blocks)
    6. [operations](#56-operations)
6. [Modifiers](#6-modifiers)
    1. [`pub`](#61-pub)
    2. [`mut`](#62-mut)
    3. [`unsafe`](#63-unsafe)
7. [Type System](#7-type-system)
    1. [intrinsic types](#71-intrinsic-types)
        1. [primitive types](#711-primitive-types)
        2. [composite types](#712-composite-types)
    2. [type conversions](#72-type-conversions)
        1. [implicit conversions](#721-implicit-conversions)
        2. [explicit conversions](#722-explicit-conversions)
    3. [type semantics](#73-type-semantics)  
        1. [linear, affine, unrestricted]()
        2. [object lifecycle](#83-object-lifecycle)
            1. [lifetime](#7313-object-lifetime)
            2. [lifecycle functions]()
                1. [`__init__`](#7311-object-construction-__init__)
                2. [`__clone__`](#7312-object-duplication-__clone__)
                3. [`__drop__`](#7314-object-destruction-__drop__)

<br>

# 1 Introduction

mini-oof is a minimal c-like programming language designed to proof the concept of [hybrid borrow checking](https://github.com/koppiju/mini-oof/blob/main/docs/hybrid_borrow_checking.md).
  
This document describes the syntax, semantics & concepts of mini-oof. 

Syntax is denoted in [extended backus naur form](https://en.wikipedia.org/wiki/Extended_Backus%E2%80%93Naur_form).

<br>

# 2 Modules

Modules are organizational units represented by `.moof` files.  
They act as namespaces, grouping one or multiple [items](#3-items).

A module can import other modules using the [`use`](#31-use) item.  
A module can make items visible to importing modules using the [`pub`](#71-pub) modifier.

<br>

# 3 Items

This document uses the term "item" to refer to language constructs that can only be declared in the root scope of a module (i.e. not in a [block](#56-blocks) scope). 
This involves type definitions, imports, aliasing and global declarations.


## 3.1 `use`

**Syntax**

```ebnf
use_stmt    = ["pub"], "use", module_path, [ "::", symbol_path ], [ "as", id ], ";";
module_path = ( "." | "src" | "std" ), { ".", id };
symbol_path = id, { "::", id };
```

**Semantics**

The `use` statement resolves a source file and optionally a specific symbol within that file.  
It performs a dual binding into the current scope:

1. The last segment of the `module_path` (or the provided alias) is bound to the resolved module.  
This allows access to all public items of that module using the `module::item` syntax.
2. If a `symbol_path` is provided, the last segment of that path (or the provided `alias`)   
is bound directly to the current scope.

Path Resolution:

* `.` : Relative to the importing modules directory.
* `src` : Relative to the project's source root.
* `std` : Relative to the standard library root.
* Each `.` in the `module_path` acts as a directory separator.  
    The final segment refers to a file with a `.oof` extension.

## 3.2 `class`

**Syntax**

```ebnf
class_field = ["pub"], datatype, id;
class       = ["pub"] "class", id, "(", 
              [class_field], { ",", class_field }, ")",
              ["with", "drop", "(", identifier, identifier, ")", body]

```

**Semantics**

- the class identifier must not already be in use by any other item within the same module
- classes marked as [`pub`](#71-pub) can be used by importing modules
- multiple fields of the same class can not have the same identifier
- the type of a class field must never be [`void`]()
- class fields marked as [`pub`](#71-pub) can be accessed by importing modules
- class types are considered as affine types and have **move semantics**
- class field types can be unrestricted as well as affine
- if a destructor is defined using `with drop`, 
    it is called whenever a value of that type goes out of scope


## 3.3 global variables

**Syntax**

```ebnf
global_variable = datatype, identifier, "=", expression, ";";
```

**Semantics**

- the variables identifier must not already be in use by any other item within the same module
- a variables type must never be `void`
- global variables marked as [`pub`](#71-pub) can be used by importing modules
- global variables must be initialized
- global variables can only be initialized with constant expressions  
    (i.e. expressions that can be evaluated at compile time)
- global variables are always immutable

## 3.4 global functions

**Syntax**

```ebnf
parameter = datatype, identifier;
function  = ['pub'], ['unsafe'], datatype, identifier, 
            '(', [parameter], { ',', parameter }, ')', block;
```

**Semantics**

- the functions identifier must not already be in use by any other item within the same module
- there must not be two function declarations that have the same name   
    within a single module => no function overloading
- a function that is marked [`pub`](#71-pub) can be used from other modules
- a function that is marked [`unsafe`](#73-unsafe) can only be called within an unsafe context
- a function that has a return-type different to [`void`](), must return in any case.  
- the type of a function parameter must never be [`void`]()

## 3.5 `extern`

`extern` blocks allow to declare functions whose sigantures are not mangled.
This provides the functionality to use extern symbols such as functions written in other languages. 

**NOTE:** libc is (currently) always linked against each binary generated by the oof compiler.
this allows to use any function of the c standard library by declaring it inside an extern block.
Currently there is no support for linking custom files.

**Syntax**

```ebnf
extern = "extern", "{", function, { function }, "}"; 
```

**Semantics**

- extern functions must neither return a reference (&T) or a pointer (*T)
- extern functions must not have a body
- functions declared in an extern block are automatically marked unsafe
- all functions declared within an extern block are called using the ["ccc" calling convention](https://llvm.org/docs/LangRef.html#calling-conventions)

<br>

# 4 Statements

This document uses the term "statement" to refer to language constructs that can only be declared within a [block](#56-blocks) scope (i.e. not in a [modules](#2-modules) root scope).

## 4.1 local variables

**Syntax**

```ebnf
local_variable = ["mut"], datatype, identifier, "=", expression, ";";
```

**Semantics**

- the variables identifier must not already be in use in the current scope   
    => no shadowing!
- local variables are immutable by default.   
    the [`mut`](#72-mut) modifier permits reassignment and in-place mutation.
- the assigned expression must either match the variables type,   
    or must be [implicitly convertable](#621-implicit-conversions) to the variables type.
- a variables type must never be void.

## 4.2 `if`, `else`

**Syntax**

```ebnf
condition_statement = "if", expression, block,
                      { "else", "if", expression, block },
                      [ "else", block ];
```

**Semantics**
- the conditional expression must evaluate to a value of type [`bool`]()  
    (i.e. either `true` or `false`) or to a value of a type [implicitly convertable](#621-implicit-conversions) to [`bool`]()
- Conditions short-circuit in the usual way when using `&&` and `||`.  
    E.g. if `a` in `a || b` evaluates to `true`, `b` isn't evaluated.

## 4.3 `while`

**Syntax**

```ebnf
while_loop = "while", expression, block;
```

**Semantics**
- the conditional expression must evaluate to a value of type [`bool`]()  
    (i.e. either `true` or `false`) or to a value of a type [implicitly convertable](#621-implicit-conversions) to [`bool`]()
- Conditions short-circuit in the usual way when using `&&` and `||`.  
    E.g. if `a` in `a || b` evaluates to `true`, `b` isn't evaluated.
- the [block](#56-blocks) is executed repeatedly as long as the expression evaluates to `true`


## 4.4 `return`

**Syntax**

```ebnf
return = "return", [expression], ";";
```

**Semantics**

- the type of the returned expression (if present) must be equal or implicitly convertable to the functions return type
- in case the functions return type is [`void`]() the return statement must not provide an expression

<br>

# 5 Expressions

An expression is a syntactic construct that evaluates to a value. Expressions can be composed of literals, variables, operators, function calls, or other expressions

## 5.1 literals

**Syntactic Predefinitions**

```ebnf
digit           = "0"…"9" ;
digits          = digit, {digit} ;
nonzero_digit   = "1"…"9" ;
sign            = "+" | "-" ;
letter          = "A"…"Z" | "a"…"z" ;
char_char       = any ASCII character except "'" and "\" ;
string_char     = any ASCII character except '"' and "\" and newline ;
escape_sequence = "\" , ( "n" | "t" | "r" | "0" | "'" | "\"" | "\" ) ;
```

**Syntax**

| literal    | syntax                                         | examples                           |
|------------|------------------------------------------------|------------------------------------|
| lit_bool   | `"true" \| "false"`                            | `true`, `false`                    |
| lit_char   | `"'", ( char_char \| escape_sequence ), "'" ;` | `'a'`, `'\n'`, `'5'`               |
| lit_int    | `[sign], ( "0" \| nonzero_digit, {digit} )`    | `42`, `89`, `-3`, `0`              |
| lit_float  | `[sign], digits, ".", [digits]`                | `3.14`, `-78.32`                   |
| lit_string | `'"', { string_char \| escape_sequence }, '"'` | `"example"`, `"yeah\n"` |

**Semantics**
- int literals exceeding the maximum of signed 64bit integers (`9_223_372_036_854_775_807`) lead to a compile time error
- floats literals are represented as 64-bit floating-point value ([IEEE 754 binary64](https://en.wikipedia.org/wiki/Double-precision_floating-point_format)) => not all fractions can be represented exactly
- string literals evaluate to a statically sized array with subtype char.

## 5.2 identifiers

**Syntax**

```ebnf
identifier = REGEX([A-Za-z_][A-Za-z0-9_]*);
```

**Semantics**

- an identifier expression always refers to the name of a [local](#41-local-variables) 
    / [global](#33-global-variables) variable, a [function](#34-global-functions) or a [struct](#32-struct).
    - in case the identifier refers to a variable, it evaluates to the variables type
    - in case the identifier refers to a function, it must be postfixed with the call operator `()`
        (see [operations](#56-operations)), otherwise the expression is malformed since function pointers
        are not supported in mini-oof.
    - in case the identifier refers to a struct, it must - same as for identifiers refereing to functions -
        be postfixed with the call operator `()` to invoke the structs constructor. 


## 5.3 brackets

**Syntax**

```ebnf
bracket_expression = "(" expression ")";
```

## 5.4 lists

**Syntax**

```ebnf
list             = "[" expression { "," expression } "]";
list_initializer = "[" expression ";" lit_int "]";
```

**Semantics**

- list expressions & initializers always evaluate to a (statically sized) array
- list initializers can be used to construct lists. e.g. `[0; 4]` constructs
    the list `[0,0,0,0]` where the first expression represents the value used for each entry, and the int_lit after the `;` definies the count.
- the expression within a list initializer is evaluated for each entry, e.g.
    `[func(5); 2]` will call `func` with the argument `5` 2 times.

## 5.5 blocks

**Syntax**

```ebnf
block_elem = statement | ( expression, ";" );
block      = "{" block_elem, { block_elem } "}"
```

**Semantics**

- blocks create their own scope.   
    variables defined within a block only live until the end of that block.
- TODO: evaluates to last expression 

## 5.6 operations

| precedence | operator                     | description                | associativity |
|------------|------------------------------|----------------------------|---------------|
| 1          | `a::b`                       | scope/namespace resolution | left-to-right |
| 2          | `a()`                        | function call              | left-to-right |
| 2          | `a[]`                        | subscript                  | left-to-right |
| 2          | `a.b`                        | member access              | left-to-right |
| 3          | `*a`                         | dereference                | right-to-left |
| 3          | `&a`                         | address-of                 | right-to-left |
| 3          | `!a`                         | logical not                | right-to-left |
| 3          | `-a`                         | unary minus                | right-to-left |
| 3          | `new`                        | dynamic memory allocation  | right-to-left |
| 4          | `a * b`, `a / b`                 | multiplication, division   | left-to-right |
| 5          | `a + b`, `a - b`                 | addition, subtraction      | left-to-right |
| 6          | `a < b`, `a <= b`, `a > b`, `a >= b` | relational operators       | left-to-right |
| 7          | `a == b`, `a != b`               | equality operators         | left-to-right |
| 8          | `a && b`                       | logical and                | left-to-right |
| 9          | `a \|\| b`                     | logical or                 | left-to-right |
| 10         | `a = b`                        | assignment                 | right-to-left |


# 6 Modifiers

## 6.1 `pub`

The `pub` modifier can be used in two ways:
1. in front of an [item](#3-items), which allows to expose the item to other [modules](#2-modules)
2. in front of a struct field, which allows to access that field outside of the declaring [module](#2-modules).

## 6.2 `mut`

The `mut` modifier can be used in two ways:
1. in front of a variable declaration (NOTE: not allowed for [global variables](#33-global-variables)),
    to make the variable itself mutable
2. within certain pointer types, to make the pointed at memory location mutable:
    - `*mut T`
    - `&mut T`
    - `*[mut T]`
    - `&[mut T]`  

The following examples list all mutability combinations:
1. `mut *T variable = <expr>` writing a new pointer/address to `variable` is allowed, but writing
    to the memory location `variable` points to is not allowed.
    - c equivalent: `int* const variable = <expr>`
2. `*mut T variable = <expr>` writing a new pointer/address to `variable` is not allowed, but writing
    to the memory location `variable` points to is allowed.
    - c equivalent: `const int* variable = <expr>`
3. `mut *mut T variable = <expr>` writing a new pointer/address as well as writing to the memory
    location `variable` points to is allowed.
    - c equivalent: `int* variable = <expr>`
4. `*T variable = <expr>` neither writing a new poinetr/address to `variable` nor writing to
    the memory location `variable` points to is allowed.
    - c equivalent: `const int* const variable = <expr>`

## 6.3 `unsafe`

Since mini-oof is considered as some sort of systems language, it requires some way to interact
with the underlaying system. However, most system apis are written in c. To make interaction 
with other languages (like c) possible, but still keep the core language safe, 
mini-oof (same as many other languages) introduces `unsafe` contexts.

The `unsafe` modifier can be used in two ways:
1. as function modifier to mark a function as unsafe (see [global functions](#34-global-functions)).  
    these functions can then only be called within an unsafe context
2. to open an unsafe context, **Syntax**:

    ```ebnf
    unsafe_context = "unsafe", expression;
    ```

# 7 Type System

mini-oof comes with a [substructural type system](https://en.wikipedia.org/wiki/Substructural_type_system).   
Types are divided into unrestricted/normal and affine types.

## 7.1 intrinsic types

Types that are part of the language and known by the compiler.

### 7.1.1 primitive types
| Type    | Internal Representation                                                  | Semantics        |
| ------- | ------------------------------------------------------------------------ | ---------------- |
| `void`  | [llvm `void`](https://llvm.org/docs/LangRef.html#void-type)              | none (no values) |
| `bool`  | [llvm `i1`](https://llvm.org/docs/LangRef.html#integer-type)             | unrestricted     |
| `char`  | [llvm `i8`](https://llvm.org/docs/LangRef.html#integer-type)             | unrestricted     |
| `int`   | [llvm `i64`](https://llvm.org/docs/LangRef.html#integer-type)            | unrestricted     |
| `float` | [llvm `double`](https://llvm.org/docs/LangRef.html#floating-point-types) | unrestricted     |


### 7.1.2 composite types

For simplicity the [semantics](#73-type-semantics) of composite types are determined by the composite type itself
and are independent of the semantics of its subtype `T`.

| Type       | Syntax   | Description                                                                | Semantics    |
| ---------- | -------- | -------------------------------------------------------------------------- | ------------ |
| Array      | `[T; N]` | where `T` is the type and `N` is an `int_lit` representing the arrays size | affine       |
| Pointer    | `*T`     | where `T` is the type of the memory pointed to                             | affine       |
| Reference  | `&T`     | where `T` is the type of the memory pointed to                             | unrestricted |
| RawPointer | `#T`     | where `T` is the type of the memory pointed to                             | unrestricted |
| Vector     | `*[T]`   | where `T` is the type of the vector's elements                             | affine       |
| Slice      | `&[T]`   | where `T` is the type of the slice's elements                              | affine       |


**NOTE:** raw pointers (i.e. `#T`) are required for c interop. Dereferencing a raw pointer
is considered [`unsafe`](#63-unsafe), and can only be done in an [`unsafe`](#63-unsafe) context.

## 7.2 type conversions
### 7.2.1 implicit conversions

Implicit conversions are type conversions that guarantee that no information is lost and can therefore automatically performed by the compiler.
The compiler can chain at most 3 implicit conversions together. This allows e.g. to implicitly convert a bool to a float, without 
having a direct implicit conversion.

|    | From     | To      |
|----|----------|---------|
| 1  | `bool`   | `char`  |
| 2  | `char`   | `int`   |
| 3  | `int`    | `float` |
| 4  | `*T`     | `&T`    |
| 5  | `&T`     | `#T`    |
| 6  | `*[T]`   | `&[T]`  |
| 7  | `[T; N]` | `&[T]`  |
| 8  | `&[T]`   | `#T`    |
| 9  | `[T; N]` | `*[T]`    |

No implicit conversions **except for 9 ([T; N] -> \*[T])** transfers ownership:
- 1,2,3 have copy semantics
- 4,6,7 implicitly create a borrow
- 5,8 raw pointer conversions
- 9 array to vector


### 7.2.2 explicit conversions

Explicit conversions are type conversions that might lead to loss of information and must be explicitly invoked by the programmer.

|   | Conversion                | Description                                                                                        |
|---|---------------------------|----------------------------------------------------------------------------------------------------|
| 1 | `bool(<char_expression>)` | `true` if the numeric value is != 0, `false` otherwise                                             |
| 2 | `bool(<int_expression>)`  | `true` if the numeric value is != 0, `false` otherwise                                             |
| 3 | `char(<int_expression>)`  | returns `char`. panics if the numeric value is > i8::max, or < i8::min                            |
| 4 | `int(<float_expression>)` | truncates the fractional part (rounds toward zero), discarding everything after the decimal point. |

## 7.3 type semantics

Types in mini-oof can either be:
- unrestricted (i.e. have copy semantics) 
- or affine (i.e. have move semantics).  

The semantics of a value depend on it's type.   
- All intrinsic type semantics are listed in the tables [primitive types](#711-primitive-types) 
and [composite types](#712-composite-types).  
- any value of super type [class](#33-class) is considered to be affine.

## 7.3.1 linear, affine, unrestricted

This chapter explains when a type is linear, affine, unrestricted and what that means in mini-oof.

- A type is considered unrestricted / normal if it's content can memcopied without further considerations.  
    This is true for primitive types such as { `bool`, `char`, `int`, `float` }

    ```c++
    int main()
    {
        int x = 3;
        int y = x; // simple memcpy

        // x, & y simply go out of scope 
        // -> they don't have/require a destructor
        return 0;
    }
    ```

- A type is considered affine, if it requires a destructor.  
    However for affine types the destructor is invoked implicitly when the object goes out of scope.  
    
    ```c++
    struct Point(int x, int y)

    pub void __drop__(Point p) 
    {
        x, y := p;
        // x & y are values of unrestricted types that simply go out of scope
        // -> they don't have/require a destructor
    }

    int main()
    {
        Point p = Point(1,2);

        // p's destructor __drop__ is invoked implicitly
        return 0;
    }
    ```

- A type is considered linear, if it requires a destructor.  
    However for linear types the destructor must be invoke explicitly.  
    Linear types can have multiple destructors (e.g. join & cancel).
    
    *thread.moof*
    ```c++
    class Thread(int tid)

    // a private destructor can only be invoked
    // from functions within this module. 
    void __drop__(Thread t) 
    {
        tid := t
    }

    pub void join(Thread t) 
    {
        ...
        // implicitly invokes __drop__
    }

    pub void cancel(Thread t) 
    {
        ...
        // implicitly invokes __drop__
    }

    Thread make(..) {
        ..
    }
    ```

    *main.moof* v0: error
    ```c++
    use src.thread::Thread;

    int main()
    {
        Thread t = thread::make(..);

        // compiler error -> the `Thread` destructor is private
        // i.e. may only be invoked by methods of the thread module.
        // this forces us to call thread::cancel(t) or thread::join(t)
        return 0;
    }
    ```

    *main.moof* v1: success
    ```c++
    use src.thread::Thread;

    int main()
    {
        Thread t = thread::make(..);

        // we move thread into join,
        // t is allowed to go out of scope implicitly in join
        // since join is defined within Threads defining module.
        thread::join(t);
        return 0;
    }
    ```

## 7.3.2 object lifecycle

- ### 7.3.2.1 object lifetime

    An objects lifetime corresponds exactly to its [lexical scope](https://en.wikipedia.org/wiki/Scope_(computer_programming)).  
    I.e. its lifetime starts on declaration and its lifetime ends at the end of the scope it's defined in, e.g.:

    ```rust
    use src.point::Point;

    int main() {
        Point p1 = Point(42, 67);       // p1 lifes 

        {
            Point p2 = Point(56, 21);   // p2 lifes
        }                               // p2 dies
    }                                   // p1 dies

    ```

- ### 7.3.2.2 lifecycle functions

    - ### 7.3.2.2.1 object construction `__init__`
        
        The mini-oof compiler synthesizes an initializer for each defined type automatically.  
        The initializer is to be called as the types constructor, e.g. 

        ```c++
        class Point(int x, int y)

        int main()
        {
            Point p = Point(1, 2);
            return 0;
        }
        ```

        The synthesized initializer is defined private unless all of the product types fields are [`pub`](#61-pub).  
        I.e. to allow the construction of an object outside its declaring module, all of its fields must be public.
        For example an instance of:

        ```rust
        pub struct File ( int fd )
        ```

        can only be constructed within the module that defines `File`.   
        However the defining module can itself provide utility functions that provide a file, e.g.:

        ```rust
        pub File create(&[char] fname) { 
            .. 
            return File(fd);
        }
        ```

        or 

        ```rust
        pub File open(&[char] fname) { 
            ..
            return File(fd);
        }
        ```

        However, when defining a struct with all fields public, e.g.:

        ```rust
        pub Point ( pub int x, pub int y )
        ```

        it can also be constructed outside its defining module, e.g.:

        ```rust
        use src.point::Point;

        int main() {
            Point p1 = Point(45, 67);
        }
        ```

        **NOTE**: the terms 'initializer' & 'constructor' are used interchangably in mini-oof,  
        since they refer to the same process of constructing/initializing an object by initializing
        all of it's fields

        **NOTE**: as mentioned in the top section, the `__init__` function is synthesized by the compiler.  
        It should therefore not by defined by the user themself.   
        Also note that the `__init__` function is usually called `__init__<SymbolId>`,   
        where `<SymbolId>` is replaced with the symbol-id of the type the initializer corresponds to.

    - ### 7.3.2.2.2 object duplication `__clone__`

        **TODO**

    - ### 7.3.2.2.3 object destruction `__drop__`

        - Destructors are restricted to affine types, and can only be defined in their defining module:

            ```cpp
            class File ( int fd )
            
            void __drop__(File f) {
                ..
            }
            ```

            the defined `__drop__` function is then called automatically when the corresponding objects lifetime ends.

        - `__drop__` must always have the return type void
        - when implementing drop for type `T`, `__drop__` must take a single argument of type `T`
        - borrowing variables of a scope (i.e. variables either of type `&[T]` or of type `&T`) are always destroyed before owning variables