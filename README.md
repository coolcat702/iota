# Iota

<p align="center">
  <img src="assets/greg.svg" alt="Greg, the Iota mascot, chilling" width="200" />
</p>

Iota is a dependently typed functional programming language designed to feel as close as possible to pure mathematics
while remaining practical for everyday programming. It draws conceptual inspiration from Haskell, F#, dependent type theory,
and combinatory logic, favoring a small, uniform core over syntactic complexity.

Iota aims to make the boundary between types, values, and computation as thin as possible: types are ordinary terms and
functions are first-class.

In Iota:

- There are no value-level infix operators; computation is expressed through functions and combinators.
- The type system is dependently typed, supporting universe polymorphism, generalized algebraic data types, dependent pairs,
  and equality proofs.
- Control flow and effects are modeled through algebraic data types and monadic abstractions such as Maybe, Either, and IO.
- Linear and erased arguments allow resource-sensitive programming and compile-time-only computation.
- Programs compile through LLVM, with support for C interoperability, callbacks, pointers, and practical systems programming.

Iota is well-suited for:

- Exploring dependent type theory and functional programming in a practical language.
- Writing composable, point-free programs using combinatory logic and composition.
- Expressing mathematical relationships directly in types, including invariants enforced through indexed data types and proofs.
- Building ordinary applications and systems software without sacrificing a strongly typed, functional programming model.
- Experimenting with the relationship between type-level computation, program correctness, and compilation.

Greg is Iota's mascot. He is a 49 year old unemployed man who mostly chills in the README, the docs,
and the favicon, and occasionally checks that your terms normalize.

<p align="center">
  <img src="assets/greg.svg" alt="Greg, the Iota mascot, chilling" width="160" />
</p>

## Contents

- [Contents](#contents)
- [Building and running](#building-and-running)
- [Defining Variables](#defining-variables)
- [Functions](#functions)
- [Pattern Matching](#pattern-matching)
- [With Clauses](#with-clauses)
- [Composition Operators](#composition-operators)
- [Combinators](#combinators)
- [Default Types](#default-types)
- [Algebraic Types](#algebraic-types)
- [Lists](#lists)
- [Conditionals](#conditionals)
- [Type Classes](#type-classes)
- [Default Type Classes](#default-type-classes)
- [Dependent Types](#dependent-types)
- [Modules and Imports](#modules-and-imports)
- [Error Handling](#error-handling)
- [Monads](#monads)
- [Input, Output and Files](#input-output-and-files)
- [Foreign Functions](#foreign-functions)
- [Standard Library](#standard-library)
- [Examples](#examples)
- [FAQ](#faq)

## Building and running

```
cargo build --release                      # needs LLVM 22.1 (see below) and clang at run time
iota examples/factorial.iota -o fact --run     # compile, link, run
iota prog.iota --emit ir                   # monomorphic typed ANF IR after optimization
iota prog.iota --emit mir                  # instances, data layouts, strict/borrowed parameters
iota prog.iota --emit llvm -o prog.ll      # textual LLVM IR
iota prog.iota --opt-mode aggressive       # inlining + partial evaluation
iota prog.iota --run -- a b c              # run it with the command line arguments a, b, c
```

Tests: `tests/run_tests.sh` runs the tests (positive programs with expected output, programs that
must be rejected, run-time traps).

The prelude, the lang manifest (`prelude/lang.def`) and the C runtime are embedded in the compiler
binary (override with `--prelude`, `--lang`). Diagnostics are rendered with
`ariadne` on stderr by `main.rs`.

## Defining Variables

Define a variable using `let`:

```iota
let x : Int = 20;
```

## Functions

Define a function using the type `T -> U`. A function value is defined with `@x -> M;`.

```iota
# let f = λx.M
let f
    : Int -> Int
    = @x -> mul 2 x;
;
```

A function of several arguments lists its parameters separated by commas; `@x, y -> M;` is
shorthand for the nested `@x -> @y -> M;;` (that is, λx.λy.M).

```iota
let add3
    : Int -> Int -> Int -> Int
    = @a, b, c -> add a (add b c);
;
```

## Pattern Matching

You can use pattern matching with a `@ ?` expression:

```iota
@ ? pat1 -> expr1
  ? pat2 -> expr2
    ...
; (expr)
```

A `@ ?` expression finds the first pattern that matches the values it is applied to.
Then, it applies the matching expression to those values.

A `_` in a match pattern matches anything and discards it.

```iota
let safe_div
    : Float -> Float -> Float
    = @ ? _, 0.0 -> 0.0
        ? x, y   -> div x y
    ;
;
```

## With Clauses

Define a scoped helper function using `&`:

```iota
let filter_evens
    : List Int -> List Int
    = filter even
& even
    : Int -> Bool
    = eq 0 ~ flip mod 2
;
```

You can use multiple `&` clauses:

```iota
let collatz
    : Int -> Int
    = fork (cond even) half next
& even
    : Int -> Bool
    = eq 0 ~ flip mod 2
& half
    : Int -> Int
    = flip div 2
& next
    : Int -> Int
    = add 1 ~ mul 3
;
```

`&` definitions can be recursive. They may call themselves, each other, and the definition they
belong to:

```iota
let count_down
    : Int -> IO Unit
    = @n -> cond (eq n 0) (return Unit:Unit) (println n > then < step n);
& step
    : Int -> IO Unit
    = @n -> count_down (pred n);
;

let parity
    : Int -> Bool
    = @n -> is_even n;
& is_even
    : Int -> Bool
    = @n -> cond (eq n 0) Bool:True (is_odd (pred n));
& is_odd
    : Int -> Bool
    = @n -> cond (eq n 0) Bool:False (is_even (pred n));
;
```

As with mutually recursive top-level definitions, the definitions that take part in a cycle
(including a definition and an `&` definition that calls it) need type annotations.

## Composition Operators

Iota has three composition operators. In order of precedence, from tightest to loosest, they are:

- `~`: Compose
     - `(f ~ g) x = f (g x)`, so `f ~ g = comp f g`.
     - Variadic: the right operand may take any number of arguments, and `f ~ g` passes them all
       to `g`: `(f ~ g) x y = f (g x y)`. See [Variadic composition](#variadic-composition).
     - Binds just below function application: `f x ~ g y = (f x) ~ (g y)`.
     - Right-associative: `f ~ g ~ h = f ~ (g ~ h)`.
     - Unlike `<` it produces a function, so it can be passed around: `map (add 1 ~ mul 2) xs`.
     - The operands are optional. `f ~` is `comp f` (that is, `@ g -> f ~ g ;`),
       `~ g` is `flip comp g` (that is, `@ f -> f ~ g ;`), and a bare `~` is `comp`.
- `<`: Forward Apply
     - `f < g x = f (g x)`
     - You can think of the argument "flowing" with the arrow into the function.
     - Right-associative: `f < g < h = f < (g < h)`
- `>`: Reverse apply
     - `x > f = f x`
     - Effectively the reverse of `<` (`f > g > h = h < g < f`)
     - Left-associative: `f > g > h = (f > g) > h`

The pair constructor `*` (`a * b = pair a b`) sits between `~` and `<`, is right-associative
(`a * b * c = a * (b * c)`), and takes optional operands in the same way as `~`:
`a *` is `pair a`, `* b` is `flip pair b` (`@ a -> a * b ;`), and a bare `*`, usually
written `(*)`, is `pair`.

A chain may be missing its first operand or its last one, but not both, unless it has no operands
at all (a bare `~`): `f ~ g ~` is `comp (f ~ g)` and `~ f ~ g` is `flip comp (f ~ g)`, but `~ f ~`
and `f ~ ~ g` are errors.

Iota eliminates all value‑level operators.
Only type combinators (`+`, `*`, `->`) and composition operators (`~`, `<`, `>`) exist.
All other relations are expressed as functions from first principles.

### Variadic composition

`~` (and `comp`, `B`) composes with a right operand of any arity:

```iota
let sum_doubled : Int -> Int -> Int = mul 2 ~ add;     # @x y -> mul 2 (add x y);
let six : Int = (mul 2 ~ add) 1 2;
let doubled_succ : Int -> Int = succ ~ mul 2;           # classic one-argument composition
```

The arguments of the right operand need not have the same type:

```iota
let contains_char : Char -> String -> Bool = neq Maybe:Nil ~ flip index_of;
```

`comp : [as : Args] -> (b -> c) -> Fn as b -> Fn as c`, where `as` is the list of the right operand's
argument types and `Fn [a1, ..., an] b` is `a1 -> ... -> an -> b`. `as` is never written; the
elaborator works it out, and it ends up written out in the compiled program.

`Fn ?as b` is a computed type, so unification cannot invert it directly. When a constraint is stuck
on an unsolved `Args`, the elaborator tries the lengths `0, 1, 2, ...` (up to 32) in trial mode, each with
a fresh type variable per argument, which unification then solves:

- if exactly one length makes the constraint hold (and leaves the class constraints satisfiable), that is
  the arity. The result type of the left operand usually settles it: with `b = Int`, only two arguments make
  `Fn as Int` equal `Int -> Int -> Int`;
- if the types leave several arities open (`id ~ add`), then once nothing more can be learned
  (the end of the definition, or of a `match` branch) one argument is used, which is what `~` always meant
  before it was variadic. A program that was valid then means the same now.

A known arity is unrolled at elaboration time, so `f ~ g` compiles to a plain `\x1..xn. f (g x1 .. xn)`
and does not recurse on `as` at run time.

## Combinators

In Iota, combinators are available both by their symbols and descriptive names.

- `I`, `id`
     - `I x = x`
- `K`, `const`
     - `K x y = x`
- `S`, `ap`
     - `S f g x = f x (g x)`
- `C`, `flip`
     - `C a b c = a c b`
- `Phi`, `fork`
     - `Phi f g h x = f (g x) (h x)`
- `D2`, `fork2`
     - `D2 f g h x y = f (g x) (h y)`
- `Psi`, `over`
     - `Psi f g x y = f (g x) (g y)`
- `B`, `comp`
     - `B f g x = f (g x)` (works with any number of arguments)
- `T`, `thrust`
     - `T x f = f x`
- `W`, `join`
     - `W f x = f x x`

It is usually preferred to make functions point-free rather than introducing bound variables.

## Default Types

```
Unit: a type with exactly one value.
Int: signed 32 bit integer
Float: 64 bit floating-point number
Char: one character
a -> b: Function from 'a' to 'b'
(a + b): algebraic sum type including one of a or b (also constructed with 'left' or 'right')
(a * b): algebraic product type including a and b (also constructed with 'pair a b', deconstructed with 'fst' or 'rst')

```

Other types are defined in the prelude. These include:

```iota
let List : (a : Type) -> Type
    = Nil + Cons
& Nil : List a
& Cons : (a * List a) -> List a
;

let String : Type = List Char;

let Maybe : (a : Type) -> Type
    = Val + Nil
& Val : a -> Maybe a
& Nil : Maybe a
;

let Either : (a : Type) -> (b : Type) -> Type
    = Left + Right
& Left : a -> Either a b
& Right : b -> Either a b
;

let Bool : Type = False + True
& False : Bool
& True : Bool;

let Nat : Type = Zero + Succ
& Zero : Nat
& Succ : Nat -> Nat;
```

## Algebraic Types

List the constructors with `+` in the body, then give each constructor its signature with
`&`. The `&` bindings are scoped members of the type, so they are written after the type in
the declaration and used as `Type:Ctor` or `:Ctor` at a use site.

```iota
let List : (a : Type) -> Type
    = Nil + Cons
& Nil : List a
& Cons : (a * List a) -> List a
;
```

A constructor has zero or one field. A field that carries several values is a product
`(a * b)`. The order of the names in the body sets the constructor order. Each `&` name
must match one name in the body.

At a use site, write a constructor as `Type:Ctor` or `:Ctor`. `:Ctor` has no space after the
colon and asks the expected type for the data type. It works in patterns, expressions, and type
indices: `? :Nil -> ...`, `? :Cons (x * _) -> :Val x`, and `Vec (:Succ n) a`. If the expected
type is missing or is not a data type, `:Ctor` is an error; write the explicit form. There are no
bare constructor names and no `T (...)` pattern pun: write `:Val x` or `Maybe:Val x`.

To instantiate this type:

```iota
let xs
    : List Int
    = List:Cons (1 *
        List:Cons (2 *
            List:Cons (3 *
                List:Cons (4 * List:Nil)
            )
        )
    )
;
# [1, 2, 3, 4]
```

## Lists

Lists have many functions that operate them, including:

```iota
[1, 2, 3, 4] > map (mul 2)
# [2, 4, 6, 8]

[1, 2, 3, 4] > filter (eq 0 ~ flip mod 2)
# [2, 4]

zip [1, 3, 5, 7] [2, 4, 6, 8]
# [1 * 2, 3 * 4, 5 * 6, 7 * 8]

zip_with add [1, 2, 3, 4] [4, 5, 6, 7]
# [5, 7, 9, 11]
```

You can create a list literal using `[]`.

```iota
[a, b, c] # = List:Cons (a * List:Cons (b * List:Cons (c * List:Nil)))
```

Since strings are just lists of chars, string literals with `""` are just syntax sugar.

```iota
"hello" # = ['h', 'e', 'l', 'l', 'o'] = List:Cons('h' * List:Cons('e' * List:Cons('l' * List:Cons('l' * List:Cons('o' * List:Nil)))))
```

## Conditionals

Conditionals can be done using `@ ?`, or using `cond`:

```iota
let cond : [a : Type] -> Bool -> a -> a -> a
    = @ ? Bool:True  -> const
        ? Bool:False -> flip const
    ;
;
# Only the branch `c` selects is ever evaluated (arguments are lazy), so it is safe to
# recurse in a branch; `and` and `or` short-circuit the same way.
```

## Type Classes

You can define a type class using `class` for polymorphic behavior. Bindings inside the class are assumed to be undefined.

```iota
# `|=` and `;` start and end a block
class Showable a |=
    let show
        : a -> String
    ;
;
```

Implement a type class using `instance`.

```iota
instance Showable String |=
    let show
        : String -> String
        = id
    ;
;
```

A class is compiled to a record of its methods, and a constraint `(a : Showable)` to a hidden
dictionary argument. The compiler specializes dictionaries away: a call at a known type
becomes a direct call of the instance's method. Instances are global and coherent, chosen by
matching the most specific head first (`Showable String` before `Showable (List a)`); an
instance is not chosen while the type still has unknowns it would have to decide. An
instance's context is inferred from the constraints its methods put on its type variables.

### Type Constraints

When using generics, you can ensure that a type implements a class using type constraints.

```iota
class MyAddable a |=
    let class_add
        : a -> a -> a
    ;
;

# type constraints are a universal qualifier, "for all types a such that a implements MyAddable, this is the type."
# ∀a. MyAddable a => a -> a -> a
let my_add : [a : MyAddable] -> a -> a -> a
    = class_add
;
```

You can also use multiple type constraints:

```iota
# ∀a b. Showable a ∧ Showable b ⇒ a → b → String
let concat_non_strs : [a : Showable] -> [b : Showable] -> a -> b -> String
    = over concat show
;
```

An implicit binder can also carry a kind instead of a class: `[a : Type]`, `[f : Type -> Type]`, or a
promoted data type such as `[n : Nat]`. In an implicit binder, `[0 n : Nat]` marks the parameter as
erased (see [Dependent Types](#dependent-types)); a linear `[1 x : T]` binder is not supported
there yet. Explicit runtime binders use `(x : T) ->`.

### Superclasses

A class can require other classes of the same type by naming them in its header. An instance of
the class must then also exist for each superclass, and a function that has the subclass in its
constraint may use the superclass's methods too:

```iota
class Named a |=
    let name : a -> String;
;

class Greeter (a : Named) |=
    let greet : a -> String;
;

instance Named Int |= let name : Int -> String = show;;
instance Greeter Int |= let greet : Int -> String = @ n -> concat "hello " (name n) ;;;

# only `Greeter a` is written, but `name` is available
let intro : [a : Greeter] -> a -> String = @ x -> concat (name x) (greet x) ;;
```

Several superclasses are listed with commas: `class Both (a : Named, Sized) |= ...`. Superclass
instances are found at the same type, so an instance cannot define the superclass's methods in
terms of the subclass's: that would be a cycle.

## Default Type Classes

The default type classes are:

```
Addable, Subable, Mulable, Divable,
Successable,
Orderable, Eqable,
Showable, Parseable,
Functor, Applicative, Monad,
Foldable, Traversable,
Semigroup, Monoid, One, Zero
```

`Monad` implies `Applicative`, which implies `Functor`; see [Superclasses](#superclasses) and
[Monads](#monads).

## Dependent Types

Types are ordinary terms: they can be passed to functions, computed, and mixed freely with
values (`Vec (add n m) a`, `let T : Type = Int -> Int`). Everything about types is checked
at compile time and erased before code generation: a `Vec 3 Int` and a `Vec 4 Int` have the
same runtime layout.

### Universes

`Type` has a hierarchy: `Type 0 : Type 1 : Type 2 ...` (there is no `Type : Type`). Every
top-level definition is universe-polymorphic: a `Type` written without a level is a level
variable, the compiler solves the constraints to the least solution, and levels left free in
a signature become the definition's level parameters. Error messages hide them.

```
let twice : Type -> Type = @t -> (t * t);;
let two_ints : twice Int = (1 * 2);
```

### Numbers

`Nat` is an arbitrary-precision natural number at compile time and a machine word at run time
(a constant that does not fit is a compile error). In a type a number is a `Nat`; in a term a
number literal is an `Int`, unless a `Nat` is expected. `Nat:add`, `Nat:mul`, `Nat:sub`,
`Nat:div` and `Nat:mod` compute on constants, and the ring laws of `+` and `*` need no proof:
`Equal Nat (Nat:add a b) (Nat:add b a)` is proved by `Equal:Refl`.

### Indexed data

A data type's parameters and indices are its explicit binders, decided by whether every
constructor result repeats them unchanged.

```iota
let Vec : (n : Nat) -> (a : Type) -> Type
    = Nil + Cons
& Nil : Vec 0 a
& Cons : (a * Vec n a) -> Vec (:Succ n) a
;

let append : [n : Nat] -> [m : Nat] -> [a : Type]
    -> Vec n a -> Vec m a -> Vec (Nat:add n m) a
    = @ ? :Nil, ys               -> ys
        ? :Cons (x * xs), ys     -> :Cons (x * append xs ys)
    ;
;

let head : [n : Nat] -> [a : Type] -> Vec (Nat:Succ n) a -> a
    = @ ? :Cons (x * _) -> x          # `Nil` is impossible here, so it needs no clause
    ;
;
```

In a function type, `[n : Nat]` is an implicit parameter and is inferred by unification.
`(n : Nat) -> T` takes a real `Nat` value; `(0 n : Nat) -> T` is erased, and callers do not
pass it. `(n : Nat) * T` is a dependent pair; `(0 n : Nat) * T` erases the first component.

A data type is a `let` value whose body lists its constructors and whose `&` lines give their
signatures. A type alias or type function is an ordinary `let` whose result is `Type`:

```iota
let String : Type = List Char;
let Ints : (a : Type) -> Type = @a -> List a; ;
let Tuple : (n : Nat) -> (a : Type) -> Type = @ ? ... ; ;
```

In a data type the explicit binders are its parameters and indices, written out in full at
each use (`Vec 3 Int`); only functions take parameters implicitly.

The `&` constructors are scoped under the type. Use `Vec:Cons` or `:Cons` in a pattern or
expression. `:Cons` asks the expected type for the data type; `Vec:Cons` names the type
explicitly. `:Nil` works for `List`, `Maybe` and `Vec` when the expected type distinguishes
them.

A `[x : K]` binder is solved by unification at each use. A type or kind parameter
(`[a : Type]`) is erased. Any other is _relevant_: it is a value
passed at run time, read off the types at the call site, so `natlen : [n : Nat] -> Vec n a -> Nat`
can return its `n`. Write `[0 n : Nat]` to erase it. A relevant implicit must be computable where
it is passed. An index that a pattern pins down is recovered at run time from the relevant index
it matches: in `append`, matching `Cons` against a relevant `n` binds the hidden `n'` as `n - 1`,
so the recursive call has its `n`. Only `Nat` successor patterns are recovered this way; an index
the patterns do not determine from a relevant one is still an error (erase it with `[0 n : Nat]`).

An implicit parameter can also be given by name, as `[name = e]` after the function it belongs to:

```
let f : Int -> Int -> Int = B [n = 2] succ add;
let g : Int -> Int = B [b = Int] [c = Int] [n = 1] succ succ;   # any order
```

`e` is checked against the parameter's type, so the arity of `B` (or `lift`) can be written out
instead of being worked out from the arguments. The argument types of a variadic function are
a `Vec n Type` (`as`), so `n` is its arity: `B [n = 2] f g` is `\x, y -> f (g x y)`, and a
different number of arguments is a type error. `as` itself is never written; it is a list of
fresh types, one per argument, that unification then fills in. Only the implicit parameters of a definition or
a constructor can be named, by the names in its signature; an unknown or repeated name is an
error that lists the ones there are. `[n = e]` is never a list: a list has no top-level `=`.

When the arity of a variadic function is left to inference and the types alone fit several
(`lift add x y` leaves the result type of `add` open), the arguments that follow decide: a call
with two arguments after the function it lifts is a two-argument call.

How implicit arguments are solved: by higher-order pattern unification (`?m x y =?= t` with
distinct variables), with pruning of metavariables that mention variables out of scope,
intersection for flex-flex problems (`?m x y =?= ?m y x`), first-order approximation against rigid
heads (`?f a =?= List Int`), and postponement of constraints that are not decidable yet (retried
as more is solved). Index arithmetic is solved by _offset unification_: both sides are read as
polynomials, what they share is cancelled, and the remainder is unified, so `?n + 1 =?= Succ k`
gives `?n = k`, `?m + 2 =?= k + 3` gives `?m = k + 1`, and `0 =?= n + 1` is impossible. The same
rule decides which constructors a match on `Vec (n + 1) a` can have. Equations such as
`?n + ?m =?= 5` have no unique solution and wait until one side is known.

A binder may stand anywhere along the arrow spine of a signature, not only first:
`let f : [a : Type] -> a -> [n : Nat] -> Vec n a -> Nat`. Since a kind is closed and implicit
arguments are never written at a use, the binder means the same wherever it stands. It is
hoisted to the front, so it may also be used in the types to its left. A binder inside
parentheses (`([n : Nat] -> ...) -> ...`, a higher-rank type) is not accepted.

A top-level `let` may leave out its type when the body determines it: `let s = "hello";`,
`let inc = @ x -> add x 1 ;;`. When the body is a function (`@ x -> ...` or `@ ? ...`), whatever
type is still unknown afterwards becomes an implicit type parameter, so `let ident = @ x -> x ;;`
works at every type, like `let ident : [a : Type] -> a -> a`. Other values are not generalized, so
`let xs = [];` is an error until its type is fixed. Class constraints on such a parameter are
inferred too (`let sh = @ x -> show x ;;` takes any showable `x`). An `export`ed binding
always needs its type written.

### Pattern matching on indexed families

A `@?` match is checked for completeness:

- patterns may be nested and mix constructors, pairs `(p * q)`, sums `(p +)`/`(+ p)`, lists,
  strings, and numeric, `Char` and `Float` literals (literals need a catch-all);
- matching refines the types in the branch, so `Vec:Cons` forces the index to be a successor;
- a case the types rule out can be left out; `_` as a clause's right-hand side declares a
  case impossible (rejected if it is possible);
- a missing case, a constructor of the wrong type, a wrong arity, a repeated variable and a
  clause that can never match are errors. When an index equation cannot be decided the error
  asks you to generalise the index.

When the scrutinee's type is not yet known (a `@?` passed to a higher-order function), use an
explicit `Type:Ctor` pattern. `:Ctor` requires a known expected type.

### Vec, Matrix and Tensor

The prelude has collections whose size is part of the type, so a wrong size is a type error:

```iota
let v : Vec 3 Int = Vec:Cons (1 * Vec:Cons (2 * Vec:Cons (3 * Vec:Nil)));

vec_head v                      # no Maybe: a Vec (n+1) always has a head
vec_zip_with add v v            # both must have the same length
vec_replicate 7 : Vec 5 Int     # the 5 is read off the expected type
vec_append v v : Vec 6 Int
```

A `Matrix r c a` is `Vec r (Vec c a)`; `transpose`, `mat_mul`, `mat_vec`, `mat_add`, `identity`,
`diag` and `trace` keep the dimensions in their types, so `mat_mul` only accepts `r x k` and
`k x c`. `Fin n` is a number below `n`, which makes `vec_index v i` safe.

A `Tensor s a` has the shape `s : List Nat`, where `Scalar` is rank 0 and a leading `n` adds an
outer dimension of size `n` (a `Vec` of `n` tensors of the remaining shape). `tensor_map`,
`tensor_zip_with`, `tensor_foldr`, `tensor_sum`, `tensor_fill`, `zeros` and `ones` work on any shape.

`Vec n`, `Tensor s` are `Functor`s and `Foldable`s, so `map`, `sum` and `len` work on them.
There is no `Applicative (Vec n)`, because `pure` would need `n` at run time; use
`vec_replicate`.

### Proofs

`Equal a x y` is an ordinary type whose one constructor is `Equal:Refl : Equal a x x`. The
compiler first normalises both sides; otherwise you rewrite by matching:

```iota
let sym : [a : Type] -> [x : a] -> [y : a] -> Equal a x y -> Equal a y x
    = @ ? Equal:Refl -> Equal:Refl
    ;
;
```

Matching on `Refl` makes `x` and `y` equal inside the branch. `e using lemma, ...` supplies
equations as rewrite rules for one expression. Proofs and erased arguments are deleted before
code generation.

### Totality

A function whose result is a proof type, or that has an erased `(0 x : T)` binder over
something other than a type, must be **total**: every recursive call must pass a structural
subterm of one fixed argument. Other functions may loop; type-level evaluation is bounded
by fuel.

### Quantities and linear arguments

A `0` binder may not be used at run time. A `(1 h : Handle) -> T` binder must be used
exactly once on every path (not dropped, not duplicated, not captured by a closure); this
is also checked on the source by the linear checker. For linear `IO` use `lreturn` and `lbind`.

```
lreturn : (1 x : a) -> IO a
lbind   : ((1 x : a) -> IO b) -> IO a -> IO b
```

### Mutual recursion

Top-level definitions may refer to each other in any order; a cycle is elaborated as a group
(the members have monomorphic universe levels).

## Modules and Imports

Here is an example project structure in iota:

```
src/
├── main.iota
└── math.iota
```

In `math.iota`, you can export a function using `export` (everything not exported is private, see below).

```iota
module Math |=

export my_add
let my_add
    : Int -> Int -> Int
    = add
;
```

The `module Math |=` declaration at the top of the file indicates that this entire file defines the math module.
There is no closing `;`; the module body continues to the end of the file.
If `;` is used, you must declare another `module` before defining anything else.

```iota
module Math |=
    export my_add
    let my_add
        : Int -> Int -> Int
        = add
    ;
;

module Constants |=
    export pi
    let pi
        : Float
        = 3.14159
    ;
;
```

In `main.iota`, you can use `my_add` by importing the math.iota file.

```iota
module Main |=

import math.iota

let x
    : Int
    = Math:my_add 2 2
;
```

To avoid having to qualify paths, you can use `as` to locally rename things.

```iota
module Main |=

import math.iota
import Math:my_add as my_add

let x
    : Int
    = my_add 2 2
;
```

`import m:x as n` introduces a local alias `n` for `m:x`, replacing it in the current module.

A directory can also be a module. It's idiomatic to use a `mod.iota` file as the module's interface.

```
src/
├── main.iota
└── utils/
    ├── mod.iota
    └── math.iota
```

`mod.iota` can re-export anything from modules it imports.

```iota
module Utils |=

import math.iota
import Math:my_add as my_add
export my_add
```

Now, anything that imports the `utils` can use `utils:my_add`.

You can also export a whole module.

```iota
module Utils |=

import math.iota
export Math
```

```iota
module Main |=

import utils/mod.iota

let x
    : Int
    = Utils:Math:my_add 2 2
;
```

### Exports and privacy

Everything a module defines is **private** unless the module says `export name`. `export` is a
standalone statement, usually written just above the definition it exports:

```iota
module Shapes |=

export Shape
let Shape : Type
    = Circle + Square
& Circle : Int -> Shape
& Square : Int -> Shape
;

export area
let area
    : Shape -> Int
    = @?
        Shape:Circle r -> mul 3 (mul r r) ;
        Shape:Square s -> mul s s ;
    ;
;

let helper            # private: only `Shapes` itself can use it
    : Int -> Int
    = add 1
;
```

- Values, types and classes each need their own `export`.
- A type's constructors are exported with the type, and a class's methods with the class.
  (`export Shape` above exports `Shape:Circle` and `Shape:Square` too.)
- Instances are global and need no export.
- A module always sees its own private names, and so do its instance bodies. Inside an
  instance, refer to a module helper as `Module:name`.
- `export` of a name the module does not define is an error. A module may re-export an
  alias (`import Math:my_add as my_add` then `export my_add`) or a whole imported module
  (`export Math`).
- Using a private name from another module is an error that names the module:
  `` `Str:drop_last_empty` is private to module `Str` ``. The same holds for the Prelude: a
  Prelude name that is not exported cannot be used.

The Prelude and the `std` modules export their documented API.

You can also use `import *` to import everything into the current namespace:

```
module Main |=

import * utils/mod.iota

let x
    : Int
    = Math:my_add 2 2
;
```

This is generally not recommended for general imports, only for things like preludes.

## Error Handling

In iota, you can handle errors using the `Either` and `Maybe` types.

```iota
# Right is typically the expected value, and Left is an error.
let Either : (a : Type) -> (b : Type) -> Type
    = Left + Right
& Left : a -> Either a b
& Right : b -> Either a b
;

let Maybe : (a : Type) -> Type
    = Val + Nil
& Val : a -> Maybe a
& Nil : Maybe a
;
```

You can use match statements or other methods to safely handle errors.
There are methods to convert an `Either` into an `Maybe` and vice versa.

```iota
let get_right : [a : Type] -> [b : Type] -> Either a b -> Maybe b
    = @?
        Either:Right x -> Maybe:Val x ;
        Either:Left _  -> Maybe:Nil   ;
    ;
;

let map_nil : [a : Type] -> [b : Type] -> a -> Maybe b -> Either a b
    = @?
        _, Maybe:Val x -> Either:Right x ;
        d, Maybe:Nil   -> Either:Left d  ;
    ;
;
```

## Monads

A monad in x is a monoid in the category of endofunctors in x. What's the problem?
In Iota, monads sit at the top of a small hierarchy. Each class implies the one before it, so
`bind` can use `apply` and `map` without extra constraints:

```iota
class Functor f |=
    let map : [a : Type] -> [b : Type] -> (a -> b) -> f a -> f b;
;

class Applicative (f : Functor) |=
    let pure : [a : Type] -> a -> f a;
    let apply : [a : Type] -> [b : Type] -> f (a -> b) -> f a -> f b;
;

class Monad (m : Applicative) |=
    let bind : [a : Type] -> [b : Type] -> (a -> m b) -> m a -> m b;
;
```

`return` is `pure` (a plain function now, not a method), and `then`, `flat_map`, `lift2`,
`lift3`, `ap_left`, `ap_right`, `void`, `when` and `unless` work for any of them.

`Foldable` is a container you can fold (`foldr` and `foldl` are its methods), and gives `sum`,
`product`, `any`, `all`, `elem`, `find`, `len`, `is_empty`, `to_list`, `maximum`, `minimum`,
`count_if`, `fold_map`, `fold` and `for_each` for free. `Traversable` adds `traverse`
(`sequence` and `map_m` follow): map each element to an action and collect the results in the
same shape. `List`, `Maybe` and `Either e` are all of these; `IO` is a `Monad`.
`Semigroup` (`combine`) and `Monoid` (`neutral`) are what `fold_map` and `fold` combine with.

Here is an example with `Maybe`, which implements the monad class.

```iota
let half
    : Int -> Maybe Int
    = fork even (Maybe:Val ~ flip div 2) (const Maybe:Nil)
& even
    : Int -> Bool
    = eq 0 ~ flip mod 2
;
# halves the value if it is even, otherwise returns 'Nil'

let res1
    : Maybe Int
    = return 20 > bind half > bind half
;
# The value gets passed through 'half' twice and we get 'Val 5'

let res2
    : Maybe Int
    = return 21 > bind half > bind half
;
# the first call of half fails and returns 'Nil' which is propagated. The second 'half' is never evaluated.

let res3
    : Maybe Int
    = return 22 > bind half > bind half
;
# the first call succeeds and returns 'Val 11' but the second fails, returning 'Nil'.
```

Because `Maybe` implements the `Monad` class, we can use `bind` on it.
Bind allows you to chain operations without losing the monadic context.

## Input, Output and Files

Everything that touches the outside world is an `IO` action: building one does nothing, and the
program runs the ones that `main` is made of. Chain them with `bind` and `then` (see [Monads](#monads)).

### The entry point and exit codes

`main` can have any of these types:

| `main : ...`             | what it means                                   |
| ------------------------ | ----------------------------------------------- |
| `IO Unit`                | run it; the exit status is 0                    |
| `IO Int`                 | run it; the `Int` it returns is the exit status |
| `List String -> IO Unit` | the same, given the command line arguments      |
| `List String -> IO Int`  | the same, and the exit status                   |

```iota
let main
    : List String -> IO Int
    = @ argv ->
        println (concat "got " (concat (show (len argv)) " arguments")) > then
        (return (len argv))
    ;
;
```

The arguments exclude the program name. `iota prog.iota --run -- a b` passes `a` and `b`; a compiled
program just takes them from its command line. The exit status is whatever the OS makes of the
`Int` (it keeps the low 8 bits). `exit : Int -> IO Unit` ends the program in the middle instead,
flushing output first.

### Files

```iota
read_file     : String -> IO (Either IOError String)
write_file    : String -> String -> IO (Either IOError Unit)     # replaces the contents
append_file   : String -> String -> IO (Either IOError Unit)
file_exists   : String -> IO Bool                                # a file, a directory, anything
```

`is_file` and `is_dir` are the narrower tests. Text is UTF-8 (malformed bytes read as U+FFFD).
`read_file_bytes`, `write_file_bytes` and `append_file_bytes` treat each `Char` as one byte
(0 to 255), for binary data. They are `IO` because reading a file gives a different answer each time
the disk changes, so they must run when and only when the program reaches them.

Failures are a `Left` holding an `IOError`: `NotFound`, `PermissionDenied`, `AlreadyExists`,
`IsADirectory`, `NotADirectory`, `DirectoryNotEmpty`, `InvalidInput`, `UnexpectedEof` or
`OtherError`, each carrying the system's message; `show` gives readable text.

```iota
let copy
    : String -> String -> IO (Either IOError Unit)
    = @ from, to -> io_and_then (@ text -> write_file to text ;) (read_file from) ;
;
```

`io_and_then f action` runs `f` on the success value of `action` and stops at the first error.

### Standard streams and the environment

```iota
read_line    : IO (Maybe String)       # Nil at the end of the input (unlike `getln`, which gives "")
read_stdin   : IO String               # everything that is left
eputstr, eputstrln : String -> IO Unit          # standard error, like putstr / putstrln
eprint, eprintln : Showable a => a -> IO Unit    # standard error, like print / println
flush        : IO Unit                 # `print` is buffered; input and sleeping flush it for you
get_env      : String -> IO (Maybe String)
args         : IO (List String)        # the same list `main` can receive
```

### Characters and numbers

The conversions the standard library is built on are in the prelude: `ord : Char -> Int`,
`chr : Int -> Char`, `int_to_float`, `float_to_int` (truncates, saturates), the bit operations
`bit_and`, `bit_or`, `bit_xor`, `bit_not`, `shift_left`, `shift_right` (zero filling),
`shift_right_arith`, `float_repr` (the shortest text that reads back as exactly the same `Float`;
`show` keeps only 6 digits) and `unit : Unit`. `Hashable` (`hash : a -> Int`) is the class
`HashMap` and `HashSet` use; give your own types an instance next to their `Eqable` one.

String and character literals accept `\n \t \r \0 \e \a \\ \' \"`, `\xHH` and `\u{H...}`, so
`"\e[31m"` is the ANSI escape for red text.

## Foreign Functions

`extern "library" "symbol"` declares an Iota binding that is implemented by a C function:

```iota
module Main |=

import std/ffi.iota

extern "c" "abs"
let c_abs : FFI:Int32 -> IO FFI:Int32 = _;

extern "m" "cbrt"
let cube_root : FFI:Float64 -> IO FFI:Float64 = _;

let main : IO Unit = bind println (c_abs (sub 0 5)) ;
```

The result is always `IO t`, because the compiler cannot know what C code does. A function
without arguments is just `IO t`.

| Iota                                               | C                                         |
| -------------------------------------------------- | ----------------------------------------- |
| `Int`, `FFI:Int32`                                 | `int32_t`                                 |
| `FFI:Int8`, `FFI:UInt8`, `FFI:Int16`, `FFI:UInt16` | `int8_t` ... `uint16_t`                   |
| `FFI:UInt32`                                       | `uint32_t`                                |
| `FFI:Int64`, `FFI:UInt64` (`high * low`)           | `int64_t`, `uint64_t`                     |
| `Float`, `FFI:Float64`                             | `double`                                  |
| `FFI:Float32`                                      | `float`                                   |
| `Bool`                                             | `bool`                                    |
| a type with only nullary constructors              | `int32_t`: 0, 1, ... in declaration order |
| `String`                                           | `const char *` (UTF-8)                    |
| `a * b * c`                                        | `struct { A a; B b; C c; }` by value      |
| `Ptr a`                                            | `A *`                                     |
| `IO Unit` (result)                                 | `void`                                    |

The fixed-width names come from `import std/ffi.iota` and are written `FFI:Int32`, `FFI:Float64`,
and so on. To Iota they are plain aliases of `Int`, `Float` and `Int * Int`. C's own `int`, `long`, `size_t` and so on are stupid and differ between
platforms for some reason, so pick the type with the width the header really means on your target.

- **Structs** are tuples in field order. A parenthesised pair is a nested struct,
  `(FFI:Float32 * FFI:Float32) * FFI:Float32`; one in the _last_ position is merged into the outer struct,
  because `a * (b * c)` and `a * b * c` are the same type. Arrays, unions and packed structs
  are not supported.
- **Strings** passed to C are temporary copies, freed when the call returns, so C must not keep
  the pointer or write through it. A NUL character ends the string. A returned string is copied
  and the original is not freed; returning `NULL` stops the program.

### Pointers and handles

`Ptr a`, from `std/ffi.iota`, is a C pointer. `let Name : Type = _;` declares an opaque type
with no values, for what C keeps to itself, so that handles of different kinds cannot be mixed
up:

```iota
module Main |=

import std/ffi.iota

let File : Type = _;

extern "c" "fopen"
let fopen : String -> String -> IO (Ptr File) = _;
extern "c" "fputs"
let fputs : String -> Ptr File -> IO FFI:Int32 = _;
extern "c" "fclose"
let fclose : Ptr File -> IO FFI:Int32 = _;

let write : Ptr File -> IO Unit
    = @ file -> cond (FFI:is_null file)
        (println "cannot open the file")
        (fputs "hello\n" file > then (fclose file > then (return unit))) ;
;

let main : IO Unit = bind write (fopen "/tmp/hello.txt" "w") ;
```

The compiler reads, writes and allocates memory itself when the library name is `"iota"`. The
size and layout are C's, for any type in the table above, structs included:

| Symbol      | Declare it as                | Does                                                     |
| ----------- | ---------------------------- | -------------------------------------------------------- |
| `"alloc"`   | `Int -> IO (Ptr t)`          | zeroed memory for that many `t`; release with `FFI:free` |
| `"load"`    | `Ptr t -> IO t`              | read                                                     |
| `"store"`   | `Ptr t -> t -> IO Unit`      | write                                                    |
| `"offset"`  | `Ptr t -> Int -> IO (Ptr t)` | the address that many elements further on                |
| `"string"`  | `Ptr a -> IO String`         | copy NUL-terminated UTF-8 (`FFI:from_cstring`)           |
| `"cstring"` | `String -> IO (Ptr a)`       | a copy that C may keep (`FFI:to_cstring`)                |

An out-parameter such as `sqlite3 **` is a `Ptr (Ptr Db)`: allocate one slot, pass it, `load`
the result. `std/ffi.iota` also has `FFI:null`, `FFI:is_null`, `FFI:same`, `FFI:to_maybe`,
`FFI:free`, and `FFI:using` and `FFI:bracket`, which release something after a function has
used it.

**Ownership is yours to track.** Nothing is freed automatically. Using a pointer after it was
freed, or beyond its allocation, is undefined behaviour; only null is detected. Iota's
fixed-width names are aliases, so the type checker does not tell `Ptr FFI:Int8` from `Ptr FFI:Int32`.

A declaration that does not match the real C function is undefined behaviour: the compiler
trusts it. Memory corruption and crashes are the likely results.

### Globals, function pointers and callbacks

A declaration with no arrow and no `IO` is the _address_ of a C variable or function: a
`Ptr t` for a variable, a `FunPtr (a -> IO b)` for a function. Read and write the variable
through the pointer with the memory operations.

```
extern "c" "environ" let environ : Ptr (Ptr FFI:Int8) = _;
extern "c" "abs"     let abs_ptr : FunPtr (FFI:Int32 -> IO FFI:Int32) = _;

extern "iota" "call"
let call_int : FunPtr (FFI:Int32 -> IO FFI:Int32) -> FFI:Int32 -> IO FFI:Int32 = _;    # call_int abs_ptr (sub 0 5)
```

`call` calls a function pointer at the type you declare (it must match the pointer's); a null
one stops the program. To give C an Iota function, declare `callback`, which takes the
function and returns a pointer to a C function that runs it:

```
extern "iota" "callback"
let make_cmp : (Ptr FFI:Int32 -> Ptr FFI:Int32 -> IO FFI:Int32)
            -> IO (FunPtr (Ptr FFI:Int32 -> Ptr FFI:Int32 -> IO FFI:Int32)) = _;
extern "c" "qsort"
let qsort : Ptr FFI:Int32 -> FFI:UInt64 -> FFI:UInt64 -> FunPtr (Ptr FFI:Int32 -> Ptr FFI:Int32 -> IO FFI:Int32) -> IO Unit = _;

# FFI:with_callback make release-after-the-body
FFI:with_callback (make_cmp compare) (@ cmp -> qsort xs (0 * 4) (0 * 4) cmp ;)   # size_t is a FFI:UInt64: high * low
```

An Iota function is never passed to C directly. A callback lives until `FFI:release`, and each
`callback` declaration has room for 32 at once (each is a small C trampoline). A callback can
take integers, floats, enums, `Bool`, pointers, function pointers and structs, and return
`Unit`, an integer of at most 32 bits, a float or an enum; it cannot take a `String` (take a
`Ptr FFI:Int8` and use `FFI:from_cstring`). It must run on the program's own thread.

### Variadic functions

The variadic part of a C function is a `List a` at the end of the parameters, where `a` is a
type whose constructors each carry one C value:

```iota
let Arg : Type
    = AInt + AUInt + AChar + ALong + ADouble + AStr + APtr
& AInt : FFI:Int32 -> Arg
& AUInt : FFI:UInt32 -> Arg
& AChar : Char -> Arg
& ALong : FFI:Int64 -> Arg
& ADouble : FFI:Float64 -> Arg
& AStr : String -> Arg
& APtr : Ptr FFI:Int8 -> Arg
;

extern "c" "printf" let printf : String -> List Arg -> IO FFI:Int32 = _;

printf "%d %c %s %.2f\n" [Arg:AInt 7, Arg:AChar 'x', Arg:AStr "hi", Arg:ADouble 2.5]
```

Integers are passed as 64-bit and floats as `double`, as C's default promotions would, so `%d`
and `%ld` both work; a `Char` is its code point. At most 8 arguments per call, and at least one
fixed parameter before the list. Nothing checks the arguments against the format string.

### Linking

Libraries named by declarations the program uses are linked with `-l<library>` (`"c"` and `"m"`
are always there). `-L DIR` adds a search directory and `--link-arg ARG` passes anything else to
the linker. A shared library outside the system paths also has to be found at run time:

```
iota examples/raylib/hello.iota -L $RAYLIB/lib --link-arg=-Wl,-rpath,$RAYLIB/lib --run
```

The compiler writes a small C wrapper for each used declaration and compiles it with `--cc`,
which takes care of the platform ABI. `--emit llvm` leaves it next to the `.ll` file as
`<name>.ffi.c`; compile and link it along with the module.

## Standard Library

The library lives in `std/` and is embedded in the compiler. Import what you need; nothing is
loaded otherwise:

```iota
import std/str.iota
import std/hashmap.iota

let main : IO Unit = println (Str:to_upper "hello");
```

A module's definitions are called `Module:name` (or `import Module:name as name`). The prelude is
visible everywhere without a qualifier; types and classes from another module are imported or
qualified by that module. A file in your project with the same path takes precedence over the
embedded one.

| Import             | Module    | What it has                                                                                                                                                                                                                                 |
| ------------------ | --------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `std/ffi.iota`     | `FFI`     | fixed-width types, pointers and function pointers for [`extern` declarations](#foreign-functions)                                                                                                                                           |
| `std/str.iota`     | `Str`     | `split`, `split_str`, `lines`, `words`, `join`, `trim`, `replace`, `starts_with`, `ends_with`, `contains`, `find`, `pad_left`/`pad_right`, `to_upper`/`to_lower`, `repeat`, `parse_int`, `parse_float`, and the ASCII character classes     |
| `std/path.iota`    | `Path`    | `join`, `basename`, `dirname`, `extension`, `stem`, `with_extension`, `normalize`, `components`, `is_absolute` (pure string work, POSIX `/` paths)                                                                                          |
| `std/fs.iota`      | `Fs`      | `list_dir`, `create_dir`, `create_dir_all`, `remove`, `rename`, `copy_file`, `current_dir`, `canonicalize`, `file_size`, `modified_time`, `read_lines`, `write_lines`                                                                       |
| `std/sort.iota`    | `Sort`    | stable merge sort: `sort`, `sort_desc`, `sort_by`, `sort_on`, `merge`, `is_sorted`, `dedup`, `sort_unique`                                                                                                                                  |
| `std/search.iota`  | `Search`  | `find`, `find_index`, `any`, `all`, `count`, `contains`, `minimum`/`maximum` (and `_on`), `unique`, `partition`, `last`, `partition_point`                                                                                                  |
| `std/hashmap.iota` | `HashMap` | an immutable hash map: `insert`, `get`, `remove`, `alter`, `fold`, `union`, `filter`, `from_list`, ...                                                                                                                                      |
| `std/hashset.iota` | `HashSet` | an immutable hash set: `insert`, `member`, `union`, `intersection`, `difference`, `is_subset`, ...                                                                                                                                          |
| `std/json.iota`    | `Json`    | `parse`, `stringify`, `pretty`, builders, `get`/`at`/`path`, `as_string`/`as_int`/...                                                                                                                                                       |
| `std/time.iota`    | `Time`    | `now`, `monotonic`, `sleep_ms`, `measure`, dates (`from_unix`, `to_unix`, `format`, `weekday`, ...), `now_local`                                                                                                                            |
| `std/math.iota`    | `Math`    | `sqrt`, `cbrt`, `floor`, `ceil`, `round`, `trunc`, `pow`, `exp`, `ln`, `log2`, `log10`, trigonometry, `hypot`, `lerp`, `pi`, `tau`, `e`, and on `Int`: `gcd`, `lcm`, `ipow`, `mod_pow`, `isqrt`, `factorial`, `binomial`, `is_prime`, `fib` |
| `std/rng.iota`     | `Rng`     | seedable pure generators: `seed`, `from_os`, `int_range`, `float`, `choose`, `shuffle`, `split`                                                                                                                                             |
| `std/process.iota` | `Process` | `run`, `run_with_input`, `shell`, `inherit`, `pid`, `environ`                                                                                                                                                                               |
| `std/ansi.iota`    | `Ansi`    | colors, styles, cursor and screen control as strings; `strip`, `visible_length`                                                                                                                                                             |
| `std/term.iota`    | `Term`    | keypresses without Enter, terminal size, resize events, raw mode                                                                                                                                                                            |

### Hash maps and sets

```iota
import std/hashmap.iota

let ages
    : HashMap String Int
    = HashMap:from_list [("ann" * 31), ("bob" * 27)]
;

# HashMap:get "ann" ages              -> Val 31
# HashMap:insert "cy" 40 ages         -> a new map; `ages` is unchanged
# HashMap:fold (@ n, k, v -> add n v ;) 0 ages
```

Both are persistent: an update returns a new structure sharing almost everything with the old one,
and lookups and updates take O(log n). Keys need `Hashable` and `Eqable`. The iteration order is
deterministic but not specified.

### JSON

```iota
import std/json.iota

# Json:parse "{\"a\": [1, 2.5, null]}"
#   -> Right (Json:JObj [("a", Json:JArr [Json:JNum 1, Json:JNum 2.5, Json:JNull])])
# Json:parse "[1,]"
#   -> Left "unexpected character at offset 3"
```

A document is `Json:JNull`, `Json:JBool Bool`, `Json:JNum Float`, `Json:JStr String`, `Json:JArr (List Json)`, or `Json:JObj (List (String * Json))`.
Objects keep their members in order. The parser is strict (no comments, trailing commas or
leading zeros), reads `\uXXXX` escapes including surrogate pairs, and prints numbers so that they read
back exactly.

### The terminal

```iota
import std/term.iota
import std/ansi.iota

let loop
    : IO Unit
    = bind (@ k ->
        cond (or (eq k (Key:Ch 'q')) (eq k Key:Eof))
            (println "bye")
            (println (Ansi:green (show k)) > then loop)
      ;) Term:read_key
;

let main : IO Unit = Term:with_raw_mode loop ;
```

Always stop on `Eof` too: once the input is closed `read_key` keeps answering `Eof`.

In raw mode a key is delivered as soon as it is pressed, nothing is echoed, and Ctrl-C is the key
`Ctrl 'c'` instead of a signal (handle it or the program cannot be stopped from the keyboard).
The terminal is put back when the program ends, however it ends: normally, through `exit`,
after a crash, or when killed by `SIGTERM`, `SIGHUP` or `SIGINT`.

Keys are `Ch c`, `Ctrl c`, `FKey n`, `Enter`, `Tab`, `Backspace`, `Escape`, `ArrowUp`/`Down`/`Left`/`Right`,
`Home`, `End`, `Insert`, `Delete`, `PageUp`, `PageDown`, and the pseudo-keys `Resize` (the window
changed size: ask `Term:size`), `Timeout` and `Eof`. `read_key_timeout ms` gives up after a while,
which is how you animate. When input is a pipe or a file instead of a terminal every byte is a key,
so interactive programs can be tested with `printf 'jjq' | ./prog`.

### Notes on modules

- A module's own definitions are visible without a qualifier only inside that module; the
  Prelude is the only thing visible everywhere. (A library can therefore define its own `filter`
  without changing what `filter` means in your program.) Instance bodies are checked outside their
  module, so they refer to its helpers as `Module:name`.
- Files are loaded dependencies first, so a type defined in an imported file can be used in the
  importing file's signatures. Type names are module-scoped `let` values, and constructors are
  scoped under their type: `Json:JNull`, `Key:Enter`. A module can also qualify a type:
  `Module:Type:Ctor`.
- A data type has at least one constructor. A one-constructor type is still a distinct,
  matchable type: `let Box : Type = Mk & Mk : Int -> Box;`. Use an opaque type
  (`let T : Type = _;`) when you need a type with no constructors.
- Import paths may contain `/`: `import std/str.iota`, `import utils/math.iota`.

## Examples

Example programs are found in `examples/`.

## FAQ

1. What makes Iota different from other functional programming languages?
      - It's worse.
2. Why does Iota avoid value-level infix operators?
      - I don't like them.
3. Do I need to understand combinatory logic to use Iota?
      - Maybe.
4. How does Iota's dependent type system work?
      - Only God knows at this point.
5. What is the difference between implicit, erased, and linear arguments?
      - They do different things.
6. Can Iota interoperate with C libraries?
      - If I didn't fuck up, yes.
7. Can I use Iota for practical application and systems development?
      - Absolutely terrible idea.
8. Where can I find examples and learn more about the standard library?
      - Are you blind? It's right there you idiot.
9. Is it any good?
      - No.

These questions are answered to the best of my ability. Some answers may become outdated as Iota develops. Some may simply be wrong.
