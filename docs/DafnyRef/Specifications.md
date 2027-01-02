# 7. Specifications {#sec-specifications}

Specifications describe logical properties of Dafny methods, functions,
lambdas, iterators and loops. They specify preconditions, postconditions,
invariants, what memory locations may be read or modified, and
termination information by means of _specification clauses_.
For each kind of specification, zero or more specification
clauses (of the type accepted for that type of specification)
may be given, in any order.

We document specifications at these levels:

- At the lowest level are the various kinds of specification clauses,
  e.g., a ``RequiresClause``.
- Next are the specifications for entities that need them,
  e.g., a ``MethodSpec``, which typically consist of a sequence of
  specification clauses.
- At the top level are the entity declarations that include
  the specifications, e.g., ``MethodDecl``.

This section documents the first two of these in a bottom-up manner.
We first document the clauses and then the specifications
that use them.

Specification clauses typically appear in a sequence. They all begin with a 
keyword and do not end with semicolons.

## 7.1. Specification Clauses {#sec-specification-clauses}


Within expressions in specification clauses, you can use
[specification expressions](#sec-list-of-specification-expressions) along with any [other expressions](#sec-expressions) you need.

### 7.1.1. Requires Clause ([grammar](#g-requires-clause)) {#sec-requires-clause}

Examples:
<!-- %check-resolve -->
```dafny
method m(i: int)
  requires true
  requires i > 0
  requires L: 0 < i < 10
```

The `requires` clauses specify preconditions for methods,
functions, lambda expressions and iterators. Dafny checks
that the preconditions are met at all call sites. The
callee may then assume the preconditions hold on entry.

If no `requires` clause is specified, then a default implicit
clause `requires true` is used.

If more than one `requires` clause is given, then the
precondition is the conjunction of all of the expressions
from all of the `requires` clauses, with a collected list
of all the given Attributes. The order of conjunctions
(and hence the order of `requires` clauses with respect to each other)
can be important: earlier conjuncts can set conditions that
establish that later conjuncts are well-defined.

The attributes recognized for requires clauses are discussed in [Section 11.4](#sec-verification-attributes-on-assertions).

A requires clause can have [custom error and success messages](#sec-error-attribute).

### 7.1.2. Ensures Clause ([grammar](#g-ensures-clause)) {#sec-ensures-clause}

Examples:
<!-- %check-resolve -->
```dafny
method {:axiom} m(i: int) returns (r: int)
  ensures r > 0
```

An `ensures` clause specifies the post condition for a
method, function or iterator.

If no `ensures` clause is specified, then a default implicit
clause `ensures true` is used.

If more than one `ensures` clause is given, then the
postcondition is the conjunction of all of the expressions
from all of the `ensures` clauses, with a
collected list of all the given Attributes.
The order of conjunctions
(and hence the order of `ensures` clauses with respect to each other)
can be important: earlier conjuncts can set conditions that
establish that later conjuncts are well-defined.

The attributes recognized for ensures clauses are discussed in [Section 11.4](#sec-verification-attributes-on-assertions).

An ensures clause can have [custom error and success messages](#sec-error-attribute).

### 7.1.3. Decreases Clause ([grammar](#g-decreases-clause)) {#sec-decreases-clause}

Examples:
<!-- %check-resolve -->
```dafny
method m(i: int, j: int) returns (r: int)
  decreases i, j
method n(i: int) returns (r: int)
  decreases *
```
Decreases clauses are used to prove termination in the
presence of recursion. If more than one `decreases` clause is given
it is as if a single `decreases` clause had been given with the
collected list of arguments and a collected list of Attributes. That is,

<!-- %no-check -->
```dafny
decreases A, B
decreases C, D
```

is equivalent to

<!-- %no-check -->
```dafny
decreases A, B, C, D
```
Note that changing the order of multiple `decreases` clauses will change
the order of the expressions within the equivalent single `decreases`
clause, and will therefore have different semantics.

Loops and compiled methods (but not functions and not ghost methods,
including lemmas) can be specified to be possibly non-terminating.
This is done by declaring the method or loop with `decreases *`, which
causes the proof of termination to be skipped. If a `*` is present
in a `decreases` clause, no other expressions are allowed in the
`decreases` clause. A method that contains a possibly non-terminating
loop or a call to a possibly non-terminating method must itself be
declared as possibly non-terminating.

Termination metrics in Dafny, which are declared by `decreases` clauses,
are lexicographic tuples of expressions. At each recursive (or mutually
recursive) call to a function or method, Dafny checks that the effective
`decreases` clause of the callee is strictly smaller than the effective
`decreases` clause of the caller.

A `decreases` clause is not allowed to call the function, method or lemma that it belongs
to, or one that is mutually recursive with it. This includes calls in the proof of an
`assert ... by` in the clause.

 What does "strictly smaller" mean? Dafny provides a built-in
 well-founded order for every type and, in some cases, between types. For
 example, the Boolean `false` is strictly smaller than `true`, the
 integer `78` is strictly smaller than `102`, the set `{2,5}` is strictly
 smaller than (because it is a proper subset of) the set `{2,3,5}`, and for `s` of type `seq<Color>` where
 `Color` is some inductive datatype, the color `s[0]` is strictly less than
 `s` (provided `s` is nonempty).

What does "effective decreases clause" mean? Dafny always appends a
"top" element to the lexicographic tuple given by the user. This top
element cannot be syntactically denoted in a Dafny program and it never
occurs as a run-time value either. Rather, it is a fictitious value,
which here we will denote $\top$, such that each value that can ever occur
in a Dafny program is strictly less than $\top$. Dafny sometimes also
prepends expressions to the lexicographic tuple given by the user. The
effective decreases clause is any such prefix, followed by the
user-provided decreases clause, followed by $\top$. We said "user-provided
decreases clause", but if the user completely omits a `decreases` clause,
then Dafny will usually make a guess at one, in which case the effective
decreases clause is any prefix followed by the guess followed by $\top$.

Here is a simple but interesting example: the Fibonacci function.

<!-- %check-verify -->
```dafny
function Fib(n: nat) : nat
{
  if n < 2 then n else Fib(n-2) + Fib(n-1)
}
```

In this example, Dafny supplies a `decreases n` clause.

Let's take a look at the kind of example where a mysterious-looking
decreases clause like "Rank, 0" is useful.

Consider two mutually recursive methods, `A` and `B`:
<!-- %check-verify Specifications.1.expect -->
```dafny
method A(x: nat)
{
  B(x);
}

method B(x: nat)
{
  if x != 0 { A(x-1); }
}
```

To prove termination of `A` and `B`, Dafny needs to have effective
decreases clauses for A and B such that:

* the measure for the callee `B(x)` is strictly smaller than the measure
  for the caller `A(x)`, and

* the measure for the callee `A(x-1)` is strictly smaller than the measure
  for the caller `B(x)`.

Satisfying the second of these conditions is easy, but what about the
first? Note, for example, that declaring both `A` and `B` with "decreases x"
does not work, because that won't prove a strict decrease for the call
from `A(x)` to `B(x)`.

Here's one possibility:
<!-- %check-verify -->
```dafny
method A(x: nat)
  decreases x, 1
{
  B(x);
}

method B(x: nat)
  decreases x, 0
{
  if x != 0 { A(x-1); }
}
```

For the call from `A(x)` to `B(x)`, the lexicographic tuple `"x, 0"` is
strictly smaller than `"x, 1"`, and for the call from `B(x)` to `A(x-1)`, the
lexicographic tuple `"x-1, 1"` is strictly smaller than `"x, 0"`.

 Two things to note: First, the choice of "0" and "1" as the second
 components of these lexicographic tuples is rather arbitrary. It could
 just as well have been "false" and "true", respectively, or the sets
 `{2,5}` and `{2,3,5}`. Second, the keyword `decreases` often gives rise to
 an intuitive English reading of the declaration. For example, you might
 say that the recursive calls in the definition of the familiar Fibonacci
 function `Fib(n)` "decreases n". But when the lexicographic tuple contains
 constants, the English reading of the declaration becomes mysterious and
 may give rise to questions like "how can you decrease the constant 0?".
 The keyword is just that---a keyword. It says "here comes a list of
 expressions that make up the lexicographic tuple we want to use for the
 termination measure". What is important is that one effective decreases
 clause is compared against another one, and it certainly makes sense to
 compare something to a constant (and to compare one constant to
 another).

 We can simplify things a little bit by remembering that Dafny appends
 $\top$ to the user-supplied decreases clause. For the A-and-B example,
 this lets us drop the constant from the `decreases` clause of A:

<!-- %check-verify -->
```dafny
method A(x: nat)
   decreases x
{
  B(x);
}

method B(x: nat)
  decreases x, 0
{
  if x != 0 { A(x-1); }
}
```

The effective decreases clause of `A` is $(x, \top)$ and the effective
decreases clause of `B` is $(x, 0, \top)$. These tuples still satisfy the two
conditions $(x, 0, \top) < (x, \top)$ and $(x-1, \top) < (x, 0, \top)$. And
as before, the constant "0" is arbitrary; anything less than $\top$ (which
is any Dafny expression) would work.

Let's take a look at one more example that better illustrates the utility
of $\top$. Consider again two mutually recursive methods, call them `Outer`
and `Inner`, representing the recursive counterparts of what iteratively
might be two nested loops:
<!-- %check-verify -->
```dafny
method Outer(x: nat)
{
  // set y to an arbitrary non-negative integer
  var y :| 0 <= y;
  Inner(x, y);
}

method Inner(x: nat, y: nat)
{
  if y != 0 {
    Inner(x, y-1);
  } else if x != 0 {
    Outer(x-1);
  }
}
```
The body of `Outer` uses an assign-such-that statement to represent some
computation that takes place before `Inner` is called. It sets "y" to some
arbitrary non-negative value. In a more concrete example, `Inner` would do
some work for each "y" and then continue as `Outer` on the next smaller
"x".

Using a `decreases` clause $(x, y)$ for `Inner` seems natural, but if
we don't have any bound on the size of the $y$ computed by `Outer`,
there is no expression we can write in the `decreases` clause of `Outer`
that is sure to lead to a strictly smaller value for $y$ when `Inner`
is called. $\top$ to the rescue. If we arrange for the effective
decreases clause of `Outer` to be $(x, \top)$ and the effective decreases
clause for `Inner` to be $(x, y, \top)$, then we can show the strict
decreases as required. Since $\top$ is implicitly appended, the two
decreases clauses declared in the program text can be:
<!-- %check-verify -->
```dafny
method Outer(x: nat)
  decreases x
{
  // set y to an arbitrary non-negative integer
  var y :| 0 <= y;
  Inner(x, y);
}

method Inner(x: nat, y: nat)
  decreases x,y
{
  if y != 0 {
    Inner(x, y-1);
  } else if x != 0 {
    Outer(x-1);
  }
}
```
Moreover, remember that if a function or method has no user-declared
`decreases` clause, Dafny will make a guess. The guess is (usually)
the list of arguments of the function/method, in the order given. This is
exactly the decreases clauses needed here. Thus, Dafny successfully
verifies the program without any explicit `decreases` clauses:
<!-- %check-verify -->
```dafny
method Outer(x: nat)
{
  var y :| 0 <= y;
  Inner(x, y);
}

method Inner(x: nat, y: nat)
{
  if y != 0 {
    Inner(x, y-1);
  } else if x != 0 {
    Outer(x-1);
  }
}
```
The ingredients are simple, but the end result may seem like magic. 
For many users, however, there may be no magic at all 
-- the end result may be so natural that the user never even has to 
be bothered to think about that there was a need to prove 
termination in the first place.

Dafny also prepends two expressions to the user-specified (or guessed) tuple of expressions
in the decreases clause. The first expression is the ordering of
the module containing the decreases clause in the dependence-ordering of 
modules. That is, a module that neither imports or defines (as submodules) any other modules 
has the lowest value in the order and every other module has a value that is higher than
that of any module it defines or imports. As a module cannot call a method in a
module that it does not depend on, this is an effective first component to the
overall decreases tuple.

The second prepended expression represents the position
of the method in the call graph within a module. Dafny analyzes the call-graph of the 
module, grouping all methods into mutually-recursive groups.
Any method that calls nothing else is at the lowest level (say level 0).
Absent recursion, every method has a level value strictly greater than any method it calls.
Methods that are mutually recursive are at the same level and they are above
the level of anything else they call. With this level value prepended to 
the decreases clause, the decreases tuple automatically decreases on any
calls in a non-recursive context.

Though Dafny fixes a well-founded order that it uses when checking
termination, Dafny does not normally surface this ordering directly in
expressions. However, it is possible to write such ordering constraints
using [`decreases to` expressions](#sec-termination-ordering-expressions).

The component order has a strict relation `s` and a compatible weak nonincrease
relation `w`. Strict tuple comparison is computed right to left as
`L_i = s_i || (w_i && L_(i+1))`, ending with `false`; weak tuple comparison
uses the same recurrence ending with `true`. Tuples are padded with TOP before
comparison. Thus only an actual strict component decrease permits an arbitrary
increase in the remaining suffix. A weak component decrease still requires the
suffix comparison to hold.

For integers, `s(x,y)` is `0 <= y && x < y`; for reals it is
`0.0 <= y && x <= y - 1.0`, where `x` is the new value and `y` the old value.
In either case `w(x,y)` is equality, or `0 <= y && x <= y`. A decrease may
end at a negative value, but cannot continue decreasing from that value.
A fractional real decrease can accompany progress in a later component, or an
unchanged suffix in a weak comparison. Sequences and inductive datatypes use
one common natural structural-rank order for both relations, including when
the two components have different representations.

The hidden `--legacy-decreases-order` switch restores the previous, unsound
comparison for migration and comparison only. It applies to ordinary and modular
checks; the hidden `--modular-termination` remains a migration aid for unchecked legacy markers. The repair is described in
https://github.com/erniecohen/dafny/issues/264.

#### 7.1.3.1. Well-founded orders: `decreases e by O` (experimental) {#sec-decreases-by}

With the option `--decreases-orders` (off by default), a component of the
`decreases` clause of a function, method or loop may name the well-founded order
that compares it: `decreases e by O`. The option needs `--type-system-refresh`
and `--general-traits=datatype` (or `full`), and loads the standard library's
module `Std.Termination.Orders`. `O` must have exactly its trait type
`Std.Termination.Orders.Wfo<T>`, and `e` must have exactly the type `T`. A value
of `Wfo<T>` has a relation `gt(x, y)` (`x` is greater than `y`) and a member
`aha` whose postcondition proves `gt` well-founded: every infinite sequence `c`
of values of `T` has an `n` with `!gt(c(n), c(n + 1))`. For the component, the
strict relation is `O.gt(old, new)`, where `old` is the value of `e` for the
caller (or at the start of the loop iteration) and `new` is its value for the
callee (or at the end of the iteration), and the weak relation is equality. The
component then takes part in the tuple comparison above like any other.

`O` must be closed: it may not mention local variables, parameters, `this` or
the heap, so that caller and callee see the same order. A call between two
callables compares a component by an order only if both clauses give that
component the same order. A callable with a component `e by O` is treated as
calling `Wfo.gt` and `Wfo.aha`, as a function is treated as calling what its
`requires` clauses call. Those implied calls have no arguments that could
decrease, so the callable must not be mutually recursive with `gt`, `aha` or
any override of them. A component with an order is not allowed in the
`decreases` clause of an iterator, or with `--legacy-decreases-order`.

To build an order, prove the relation well-founded and pass it to
`Std.Termination.Orders.Of`, whose postcondition says that the order's `gt` is
the relation:

<!-- %check-verify %options --standard-libraries --type-system-refresh --general-traits=datatype --decreases-orders -->
```dafny
import opened Std.Termination.Orders

ghost predicate Up(x: nat, y: nat) { x < y <= 100 }

lemma UpWellFounded() ensures wellFounded<nat>(Up) {
  forall c: Chain<nat> ensures stops<nat>(Up, c) {
    if forall n: nat :: Up(c(n), c(n + 1)) {
      Climbs(c, 101);
      assert Up(c(101), c(102));
    }
  }
}

lemma Climbs(c: Chain<nat>, n: nat)
  requires forall k: nat :: Up(c(k), c(k + 1))
  ensures c(n) >= n
{
  if n > 0 { Climbs(c, n - 1); }
}

ghost function UpOrder(): Wfo<nat> { UpWellFounded(); Of(Up) }

function CountUp(i: nat): nat
  requires i <= 100
  decreases i by UpOrder()
{
  if i == 100 then 0 else 1 + CountUp(i + 1)
}
```

A datatype of another module may also implement `Wfo<T>` itself, giving `gt`
and proving `aha`. Like any type that extends a trait of another module, it
must then be marked `{:AssumeCrossModuleTermination}`, which `dafny audit`
reports as an assumption.

Under `--modular-termination`, a component `e by O` may also appear in a
`decreases {:global}` or `decreases {:callback g}` bound ([global
bounds](#sec-global-decreases)). Such a bound compares components by `O` as an
ordinary clause does. That option does not load the bundled standard library,
but it does load the orders library, and that library is verified together with
the program that uses it rather than trusted. The bound must not reach open
dispatch, and that includes the code of `O`:

* An order used in the bounds of another module must be built by a function
  marked `{:termination_closed}`, such as
  `ghost function {:termination_closed} UpOrder(): Wfo<nat>`. The library's `Of`,
  `WfoOf`, `wellFounded` and `stops` count as applications of the relations and
  chains that they are given.
* The well-foundedness proof must bind each chain with a quantifier, as in
  `forall c: Chain<nat> ensures ...` or
  `ensures forall c: Chain<nat> :: ...`, not take it as a lemma parameter. This
  is the _binder rule_ described with global bounds. The example above passes
  `c` to `Climbs` as a parameter, so under `--modular-termination` its `Climbs`
  would instead state `ensures forall c: Chain<nat> :: (forall k: nat ::
  Up(c(k), c(k + 1))) ==> c(n) >= n`.
* A checked user implementation of `Wfo.aha` may apply its total chain
  parameter directly. For the implied well-foundedness dependency of a bound,
  that parameter is a logical input, ranging over all total chains. The body
  and postcondition of `aha` are still verified, and its calls to other code
  are still analyzed. Passing the chain to an ordinary helper that applies its
  parameter remains unknown code; a helper can instead quantify over chains.
  Unchecked implementations do not receive this logical-chain summary.
* An ordinary call of `aha(c)` also accounts for the code of the actual `c`.
  Under a global bound, `c` must be a lambda, known closed code, or a logical
  quantifier binder. A callback bound is not transferred through this call.
  A witness selected as a function value is conservatively unknown code.

**Reusable constructions.** `Std.Termination.Orders` also provides
`LexicographicOf(r, bound)`, `PointwiseOf(r)`, `ProductOf(r, s)` and
`InverseImageOf(r, f)`. Each requires proved well-foundedness of its base relations.
Lexicographic comparison orders sequences whose lengths are at most `bound`, with proper
prefixes smaller; a strict leading decrease allows the remaining tail to reset.
Pointwise comparison orders equal-length finite sequences coordinate by coordinate,
requiring at least one strict step. Product comparison does the same for a pair.
Inverse image compares `f(x)` with `f(y)`; `f` is total and need not be injective.
The corresponding `*Gt` predicates and proved `*WellFounded` lemmas are available separately.
All four constructions support modular bounds.

With `--decreases-orders` and the modular termination rules enabled, a static ghost function
or lemma marked `{:termination_closed}` can receive a checked application summary. Its
function-valued parameters may be applied directly or forwarded to `Of`, `wellFounded`,
`stops` or another summarized helper. The check includes specifications, measures and defaults.
A local alias or lambda may be consumed immediately in those positions. A function parameter
cannot escape in a datatype, returned function or captured closure, or be passed to a helper
without a summary. Hidden function fields and unknown returned functions are conservative
failures. Summaries propagate from checked helpers to their callers to a least fixpoint;
a mutually recursive group cannot justify itself. Direct self recursion preserves exactly
the function parameters and must terminate by an ordinary decreases clause.
A refinement may retain a summary established by its base, but cannot weaken an inherited
unconditional closed contract into an argument-dependent summary.

At a summarized call, Dafny checks the effects of the actual function arguments in the
caller's context. A summary therefore does not make an unknown or dispatched actual argument
closed. For example, a checked `Forward(r) { Of(r) }` can construct an order used in modular
bounds when the relation supplied to `Forward` is itself closed. The existing intrinsic
summaries of the orders library remain available.

**The multiset order.** `Std.Termination.Orders.MultisetOf(r)` is the multiset
order over a relation `r` proved `wellFounded`, in the form of Huet and Oppen
that VeriFast uses for its bags of call permission levels.
`MultisetGe(r, M, N)` (`M` is at least `N`) holds when each element of `N - M`
is below some element of `M - N`, where `-` is multiset difference, and
`MultisetGt(r, M, N)` (`M` is above `N`) when also `M != N`. So one element may
be exchanged for any finite number of smaller ones. The library proves this
order well-founded; nothing about it is assumed. `MultisetRel(r)` is the order
as a relation, so multiset orders nest (`MultisetOf(MultisetRel(r))` orders
multisets of multisets). Lemmas prove the usual steps: `MultisetReplaceOne`
(an element of a multiset replaced by finitely many below it),
`MultisetReplaceLower`, `MultisetReplaceByLower`, `MultisetAddOne`,
`MultisetDrop`, `MultisetSub`, `MultisetGeAdd`, `MultisetGeUnion` and
`MultisetGeCons`. When `r` is also transitive, `MultisetGeTransitive`,
`MultisetGtGe`, `MultisetGeGt` and `MultisetTransitive` show that the order is
transitive and that `>=` followed by `>`, in either order, gives `>`. Those
lemmas that need `r` to be irreflexive or transitive require
`wellFounded(r)` or `Transitive(r)`:

<!-- %check-verify %options --standard-libraries --type-system-refresh --general-traits=datatype --decreases-orders -->
```dafny
import opened Std.Termination.Orders

ghost predicate Gt(x: nat, y: nat) { x > y }

lemma GtWellFounded() ensures wellFounded<nat>(Gt) {
  forall c: Chain<nat> ensures stops<nat>(Gt, c) {
    if forall n: nat :: Gt(c(n), c(n + 1)) {
      Descends(c(0) + 1);
    }
  }
}

lemma Descends(n: nat)
  ensures forall c: Chain<nat> :: (forall k: nat :: Gt(c(k), c(k + 1))) ==> c(n) + n <= c(0)
{
  if n > 0 {
    Descends(n - 1);
    forall c: Chain<nat> | forall k: nat :: Gt(c(k), c(k + 1)) ensures c(n) + n <= c(0) {
      assert Gt(c(n - 1), c(n));
    }
  }
}

ghost function Bags(): Wfo<multiset<nat>> { GtWellFounded(); MultisetOf(Gt) }

// One permission at level L is exchanged for two at level L - 1
function Spend(bag: multiset<nat>, L: nat): nat
  requires L in bag
  decreases bag by Bags()
{
  if L == 0 then 0 else
    var next := bag - multiset{L} + multiset{L - 1, L - 1};
    GtWellFounded();
    MultisetReplaceOne<nat>(Gt, bag, L, multiset{L - 1, L - 1});
    1 + Spend(next, L - 1)
}
```

Under `--modular-termination`, `MultisetOf`, `MultisetRel`, `MultisetGe`,
`MultisetGt` and `Transitive`, and calls of the lemmas, count as applications of
the relation they are given, as `Of` does. The relation must itself be known code,
such as a function marked `{:termination_closed}` when another module uses it.

The design is described in https://github.com/erniecohen/dafny/issues/245.

#### 7.1.3.2. Global bounds: `decreases {:global}` (experimental) {#sec-global-decreases}

The module and call-graph components that Dafny prepends to a decreases tuple order only
the calls that some module can see.  A call to a bodyless member of a trait is dispatched
to whichever implementation the receiver has, and an implementation may live in a module
that the trait's module does not import.  Dafny therefore lets a type extend a trait of
another module only if the trait is marked `{:termination false}` or the type
`@AssumeCrossModuleTermination`; calls through such a trait are not checked for
termination, and a program can recurse through them forever and still verify.

Dafny checks these calls.  A method or function may declare a _global bound_:

<!-- %no-check -->
```dafny
trait {:termination false} T {
  function F(other: T, n: nat): int
    decreases {:global} n
}
```

A global bound is a list of expressions, compared as a decreases tuple is, but it is kept
apart from the ordinary decreases clause: Dafny prepends nothing to it, and the two are
not concatenated.  A member has at most one `decreases {:global}` clause.  An override
that declares none inherits its parent's; one that declares its own must give a bound no
greater than its parent's, as an override's ordinary decreases clause must.

Any trait may be extended from any module, with no `{:termination false}`
or `@AssumeCrossModuleTermination`. What an implementation may do depends on whether the member
it implements declares a global bound:

* A member with a declared or inherited global bound binds every implementation, in the trait's
  module (its _home_) and in any other (a _foreign_ implementation). A dispatched call to it must
  go to a smaller bound.
* A foreign implementation of a member with no bound must either be a _leaf_ or have a global bound
  of its own, declared on it or inherited from a subtrait. A leaf makes no dispatched call through a
  trait and applies no function value whose code is not known, itself or through the code it calls,
  including its specifications and implicit evaluations; an imported helper it calls must promise
  `{:termination_closed}`. An implementation with a bound is checked like any other code with a bound.
  A home implementation keeps the ordinary check of its module. A member with a global bound may not
  dispatch to a member without one, which is TOP; a member without a bound may.
* A member that every implementation should be able to call, as a leaf could, is given a low bound,
  such as `decreases {:global} 0`. A dispatched call to it then needs a caller whose bound is above it.

These rules apply to every call, including a call of a least or greatest predicate, of its prefix
predicate, and a co-call: the clusters that exempt those from the ordinary decreases check do not see
calls across modules. An extreme predicate cannot declare a decreases clause, so it has no bound: a
member with a global bound may call one only if it reaches no dispatched call, and may not dispatch to
an extreme predicate slot. A least or greatest lemma's body, which
is checked as its prefix lemma's, runs under the lemma's global bound.

A foreign subtrait may redeclare a member with no bound and give it one. Calls through the subtrait
then see that bound, and its implementations inherit it, so they are checked under it.

The order of global bounds has no bottom. An `int` bound needs only the caller's bound to be at least
0, so `-1` is below `0`; and a shorter tuple is padded with TOP, so `0, 5` is below `0`. So a bound such
as `0` is not the least, and a foreign implementation with a bound may sit below every bound in the
trait's module. That is sound because what the rules protect is TOP, not the bottom: code with a bound
can never reach a dispatched call to a member without one, whether directly, through a known call, a
function value or an extreme predicate, so no cycle through such a dispatch can close. A cycle through
code with bounds needs a dispatched call that goes down, and each step down passes Dafny's ordinary
decreases check, which admits no infinite descent: a caller at `-1` can make no call that needs a
smaller bound, and a padded tuple descends as any tuple does.

The legacy forms keep their meaning: an undeclared member of a trait with `{:termination false}`, or
implemented by a type with `@AssumeCrossModuleTermination`, is exempt from the leaf rule, as an
unchecked premise that `--warn-unchecked-termination` reports. Declared bounds still bind it. A
dispatched call from code with a bound to an undeclared member of a `{:termination false}` trait is
accepted on the same premise, as it is in Dafny 4.11; the experimental `--modular-termination`
rejects it, as it rejects any call to TOP.

The checks run on every program that uses this design: one that declares a global or callback
bound, promises `{:termination_closed}`, or has a type that extends a trait of another module
with neither legacy form, or uses a `bounded` callable type. A program that does none of these is accepted or rejected as in Dafny
4.11, with the same proof obligations. The hidden option `--legacy-no-modular-termination`, kept
for migration and comparison, restores the rules of Dafny 4.11: a type may extend a trait of
another module only with a legacy form, `decreases {:global} E` and `decreases {:callback g} E`
are ordinary decreases clauses, and none of these checks runs. A library built under one setting
of that option cannot be used under the other.

A missing bound is above every other.  So a call from a member with a global bound to a member
without one always fails, and so does a foreign implementation of a member without one that calls back
through a trait without a bound of its own. This rejects
the program below, in which no module's call graph has a cycle, but `Tie(x, y)` never
terminates: whatever bounds `A` and `B` declare, one of the two dispatched calls goes up.

<!-- %no-check -->
```dafny
module Tr {
  trait T {
    function A(other: T): int
    function B(other: T): int
  }
}
module X {
  import Tr
  class X extends Tr.T {
    function A(other: Tr.T): int { 0 }
    function B(other: Tr.T): int { other.A(this) }
  }
}
module Y {
  import Tr
  class Y extends Tr.T {
    function A(other: Tr.T): int { other.B(this) }
    function B(other: Tr.T): int { 1 }
  }
}
module L {
  import Tr
  function Tie(t1: Tr.T, t2: Tr.T): int { t1.B(t2) }
}
```

Here `Y.A` and `X.B` are foreign implementations of members without a bound that are not leaves.
With a parameter `n: nat` and `decreases {:global} n` on both members, and
`other.A(this, n - 1)` and `other.B(this, n - 1)` under `n != 0`, the program verifies.

An imported operation has a public termination effect. Without `{:termination_closed}`, it is
_General_: its declared or inherited global bound applies, or TOP when it has no bound.
An exact call to General code requires the callee's bound to be at most the caller's entry
bound, in addition to the ordinary termination checks. This holds even if the imported body
currently returns a constant. Private body analysis never strengthens an imported contract,
including when both modules are supplied as source in one invocation.

The optional `{:termination_closed}` attribute promises that the operation's body,
specifications, measures, defaults and implicit evaluations cannot reach open dispatch,
an unknown function-value application or an imported General operation. Dafny checks that
promise in its defining module. Locally inferred closed helpers remain available there;
imported helpers need their own public promise. Exact calls to Closed code need no outer
bound comparison, but still obey the ordinary termination discipline. Closed cannot be combined
with callback bounds or promised by an overridable slot of a trait; such a slot may have a low
global bound instead. An override or refinement must preserve the promise.

Within a module, Dafny can infer whether exact code reaches open dispatch. A function, method or
lemma without a body is taken to reach it, unless it promises `{:termination_closed}`: a refining
module may give it a body, and the code it inherits, whose calls were checked in the base, is not
checked again. To call such a member from a member with a bound, give it a bound of its own, which its
body in a refinement must then keep, or the promise. A local closed
callee needs no outer comparison; a local forwarding helper needs a global bound of its own:

<!-- %no-check -->
```dafny
module Tr { trait {:termination false} T { function F(n: nat): nat decreases {:global} n } }
module L {
  import Tr
  function H(t: Tr.T, n: nat): nat decreases {:global} n { if n == 0 then 0 else t.F(n - 1) }
}
module Y {
  import Tr
  import L
  class Y extends Tr.T { function F(n: nat): nat { L.H(this, n) } }
}
```

Refinement checks inherited bodies against their global and callback bounds in the refined
module, including bounds acquired through a new parent trait. The inherited calls must satisfy
the refined contracts even when the refinement base had no bound. This includes forwarding
bounded values from an unbounded caller to a refined callback contract. Unrelated assertions already
checked by the refinement base remain assumed. `--legacy-no-modular-termination` restores the
previous modular-termination behavior, including when the earlier experimental checks are
explicitly selected with `--modular-termination`.

Here `Y.F` inherits the bound `n` and calls `L.H(this, n)`, whose bound `n` is not larger;
`L.H` makes the dispatched call at the smaller bound `n - 1`. Without the bound on `H`, or with
`t.F(n)` in place of `t.F(n - 1)`, or with a larger bound such as `n + 1` on `H`, the program is
rejected. Calls with the same bound may recurse: the ordinary decreases clause orders them, as
before. Bounds of different lengths are compared as decreases tuples are, with missing components
above every value: a bound `n, 7` is at most `n`, but `n` is not at most `n, 0`. The method of a
function's `by method` body has the function's bound.

A least or greatest lemma may declare a global bound and callback bounds. Its body is verified
as the body of its prefix lemma, which has the same bounds, and a call `L#[k](...)` of the prefix lemma
is checked as a call of `L`.

A lemma with a global bound that can reach a dispatched call runs under that bound, and so does every
instance of itself that its proof uses. So its automatic induction hypothesis covers
only the instances whose bound is at most the lemma's own bound (below it, if the lemma is itself an
overridable member of an extensible trait). The same holds for the induction hypothesis of a prefix
lemma, and for the case that Dafny generates for a prefix lemma at a limit ordinal. A proof that used
one of these at a larger bound does not verify.

Some code belongs to no method or function: the constraint and the witness of a subset type or
newtype, the default values of a datatype's or class's components (which a witness or an allocation
may evaluate), and the initializer of a constant. Such code has no global bound, so it is TOP.
It runs where a type test `x is T`, a conversion `x as T`, a subset check (when a value is assigned,
passed or returned at type `T`), or the creation of a default value evaluates it, and where a
constant is read. This counts as a call from the member in which it happens, under the
same-bound rule: if that code can reach a dispatched call, a member with a global bound may not
evaluate it, and a member without one reaches the dispatched call too, so that a member with a bound
may not call it either. Dafny does not track which of these evaluations happen at run time, so it
takes every type that a member mentions (the type of any of its expressions, variables, parameters
and results, and any type it names) as evaluated there. For example, in

<!-- %no-check -->
```dafny
module Tr { trait {:termination false} T { function F(n: nat): nat decreases {:global} n } }
module S { import Tr type Good = t: Tr.T | t.F(0) == 0 witness * }
module Y {
  import Tr
  import S
  class Y extends Tr.T {
    function F(n: nat): nat { var me: Tr.T := this; if me is S.Good then 1 else 0 }
  }
}
```

the type test runs `Good`'s constraint, which calls `t.F(0)`, in `Y.F`, whose inherited bound is
`n`; the program is rejected. Without the check it verifies, and `F(0) == 1 <==> F(0) == 0` proves
`false`. Locally, a type whose constraint, witness and components reach no dispatched call,
such as `nat`, needs nothing. Across imports, constraints, witnesses, component defaults and
constant initializers also need stable effects. An opaque type or hidden evaluation hook is
General(TOP) unless its owner publishes `{:termination_closed}`. The attribute is allowed on
constants, type declarations and iterators. On a type it covers its evaluation hooks, including
field/component types and defaults, rather than its virtual members; on an iterator it covers
its protocol and specifications. Public signature structure may establish that a hook is absent.
Invalid attribute arguments or placement are rejected.

A call through a function value runs code that the call does not name. An application
`f(x)` (and a call of `f.requires` or `f.reads`, and the initializing function of `seq(n, f)` and
`new T[n](f)`) counts as follows:

* If the value is a lambda expression, written at the application, its body is part of the code around
  it and is checked there, under the same rules.
* If the value is a function named as a value that is locally closed, or publishes
  `{:termination_closed}` across an import, nothing needs to be checked.
* If the value is an in-parameter with a _callback bound_ (below), the application is a call to code
  whose bound is that callback bound: the callback bound, evaluated on entry, must be below the caller's
  global bound on entry, or, inside a lambda expression, below the bound under which the lambda runs,
  evaluated where the lambda is formed (the smaller-bound rule). The actual runs under its callback bound
  in every later state, so a lambda can keep the parameter and apply it later.
* Any other value runs code that is not known, which has no bound (TOP), like a dispatched call to a
  member without a bound. A member with a global bound may not apply it; a member without one may, and
  then it can reach a dispatched call, so that a member with a bound may not call it in turn.

A method or function gives one of its in-parameters `g`, of an arrow type, a callback bound with the
clause `decreases {:callback g} E`, where `E` is a list of expressions in its in-parameters:

<!-- %no-check -->
```dafny
function Apply(g: nat -> nat, n: nat): nat
  decreases {:global} n, 1
  decreases {:callback g} n, 0
{
  g(n)
}
```

The callback bound is an obligation where the value is passed, never an assumption. A call of `Apply` must
pass for `g` a lambda expression, whose body (with its `requires` and `reads` clauses) is then checked under
the callback bound at the call's arguments, as if that were the bound of the member it belongs to, also
when the caller has no bound; an in-parameter of the caller that has a callback bound of its own, which must
be at most the callee's, at the call's arguments (both evaluated as above); or a function named as a value that
reaches no dispatched call. Any other value is rejected. So in

<!-- %no-check -->
```dafny
module Tr { trait {:termination false} T { function F(n: nat): nat decreases {:global} n } }
module Y {
  import Tr
  import L  // the module of Apply, above
  class Y extends Tr.T {
    function F(n: nat): nat {
      if n == 0 then 0 else var t: Tr.T := this; L.Apply(_ => t.F(n - 1), n)
    }
  }
}
```

`Y.F`, whose inherited bound is `n`, calls `Apply` at the bound `(n, 1)`, which is at most `n`; the lambda's
body runs under the callback bound `(n, 0)` and makes the dispatched call `t.F(n - 1)` at the bound
`n - 1`, below it; and `Apply` applies `g` at `(n, 0)`, below its own `(n, 1)`. With `t.F(n)` in the lambda,
the program is rejected. A member has at most one callback clause per parameter. An override has the
callback bounds of the member it overrides and cannot declare its own, and a member with a callback bound
cannot be used as a function value, since an application of that value would pass no checked argument.

Function values that are stored in the heap, in a datatype value or in a collection, or returned by a
function, have no bound in this version: a member with a global bound cannot apply them.

Inside a lambda expression, the bound of the member it belongs to is the value on entry to that member,
also where the lambda's body is checked in a heap of its own.

The intended composition argument combines outer-bound descent with the ordinary termination
discipline. The option remains experimental: the separate comparison repair and the remaining
library-openness work must complete before it establishes termination of every accepted composition.

A global bound, and a callback bound, may only use code that cannot reach a dispatched call: the
functions and methods it calls, the constants it reads, the types it mentions (their constraints,
witnesses and component defaults) and the function values it applies must reach none, directly or
through the code they call in turn, and a function value whose code is not known counts as reaching
one. The exception is the _binder rule_ (https://github.com/erniecohen/dafny/issues/245). An application `c(x)` calls nothing
when `c` is a variable of a total arrow type `A -> B` (not `A --> B` or `A ~> B`) that is bound by a
`forall` or `exists` expression, or by a `forall` statement in ghost code. Such a variable ranges over
every function of its type, and all of those exist before the code that mentions them, so the
application is a formula over them, not a call through a value that the program computed. The rule does
not cover parameters, locals, fields, results or lambda expressions bound to a variable, and it does not
let such a variable be passed for a parameter with a callback bound. Across imports, the supporting operations must publish `{:termination_closed}`; a hidden
leaf body is insufficient. The value of a bound is the measure that these rules decrease, so it must not be computed by the
code whose termination they establish.  Before this rule, the program below verified, `assert false`
included, and when run it overflowed the stack:

<!-- %no-check -->
```dafny
module Tr { trait {:termination false} T { function F(n: nat): nat decreases {:global} 7 } }
module Z { import Tr function R(x: Tr.T): nat decreases {:global} 8 { x.F(0) } }
module X {
  import Tr
  import Z
  class C extends Tr.T {
    function F(n: nat): nat decreases {:global} Z.R(this) { var me: Tr.T := this; me.F(n) + 1 }
  }
}
```

(with `{:fuel 3,4}` on the three functions, so that the solver unfolds them).  The override's bound
`Z.R(this)` is `this.F(0)`, that is, `C.F(this, 0)`, which is `C.F(this, 0) + 1`; the checks of `C.F`'s
calls used that definition, of the very function whose termination they establish, and proved anything
from it.  Now the bound is rejected, and the error names the route by which it reaches a dispatched call,
here `'Z.R' -> dispatch of 'Tr.T.F'`.  Such a function may still be called elsewhere, in a
specification or an ordinary decreases clause, under the two rules above: there its call is checked
like any other, against a bound that it cannot compute.

With `--show-hints`, Dafny reports each call that needs one of the two rules: each dispatched call
described above, each call to known code that can reach one, each use of code without a bound that
can reach one, and each call through a function value that is not a lambda expression (an application
`f(x)`, a call of `f.requires` or `f.reads`, and the initializing function of `seq(n, f)` and
`new T[n](f)`). Where such a use or call is rejected, it is an error instead.

**This version does not yet establish termination in every program.** A program that it accepts
can still fail to terminate, and can prove `false`, through what it does not check:

* The legacy forms are premises. A library verified on its own does not see a type
  that a later program declares with `@AssumeCrossModuleTermination` to extend one of its
  traits, or a later implementation of a `{:termination false}` trait. Calls through such a trait,
  and to the code that reaches them, were verified without the rules. `{:termination false}` and
  `@AssumeCrossModuleTermination` keep their meaning; `dafny audit` reports them, and so does
  `dafny verify`, by default (`--warn-unchecked-termination`). A later extension without a legacy form
  is checked in the program that declares it: its implementations of members without a bound are
  leaves, and those of members with one respect the bound.

It also rejects some programs that terminate:

* A helper that forwards a dispatched call needs a global bound of its own; Dafny does not infer
  one from its callers.
* A bound cannot be a rank computed through dispatch, such as `decreases {:global} t.Size()`
  for a trait member `Size` (see the rule for bounds above).  A later version may admit such
  ranks at a level of their own, below the bound they compute.
* Dafny takes every type that a member mentions as evaluated there, and so it may reject a member
  that only passes values of a type whose constraint reaches a dispatched call. A type or constant
  cannot declare a bound of its own.
* Inside a lambda expression, an in-parameter with a callback bound counts as a function value whose
  code is not known, and it cannot be passed on for another parameter with a callback bound; nor can
  the initializing function of `seq(n, f)` or `new T[n](f)` be one. A function value stored in the
  heap, in a datatype value or in a collection, or returned by a function, has no bound.
* An iterator has no global bound, so a call of an iterator that reaches a dispatched call is
  rejected from a member with a bound.
* A least or greatest predicate has no global bound, so one that reaches a dispatched call, or one
  imported from a module that does not promise `{:termination_closed}` for it, cannot be used by a
  member with a bound.
* The C# parser is what turns `decreases {:global} E` and `decreases {:callback g} E` into bounds. A
  program that reaches Dafny through another front end, serialized, keeps them as ordinary decreases
  clauses with argument-less `{:global}` attributes or one-argument `{:callback g}` attributes.

A library that Dafny does not verify with the program and that was not verified under these rules is
refused when it uses them: a source or `.dll` file given with `--library`, or a `.doo` file written by
a version of Dafny without them, that declares a global or callback bound or a `{:termination_closed}`
promise, uses a bounded callable type, or extends a trait of another module without a legacy form. Its leaf and bound obligations
were never checked. Verify such a library with the program, or rebuild it. A library that uses none of
these is read as before.

A library that uses the checked design is admitted only as a certified `.doo` file.
`dafny build --target:lib` writes a termination record whenever its program uses the design. The record includes
a hash of its program, of the build of Dafny that verified it (its Dafny and Boogie
assemblies and the prelude file it read), and of the options that change what a proof means (each also
listed by name), the version and a hash of the Z3 binary that verified it, and the termination contract
of each module it defines. A contract is the module's interface: its declarations with the bodies of methods, lemmas,
iterators and by-method implementations left out; function bodies stay, since a client may reveal them.
Issuing a complete certificate requires complete certificates for every unverified dependency,
even an ordinary library that declares no termination promises. Ordinary libraries remain usable
as TOP code in clients, but their unchecked functional premises cannot be laundered into a complete certificate.
The record also lists the contracts of the libraries the build was verified against, and ends with a
hash of the whole record. The build writes a library only when its whole program was verified, every
verification task conclusively, without `--no-verify`, `--boogie` arguments, `{:verify false}`, `{:only}`,
`decreases *` or included files that were not verified, and without unchecked premises. These are
every assumption that `dafny audit` reports in the library's own files (such as `assume` statements,
`{:axiom}`, `{:extern}` members with contracts, `@AssumeCrossModuleTermination`, `forall` statements
and loops without a body, and bodyless members with a postcondition), together with `assume` anywhere in
the program, members without a body other than instance members of traits and members of abstract
modules, `{:extern}` members, and `--allow-axioms`. Only one assumption that `dafny audit` reports is
accepted: `{:termination false}` on a trait, which under the option is checked against the global
bounds. The reveal lemma that Dafny generates for an opaque function states the function's definition
and is not an assumption; it is recognised as the lemma Dafny generated, not by its attributes. The
attributes `{:auto_generated}` and `{:opaque_reveal}`, which mark declarations that Dafny generates, may
not be written in a library's sources. Iterators are not yet supported: `dafny audit` reports the members
that Dafny generates for an iterator as axioms, and the build refuses a library that declares one. The
build reports the first of these it finds and writes nothing. `--allow-warnings` does not hide them; it is
recorded with the other options.

In a program that uses the checked design, a module cannot refine or replace a module of a library: it would inherit bodies
that are not part of the library's contracts, so a change to them would not be detected.

For a modular certificate, `--boogie` arguments are refused, both when a library is built and when one is loaded:
many of them (such as `/loopUnroll`, `/noVerify`, `/proc` and some `/proverOpt` settings) can make a
program verify that is not proved. Only arguments on a reviewed list of ones that cannot weaken a proof
are allowed, and that list is empty for now. A `--solver-plugin` is refused in the same way, and each `--solver-option`
is recorded. The options are recorded with their values as given. Two libraries that both declare
top-level members outside any module, in the default module, cannot be loaded together, since both
provide the module `_default`.

When a program loads such a library, Dafny recomputes these hashes and the contracts
from the library's program, and rejects the library, naming the mismatch, when any differs: its program,
its contracts, its record (missing, incomplete, of an unknown format or not matching its own hash), the
build of Dafny or its prelude, the Z3 binary that the current run uses (the library must be checked
with the same one; every command that loads libraries, `dafny resolve`, `dafny audit`, `dafny doc`,
`dafny extract` and `dafny format` included, takes `--solver-path` to name it), or an option whose value differs from the current one. A library verified against another must be loaded
with it, and with one that provides the same contracts: a dependency whose method bodies changed is
accepted, and one whose contracts changed is rejected. An unverified source or ordinary library
that uses the design is rejected; ordinary libraries that use none of it remain usable as TOP code.
They cannot serve as unverified dependencies of a complete certificate. The default standard-library
catalog remains the ordinary legacy catalog. A certified core can be built from
`Source/DafnyStandardLibraries/modular-termination` and loaded with `--library`; its `README.md`
lists the included modules and trust boundaries. The separate checked catalog and its named
trust-list opt-ins are described below. The hidden legacy opt-out rejects recorded libraries,
so that their records are never silently ignored.

The record certifies the program stored in the library, which is the program Dafny parsed from the
library's sources, printed back. After verifying the sources, the build checks that the stored program
parses and prints back to the same text, then parses, resolves and verifies the stored program again,
with the same libraries and options, and takes its assumption check, its inventory of verified
implementations, its contracts and its imports from that program. The library is written only when
that second verification is also complete and conclusive, so a difference between the printed and the
verified program cannot reach a record. The second verification roughly doubles the verification cost
of a library build.

The record shows that the library was built by this build of Dafny, from this program, under these
options; it is checked, not signed, so a library whose record was rewritten as a whole, with every hash
recomputed, is trusted like any other input of the build.

A library may also record named trusted premises, with the option
`--modular-termination-trust:standard-library` (the default is `none`, under which nothing changes).
Dafny compiles in one trust list, `standard-library`: 18 `{:axiom}` lemmas of the
standard library's `Axioms`, `Ordinal` and `Strings` modules, each with a reviewed reason and with
digests of its statement and of its context (the contracts of the modules it can see). Under the option,
a build accepts an `{:axiom}` declaration only when it is an entry of the list and both digests match,
records each such premise in the library, and says in its verification summary how many trusted premises
its results assume; every other assumption is refused as before. A client admits a library that records
premises only when it selects the same list, and then reports them in its own summary and in
`dafny audit`. Every entry is a lemma, so its conclusion enters a proof only where it is called. The project
`Source/DafnyStandardLibraries/modular-termination/trusted` builds the standard-library core together with
`Axioms`, `RealCompleteness`, `Ordinal` and `Strings`, and its record lists all 18 premises.

Runtime contracts use a **separate** opt-in, `--modular-termination-runtime-trust:standard-library`.
Its default, `none`, admits no runtime assumptions. A target bundle that requires them is unavailable
to modular certificates without this opt-in; its error explains the option. Selecting it does not
select the ghost-premise trust list, or conversely. The reviewable list is
`Source/DafnyCore/ModularTerminationRuntimeContracts.tsv`: each entry names one callable and pins
its statement and context. Unlisted or changed contracts are rejected. Library records keep runtime
premises separate from ghost premises, and verification summaries and `dafny audit` name the runtime
contracts being assumed, including termination.

A result using that option is conditional on every named runtime contract: termination, functional
behavior and frame/effect promises. For example, the verifier does not prove that a filesystem
operation completes or a waiting lock is eventually acquired. The option assumes the corresponding
runtime termination promises under their stated preconditions. It does not permit statement
assumptions or omitted verification tasks in source bodies.

A module of the library may refine another one that has opaque functions: the copies that the
refinement makes of the reveal lemmas Dafny generates for them are generated too, and their
`{:verify false}` is not refused. The library may also declare an `opaque const`: the reveal lemma
Dafny generates for it states the constant's definition and has no body, and it is not counted as a
premise, nor are the copies a refinement makes of it.

Before milestone M4a, a bound could call code that reaches a dispatched call, and a program could
prove `false` through it, as in the example above; the rule for bounds closes that.

Before milestone M3, a type test, a conversion or a witness could evaluate a constraint that made a
dispatched call with nothing to check, and a program could prove `false` through it; the rule for
code without a bound above closes that. Calls through function values were reported but not checked,
and code that a function value calls was not part of what a callee can reach.

The first version of the option compared a dispatched call only with the bound of the member
that made it directly, so a helper without a bound, or with a larger one, could forward a
dispatched call and hide a cycle; the rule for calls to known code rejects such a helper.

Internally, the global clause is the attribute `{:global E}` on the decreases clause, and
that spelling is read the same way: `decreases {:global n} 7` declares
the global bound `n` and the ordinary decreases clause `7`.

Under `--legacy-no-modular-termination`, `decreases {:global} E` is an ordinary decreases clause
with an unknown attribute, as in Dafny 4.11.

The hidden `--modular-termination` is a migration aid: it applies the strict checks to legacy
termination markers. It is unnecessary for bounded callables, well-founded order loading,
certificate production or admission, and the named trust lists. The hidden
`--legacy-no-modular-termination` disables this design and cannot admit a modular certificate.

The legacy standard-library catalog remains the default when neither named trust list is selected.
Selecting either named standard-library trust list requests the separate checked catalog with
`--standard-libraries`. The checked common library requires the ghost-premise opt-in; target bundles
also require the runtime-contract opt-in. Missing checked resources report the build instruction.
Selecting one list never selects the other, and each runtime assumption remains named in the summary.

#### 7.1.3.3. Bounded callables: `bounded<O, F>` (experimental) {#sec-bounded-callables}

By default, the system module declares the type `bounded<O, F>` of a
_bounded callable_: a function value of the arrow type `F` together with persistent evidence that
every call of it terminates below a ghost bound in the order `O`
(https://github.com/erniecohen/dafny/issues/266). A value is formed by `bounded.certify(a, f)`, its
bound `c.bound` (ghost) and function `c.erase` are projected, and applying it, `c(x)` or
`c.erase(x)`, spends the evidence. A value can be passed, returned and stored in locals, fields, collections and
generic containers, also when its function reads the heap, since each application checks the bound of
the value it applies.

- The order `O` is `nat` or `ORDINAL`, or a type synonym for one of them, with its built-in order.
  `O` is non-variant: `bounded<nat, F>` and `bounded<ORDINAL, F>` are unrelated.
- The payload `F` is an arrow type: `A ~> B`, `A --> B` or `A -> B`. A bounded type has exactly the
  subtyping of its payload, so `bounded<nat, int -> nat>` is a subtype of
  `bounded<nat, int -> int>`, which is a subtype of `bounded<nat, int --> int>`. A conversion the
  other way is a subset-type check that cannot be proved.
- A bounded type has no compiled equality, no default value and is not known to be nonempty. It
  cannot be the element type of a compiled set or the argument of a `(0)` or `(00)` type
  parameter. Definite assignment applies to its variables and fields. Ghost equality is allowed.
- The compilers erase `bounded<O, F>` to `F`, with no wrapper and no run-time cost.
- A function value that reads the heap cannot be stored in a field, nor passed for a type parameter
  whose values may be stored, but a bounded value can, also one of type `bounded<O, A ~> B>`. Its formation checked its function in every later state, so a
  cycle through the heap would apply it under its own bound or a larger one, which the rule for
  applications below rejects. Only the top-level arrow of `F` is exempt: the order type `O`, and the
  parameter and result types of `F`, are checked as before, so `bounded<nat, () -> (() ~> bool)>`
  cannot be stored, since its function could hand out a raw heap-reading function to code without
  a bound.

Formation and application:

- `bounded.certify(a, f)`, with `a` of type `O` and `f` of type `F`, has type `bounded<O, F>`, and
  `bounded.certify(a, f).bound == a` and `bounded.certify(a, f).erase == f`. It checks that `f` runs
  under `a`. A lambda expression's body is checked as code with the global bound `a`, evaluated where
  the value is formed, in every state that can follow, as for any lambda that reads the heap. The function
  of a bounded value, `c.erase`, needs `c.bound <= a`. An in-parameter `g` with a callback bound
  needs that bound, evaluated on entry, to be at most `a`, so a member can keep a callback it is
  given. A named function `g` (or `o.g`), which runs
  its own code, needs a `decreases {:global}` bound that does not exceed `a`, unless it can reach no
  dispatched call; its bound must not depend on its parameters or the heap, it may not be a trait
  member whose implementation dispatch chooses, and it may not have a parameter with a
  `decreases {:callback}` bound. Any other function value is rejected: certify a lambda that calls it.
- An application `c(x)`, `c.erase(x)`, `c.requires(x)` or `c.reads(x)` needs `c.bound` strictly
  below the bound of the code that applies it: the bound of the lambda expression around it, or
  else the caller's `decreases {:global}` bound. Code without a bound is above every bound.
- Passing `c.erase` for a parameter with a `decreases {:callback}` bound `E` needs `c.bound <= E`.
  Otherwise `c.erase` is a function value whose code is not known, which code with a bound cannot
  apply.
- A constructor may store into a field of the object a bounded value whose function calls the
  object's members. A call cycle through the field would apply the value under its own bound, which
  the rule above rejects. Only the top-level arrow of the function type is exempt: a parameter or
  result type that holds a function on the object, as in `bounded<nat, () -> (C -> int)>`, is
  rejected as it would be anywhere else in the field's type, since the bounded function could hand
  that raw function out to code without a bound.

`bounded` is a contextual name. A module that declares a type named `bounded`, or opens an import
that declares one, uses that declaration instead. Under the hidden legacy opt-out the name is not declared,
and programs are compiled and verified exactly as before.

### 7.1.4. Framing ([grammar](#g-frame-expression)) {#sec-frame-expression}

Examples:
<!-- %no-check -->
```dafny
*
o
o`a
`a
{ o, p, q }
{}
```

Frame expressions are used to denote the set of memory locations
that a Dafny program element may read or write. 
They are used in `reads` and `modifies` clauses.
A frame expression is a set expression. The form `{}` is the empty set.
The type of the frame expression is `set<object>`.

Note that framing only applies to the heap, or memory accessed through
references. Local variables are not stored on the heap, so they cannot be
mentioned (well, they are not in scope in the declaration) in frame
annotations. Note also that types like sets, sequences, and multisets are
value types, and are treated like integers or local variables. Arrays and
objects are reference types, and they are stored on the heap (though as
always there is a subtle distinction between the reference itself and the
value it points to.)


The ``FrameField`` construct is used to specify a field of a
class object. The identifier following the back-quote is the
name of the field being referenced.
If the `FrameField` is preceded by an expression the expression
must be a reference to an object having that field.
If the `FrameField` is not preceded by an expression then
the frame expression is referring to that field of the current
object (`this`). This form is only used within a method of a class or trait.

A ``FrameField`` can be useful in the following case:
When a method modifies only one field, rather than writing

<!-- %check-verify -->
```dafny
class A {
  var i: int
  var x0: int
  var x1: int
  var x2: int
  var x3: int
  var x4: int
  method M()
    modifies this
    ensures unchanged(`x0) && unchanged(`x1) && unchanged(`x2) && unchanged(`x3) && unchanged(`x4)
  { i := i + 1; }
}
```

one can write the more concise:

<!-- %check-verify -->
```dafny
class A {
  var i: int
  var x0: int
  var x1: int
  var x2: int
  var x3: int
  var x4: int
  method M()
    modifies `i
  { i := i + 1; }
}
```

There's (unfortunately) no form of it for array
elements -- but to account for unchanged elements, you can always write
`forall i | 0 <= i < |a| :: unchanged(a[i])`.

A ``FrameField`` is not taken into consideration for
lambda expressions.

### 7.1.5. Reads Clause ([grammar](#g-reads-clause)) {#sec-reads-clause}

Examples:
<!-- %no-check -->
```dafny
const o: object
const o, oo: object
function f()
  reads *
function g()
  reads o, oo
function h()
  reads { o }
method f()
  reads *
method g()
  reads o, oo
method h()
  reads { o }
```

Functions are not allowed to have side effects; they may also be restricted in
what they can read. The _reading frame_ of a function (or predicate) consists of all
the heap memory locations that the function is allowed to read. The reason we
might limit what a function can read is so that when we write to memory,
we can be sure that functions that did not read that part of memory have
the same value they did before. For example, we might have two arrays,
one of which we know is sorted. If we did not put a reads annotation on
the sorted predicate, then when we modify the unsorted array, we cannot
determine whether the other array stopped being sorted. While we might be
able to give invariants to preserve it in this case, it gets even more
complex when manipulating data structures. In this case, framing is
essential to making the verification process feasible.

By default, methods are not required to list the memory location they read.
However, there are use cases for restricting what methods can read as well.
In particular, if you want to verify that imperative code is safe to execute concurrently when compiled,
you can specify that a method does not read or write any shared state,
and therefore cannot encounter race conditions or runtime crashes related to
unsafe communication between concurrent executions.
See [the `{:concurrent}` attribute](#sec-concurrent-attribute) for more details.

It is not just the body of a function or method that is subject to `reads`
checks, but also its precondition and the `reads` clause itself.

A `reads` clause can list a wildcard `*`, which allows the enclosing
function or method to read anything. 
This is the implicit default for methods with no `reads` clauses,
allowing methods to read whatever they like.
The default for functions, however, is to not allow reading any memory.
Allowing functions to read arbitrary memory is more problematic:
in many cases, and in particular in all cases
where the function is defined recursively, this makes it next to
impossible to make any use of the function. Nevertheless, as an
experimental feature, the language allows it (and it is sound).
If a `reads` clause uses `*`, then the `reads` clause is not allowed to
mention anything else (since anything else would be irrelevant, anyhow).

A `reads` clause specifies the set of memory locations that a function,
lambda, or method may read. The readable memory locations are all the fields
of all of the references given in the set specified in the frame expression
and the single fields given in [`FrameField`](#sec-frame-expression) elements of the frame expression.
For example, in
<!-- %check-verify -->
```dafny
class C {
  var x: int
  var y: int

  predicate f(c: C) 
    reads this, c`x
  {
    this.x == c.x
  }
}
```
the `reads` clause allows reading `this.x`, `this,y`, and `c.x` (which may be the same
memory location as `this.x`).
}

If more than one `reads` clause is given
in a specification the effective read set is the union of the sets
specified. If there are no `reads` clauses the effective read set is
empty. If `*` is given in a `reads` clause it means any memory may be
read.

If a `reads` clause refers to a sequence or multiset, that collection
(call it `c`) is converted to a set by adding an implicit set
comprehension of the form `set o: object | o in c` before computing the
union of object sets from other `reads` clauses.

An expression in a `reads` clause is also allowed to be a function call whose value is 
a collection of references. Such an expression is converted to a set by taking the
union of the function's image over all inputs. For example, if `F` is
a function from `int` to `set<object>`, then `reads F` has the meaning

<!-- %no-check -->
```dafny
set x: int, o: object | o in F(x) :: o
```

For each function value `f`, Dafny defines the function `f.reads`,
which takes the same arguments as `f` and returns that set of objects
that `f` reads (according to its reads clause) with those arguments.
`f.reads` has type `T ~> set<object>`, where `T` is the input type(s) of `f`.
If the `reads` clause of `f` is `*`, `f.reads` consists of the objects that `f`
actually reads. The verifier knows only that these objects are allocated, if `f`
and its arguments are; it does not know which objects they are.

This is particularly useful when wanting to specify the reads set of
another function. For example, function `Sum` adds up the values of
`f(i)` where `i` ranges from `lo` to `hi`:

<!-- %check-verify -->
```dafny
function Sum(f: int ~> real, lo: int, hi: int): real
  requires lo <= hi
  requires forall i :: f.requires(i)
  reads f.reads
  decreases hi - lo
{
  if lo == hi then 0.0 else
    f(lo) + Sum(f, lo + 1, hi)
}
```

Its `reads` specification says that `Sum(f, lo, hi)` may read anything
that `f` may read on any input.  (The specification
`reads f.reads` gives an overapproximation of what `Sum` will actually
read. More precise would be to specify that `Sum` reads only what `f`
reads on the values from `lo` to `hi`, but the larger set denoted by
`reads f.reads` is easier to write down and is often good enough.)

Without such `reads` function, one could also write the more precise
and more verbose:
<!-- %check-verify -->
```dafny
function Sum(f: int ~> real, lo: int, hi: int): real
  requires lo <= hi
  requires forall i :: lo <= i < hi ==> f.requires(i)
  reads set i, o | lo <= i < hi && o in f.reads(i) :: o
  decreases hi - lo
{
  if lo == hi then 0.0 else
    f(lo) + Sum(f, lo + 1, hi)
}
```

Note, only `reads` clauses, not `modifies` clauses, are allowed to
include functions as just described.

A lambda expression's `reads` clause is checked before its precondition, in an
arbitrary later heap. So `reads f.reads` in a lambda, where `f` reads the heap,
cannot establish `f.requires`, and its well-formedness check fails. Compute the set before forming
the lambda, for example `var R := set i, o | lo <= i < hi && o in f.reads(i) :: o;`,
and use `reads R` instead.

Iterator specifications also allow `reads` clauses,
with the same syntax and interpretation of arguments as above,
but the meaning is quite different!
See [Section 5.11](#sec-iterator-types) for more details.

### 7.1.6. Modifies Clause ([grammar](#g-modifies-clause)) {#sec-modifies-clause}

Examples:
<!-- %check-resolve -->
```dafny
class A { var f: int }
const o: object?
const p: A?
method M()
  modifies { o, p }
method N()
  modifies { }
method Q()
  modifies o, p`f
```

By default, methods are allowed to read
whatever memory they like, but they are required to list which parts of
memory they modify, with a `modifies` annotation. These are almost identical
to their `reads` cousins, except they say what can be changed, rather than
what the definition depends on. In combination with reads,
modification restrictions allow Dafny to prove properties of code that
would otherwise be very difficult or impossible. Reads and modifies are
one of the tools that allow Dafny to work on one method at a time,
because they restrict what would otherwise be arbitrary modifications of
memory to something that Dafny can reason about.

Just as for a `reads` clause, the memory locations allowed to be modified
in a method are all the fields of any object reference in the frame expression
set and any specific field denoted by a [`FrameField`](#sec-frame-expression) in the `modifies` clause.
For example, in
<!-- %check-resolve -->
```dafny
class C {
  var next: C?
  var value: int

  method M() 
    modifies next
  { 
    ... 
  }
}
```
method `M` is permitted to modify `this.next.next` and `this.next.value`
but not `this.next`. To be allowed to modify `this.next`, the modifies clause
must include `this`, or some expression that evaluates to `this`, or ``this`next``.

If an object is newly allocated within the body of a method
or within the scope of a `modifies` statement or a loop's `modifies` clause,
 then the fields of that object may always be modified.

A `modifies` clause specifies the set of memory locations that a
method, iterator or loop body may modify. If more than one `modifies`
clause is given in a specification, the effective modifies set is the
union of the sets specified. If no `modifies` clause is given the
effective modifies set is empty. There is no wildcard (`*`) allowed in
a modifies clause. A loop can also have a
`modifies` clause. If none is given, the loop may modify anything
the enclosing context is allowed to modify.

Note that _modifies_ here is used in the sense of _writes_. That is, a field
that may not be modified may not be written to, even with the same value it
already has or even if the value is restored later. The terminology and
semantics varies among specification languages. Some define frame conditions
in this sense (a) of _writes_ and others in the sense (b) that allows writing
a field with the same value or changing the value so long as the original
value is restored by the end of the scope. For example, JML defines
`assignable` and `modifies` as synonyms in the sense (a), though KeY
interprets JML's `assigns/modifies` in sense (b).
ACSL and ACSL++ use the `assigns` keyword, but with _modify_ (b) semantics.
Ada/SPARK's dataflow contracts encode _write_ (a) semantics.

### 7.1.7. Invariant Clause ([grammar](#g-invariant-clause)) {#sec-invariant-clause}

Examples:
<!-- %check-resolve-warn Specifications.2.expect -->
```dafny
method m()
{
  var i := 10;
  while 0 < i
    invariant 0 <= i < 10
}
```

An `invariant` clause is used to specify an invariant
for a loop. If more than one `invariant` clause is given for
a loop, the effective invariant is the conjunction of
the conditions specified, in the order given in the source text.

The invariant must hold on entry to the loop. And assuming it
is valid on entry to a particular iteration of the loop, 
Dafny must be able to prove that it then
holds at the end of that iteration of the loop.

An invariant can have [custom error and success messages](#sec-error-attribute).

## 7.2. Method Specification ([grammar](#g-method-specification)) {#sec-method-specification}

Examples:
<!-- %check-resolve -->
```dafny
class C {
  var next: C?
  var value: int

  method M(i: int) returns (r: int)
    requires i >= 0
    modifies next
    decreases i
    ensures r >= 0
  { 
    ... 
  }
}
```

A method specification consists of zero or more `reads`, `modifies`, `requires`,
`ensures` or `decreases` clauses, in any order.
A method does not need `reads` clauses in most cases,
because methods are allowed to read any memory by default,
but `reads` clauses are supported for use cases such as verifying safe concurrent execution.
See [the `{:concurrent}` attribute](#sec-concurrent-attribute) for more details.

## 7.3. Function Specification ([grammar](#g-function-specification)) {#sec-function-specification}

Examples:
<!-- %check-resolve -->
```dafny
class C {
  var next: C?
  var value: int

  function M(i: int): (r: int)
    requires i >= 0
    reads this
    decreases i
    ensures r >= 0
  { 
    0 
  }
}
```

A function specification is zero or more `reads`, `requires`,
`ensures` or `decreases` clauses, in any order. A function
specification does not have `modifies` clauses because functions are not
allowed to modify any memory.

## 7.4. Lambda Specification ([grammar](#g-lambda-specification)) {#sec-lambda-specification}

A lambda specification provides a specification for a lambda function expression;
it consists of zero or more `reads` or `requires` clauses.
Any `requires` clauses may not have labels or attributes.
Lambda specifications do not have `ensures` clauses because the body
is never opaque.
Lambda specifications do not have `decreases`
clauses because lambda expressions do not have names and thus cannot be recursive. A
lambda specification does not have `modifies` clauses because lambdas
are not allowed to modify any memory.

## 7.5. Iterator Specification ([grammar](#g-iterator-specification)) {#sec-iterator-specification}

An iterator specification may contains `reads`, `modifies`, 
`decreases`, `requires`, `yield requires, `ensures`
and `yield ensures` clauses.

An iterator specification applies both to the iterator's constructor
method and to its `MoveNext` method.
- The `reads` and `modifies`
clauses apply to both of them (but `reads` clauses have a [different meaning on iterators](#sec-iterator-types) than on functions or methods).
- The `requires` and `ensures` clauses apply to the constructor.
- The `yield requires` and `yield ensures` clauses apply to the `MoveNext` method.

Examples of iterators, including iterator specifications, are given in
[Section 5.11](#sec-iterator-types). Briefly
- a requires clause gives a precondition for creating an iterator
- an ensures clause gives a postcondition when the iterator exits (after all iterations are complete),
that is, for the call of `MoveNext` that returns `false`
- a decreases clause is used to show that the iterator will eventually terminate
- a yield requires clause is a precondition for calling `MoveNext`
- a yield ensures clause is a postcondition for calling `MoveNext` (when it returns `true`)
- a reads clause gives a set of memory locations that will be unchanged after a `yield` statement
- a modifies clause gives a set of memory locations the iterator may write to

In both `ensures` and `yield ensures` clauses, `old(E)` denotes the value of `E` in the state before
the call of `MoveNext` for which the clause is a postcondition. It does not denote the value at the
creation of the iterator or before an earlier call. The same state is used by `fresh`, `unchanged` and
calls of two-state functions. For an iterator that has yielded, it is the state in which the body
resumed after the last `yield`. In the body of the iterator, however, `old(E)` denotes the value of
`E` at the start of the iterator.
<!-- %check-verify -->
```dafny
class Cell { var data: int }
iterator Twice(c: Cell) yields (x: int)
  modifies c
  reads c
  yield ensures c.data == old(c.data) + 1
  ensures c.data == old(c.data) + 10
{
  c.data := c.data + 1;
  yield c.data;
  c.data := c.data + 10; // relative to the state after the yield
}
```
A loop does not retain how the state after the last `yield` relates to the state at the start of
an iteration, and an invariant cannot mention that state. If a clause that uses `old` cannot be proved
after a loop, leave the loop with a `break` after the `yield`, before the next iteration starts.

## 7.6. Loop Specification ([grammar](#g-loop-specification)) {#sec-loop-specification}

A loop specification provides the information Dafny needs to
prove properties of a loop. It contains `invariant`,
`decreases`, and `modifies` clauses.

The `invariant` clause
is effectively a precondition and it along with the
negation of the loop test condition provides the postcondition.
The `decreases` clause is used to prove termination.

## 7.7. Auto-generated boilerplate specifications

AutoContracts is an experimental feature that inserts much of the dynamic-frames boilerplate
into a class. The user simply
- marks the class with `{:autocontracts}` and
- declares a function (or predicate) called Valid().

AutoContracts then

- Declares, unless there already exist members with these names:
<!-- %no-check -->
```dafny
  ghost var Repr: set(object)
  predicate Valid()
```

- For function/predicate `Valid()`, inserts
<!-- %no-check -->
```dafny
  reads this, Repr
  ensures Valid() ==> this in Repr
```
- Into body of `Valid()`, inserts (at the beginning of the body)
<!-- %no-check -->
```dafny
  this in Repr && null !in Repr
```
  and also inserts, for every array-valued field `A` declared in the class:
<!-- %no-check -->
```dafny
  (A != null ==> A in Repr) &&
```
  and for every field `F` of a class type `T` where `T` has a field called `Repr`, also inserts
<!-- %no-check -->
```dafny
  (F != null ==> F in Repr && F.Repr SUBSET Repr && this !in Repr && F.Valid())
```
  except, if `A` or `F` is declared with `{:autocontracts false}`, then the implication will not
be added.
- For every constructor, inserts
<!-- %no-check -->
```dafny
  ensures Valid() && fresh(Repr)
```
- At the end of the body of the constructor, adds
<!-- %no-check -->
```dafny
   Repr := {this};
   if (A != null) { Repr := Repr + {A}; }
   if (F != null) { Repr := Repr + {F} + F.Repr; }
```

In all the following cases, no `modifies` clause or `reads` clause is added if the user
has given one.

- For every non-static non-ghost method that is not a "simple query method",
inserts
<!-- %no-check -->
```dafny
   requires Valid()
   modifies Repr
   ensures Valid() && fresh(Repr - old(Repr))
```
- At the end of the body of the method, inserts
<!-- %no-check -->
```dafny
   if (A != null && !(A in Repr)) { Repr := Repr + {A}; }
   if (F != null && !(F in Repr && F.Repr SUBSET Repr)) { Repr := Repr + {F} + F.Repr; }
```
- For every non-static non-twostate method that is either ghost or is a "simple query method",
add:
<!-- %no-check -->
```dafny
   requires Valid()
```
- For every non-static twostate method, inserts
<!-- %no-check -->
```dafny
   requires old(Valid())
```
- For every non-"Valid" non-static function, inserts
<!-- %no-check -->
```dafny
   requires Valid()
   reads Repr
```

## 7.8. Well-formedness of specifications {#sec-well-formedness-specifications}

Dafny ensures that the [`requires` clauses](#sec-requires-clause)
and [`ensures` clauses](#sec-ensures-clause), which are expressions,
are [well-formed](#sec-assertion-batches) independent of the body
they belong to.
Examples of conditions this rules out are null pointer dereferencing,
out-of-bounds array access, and division by zero.
Hence, when declaring the following method:

<!-- %check-verify -->
```dafny
method Test(a: array<int>) returns (j: int)
  requires a.Length >= 1
  ensures a.Length % 2 == 0 ==> j >= 10 / a.Length
{
  j := 20;
  var divisor := a.Length;
  if divisor % 2 == 0 {
    j := j / divisor;
  }
}
```

Dafny will split the verification in two [assertion batches](#sec-assertion-batches)
that will roughly look like the following lemmas:

<!-- %check-verify %options --allow-axioms -->
```dafny
lemma Test_WellFormed(a: array?<int>)
{
  assume a != null;       // From the definition of a
  assert a != null;       // for the `requires a.Length >= 1`
  assume a.Length >= 1;   // After well-formedness, we assume the requires
  assert a != null;       // Again for the `a.Length % 2`
  if a.Length % 2 == 0 {
    assert a != null;     // Again for the final `a.Length`
    assert a.Length != 0; // Because of the 10 / a.Length
  }
}

method Test_Correctness(a: array?<int>)
{ // Here we assume the well-formedness of the condition
  assume a != null;       // for the `requires a.Length >= 1`
  assume a != null;       // Again for the `a.Length % 2`
  if a.Length % 2 == 0 {
    assume a != null;     // Again for the final `a.Length`
    assume a.Length != 0; // Because of the 10 / a.Length
  }

  // Now the body is translated
  var j := 20;
  assert a != null;          // For `var divisor := a.Length;`
  var divisor := a.Length;
  if * {
    assume divisor % 2 == 0;
    assert divisor != 0;
    j := j / divisor;
  }
  assume divisor % 2 == 0 ==> divisor != 0;
  assert a.Length % 2 == 0 ==> j >= 10 / a.Length;
}
```

For this reason the IDE typically reports at least two [assertion batches](#sec-assertion-batches)
when hovering a method.
