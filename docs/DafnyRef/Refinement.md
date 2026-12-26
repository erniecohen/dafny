# 10. Refinement {#sec-module-refinement}

Refinement is the process of replacing something somewhat abstract with something somewhat more concrete.
For example, in one module one might declare a type name, with no definition,
such as `type T`, and then in a refining module, provide a definition.
One could prove general properties about the contents of an (abstract) module,
and use that abstract module, and then later provide a more concrete implementation without having to redo all of the proofs.

Dafny supports _module refinement_, where one module is created from another,
and in that process the new module may be made more concrete than the previous.
More precisely, refinement takes the following form in Dafny. One module
declares some program entities. A second module _refines_ the first by
declaring how to augment or replace (some of) those program entities.
The first module is called the _refinement parent_; the second is the
_refining_ module; the result of combining the two (the original declarations
and the augmentation directives) is the _assembled_ module or _refinement result_.

Syntactically, the refinement parent is a normal module declaration.
The refining module declares which module is its refinement parent with the
`refines` clause:
<!-- %check-resolve -->
```dafny
module P { // refinement parent
}
module M refines P { // refining module
}
```

The refinement result is created as follows.

0) The refinement result is a module within the same enclosing module as the
refining module, has the same name, and in fact replaces the refining module in their shared scope.

1) All the declarations (including import and export declarations) of the parent are copied into the refinement result.
These declarations are _not_ re-resolved. That is, the assignment of
declarations and types to syntactic names is not changed. The refinement
result may exist in a different enclosing module and with a different set of
imports than the refinement parent, so that if names were reresolved, the
result might be different (and possibly not semantically valid).
This is why Dafny does not re-resolve the names in their new context.
Dafny enforces this by checking that every name in a copied declaration denotes, in the
refinement result, the counterpart of what it denoted in the parent. If a declaration that the
refining module adds would capture such a name (for example, a function with the same name as
one that the parent uses from an opened import, or a constant with the name of a pattern
variable), the refining module is rejected, and the error names both declarations; rename the
added declaration.

2) All the declarations of the refining module that have different names
than the declarations in the refinement parent are also copied into the
refinement result.
However, because the refining module is just a set of augmentation
directives and may refer to names copied from the refinement parent,
resolution of names and types of the declarations copied in this step is
performed in the context of the full refinement result.

3) Where declarations in the parent and refinement module have the same name,
the second refines the first and the combination, a refined declaration, is
the result placed in the refinement result module, to the exclusion of the
declarations with the same name from the parent and refinement modules.

The way the refinement result declarations are assembled depends on the kind of declaration;
the rules are described in subsections below.

So that it is clear that refinement is taking place, refining declarations
have some syntactic indicator that they are refining some parent declaration.
Typically this is the presence of a `...` token.

## 10.1. Export set declarations

A refining export set declaration begins with [the syntax](#g-module-export)
````grammar
"export" Ident ellipsis
````
but otherwise contains the same `provides`, `reveals` and `extends` sections,
with the ellipsis indicating that it is a refining declaration.

The result declaration has the same name as the two input declarations and the unions of names from each of the `provides`, `reveals`, and `extends`
sections, respectively.

An unnamed export set declaration from the parent is copied into the result
module with the name of the parent module. The result module has a default
export set according to the general rules for export sets, after all of
the result module's export set declarations have been assembled.

## 10.2. Import declarations

Aliasing import declarations are not refined. The result module contains the union
of the import declarations from the two input modules.
There must be no names in common among them.

Abstract import declarations (declared with `:` instead of `=`, [Section 4.6](#sec-module-abstraction)) are refined. The refinement parent contains the
abstract import and the refining module contains a regular aliasing
import for the same name. The module that the refining import names must be a
refinement of the abstract import's module: that module itself, or a module that
reaches it along a chain of `refines` clauses.

## 10.3. Sub-module declarations

With respect to refinement, a nested module behaves just like a top-level module. It may be declared abstract and it may be declared to `refine` some refinement parent. If the nested module is not refining anything and not being refined, then it is copied into the refinement result like any other declaration.

Here is some example code:
<!-- %check-verify -->
```dafny
abstract module P {
  module A { const i := 5 }
  abstract module B { type T }
}

module X refines P {
  module B' refines P.B { type T = int }
  module C { const k := 6}
}

module M {
  import X
  method m() {
    var z: X.B'.T := X.A.i + X.C.k;
  }
}
```
The refinement result of `P` and `X` contains nested modules `A`, `B'`, and `C`. It is this refinement result that is imported into `M`.
Hence the names `X.B'.T`, `X.A.i` and `X.C.k` are all valid.

## 10.4. Const declarations

Const declarations can be refined as in the following example.

<!-- %check-verify -->
```dafny
module A {
  const ToDefine: int
  const ToDefineWithoutType: int
  const ToGhost: int := 1
}

module B refines A {
  const ToDefine: int := 2
  const ToDefineWithoutType ... := 3
  ghost const ToGhost: int
  const NewConst: int
}
```

Formally, a child `const` declaration may refine a `const` declaration
from a parent module if

* the parent has no initialization,
* the child has the same type as the parent, and
* one or both of the following holds:
   * the child has an initializing expression
   * the child is declared `ghost` and the parent is not `ghost`.

A refining module can also introduce new `const` declarations that do
not exist in the refinement parent.

## 10.5. Method declarations

Method declarations can be refined as in the following example.

<!-- %check-verify -->
```dafny
abstract module A {
  method ToImplement(x: int) returns (r: int)
    ensures r > x

  method ToStrengthen(x: int) returns (r: int)

  method ToDeterminize(x: int) returns (r: int)
    ensures r >= x
  {
    var y :| y >= x;
    return y;
  }

}

module B refines A {
  method ToImplement(x: int) returns (r: int)
  {
    return x + 2;
  }

  method ToStrengthen ...
    ensures r == x*2
  {
    return x*2;
  }

  method ToDeterminize(x: int) returns (r: int)
  {
    return x;
  }
}
```

Formally, a child `method` definition may refine a parent `method`
declaration or definition by performing one or more of the following
operations:

* provide a body missing in the parent (as in `ToImplement`),
* strengthen the postcondition of the parent method by adding one or more
  `ensures` clauses (as in `ToStrengthen`),
* provide a more deterministic version of a non-deterministic parent
  body (as in `ToDeterminize`), or

The type signature of a child method must be the same as that of the
parent method it refines. This can be ensured by providing an explicit
type signature equivalent to that of the parent or by using an ellipsis
(`...`) to indicate copying of the parent type signature. The explicit
signature repeats the names of the parent's parameters and type parameters,
unless the option `--refinement-renaming` is used
(see [renaming in a refinement](#sec-refinement-renaming)). The body of a child method must satisfy
any ensures clauses from its parent in addition to any it adds.

A refined method is allowed only if it does not invalidate any parent
lemmas that mention it.

A refining module can also introduce new `method` declarations or
definitions that do not exist in the refinement parent.

## 10.6. Lemma declarations

As lemmas are (ghost) methods, the description of method refinement from
the previous section also applies to lemma refinement.

A valid refinement is one that does not invalidate any proofs. A lemma
from a refinement parent must still be valid for the refinement result
of any method or lemma it mentions.

## 10.7. Function and predicate declarations

Function (and equivalently predicate) declarations can be refined as in
the following example.

<!-- %check-verify -->
```dafny
abstract module A {
  function F(x: int): (r: int)
    ensures r > x

  function G(x: int): (r: int)
    ensures r > x
  { x + 1 }
}

module B refines A {
  function F ...
  { x + 1 }

  function G ...
    ensures r == x + 1
}
```

Formally, a child `function` (or `predicate`) definition can refine a
parent `function` (or `predicate`) declaration or definition to

* provide a body missing in the parent,
* strengthen the postcondition of the parent function by adding one or more
  `ensures` clauses.

If the child provides the body, it can also provide a `by method` body. If the
parent has a body, the child inherits it, together with the parent's `by method`
body, if any.

The relation between the type signature of the parent and child function
is the same as for methods and lemmas, as described in the previous section.

A refining module can also introduce new `function` declarations or
definitions that do not exist in the refinement parent.


## 10.8. Class, trait and iterator declarations

Class, trait, and iterator declarations are refined as follows: 
- If a class (or trait or iterator, respectively) `C` in a refining parent contains a
member that is not matched by a same-named member in the class `C` in the refining module, or vice-versa, then that class is copied as is to the 
refinement result.
- When there are members with the same name in the class in the refinement parent and in the refining module, then the combination occurs 
according to the rules for that category of member.

Here is an example code snippet:
<!-- %check-verify -->
```dafny
abstract module P {
  class C {
    function F(): int
      ensures F() > 0
  }
}

module X refines P {
  class C ... {
    function F...
      ensures F() > 0
    { 1 }
  }
}
```

A member that overrides a trait member must meet the trait member's specification
(the override check). A refining module may change a trait member's specification, for
example by adding a postcondition, or it may give a class a parent, by refining an
abstract type into a class that extends a trait. In both cases, the refining module
makes the override check of every member that overrides the changed trait member, or
that now overrides a member of the new parent. It does so even when it inherits the
overriding member unchanged. A failure is reported at the inherited member, with the
refining module as a related location. An override pair that the refining module
inherits unchanged is not checked again.

A refining module may add fields to a class whose constructor it inherits unchanged. A
constructor must assign every field that is subject to definite-assignment rules before `new;`,
or by the end of its body if it has no `new;`. An inherited constructor cannot assign a field
that the refining module adds. So when the refining module adds such a field, it verifies the
inherited constructor's body, which reports the unassigned field at the inherited constructor,
with the refining module as a related location. To initialize the new field, the refining
module declares the constructor itself.

An iterator declaration that refines an inherited iterator is verified in the refining module.
If the refining declaration gives a body and the inherited iterator has none, the body must
establish the inherited `ensures` and `yield ensures` clauses in addition to any that the refining
declaration adds. If the inherited iterator has a body, the inherited clauses were verified with
that body, and only the added statements and clauses are checked. There is one exception, for methods
and iterators alike: if the refining module adds a statement to an inherited body that may change
something that the inherited code depends on, the whole body and all its clauses are checked again.
These statements are
- `new`, and a call to a method that may allocate objects,
- an assignment to a field of an imported class, or to the `_new` field of an iterator,
- an assignment to a field that the refining module adds, if the inherited code may observe that field
  (for example, through a function to which the refining module gives a body),
- a `modify` statement without a body, and a loop without a body.

With the option `--refinement-extends`, a class or trait declaration in a refining module may
add parent traits to the declaration it refines, by writing an `extends` clause after the `...`.

<!-- %no-check -->
```dafny
module A {
  trait T extends object {
    function Size(): nat
  }
  class C extends T {
    constructor () {}
    function Size(): nat { 2 }
  }
}

module B refines A {  // needs --refinement-extends
  trait Sized extends object {
    function Size(): nat
    predicate IsEmpty() { Size() == 0 }
  }
  trait T ... extends Sized {}
  method Test() {
    var c := new C();
    var s: Sized := c;
    assert !s.IsEmpty();
  }
}
```

The parents of `B.T` are the parents of `A.T`, followed by the added ones; a parent that is
named twice counts once. `B.T` is a type of `B`; `A.T` is unchanged. An added parent is checked
in the refining module as it would be on a new declaration, also where the text concerned is
inherited:

- The added parents are subject to the usual rules for an `extends` clause: no cycles, type
  arguments with the required characteristics, one instantiation of each generic parent, and
  the rule for a parent trait from another module.
- An inherited member of the refined type, or of a type below it, that has the name of a
  member of an added parent becomes an override of it. The refining module makes the
  override check, as described above. A field of the parent, and a function of the parent
  that has a body, cannot be redeclared, so a clash with one is an error.
- Every class below the refined type must implement the bodiless members of the added
  parent. A class that the refining module inherits is refined (`class C ... { }`) to add
  them.
- The fields of the added parent become fields of every class below the refined type, and
  each constructor of such a class, inherited or not, must leave them definitely assigned.
- A call in inherited text that the new overrides put on a cycle of calls is checked for
  termination in the refining module.
- A member of the added parent cannot capture a name that inherited text uses for another
  declaration.
- A refinement cannot make a trait a reference type: if the refined trait does not have
  `object` as an ancestor, no added parent may have it either.
- Under the default trait-extension termination rules (also selected explicitly by
  `--modular-termination`), the `decreases {:global}` bound of an inherited member that becomes
  an override must be below or equal to the bound in the added parent, a member that declares no bound inherits
  the parent's, and an inherited member that becomes an implementation of a member of another
  module that has no bound must be a leaf or have a bound of its own. If an inherited
  body acquires a bound from its new parent, its calls are checked against that bound
  in the refining module, even when its local call-graph component is unchanged.

A module that imports `A` abstractly and declares a type below `T` gets the same obligations
when the import is bound to `B`.

A datatype, codatatype or newtype adds parents with a different spelling and without the
option; see the next section.

## 10.9. Type declarations

Types can be refined in two ways:

- Turning an abstract type into a concrete type;
- Adding members to a datatype or a newtype.

For example, consider the following abstract module:

<!-- %check-verify %save Parent.tmp -->
```dafny
abstract module Parent {
  type T
  type B = bool
  type S = s: string | |s| > 0 witness "!"
  newtype Pos = n: nat | n > 0 witness 1
  datatype Bool = True | False
}
```

In this module, type `T` is opaque and hence can be refined with any type,
including class types.  Types `B`, `S`, `Pos`, and `Bool` are concrete and
cannot be refined further, except (for `Pos` and `Bool`) by giving them
additional members or attributes (or refining their existing members, if any).
Hence, the following are valid refinements:

<!-- %check-verify %use Parent.tmp -->
```dafny
module ChildWithTrait refines Parent {
  trait T {}
}

module ChildWithClass refines Parent {
  class T {}
}

module ChildWithSynonymType refines Parent {
  type T = bool
}

module ChildWithSubsetType refines Parent {
  type T = s: seq<int> | s != [] witness [0]
}

module ChildWithDataType refines Parent {
  datatype T = True | False
}

abstract module ChildWithExtraMembers refines Parent {
  newtype Pos ... {
    method Print() { print this; }
  }

  datatype Bool ... {
    function AsDafnyBool() : bool { this.True? }
  }
}
```

(The last example is marked `abstract` because it leaves `T` opaque.)

Note that datatype constructors, codatatype destructors, and newtype definitions
cannot be refined: it is not possible to add or remove `datatype` constructors,
nor to change destructors of a `codatatype`, nor to change the base
type, constraint, or witness of a `newtype`.

A refining datatype, codatatype or newtype may add parent traits, by writing an `extends`
clause before the `...`. (A datatype extends a trait under `--general-traits=datatype`, and a
newtype under `--general-traits=full`.) This needs no other option.

<!-- %no-check -->
```dafny
module A {
  datatype Color = Red | Green {
    function Code(): nat { if this == Red then 1 else 2 }
  }
}

module B refines A {
  trait Coded {
    function Code(): nat
    predicate IsFirst() { Code() == 1 }
  }
  datatype Color extends Coded ... {}
  method Test() {
    var c: Coded := Red;
    assert c.IsFirst();
  }
}
```

The parents of `B.Color` are the added ones and those of `A.Color`. An added parent is checked
in the refining module as it would be on a new declaration, by the rules listed for classes
and traits in the previous section: an inherited member with the name of a member of the added
parent becomes an override of it and is checked as one, the refined type must implement the
parent's bodiless members, a call in inherited text that a new override puts on a cycle is
checked for termination, and a member of the parent cannot capture a name that inherited text
uses for another declaration. A value type cannot have a reference type as a parent, and the
admission rules for the parents of a datatype apply to the added ones. A type parameter of a
datatype gets the characteristics that its parents require, so an added parent can make an
inherited use of the datatype an error in the refining module.

When a type takes arguments, its refinement must use the same type arguments
with the same type constraints and the same variance.
 
When a type has type constraints, these type constraints must be preserved by
refinement.  This means that a type declaration `type T(!new)` cannot be refined
by a `class T`, for example. Similarly, a `type T(00)` cannot be refined by a
subset type with a `witness *` clause.

The refinement of an abstract type with body-less members can include both a definition
for the type along with a body for the member, as in this example:
<!-- %check-verify -->
```dafny
abstract module P {
  type T3 {
    function ToString(): string
  }
}

module X refines P {
  newtype T3 = i | 0 <= i < 10 {
    function ToString... { "" }
  }
}
```

Note that type refinements are not required to include the `...` indicator that they are refining a parent type.

A type synonym cannot declare members, so by default it cannot refine an abstract type
with members.  With the option `--synonym-refines-abstract-type`, it can, when it has the
form `type T<X1, ..., Xn> = U<X1, ..., Xn>`: the right-hand side names a class, trait,
datatype, newtype or abstract type `U` declared in the refining module (and not in the
module it refines), applied to the synonym's own type parameters in order.  The members of
`T` are then merged into `U`, exactly as they would be merged into a declaration of `T`
itself: members of `T` that `U` does not declare are copied into `U`, and members that `U`
declares must refine those of `T`, with the same signatures (repeated syntactically, so a
type written `T` in the refined module is written `T` again, not `U`) and inheriting their
specifications.  The type parameters of `U` must agree with those of `T` as above, and
`T`'s type characteristics must hold of the synonym.  Each `U` can be the right-hand side
of only one such synonym.

<!-- %no-check -->
```dafny
abstract module A {
  type O { predicate i() }
}

module B refines A {  // needs --synonym-refines-abstract-type
  type T { predicate i() }
  type O = T
}
```

## 10.10. Statements

The refinement syntax (`...`) in statements is deprecated.

Where it is still used, the merged body contains every inherited statement. A statement that refines an
inherited one keeps the inherited labels, and a local variable declaration that refines an inherited one
keeps the inherited type. If the refining declaration omits a type that the inherited one gives, it gets that type.


## 10.11. Renaming parameters and type parameters {#sec-refinement-renaming}

With the option `--refinement-renaming`, a declaration in a refining module may rename what is
internal to the declaration it refines:

* the type parameters of a function, method, lemma, class, trait, datatype, newtype or abstract type,
* the out-parameters of a method or lemma, and the result of a function,
* the name by which a function, method, lemma or constructor refers to one of its own in-parameters.

The renaming goes by position. Everything that the refining declaration inherits (its
specification, default-valued parameters, body, and, for a type, the members that mention its type
parameters) is renamed with it: the inherited text means what it meant in the parent, with each
renamed name replaced by its new name.

An in-parameter has two names. Its _label_ is what a caller writes in a named argument, and it is
the name the parameter had where the declaration was first given; no refinement changes it. Its
local name is what the declaration's own specification and body use. So callers, including
inherited ones, are unaffected by a renaming.

<!-- %check-verify %options --refinement-renaming -->
```dafny
abstract module A {
  function Take<T>(s: seq<T>, n: nat): (r: seq<T>)
    requires n <= |s|
    ensures |r| == n
  {
    s[..n]
  }
  method Swap<T>(a: T, b: T) returns (c: T, d: T)
    ensures c == b && d == a
}

module B refines A {
  // the specification and the body are those of A.Take, in the new names
  function Take<Elem>(items: seq<Elem>, count: nat): (prefix: seq<Elem>)

  method Swap<V>(first: V, second: V) returns (x: V, y: V)
  {
    x, y := second, first;
  }

  method Test() {
    var p := Take(s := [1, 2, 3], n := 2);  // labels: the names given in A
    assert p == [1, 2];
  }
}
```

A renaming must not change what any name in the inherited text refers to. If the new name of a
parameter is the name of a variable, constant or type that the inherited text uses, or is bound
again inside the inherited text where the parameter is used, the refining module is rejected, and
the error names the two declarations. A renaming is also rejected if the old or the new name of a
parameter or type parameter is the name of a label that the inherited text names in a `reveal`
statement. Giving two parameters the same name is an error, as in any declaration. The number of
parameters and their modifiers must still agree with the parent, and a refining declaration still
cannot give a parameter a default value.

The type of a parameter, and the result type of a function, must be the type it is in the parent.
With the option it need not be written the same way. A refining module that gives a type a second
name can use that name in its signatures, and it can write an imported type with or without the
name of its module:

<!-- %check-verify %options --refinement-renaming -->
```dafny
abstract module Chains {
  type T
  function Next(t: T): T
}

module Lists refines Chains {
  datatype Node = Nil | Cons(tail: Node)
  type T = Node
  function Next(n: Node): Node {
    if n.Nil? then n else n.tail
  }
}
```

The two types are compared once the refining module's types are known, with type synonyms
replaced by what they stand for. A subset type and a newtype are types of their own, so `nat` does
not stand in for `int`. A type that the refining module knows only as an opaque type is the same as
no other type. Whatever the refining declaration writes, the declaration that results has the
types of the parent. The type of a `const` or a field and the bound of a type parameter must still
be written as in the parent.

The type parameters of an iterator cannot be renamed, nor can those of an abstract type with
members that a type synonym refines (`--synonym-refines-abstract-type`). When one module is refined
in several steps, each step may rename again; the labels remain those of the first declaration.
