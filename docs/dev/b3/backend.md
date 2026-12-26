# The experimental B3 backend

This is [P3](https://github.com/erniecohen/dafny/issues/120), the first vertical slice
of the [B3 campaign](https://github.com/erniecohen/dafny/issues/116). Real Dafny methods
go through Dafny's own translation, prelude included, are lowered to B3, and are proved
by the [B3 worker](worker.md) with the pinned Z3. The backend is experimental and
opt-in. Boogie stays the default. A [release zip](installation.md) includes the
worker and solver, so selecting B3 is sufficient there. In a source build use:

```sh
dafny verify program.dfy --verification-backend b3 \
  --b3-worker Source/DafnyB3.Worker/bin/Debug/net10.0/DafnyB3.Worker.dll
```

- `--verification-backend boogie|b3`: the backend. The default is `boogie`.
- `--b3-worker <path>`: the worker, as `DafnyB3.Worker.dll` (run with `dotnet`) or as
  its executable. Supply it to override the bundled worker or to run from a source build.
- `--b3-solver <path>`: the solver for the worker and shared frontend. See the
  [solver lookup order](installation.md#worker-and-solver-lookup).

`dafny verify`, `build`, `run`, `test` and `translate` accept the backend on the CLI and in a
project file. The compiling commands verify with B3 before they compile. The
[option inventory](options.md) describes the command and project capability gate.

## Where it sits

The backend plugs into the backend-neutral seam of
[P1](https://github.com/erniecohen/dafny/issues/118), after the shared pre-VC
translation. It receives the same Boogie program the native backend receives, and
resolves and type-checks it. It then selects the implementations the native backend
would verify: `--filter-symbol`, `{:verify false}` and the rest select exactly as
natively. It never creates a Boogie verification task, a VC or a prover. A test
substitutes a native prover that records every request and fails it: under `b3`,
the program verifies and the prover is never asked; under the default backend, the
same run asks it and fails.

Each selected implementation is one work item with one verdict, under its native
identity. So the CLI summary accounts for every selected implementation, as it does
natively.

## Obligations

The lowering (`Source/DafnyDriver/B3/B3Lowering.cs`) walks one implementation in
program order and numbers its checked sites:

- each `assert`;
- each checked `requires` of each call;
- each checked `ensures` at each `return`, and at the end if control can fall off it.

For each site it emits one B3 program. That program checks the site and assumes every
other site, in the same position, as Boogie assumes an assertion after checking it.
The worker proves each program separately.

A B3 program may generate several solver goals as the verifier explores its
paths. The worker passes `--verification-time-limit` to Z3 for each check and
allows up to five extra seconds for the solver exchange. The driver starts a
watchdog for the goal limit plus 30 seconds and renews it on each correlated
`goal-completed` frame. The extra time covers startup, processing between
goals, and final reporting and cleanup. A unit can keep running while it
finishes goals, even when their total time exceeds a single watchdog interval.

A goal timeout is inconclusive. If the solver stalls beyond its exchange cap,
the worker kills the solver session and reports the timeout. If the worker
stops making progress or fails to exit within the watchdog interval, the driver
kills it and reports a tool error. Only the complete manifest and a matching
exit status can establish a result. These deadlines run only in B3 and leave
native verification output and resource counts byte-identical.

Boogie does not always assume an assertion after checking it: Dafny emits
`assert {:subsumption 0}` for some checks, and after those Boogie assumes nothing
([Wlp](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/VCGeneration/Wlp.cs#L265)).
B3 ignores the attribute and assumes every site after it. The argument below shows
that this proves nothing false, but B3 may then verify a correct program that native
Boogie rejects, when a later check needs the earlier assertion as a hypothesis and the
solver does not derive it again.

This is sound. Take an execution that violates some checked site, and let `k` be the
first site it violates. Every site before `k` holds on that execution, so the
execution is also an execution of program `k`, and the check at `k` fails there. So
if every program is proved, no execution violates a site.

Around the sites, the lowering keeps Boogie's meaning:

- the implementation assumes the where clauses of the global variables, of its
  parameters and of the locals it uses, and all its `requires`, free ones included; the
  where clause of a local it never uses is not assumed, since Boogie removes that local
  first;
- each `return` checks the checked `ensures` in order, and assumes each free
  `ensures {:always_assume}`;
- a call checks the checked `requires` in order, and assumes each free
  `requires {:always_assume}`. It then havocs the globals the callee modifies and its
  outputs, assumes the where clauses of those globals and of the *callee's* output
  formals, and the callee's `ensures`, before it assigns the targets. It never
  assumes the where clause of a caller's target, which Boogie does not assume either;
- `havoc x, y` havocs both, then assumes both where clauses.

"State, old and calls" below gives each rule with the place in the pinned Boogie that
it follows ([P5](https://github.com/erniecohen/dafny/issues/122)).

## The fragment

The slice models variables of the *modeled sorts*: parameters, outputs and locals. The
modeled sorts are `int`, `bool`, `real`, positive-width bitvectors, and every Boogie
type constructor without arguments after type synonyms are expanded ([P4](https://github.com/erniecohen/dafny/issues/121),
M1; see "Sorts" below), and every map type without type parameters over modeled sorts
(M3; see "Maps" below), also where a type variable among its components stands for a
native type ([P7](https://github.com/erniecohen/dafny/issues/124) M4; see "Polymorphism" below). Polymorphic functions and axioms over types are specialized at
the types in use (M4; see "Polymorphism" below). Within it, the lowering covers:

- **Statements:** assignment, simultaneous assignment, assignment to a map location,
  havoc, assume, assert, calls,
  `if` with or without a guard, `return`, `while` with its invariants and unlabeled
  `break`, and `goto` forward to a label of an enclosing statement list (P6; see "Loops"
  below). `hide`, `reveal`, `push` and `pop` control axiom availability at a check,
  also across joins, loops and gotos. See "Definition visibility" below.
- **Expressions:** literals; the arithmetic, comparison and logical operators (the
  arithmetic and ordering ones over `int` and `real`); typed bitvector operations; equality, `if then else` and `let` over
  every modeled sort; map reads and writes; lambdas (M5, see "Lambdas" below); `old`; and `forall`/`exists` over the modeled sorts, with their
  positive triggers. Each trigger stays one multi-term pattern; one that cannot be
  lowered is dropped whole, which only steers instantiation. Negative triggers are
  dropped. A quantifier over no variables, as in Dafny's axioms for an extreme predicate
  without parameters, is lowered to its body, as natively: B3's syntax has no empty
  binder.
  B3 writes a conditional as `if guard then-branch else else-branch`, with
  nothing between the guard and the branch, so the lowering parenthesizes the guard: a
  guard that ends in a name would otherwise read as a call when the branch starts with
  `(` ([issue 771](https://github.com/erniecohen/dafny/issues/771)). The right-hand
  side of a `let` is parenthesized for the same reason.
  No right-hand side of a B3 `val` binding holds a binder: the vendored B3
  drops the incarnations of variables bound there (`Incarnations.CreateForBoundVariables`
  extends the incarnations from before the right-hand side), and its substitution then
  halts on them. A `let` inside a right-hand side, also under `old` or as an operand of
  a rotation (which binds its operands), floats out ahead of the binding. Every bound
  name is fresh and every term total, so this only reorders definitions. A right-hand
  side that contains a quantifier is not bound but substituted for its variable. A
  later right-hand side that reads that variable then contains the quantifier too, so
  it is substituted as well ([issue 747](https://github.com/erniecohen/dafny/issues/747)).
  Each use copies the value, so a chain of such bindings can grow exponentially: a
  right-hand side of more than 1 Mi characters that would be substituted puts the
  expression outside the fragment. A trigger that reads such a variable is dropped,
  since a pattern cannot contain a quantifier.
- **Variables:** parameters, outputs, locals and global variables of the modeled sorts
  (globals since P5).
- **Symbols:** functions and constants of the modeled sorts. A function's body is lowered
  when it can be, and otherwise the function is uninterpreted. A call of an `{:inline}`
  function is replaced by the function's body, as natively. See "Inline functions" below.
- **Axioms:** with declaration pruning enabled, the pinned Boogie's declaration
  dependency graph bounds the candidate set before axiom lowering. Within that
  set, B3 lowers relevant axioms and repeats as new symbols and type instances
  come into use. It lowers each axiom whole or drops it. See "Definition visibility"
  for the roots and the effect of hiding.

A one-argument function marked `{:identity}`, such as `Lit`, `LitInt` or `LitReal`,
is replaced by its argument when it does not change the type. The attribute alone
is not trusted. The program must also define the function as the identity: either
its body is its argument, or an axiom states exactly `forall x :: f(x) == x`, as
Dafny's prelude does for each of the three. That axiom is an assumption of the
Boogie program anyway.

An identity stays a function, with its definition, in an obligation where a trigger
needs it ([issue 788](https://github.com/erniecohen/dafny/issues/788)). Dafny unrolls
a call at literal arguments without spending fuel, by an axiom triggered on
`f($LS(ly), Lit(n))`. With `Lit` erased, that axiom was out of use, so `Fib(3)` could
not be computed. Kept with the trigger `f($LS(ly), n)`, it would match every call and
unroll without bound. So B3 lowers the obligation with the identities erased and looks at
each axiom that the declaration graph admits. If one of its triggers
mentions an erased identity, and every other symbol of that trigger is in use, B3 lowers the
obligation again with the trigger's identities kept as functions, everywhere in the program,
as natively. It repeats this until no trigger needs another. An axiom that erasure makes a
reflexive equation, as Dafny's that move `Lit` through `$Box`, needs nothing by itself. Where
keeping an identity exceeds the bounds of specialization, the program of the previous
round is used. An erased identity still counts as a root of the declaration graph, as
natively. No axiom is added that the Boogie program does not have. An obligation whose
identities no trigger needs gets the same program as before.

**Weights.** Dafny gives its literal axiom `{:weight 3}`, which limits how deep the solver unrolls it:
each instance costs its weight on top of the cost of the terms that led to it, and the solver puts an
instance off above a threshold. The lowering passes on a quantifier's weight as Boogie does. It reads the
first `{:weight}` with one argument, if that is an integer literal, and writes it unless it is 1, the
default; 0 is written. A quantifier inside another has its own weight. Boogie cannot read a weight above
31 bits, and there B3 uses the default. The vendored B3 carries the weight as an optional part of a
quantifier, `forall x: int weight 3 pattern f(x) ...`, from its parser to the solver's `:weight`
([README](../../../ThirdParty/B3/README.md)). A quantifier without a weight gives the same text as before,
and so do the axioms that B3 generates itself. A weight changes no meaning, only which instances the
solver tries.

A lambda's own weight counts only under `/freeVarLambdaLifting`, as natively: Boogie's default lifting makes the
weight's literal a parameter of the lifted function, like any other literal.

The threshold itself differs. Dafny raises Z3's `smt.qi.eager_threshold` from 10 to 44 for native
verification. B3 passes no such option (see [the solver shim](solver-shim.md)), so it unrolls a call at a
literal argument less deeply than native verification. It proves `Fib(10) == 55`, but neither `Fib(12) == 144` nor the
assertion `G(10) == 5` in `dafny4/Bug120.dfy`; native verification proves all three, and B3 without weights did too.
B3 with 44 proves them, but then exhausts a limit of 2,000,000 on `pow2` in `dafny1/pow2.dfy` and on
`InsertBalanced_A` and `InsertBalanced_B` in `dafny4/Regression16.dfy`, which it proves with 10.

`old(e)` reads each global variable in `e` in the old state: its value on entry to the
implementation, or, in a callee's `ensures` at a call, its value before the call. Every
other variable keeps its meaning inside `old`, as in Boogie ("State, old and calls").

### Names

Every symbol gets a canonical B3 name, a function of its Boogie name and its kind only
(`Source/DafnyDriver/B3/B3Names.cs`). So the same symbol has the same name in every
obligation's program, whatever order the lowering meets it in.

- A type is `T.e`, a function `F.e`, a constant `C.e` and a variable of the
  implementation `V.e`, where `e` encodes the Boogie name. An instance of a polymorphic
  function at the sorts `s1`, ..., `sn` is `I.e`, where `e` encodes `f<s1,...,sn>` (M4).
  Names the lowering makes up, such as bound variables, temporaries, function formals
  and map sorts, are `G.` followed by a word and a number.
- `e` keeps ASCII letters, digits and `_`, and escapes every other character, `$`
  included. The punctuation of Boogie identifiers, and the `<`, `,` and `>` of instance
  names, are `$` and one letter from `g` to `z` (`.` is `$p`, `#` is `$h`, `$` is `$s`).
  Anything else is `$` and four hexadecimal digits of its UTF-16 code unit. An escape
  begins with the one character that is never kept, and the character after it gives
  its width (a letter past `f`: one; a hexadecimal digit: four), so the encoding is
  injective. Boogie names are unique within a kind, and no Boogie name or B3 sort
  contains `<`, `,` or `>`, so distinct symbols and instances get distinct names.
- B3 derives names of its own: `f..p` and `f..tag` for a function, and `x%n` and
  `x%old` for incarnations. A canonical name contains exactly one dot and no `%`, so it
  is never one of those, never a B3 keyword and never an SMT reserved word.

### Sorts

`int`, `bool`, `real` and each positive-width bitvector sort are built in. A modeled
nominal sort is a Boogie type constructor of arity zero, after synonyms are expanded, such as Dafny's `Ty`, `Box`, `ref`,
`Field`, `char`, `DatatypeType`, `LayerType`, `Seq`, `Set`, `Map` or `HandleType`, and
`ORDINAL`, a synonym of `Box`. Each becomes a B3 `type` of its own, declared when it is
first used. Distinct constructors are distinct sorts. None is merged with `int` or
with another.

This adds no fact. A B3 `type` is an uninterpreted, nonempty SMT sort, as a Boogie type
constructor is. Take any model of the Boogie program. Interpret each B3 sort as the
domain of its Boogie type, and each lowered function and constant as the Boogie one.
That is a model of the lowered program: every lowered axiom, assumption and function
body is a Boogie one, read in the same domains. So whatever the B3 program proves holds
in every model of the Boogie program. The argument needs the sorts to be distinct. A
merged sort would identify two domains, and a Boogie type with a single element would
then force every value of the other sort to be equal. The tests check the sorts in the
lowered text, and check that single-element axiom semantically.

#### Unique constants

The `unique` constants of one Boogie type are pairwise distinct, as in Boogie
([issue 771](https://github.com/erniecohen/dafny/issues/771)). Dafny relies on this for
field names, datatype constructors and type tags: a callee's field-granularity frame,
`(o, f) != (this, x)`, needs `f != x`. Each sort with a unique constant in use gets a
function `G.uniqueN` from the sort to `int`, and each unique constant of that sort in use
gets its own number: `axiom (G.uniqueN(C.c()) == k)`. So any two of them differ.

This adds no fact that the Boogie program does not state. Boogie makes all the unique
constants of a type distinct; the lowering numbers only those in use, a subset. Given a
model of the Boogie program, interpret `G.uniqueN` as the map from each numbered constant
to its number, and everything else to 0: it is a model of the lowered program. Constants
of different types are never related, since a sort is one Boogie type. A constant that
is not `unique` gets no number. Boogie's partial orders over constants (`extends`) are
not modeled; Dafny's translation uses none.

These types are not modeled, so any variable, symbol or check that mentions one is
handled as below: a type constructor with arguments, a constructor with a `{:builtin}`
interpretation, a Boogie `datatype`, a map type with type parameters or with an index
or result that is not modeled, an undetermined type variable, and raw Boogie `bv0`.

Where the fragment cannot express something, the lowering only weakens what it
assumes, and never what it checks:

- an assumption, a where clause, a callee `ensures` or an axiom is dropped;
- a value is replaced by an arbitrary one (`reinit`);
- a guard becomes a nondeterministic choice;
- a function becomes uninterpreted;
- an expression too deep to lower on the lowering's stack is treated as one the
  fragment cannot express. The lowering runs on a thread of its own with a 256 MB
  stack (`B3VerificationWork.LoweringStackBytes`), so how deep it goes does not
  depend on the thread that runs the work, and a string literal of thousands of
  characters, nested one level per character, is lowered whole
  ([issue 767](https://github.com/erniecohen/dafny/issues/767)).

Every variable outside the fragment (a global of a sort that is not modeled among
them) is left out entirely, so no lowered expression can read it.

### Maps

**The reference semantics is the pinned arguments encoding.** Dafny sets Boogie's
type encoding to `:a` (`TypeEncodingMethod = Arguments` in `DafnyOptions`, checked by
`ThePinnedTypeEncodingIsArguments`). Under it, the pinned Boogie
([TypeErasureArguments](https://github.com/erniecohen/boogie/blob/677b5f6cfd74207612865adf1ecc08887ae15953/Source/VCExpr/TypeErasure/TypeErasureArguments.cs#L359))
gives each map type a select and a store function and exactly two kinds of axiom:

- **R0**, read over the same write: `select(store(m, i, v), i) == v`. The fork's
  repair guards it, for a native result type, by the value being canonical (its
  encoding decodes to itself);
- **R1**, read over another write, one axiom per index coordinate *k*:
  `i_k == j_k || select(store(m, i, v), j) == select(m, j)`.

There is no extensionality axiom: two maps that agree at every index are not thereby
equal. Native Boogie switches a program with no polymorphism at all to its monomorphic
encoding and extensional SMT arrays, whatever was asked for. No program Dafny produces
is monomorphic (its prelude is not), so that never happens to Dafny's output.
`AMonomorphicProgramIsNativelyExtensional` records the difference on hand-written Boogie,
where the lowering is the weaker of the two.

**The lowering.** Each map type whose indexes and result are modeled sorts becomes a
B3 sort `G.mapN`, one per signature: the sorts of all the indexes and of the result,
in order. It gets `G.selectN` and `G.storeN`, n-ary in the indexes, and R0 and one R1
per index coordinate, each with the pattern of its read. Reads `m[i, j]` and writes
`m[i, j := v]` lower to them. A map type with type parameters (`<a>[Field a]a`) is not
modeled yet ([P4](https://github.com/erniecohen/dafny/issues/121), M4). Dafny's own
`Map#Equal`, `IMap#Equal` and collection extensionality are prelude axioms over other
functions, and are lowered like any other axiom.

**Why the axioms hold.** Interpret each map sort as the domain `U` of the pinned
encoding, `G.selectN(m, i)` as the encoding's select at the encoded indexes, decoded
at the result type, and `G.storeN(m, i, v)` as its store of the encoded value. For a
non-native index or result type, encoding and decoding are the identity; for `int`
and `bool` they are the encoding's casts, and decoding an encoded value gives it back
(the casts' forward axiom, which the repair keeps). So an encoded B3 value is
canonical, R0's guard holds, and B3's R0 follows. Distinct B3 indexes have distinct
encodings, so B3's R1 follows from the encoding's R1 for the same coordinate. The
model-extension argument under "Sorts" then carries over: whatever the B3 program
proves holds in every model of the Boogie program.

**Controls** (`B3LoweringTests`, each compared with native Boogie under `:a`):

- *Positive:* R0, over `int` and `bool` results; R1 in each coordinate of a two-index
  map, and in the coordinate that differs; nested heap-like updates
  `h[o := h[o][f := v]]`, read at the same and at other references and fields; both
  laws stated universally; a map equal to itself.
- *Negative:* a wrong value; a wrong index; the coordinate that does not differ; a
  nested read at another reference; two maps equal at every index are not proved
  equal, nor is a write of the value already there.
- *Vacuity:* `assert false` fails with both laws instantiated.
- *Structure:* five signatures give five sorts and exactly the eleven axioms R0 and R1
  call for; a polymorphic map is unsupported, with its reason, as is a map type without
  indexes (`[]int`), which Dafny never emits.

### Inline functions

Boogie gives a function a body exactly when it is `{:inline}`, and expands each call of it,
in a trigger too, when it translates to the solver's language. The prelude's `read` and
`update` of the heap are such functions, so natively a trigger on `read` is a trigger on map
selects, and matches a read of a later heap once its updates are resolved. The lowering
expands the calls in the same way
([issue 789](https://github.com/erniecohen/dafny/issues/789)); with a call left in the
trigger, the facts about the elements of `new int[3](i => i)` matched nothing.

- **The expansion** lowers the body with only the formals in scope, each standing for its
  lowered argument, at the types of the instance, with the casts a call would have. Binders
  in the body get fresh names, so nothing is captured. Calls inside the body are expanded in
  turn. The body is the function's definition, so this adds no assumption.
- **Patterns.** At the top of a trigger's term, a comparison `e == literal` or
  `e != literal` that comes from a body becomes `e`, as Boogie prints it. Other arithmetic,
  orderings and equalities stay in the pattern, as natively. A trigger is dropped whole if its
  expansion has a quantifier, another Boolean operator or a conditional, is a variable or
  constant alone, or misses a bound variable. Z3 ignores such a pattern natively, with a
  warning (it reports an error for a variable alone or a quantifier), and B3 would reject a
  program whose pattern misses a bound variable. A quantifier left without patterns gets the
  ones that Z3 infers.
- **Bounds.** A function whose fully expanded body has more than 1000 nodes is not expanded,
  nor is a call whose copied arguments would take more than 64 Ki characters. Such a call
  stays a call of a declared function with its definition as an axiom, which loses only
  matching. The size is computed before anything is expanded, so nested calls cannot make the
  lowering exponential. A function that can reach itself through inline bodies is not
  expanded either; Boogie rejects such a program before it gets here. The same holds for a
  body outside the fragment.
- **Choice of axioms.** Boogie prunes the program before it expands it. So an expanded
  function still counts as mentioned, with its type instance, for the relevance of axioms, for
  reachability and for the visibility rules, as if the call were still there.

### Polymorphism

**Instances.** A call of a polymorphic function carries its type arguments, which
Boogie's type checker determines. Each distinct list of their sorts makes an instance:
a B3 function of its own, `I.e` with `e` the encoding of `f<s1,...,sn>`, whose formals,
result and body are the function's at those types. `$Box<int>`, `$Box<DatatypeType>` and
`$Unbox<int>` are three functions. A type argument that is not a modeled sort, or a type
variable nothing determines, leaves the call outside the fragment.

**The carrier at the native sorts.** In the pinned arguments encoding a value of a type
variable is a value of the carrier `U`, also where the variable stands for `int` or
`bool`. The program's ints and bools cross into `U` by casts, with one law,
`U2Int(Int2U(n)) == n`; the reverse cast `Int2U(U2Int(u)) == u` is deliberately not
part of the encoding, since with it every value of `U` would be an int and, at `bool`,
`U` would have at most two elements. So at `int` or `bool` the positions of a type
variable in an instance or an axiom instance have the sort `G.U`, declared with the
casts `G.int2U`, `G.U2int`, `G.bool2U`, `G.U2bool` and only the left-inverse law, and
never the sort `int` or `bool`: `$Box<int>` is `G.U -> T.Box`, and a quantifier over
`T` at `int` ranges over all of `U`, not over the image of the ints. A call casts an
argument from `int` into `G.U` and its result back, where the caller has an int, as the
encoding does (`Int2U(U2Int(t))` for an int at a `U` position); a value that stays in
`U`, one call's result passed to another at the same type variable, is not cast. A map
type with a type variable at a native type among its components is read through its
carrier view ("Maps at a native type variable" below).

The pinned Boogie keeps `real` and every bitvector width native too
([TypeErasure](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/VCExpr/TypeErasure/TypeErasure.cs),
`UnchangedType`), and `GetTypeCasts` gives each such type the same pair of casts with
the same single law: `real_2_U` and `U_2_real` with `U_2_real(real_2_U(x)) == x`,
triggered on `real_2_U(x)`, and likewise `bv8_2_U` and `U_2_bv8` for `bv8`. The
arguments encoding's reverse-cast axiom is `true` for every one of them
(`TypeErasureArguments.GenReverseCastAxiom`), and its other cast axioms are `true` as
well. Its call normal form casts a value of any native type, not only `int`, that reaches
a `U` position (`OpTypeEraserArguments.AssembleOpExpression`). P7 milestone 3
([issue 124](https://github.com/erniecohen/dafny/issues/124)) follows it: at `real` or
at a positive width `N`, a type-variable position has the sort `G.U`, with the casts
`G.real2U` and `G.U2real`, or `G.bvN_2U` and `G.U2bvN` (the underscore keeps the width
apart from the cast), and only the left-inverse law, triggered on the cast into `G.U`.
`int` and `bool` keep their casts as before, declared together; the casts of `real` and
of each width are declared only where an instance uses them. So `$Box<real>` is
`G.U -> T.Box`, `$Unbox($Box(r)): real` lowers to `G.U2real(I.$sUnbox$lreal$g(I.$sBox$lreal$g(G.real2U(V.r))))`,
and boxes of a real, an int and a bitvector are neither equal nor distinct, as natively:
all share the carrier and no law relates their casts. A type variable at Boogie's raw
`bv0` stays outside the fragment, since `bv0` is not a modeled sort. A map of reals or bitvectors passed whole at a type variable, such as
`$Box<[int]real>`, is a value of its own map sort, not a native one, and needs no cast.

**Axioms over types.** Only an axiom's own top-level `forall<T>` may bind types; a
quantifier over types anywhere else is outside the fragment, and an `exists<T>` is
never instantiated. Such an axiom is instantiated at the types the instances in use
determine: each call of a polymorphic function in it is matched against each instance
of that function in use, and each type variable takes every type a match gives it.
New instances in the instantiated axioms are matched again, to a fixpoint, so `AtLayer`
at `[LayerType]Box` comes in with the map sort of M3. An axiom whose type variables no
instance determines is dropped and recorded.

**Identity per instance.** `{:identity}` is applied at an instance only where the call
and its argument have the same sort there, besides the program defining the function as
the identity. A function `Conv<T, U>` defined as the identity at `T = U` is
uninterpreted at `Conv<int, bool>`.

**Bounds.** Specialization stops at 1,000 instances of functions, 1,000 instances of
axioms, or a type argument nested deeper than 8. Past any of them the obligation is
unsupported with the bound it passed; nothing is truncated. An axiom such as
`forall<T> x: T, m: [int]T :: F(x) ==> F(m)` makes ever deeper map types and hits the
depth bound.

**Why it is sound.** Under the pinned arguments encoding a type argument is an ordinary
argument of the function, a type code, and a type variable of an axiom is an ordinary
bound variable over type codes. An instance is the Boogie function with that argument
fixed to the type's code. Its formals and result are values of the Boogie domain of
their sort: at a type variable that is the carrier `U` itself, interpreted as `G.U`,
also at `int` and `bool`; at a modeled monomorphic sort the sort's own domain. So it is
a definable function in any model of the Boogie program. An axiom's instance is the
axiom with its type variables fixed and nothing else changed (a value variable of a type
variable still ranges over all of `U`): a consequence of the axiom. The casts are the
encoding's own, with only the law it has. None of this adds a fact. For the casts at
`real` and the bitvector widths (P7 M3) the model extension is the same: interpret
`G.U` as the domain `U` of the pinned encoding, and `G.real2U`, `G.U2real`, `G.bvN_2U`
and `G.U2bvN` as its `real_2_U`, `U_2_real`, `bvN_2_U` and `U_2_bvN`. Each declared law
is the encoding's `typeInv` axiom for that type, so it holds in every model of the
encoded Boogie program, and a lowered call is the encoded call: its arguments cast into
`U` exactly where the encoding casts them, and its result cast back where the caller
has the native type. No reverse law, and no law between the casts of different types,
is declared, so nothing identifies `U` with the reals or with the words of a width.

**Controls** (`B3LoweringTests`, each compared with native Boogie):

- *Positive:* `$Unbox($Box(x)) == x` at `int`, `bool` and a datatype; `Lit` through
  `$Box`; `AtLayer` over a map sort; boxing injective at one type; `Conv<int, int>` is
  the identity.
- *Negative:* the reverse law `$Box($Unbox(b)) == b`, which no box has, at `int` and at a nominal
  type (at `int` the cast normal form alone would refute it, so the nominal row is the one
  that catches the law); `$Box` of
  different types neither equal nor distinct; a wrong value; `Conv<int, bool>` not the
  identity; and `assert false` with the laws instantiated. From the review of M4: no
  reverse cast, at `int` or `bool`, through one call's result passed to another at a
  type variable (`forall<T> x: T :: Q(g(x))` with `forall i: int :: !Q(i)` does not
  give `false`), and an existential over a type variable at `bool` does not bound the
  number of boxes.
- *Unsupported:* the expansive axiom above, with its bound; an axiom over types no
  instance determines is recorded as lost.
- *Structure:* instances are named by their sorts, a type variable at `int` is in
  `G.U` with the casts at the call, and no instance is declared that nothing uses.

**Controls at real and the bitvectors** (P7 M3, `B3LoweringTests`, each compared with
native Boogie):

- *Positive:* `$Unbox($Box(x)) == x` at `real`, `bv8` and `bv16`; `Lit` through `$Box`;
  boxing injective at `real` and at `bv8`; a generic body (`Id<T>`) at both, with native
  arithmetic, division and extract on what comes out of the carrier; one call's result
  passed to another; a map of reals boxed whole; and int, real and `bv8` boxes in one
  check.
- *Negative:* the reverse law at `real` and at `bv8`; boxes of a real and an int, of a
  real and a `bv8`, and of `bv8` and `bv16` neither equal nor distinct; distinct reals do
  not box alike; a wrong value through `$Unbox` and through `Id`; and `assert false`
  with the laws and both casts instantiated. The review counterexamples of M4, at `real`,
  `bv8` and `bv16`: no reverse cast through one call's result passed to another, and an
  existential over a type variable at the native sort does not bound the number of boxes.
- *Structure:* the casts of `real` and `bv8` are declared, each with its left-inverse law
  triggered on the cast into `G.U`; no reverse law; one `G.U`; and no cast of `int` or
  of `bv16` where no instance uses them.

The Dafny regression `git-issue-124-b3-casts.dfy` runs one program under both
backends and requires the same report: reals and bitvectors boxed in sequences, sets,
maps and datatypes and passed through generic functions, a bitvector converted through
`int` to `real` and back from a generic position, a false assertion about a real and
one about a bitvector read through a type variable, and `assert false` after the casts
are in context.

**Maps at a native type variable** (P7 M4, [issue 124](https://github.com/erniecohen/dafny/issues/124)).
In the pinned arguments encoding every map is a value of `U`, whatever its type. Each
abstracted map type has one select and one store, which take the type arguments and give
and take every index and the value in `U`
([MapTypeAbstractionBuilderArguments](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/VCExpr/TypeErasure/TypeErasureArguments.cs),
`GenSelectStoreFunctions`). A read or write casts each component of a native type into
`U`, and the result of a read back, while a component whose type is a type variable is
already in `U` and is not cast (`OpTypeEraserArguments.AssembleOpExpression`). So
`[LayerType]A` at `A := int` and `[LayerType]int` are one map, read by one select at the
same type arguments; only the casts around it differ.

The lowering follows. A map type keeps the sort of its ground signature, `G.mapN`,
whatever its type variables stand for. A map sort read or written where a component is a
type variable at a native type gets a *carrier view*, `G.selectUN` and `G.storeUN` over
the same sort, with each component of a native type (`int`, `bool`, `real` or a
positive-width bitvector) in `G.U` and each other component in its own sort, for which the
encoding's casts are the identity. The view has the encoding's R0, guarded at a native
result by the value being canonical (`G.real2U(G.U2real(v)) == v` at `real`), as the
repaired encoding guards it at that result type, and one R1 per index coordinate. Two
definitions tie the map's own select and store to the view, as the encoding reads and
writes the map at its ground types; for `[int]real`,

    G.selectN(m, i) == G.U2real(G.selectUN(m, G.int2U(i)))
    G.storeN(m, i, v) == G.storeUN(m, G.int2U(i), G.real2U(v))

each with the pattern of its left side. A read or write where a component is a type
variable at a native type goes to the view: each component of a native type in the
access is cast into `G.U`, each type-variable component is passed as it is, and a read's
result is cast back where the access has a native type. A lambda whose map has such a
component is read through the view in its axiom. A map sort that no such access reaches
gets no view, so the lowering of the rest is unchanged, and the default Boogie route is
not touched.

*Why the axioms hold.* Interpret `G.mapN` as `U`, as under "Maps", `G.selectUN` and
`G.storeUN` as the encoding's select and store at the type arguments of the ground
signature, and `G.selectN` and `G.storeN` as before: the encoding's select at the encoded
indexes, decoded, and its store of the encoded indexes and value. The two definitions
then hold by construction. The view's R0 and R1 are the encoding's R0, with the same
guard, and R1 at those type arguments. The ground R0 and R1 follow from the view's
through the definitions, since an encoded B3 value is canonical and the encoding is
injective, so they stay consistent with them. No axiom is added beyond the encoding's
own, and the model-extension argument under "Sorts" carries over.

*One difference from native Boogie*, which B3 already had at nominal types. Native Boogie
lifts a lambda in the body of a polymorphic function, or of an axiom over types, without
the type parameters it mentions: the type in the lifted lambda's axiom is a fresh
constant, so native proves nothing about the lambda at an instance. B3 lowers the
occurrence at the instance's types ("Lambdas" below) and proves, for example,
`Const(r)[i] == r` for `function Const<K, V>(v: V): [K]V { (lambda k: K :: v) }`. That
is B3 proving more than native Boogie on hand-written Boogie, from the lambda's own
definition; Dafny's translation has no lambda in a polymorphic declaration.

Dafny's translation reaches none of this today: the prelude's one map over a type
variable is `AtLayer`'s, and the translation instantiates `AtLayer` only at `HandleType`.
So no Dafny regression is added, and the acceptance corpus is expected not to move.

**Polymorphic maps** (`<a>[Field a]a`) are a different design and stay outside the
fragment. Their select and store take the type argument of each access as a term, and R1
then also separates two accesses at different type arguments. B3 has no type terms: the
plan is one view per type argument in use, over one map sort, with R0 and R1 per view and
R1 across views stated per pair of distinct type arguments, and the same carrier casts at
a native type argument. Dafny's translation no longer emits a polymorphic map (its heap is
`[ref][Field]Box`), so nothing in the corpus needs it.

**Controls at maps over a native type variable** (P7 M4, `B3LoweringTests`, each compared
with native Boogie):

- *Positive:* a generic read (`Get`, `AtLayer`) is the ground read, and a generic write
  (`Put`) the ground write, at `int`, `bool`, `real` and `bv8`, in index and in result
  positions; a read over a write, through either, at the same index and at another; a
  generic read of a nested map; and a value read back through a generic body (`Probe`),
  also one call's result passed to another at the type variable.
- *Negative:* a wrong value, a wrong index and another index through a type-variable
  position, at a real and a bitvector; a write of the value already there is not the same
  map (no extensionality); and a quantifier over the type variable at `real` and at `bool`
  ranges over the whole carrier, so the guarded R0 does not read back a value that need
  not be canonical (`(forall x: V :: m[0 := x][0] == x)` is not proved).
- *Vacuity:* `assert false` fails with the view, both definitions, a lambda and the casts
  of `int`, `bool`, `real` and `bv8` instantiated.
- *Lambdas:* a constant map and a one-point update lifted in a generic body are proved by
  B3 and not by native Boogie, for the reason above; a wrong value is reported by both.
- *Structure:* the view's select and store are declared over the map sort with the
  carrier at the native components, its R0 guarded, one R1, and both definitions; a map
  read only at its ground types gets no view.

### Lambdas

**Lifting.** Each lambda occurrence becomes a fresh function `G.lambdaN` whose
parameters are the variables the lambda captures, in the order they first occur in
its body, and whose result is the lambda's map sort. Its one axiom is

    forall caps, args :: {select(L(caps), args)} select(L(caps), args) == body

and the lambda's value is `L` applied to the captures' current values, so a capture
keeps the value it had when the lambda was evaluated, whatever is assigned to its
variable later. The body is lowered over the axiom's own bound variables, never the
enclosing scope's names, so the substitution cannot capture. This per-occurrence lifting
is the route only where B3 does not share Boogie's templates (below): under
`/freeVarLambdaLifting`, inside a declaration B3 specializes over types, and for the few
bodies whose template B3 does not reproduce. Elsewhere alpha-equivalent occurrences share
one function, as natively: both prove `(lambda y: int :: y) == (lambda v: int :: v)`.
A lambda over types, a lambda whose map sort is not modeled, and one with a rejected
attribute stay outside the fragment; a lambda whose map has a type variable at a native
type among its components is read through the map's carrier view (see "Polymorphism"). An occurrence is lowered at the types bound where it is (in an
instance of a polymorphic function or of an axiom over types), so one occurrence at two
types is two functions, each with its body at its own types.

**State** ([P5](https://github.com/erniecohen/dafny/issues/122) M2). A lambda that
reads the state captures it where the lambda is evaluated. A global variable free in its
body is a capture like any other, at its current value. A global free inside an `old` in
its body is a capture of its own, at its value in the old state of that point: on entry
in the body and in the implementation's `ensures`, before the call in a callee's
`ensures`. A global read both in and out of `old` is two captures. Inside `old` every
other variable keeps its current value, so it is an ordinary capture; and inside the
lifted body `old(g)` reads the old-state capture. A lambda under an `old` reads its globals
in the old state, as any expression there does. This is how Boogie reads a lambda, from
its source (release `v3.5.5+review.cd626498`, commit `9687b100`; the pinned
`v3.5.5+review.f252aed0` differs only in two fixes of the same lifting,
[796](https://github.com/erniecohen/dafny/issues/796) and
[797](https://github.com/erniecohen/dafny/issues/797), which make it follow these rules
where it did not):

- Boogie lifts every lambda before it verifies anything
  ([PreProcessProgramVerification](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/ExecutionEngine/ExecutionEngine.cs#L682)
  calls `LambdaHelper.ExpandLambdas`), so the lifted function's arguments are ordinary
  expressions of the implementation, read in its states like any other.
- Dafny leaves `/freeVarLambdaLifting` off, so Boogie lifts by
  [LiftLambdaMaxHoles](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/LambdaHelper.cs#L388). It first replaces each
  global `g` free inside an `old` in the body by `old(g)`, and drops the `old` around it
  ([L392-L406](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/LambdaHelper.cs#L392-L406)); `OldFinder` collects the
  variables free inside `old`, and only globals are replaced
  ([L397](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/LambdaHelper.cs#L397)).
- Then every maximal subexpression without the lambda's bound variables, a global and an
  `old(g)` included
  ([VisitIdentifierExpr](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/MaxHolesLambdaLifter.cs#L117),
  [VisitOldExpr](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/MaxHolesLambdaLifter.cs#L475)), becomes a parameter of
  the lifted function, and the lambda is the function applied to those expressions where
  the lambda was ([L359-L452](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/MaxHolesLambdaLifter.cs#L321-L450)). The
  axiom quantifies over every value of the parameters.

The `/freeVarLambdaLifting` route
([LiftLambdaFreeVars](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/LambdaHelper.cs#L196)) reads the same values: a free
global is a parameter at its current value, and a global under `old` a parameter at
`old(g)`.

So the value of a lambda that reads the state is fixed where it is evaluated: a later
assignment, havoc or call changes the globals, not the map. Without globals, `old` is the
identity inside a lambda, as everywhere else.

**Why it is sound.** The axiom is the one Boogie's own lambda lifting gives the lambda:
interpret `L(caps)` as the map that Boogie's lifted function denotes at the values its
parameters, the holes, take when the captures have those values (each hole is an
expression over the captures: a variable, a global, `old(g)`, or a term over them), and
the axiom holds in every model of the Boogie program, because Boogie's axiom holds for
every value of the holes. The captures of a lambda that reads the state are the values
Boogie's holes take at the same point: the current incarnation of a global, and for
`old(g)` the incarnation Boogie's substitution of old expressions gives it there, which is
the one `old` reads outside lambdas ("State, old and calls"). Lifting each occurrence on
its own only makes fewer maps known equal.

**Templates (P5 M3, M5).** Outside those cases B3 follows Boogie's maximal-hole lifting
([MaxHolesLambdaLifter](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/MaxHolesLambdaLifter.cs#L321-L450),
[LambdaLiftingMaxHolesFiller](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/LambdaLiftingMaxHolesFiller.cs))
and reads the shared expression graph as input. M3 did so for unary predicates with a
first-order body; M5 covers every lambda without attributes or type parameters: any number
of bound variables, any result type, and quantifiers, lets, lambdas and `old` in the body.

- A *hole* is a maximal subexpression that reads none of the variables the lambda binds,
  its own and those of the quantifiers, lets and lambdas inside it. Literals, constants,
  globals and `old(g)` are holes, as in Boogie. Each occurrence of a hole is a parameter of
  its own, in the order the holes occur.
- A quantifier or let inside the body stays in the template, with its triggers, and so
  does its own bound variable. A quantifier that reads no bound variable at all is a hole.
- Boogie lifts a lambda inside the body first, so in the outer template it is a call of
  its lifted function on its own holes. A lambda inside that reads none of the outer
  variables is therefore a hole; one that does stays in the template, with the outer
  template's holes replaced in its body, and is lowered as any lambda is: by its own
  template.
- Before lifting, Boogie replaces each global `g` read inside an `old` by `old(g)` and
  drops the `old`
  ([LiftLambdaMaxHoles](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/LambdaHelper.cs#L388)).
  An `old` around a hole stays with the hole, `old(e)` being `e` with each global read in
  the old state. An `old` around an expression that reads a bound variable is dropped,
  and each hole inside it is evaluated under `old`: `(lambda y: int :: old(g + y))` is the
  template of `(lambda y: int :: old(g) + y)`, with the hole `old(g)`.

B3 shares a function when two templates have the same map type and agree under the
positional renaming of every bound variable, holes included: the same operators and
function declarations, the same types and actual type arguments, the same quantifier
kinds, triggers and attributes, the same lets. Each application evaluates its own hole
expressions, in the state at that occurrence.

Boogie memoizes the lifted lambdas by alpha equality
([LiftedLambdas](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/LambdaHelper.cs#L14-L31),
[AlphaEquality](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/AlphaEquality.cs)).
B3's comparison is the stricter of the two: alpha equality renames bound variables by
position and the holes by first occurrence, which for two templates of the same shape is
the positional renaming, and its `NAryExpr` equality ignores type arguments, which B3
compares. So the shared B3 function can be interpreted by Boogie's one function for those
lambdas. Independently of Boogie, the sharing is sound in B3 itself: substituting an
occurrence's hole expressions for the template's parameters recovers that occurrence's
body, so the pointwise definition gives each occurrence its own value.

B3 keeps the occurrence's own function where the body reads a bound variable in an
expression of a kind it does not template, or in a quantifier, let or lambda over types
or with attributes. Boogie compares attributes by `QKeyValue.Equals`, which compares their
parameter lists by reference, so it never identifies two distinct occurrences whose
templates contain an attributed binder, and B3 does not either: with `{:qid "a"}` on the
quantifier inside, two otherwise alpha-equivalent lambdas are not proved equal by either.
Dafny puts attributes on most of its quantifiers, so a lambda with a quantifier inside is
usually unshared on both sides. Elsewhere in this list B3 is the weaker of the two.

In `InSetComprehension`, the finite-image membership assumption is guarded by
equality with the characteristic map. The precondition and postcondition each
refer to the conversion of that map. Separate lifted names prevented the
membership assumption from reaching the conversion used in the contracts.
For an inferred decreases tuple with `reads xs` and `xs: seq<object>`, the reads
set is the first component. Its comparison uses characteristic maps with holes
for the sequence at each occurrence. In particular, the fact for `xs[1..]` and
the check for the temporary holding that slice have the same template. The
subset check can now use the membership fact before comparing the sequence ranks.

**Controls** (`B3LoweringTests`, each compared with native Boogie):

- *Positive:* application; a capture read after its local is reassigned; a lambda in
  a quantifier and a quantifier in a lambda; a lambda in a lambda; lambdas of two map
  sorts with the same body text.
- *Negative:* equal bodies over different captures are not equal; a wrong value; a
  capture is not another variable; `assert false` with the axiom instantiated.
- *From the review of M5:* a lambda in an axiom over types, instantiated at two types,
  does not give one instance's body to the other (with `P` true at one type and false
  at the other, the second instance's value is not known true), and at the first type
  its value follows.
- *Structure:* where B3 does not share templates, two equal occurrences are two
  functions, each over its captures, with the axiom triggered on its application, and
  two alpha-equivalent lambdas are not proved equal (under free-variable lifting).
- *Templates (P5 M5), each compared with native Boogie:* positive: alpha-equivalent
  lambdas of two bound variables, with a quantifier with a trigger, with a let, with a
  lambda inside that reads the outer variable and one that does not, and with `old`
  around a bound variable, are equal maps; holes with equal values make equal maps; a
  hole under `old` reads the old state. Negative: templates that differ in the order of
  the bound variables or of an operator's arguments (equal maps, which neither proves
  without extensionality), in a quantifier's kind or trigger, in where a nested bound
  variable is read, in a let, or in a lambda inside; equal templates over different
  holes, a global's old and current value among them. Vacuity: `assert false` fails with
  a shared template's axiom instantiated. Structure: alpha-equivalent occurrences are one
  function over their maximal holes, each applied to its own; a hole under a dropped
  `old` is passed the entry value. An attributed quantifier or let inside: two otherwise
  alpha-equivalent lambdas are proved equal by neither (negative), by both without the
  attribute (positive), and each occurrence keeps its own function (structure). The
  template comparison does not look at attributes; the one guard is that an attributed
  binder reading a bound variable makes the template unsupported, and the mutation run
  removes it for quantifiers and lets separately. The controls declare one polymorphic function, as
  every program Dafny produces does: a monomorphic program is natively encoded with
  extensional arrays, which prove lambdas equal pointwise.
- *State (P5 M2), each compared with native Boogie:* positive: a lambda reads a global
  where it is evaluated, after a later assignment and a later call; `old` in a lambda
  reads the entry state; both in one lambda; a lambda under `old`; a lambda in a lambda
  over both states; a lambda in a callee's `ensures` reads `old` before the call; a lambda
  in the implementation's `ensures` reads the entry state, at every return. Negative:
  the map does not follow a later assignment or call; `old` in a lambda is not the
  current state; a callee's `old` in a lambda is neither the state after the call nor the
  entry state; lambdas over different globals are not equal. Vacuity: `assert false`
  fails with the axiom instantiated over both states. Structure: a global read in and
  out of `old` is two captures, passed `O.g` and `S.g`.

### State, old and calls

[P5](https://github.com/erniecohen/dafny/issues/122) models the global variables and
the calls' frames. Each rule below is the pinned Boogie's (release
`v3.5.5+review.1f559969` of erniecohen/boogie, commit `11a0df7b`, which this line built
against when P5 began), read from its source, not presumed; the links are to that commit.
The line now builds against `v3.5.5+review.f252aed0` (commit `8765f036`); none of the
files cited here differs between the two commits.

- **Globals.** Each global variable of a modeled sort is a variable of the B3 program,
  `S.e`, arbitrary at the start: an implementation may start in any state. Dafny's heap
  is one: its type is `[ref][Field]Box`, a map type without type parameters (M3), so
  reads, updates, `old($Heap)` and the frames of calls are now lowered. A global of a
  sort that is not modeled is left out, as before.
- **Entry.** Boogie assumes the where clauses of every global variable, then of the
  parameters and locals, then every `requires`, free or not
  ([PassifyImpl](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/VCGeneration/VerificationConditionGenerator.cs#L672),
  [InjectPreconditions](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/VCGeneration/ConditionGeneration.cs#L230)). The lowering
  does the same, with one exception. Before it verifies, Dafny's native route runs
  `ExecutionEngine.EliminateDeadVariables`
  ([UnusedVarEliminator](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/Analysis/UnusedVarEliminator.cs)),
  which keeps only the locals a `VariableCollector` finds in the implementation's blocks,
  its procedure and its formals. The collector does not visit where clauses
  (`ReadOnlyVisitor.VisitTypedIdent` visits only the type), so a local that is read only
  in a where clause, its own or another's, is removed together with its where clause,
  and natively that clause is assumed nowhere. The lowering runs the same collector over
  the implementation and does not assume the where clause of such a local. The local is
  still a B3 variable, arbitrary, as the removed local's raw name is when another where
  clause reads it. Until this was fixed the lowering assumed those clauses, and that was
  unsound relative to native: `var d: bool where false; assert false;` verified under B3
  and failed natively. No Dafny program is known to have been affected: it would take an
  unused local whose where clause is unsatisfiable, or constrains a global.
- **Entry old.** In the body and in the implementation's `ensures`, `old(g)` is `g` on
  entry: Boogie maps each modified global to its initial incarnation, and leaves the
  others, which the implementation cannot change, at their current value, the same one
  ([ComputeOldExpressionSubstitution](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/VCGeneration/ConditionGeneration.cs#L853)).
  The lowering keeps every modeled global's entry value, `O.e`, before any statement,
  and reads `old(g)` as it. `old` changes nothing but globals: inside it, parameters
  and locals keep their current values, in Boogie too
  ([ReplacingOldSubstituter](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/Core/Duplicator.cs#L1050)).
- **Returns.** At each `return`, and at the end if control can fall off it, each checked
  `ensures` is checked and each free `ensures {:always_assume}` assumed, in order; a
  free `ensures` without it is neither
  ([InjectPostConditions](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/VCGeneration/Transformations/DesugarReturns.cs#L80)).
- **Calls** follow Boogie's desugaring of a call
  ([CallCmd.ComputeDesugaring](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/Core/AST/Commands/CallCmd.cs#L720)), step by step:
  1. the arguments are evaluated, in the current state, into temporaries;
  2. each checked `requires` is checked (together, with a wildcard argument: below) and
     each free `requires {:always_assume}` assumed, in order ([L828](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/Core/AST/Commands/CallCmd.cs#L828)). A `free call`
     checks none; it assumes only the always-assumed free ones. `old` cannot occur in a
     `requires` (Boogie resolves it in one state);
  3. the value of each global in the callee's `modifies` is kept;
  4. those globals and the outputs are havocked together; the outputs are fresh
     temporaries, not the targets;
  5. then the where clauses of everything havocked are assumed: the callee's output
     formals' (over the arguments, the outputs and the new state) and the globals' own
     ([L996](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/Core/AST/Commands/CallCmd.cs#L996),
     [TurnIntoPassiveCmd](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/VCGeneration/ConditionGeneration.cs#L1283)). Never the
     where clause of a caller's target, and never one of a callee's input;
  6. every `ensures` of the callee, free or not, is assumed, with `old(g)` the value kept
     in step 3 for a global in the frame, and the current value for any other global,
     which the call did not change ([L1019](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/Core/AST/Commands/CallCmd.cs#L1019));
  7. the targets are assigned the outputs, in order
     ([L1054](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/Core/AST/Commands/CallCmd.cs#L1054)).

  So a target that is also in the frame ends with the output's value, and an `ensures`
  about that global speaks of the frame's new value, not of the target. A global the
  callee does not modify keeps its value. Boogie's type checker makes the callee's
  `modifies` part of the caller's, and makes every global an implementation assigns part
  of its own ([CheckAssignments](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/Core/AST/Commands/AbsyCmd.cs#L170)), and the lowering
  only receives programs that type-check. An asynchronous call is outside the fragment.
- **Wildcard arguments** (P5 M4). A call argument may be a wildcard, `call P(*)`: a
  null argument of the `CallCmd`. The pinned parser accepts none
  ([CallParams](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/BoogiePL.atg#L1335)), and Dafny's translation builds none, but the
  resolver, the type checker and the desugaring handle one, so the lowering follows the
  desugaring ([L750](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/AST/Commands/CallCmd.cs#L750)–[L935](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/AST/Commands/CallCmd.cs#L935)):
  1. each wildcard is a fresh temporary, havocked, with no where clause;
  2. the checked `requires` are not checked one by one: Boogie checks one assertion, at the
     call and with the call's attributes, `exists w :: Pre1 && ... && Prek`, over the
     wildcards, with the other formals the arguments' values
     ([L886](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/AST/Commands/CallCmd.cs#L886)). With none checked, in a `free call`, it
     is `exists w :: true`. The lowering makes it one obligation, an assertion, and assumes
     it after the site as it assumes any other;
  3. then every `requires` that is not free is assumed over the arguments and the
     temporaries, *a free call's too* ([L915](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/AST/Commands/CallCmd.cs#L915)). So
     `free call F(*)` with `requires false` makes the rest of the path vacuous natively,
     and in the lowering, while `free call F()` assumes nothing;
  4. the rest of the call is as above, with the temporaries for the wildcards: the
     `ensures` speak of the values step 3 constrains.

  The existential has no trigger. Z3 infers one from the `requires` (an uninterpreted
  function application), natively and in B3 alike; over arithmetic alone, such as
  `exists x :: 0 < x && x < 5`, neither proves it. A free `requires {:always_assume}` is
  assumed before the check, by Boogie with the existential's bound variable substituted
  outside its binder ([L869](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/AST/Commands/CallCmd.cs#L869)); native verification of
  such a program fails with an internal error. The lowering assumes one that reads no
  wildcard, and drops, recording the loss, one that reads a wildcard. Before M4 a
  `requires` that read a wildcard was unsupported, and an `ensures` or assumption that
  read one was dropped.
- **Havoc.** `havoc x, y` havocs every variable, then assumes every where clause, so
  where clauses that read each other see the new values
  ([L1283](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/VCGeneration/ConditionGeneration.cs#L1283)).
  During passification Boogie also copies the procedure's output where clauses onto the
  implementation's outputs
  ([GetParamWhereClauses](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/VCGeneration/ConditionGeneration.cs#L392-L405)),
  so natively a havoc of an output assumes the procedure's where clause. The lowering
  assumes that clause only on entry, and is the weaker of the two: with
  `returns (r: int where r > 0)` on the procedure, `havoc r; assert r > 0` verifies
  natively and fails under B3. Apart from these, and the premature assumption below, a
  where clause is assumed nowhere else.
- **Assignment to a map location.** `m[i] := v` assigns `m := m[i := v]`, by Boogie's own
  rewriting ([AsSimpleAssignCmd](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/Core/AST/Commands/AbsyCmd.cs#L603), which passification
  applies, [L1116](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/VCGeneration/ConditionGeneration.cs#L1116)). Before P5 the lowering
  skipped such a target, so the map kept its old value; that was unsound
  (`assume a[0] == 0; a[0] := 1; assert a[0] == 0` verified). Dafny's translation does
  not emit one into a modeled map, so no Dafny program was affected.

**Where the lowering is weaker than Boogie.** When Boogie enters the block of a call, it
assumes the where clauses of the call's local temporaries, the outputs among them,
before it checks the `requires` and before the havoc
([TurnIntoPassiveCmd](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/VCGeneration/ConditionGeneration.cs#L1335)).
It assumes them as written, without substituting the current incarnations, which it
does for every other passive command. So a global is read at its initial incarnation,
its value on entry to the implementation, the value `old` reads; and the call's
temporaries are raw variables, distinct from their incarnations and otherwise
unconstrained. With `returns (r: int where g > 0)`, the assumption is that `g` was
positive on entry: where `g` has not changed since entry, native Boogie proves the
callee's `requires g > 0`, and `old(g) > 0` after the call; after `g := 0` it does not
prove the `requires`. The lowering never takes that premature assumption, and assumes
the where clause only after the havoc, so there it is the weaker of the two. A where
clause that reads only the outputs, as Dafny's do, is unaffected: the raw outputs are
arbitrary.

**Why it is sound.** Every assumption the lowering adds is one Boogie makes at the same
point of the same path, over the same values: the B3 program's states are Boogie's, with
the frame value and the entry value as the incarnations Boogie keeps for them. So each
B3 program is Boogie's program for that site, after Boogie's removal of unused locals,
less the assumptions it cannot lower (and less the premature one and the output where
clause at a havoc above), and whatever it proves, Boogie proves. The one exception is
an assertion Dafny marks `{:subsumption 0}`, which B3 assumes after checking it and
Boogie does not ("Obligations"): that assumption holds on every execution that reaches
a later site, so it proves nothing false, but it may let B3 verify a correct program that
native Boogie rejects.

**Controls** (`B3LoweringTests`, each compared with native Boogie):

- *Positive:* a call changes exactly its frame; its `ensures` reads `old` before the call,
  two calls in sequence compose, and the implementation's own `ensures` reads `old` on
  entry; an `ensures` reads a global outside the frame in its `old`; an argument is
  evaluated before the havoc; a target in the frame takes the output; an output is also
  an argument; a frame global's where clause is assumed after the call; simultaneous
  assignment of globals; cross-dependent where clauses after a havoc; a free `ensures` of
  the callee assumed at the call; a `free call`; map location assignments, nested ones
  included.
- *Negative:* a modified global is havocked; `old` in the callee's `ensures` is not the
  entry state, nor the state after the call; a target in the frame does not keep the
  frame's value; a where clause re-assumed only for what was havocked; a free `requires`
  is not assumed at a call without `{:always_assume}`, and a free call assumes none; an
  `ensures` failing at only one of two returns fails there and only there; an earlier
  failure stays in the aggregate when a later site learns its condition; the map
  assignment counterexample above.
- *Vacuity:* `assert false` fails after a call with its `ensures` assumed.
- *Wildcards (P5 M4), each compared with native Boogie:* positive: the existential is
  proved from the other argument's value and from the state, a wildcard's value after the
  call satisfies the `requires` that the `ensures` then reads, and a free call with a
  wildcard assumes the `requires`, `false` included; negative: the `requires` must hold
  together (two requires each witnessed by a different value fail together), the other
  argument and the state are read, nothing more is known of a wildcard's value, a free
  call's assumed `requires` gives no more than it says, and an existential over
  arithmetic alone is not proved; vacuity: `assert false` fails after the call. Structure:
  one obligation, an assertion of an existential, per call; an always-assumed free
  `requires` over a wildcard is dropped and recorded, where native Boogie fails.
- *Weaker than native:* the premature where clause above, where native proves the
  `requires` only while the global is unchanged since entry (after `g := 0` both fail);
  the procedure's output where clause at a havoc of the output.
- *Unused locals (review of this note, W1), each compared with native Boogie prepared as
  Dafny prepares it:* negative: the two counterexamples, `var dead: int where g > 0` with
  `ensures g > 0`, and `var d: bool where false; assert false`; a local read only in
  another local's where clause, whose own where clause is not assumed (the other's still
  is). Positive: the where clause of a local that is read, assigned or havocked; a local
  read in another's where clause and elsewhere. Vacuity: `assert false` fails with a used
  local's where clause assumed. The test's native run now prepares the program as
  Dafny's route does (`EliminateDeadVariables`, `CollectModifies`, `CoalesceBlocks`,
  `Inline`); no other control's native verdict changed.
- *Structure:* the lowered text declares the global, keeps its entry value, and havocs only
  the frame.

### Attributes and builtins

Every Boogie attribute the lowering meets is looked up in one table
(`Source/DafnyDriver/B3/B3Attributes.cs`, [P4](https://github.com/erniecohen/dafny/issues/121)
M2). It lists each attribute that Dafny's translation and its prelude emit, and the
ones Boogie interprets that they could carry. An attribute is *honored* (the lowering
implements its meaning), *ignored* (it only names, reports, steers the search, or splits
or selects checks, so ignoring it adds no fact), or *rejected*. An
attribute that is not in the table is rejected, so an unknown one never passes
silently.

What carries a rejected attribute is not modeled:

- an assumption, a free contract, a where clause or an axiom is dropped, and the loss
  is recorded;
- a checked assertion, `requires` or `ensures` is unsupported;
- a function, constant, type or variable is left out, so whatever mentions it is
  handled as above;
- a quantifier or `let` cannot be lowered;
- an implementation, its procedure, or a call (or a formal of the callee) makes the
  whole implementation unsupported.

The typed bitvector allowlist below interprets a `{:bvbuiltin}` on a function call.
Other solver interpretations are unsupported. An unsupported builtin in a checked
condition makes the check unsupported. When only an assumption uses it, B3 drops
the assumption and records the reason.

Ignoring an attribute can only make B3 check more than Boogie does. With
`{:selective_checking}`, for example, Boogie assumes the assertions before
`{:start_checking_here}`, and B3 checks them all. Boogie itself hides a declaration
marked `{:ignore}`, so the lowering never sees one.

| Attribute | Disposition | Effect |
| --- | --- | --- |
| `{:identity}` | honored | a call of a one-argument function is its argument, only where the program defines the function as the identity |
| `{:inline}` | honored | a call of a function is expanded to its body, in a trigger too, as natively; a call to an inlined procedure makes the implementation unsupported |
| `{:always_assume}` | honored | a free requires or ensures is assumed only with it, as natively |
| `{:verify}` | honored | selects implementations exactly as natively |
| `{:include_dep}` | honored | an axiom becomes relevant through any symbol it mentions, as in Boogie's pruning |
| `{:weight}` | honored | the solver gets a quantifier's weight, as natively; it only steers instantiation |
| `{:timeLimit}` | honored | the wall-clock limit in seconds of each obligation of the implementation, in place of the run's, as natively; outside 1 to 600 the implementation is unsupported |
| `{:rlimit}` | honored | the resource limit of each obligation of the implementation, in place of the run's, as natively; 0 is no limit |
| `{:keep}` | ignored | forces Boogie's pruning to keep a declaration; B3's relevance may leave it out, which only weakens |
| `{:id}` | ignored | names or reports a site; no fact depends on it |
| `{:verboseName}` | ignored | names or reports a site; no fact depends on it |
| `{:checksum}` | ignored | names or reports a site; no fact depends on it |
| `{:captureState}` | ignored | names or reports a site; no fact depends on it |
| `{:qid}` | ignored | names or reports a site; no fact depends on it |
| `{:skolemid}` | ignored | names or reports a site; no fact depends on it |
| `{:error}` | ignored | names or reports a site; no fact depends on it |
| `{:msg}` | ignored | names or reports a site; no fact depends on it |
| `{:extern}` | ignored | marks a symbol as implemented elsewhere; no verification meaning |
| `{:never_pattern}` | ignored | steers the solver's search or instantiation; a fact never depends on it |
| `{:nopats}` | ignored | steers the solver's search or instantiation; a fact never depends on it |
| `{:trigger}` | ignored | Boogie itself ignores this attribute; the patterns are the quantifier's triggers |
| `{:smt_option}` | mapped on implementations for Dafny's arithmetic and injectivity settings | other attributes with this key steer solver search or instantiation |
| `{:subsumption}` | ignored | whether a checked assertion is assumed afterwards; B3 assumes it, which its own proof justifies |
| `{:minimize}` | ignored | orders counterexamples; the assumption it decorates is kept |
| `{:maximize}` | ignored | orders counterexamples; the assumption it decorates is kept |
| `{:split_here}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:split}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:isolate}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:focus}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:partition}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:vcs_split_on_every_assert}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:isolate_assertions}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:allow_path_isolation}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:vcs_max_cost}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:vcs_max_keep_going_splits}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:vcs_max_splits}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:selective_checking}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:start_checking_here}` | ignored | splits, selects or focuses Boogie's checks; B3 checks every site of the implementation, so at most it checks more |
| `{:testEntry}` | ignored | test generation only |
| `{:testInline}` | ignored | test generation only |
| `{:builtin}` | rejected | a symbol with a solver interpretation that the lowering does not model |
| `{:bvbuiltin}` | checked on function calls | the typed allowlist under “Bitvectors” interprets it at a matching signature |
| `{:ignore}` | rejected | its effect on what Boogie includes is not modeled |
| `{:assumption}` | rejected | an assumption variable, whose treatment is not modeled |
| `{:assumption_variable_initialization}` | rejected | initializes an assumption variable |

### Native numbers

P7 milestone 1 adds the concrete `real` carrier. Its correspondence is with
[Boogie2VCExpr](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/VCExpr/Boogie2VCExpr.cs)
and the pinned
[SMT-LIB linearizer](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Provers/SMTLib/SMTLibLineariser.cs).
Both backends interpret the lowered expressions in the same SMT sorts.

| Boogie input | B3 and SMT representation |
| --- | --- |
| `real`, including monomorphic signatures and bound variables | B3 `real`, SMT `Real` |
| `BigDec` literal | The exact magnitude from Boogie's decimal formatter, with negation for a signed literal. B3 carries the fractional digits as a string constrained to nonempty decimal digits, so leading zeros survive parsing and printing. |
| Addition, subtraction, multiplication, negation and order | The corresponding SMT arithmetic operator, with homogeneous integer or real operands |
| `RealDiv` | SMT `/` on reals. As in Boogie, each integer operand is first embedded with `to_real`. B3's input grammar requires those embeddings explicitly. |
| Arithmetic coercions `real(e)` and `int(e)` | B3 `@to_real(e)` and `@to_int(e)`, which emit SMT `to_real` and `to_int` with fixed operand and result sorts. `to_int` is floor, including for negative fractions. |
| Integer `div` and `mod` | The existing SMT `div` and `mod`, including for negative operands |

The prelude defines `Real`, `Int` and `_System.real.Floor` using these typed
coercions. The normal function-definition path lowers their bodies. The operator
table uses Boogie's typed nodes, so a function name or attribute spelling cannot
declare a new interpretation. Divisor and integral-conversion checks remain
ordinary obligations. No theory axiom or assumed side condition is introduced.
`Pow` and other unhandled operators still give the ordinary unsupported result.

#### Bitvectors

P7 milestone 2 gives each positive width its own B3 sort `@bvN` and SMT
`(_ BitVec N)`. Its correspondence uses the same pinned Boogie sources as the
real encoding. `Boogie2VCExpr` preserves each literal's magnitude and width and
the extract and concat operands. The linearizer prints the literal bits in hex
or binary, converts the exclusive extract end to an inclusive high bit, and
prints concat with its high operand first.

| Boogie input | B3 and SMT representation |
| --- | --- |
| `BvConst` with magnitude `v` and width `N` | `@bv_literal[N, v]()` emits `(_ bvV N)` for the exact nonnegative magnitude. The checker requires that the magnitude fit the width. |
| `x[end:start]`, or the typed `(_ extract high low)` builtin used inside Dafny's lambdas | `@extract[high, low](x)` emits `((_ extract high low) x)`. For a node, `high = end - 1`. The bits run from `low` through `high` inclusive. |
| `high ++ low`, or the typed `concat` builtin | `@concat(high, low)` emits SMT `concat`. The result width is the sum of the operand widths. |
| `bvnot`; `bvand`, `bvor`, `bvxor`; `bvadd`, `bvsub`, `bvmul`, `bvudiv`, `bvurem`; `bvshl`, `bvlshr` | The corresponding SMT operator with the same positive width on every operand and the result. Overflow wraps modulo `2^N` at width `N`. A logical shift by a count at least the width returns zero. |
| `bvult`, `bvule`, `bvugt`, `bvuge` | The corresponding unsigned SMT comparison, with two operands of the same positive width and a Boolean result. |
| Indexed `int2bv`, and `bv2int` | B3 emits the standard SMT-LIB operators `(_ int_to_bv N)` and `ubv_to_int`. Under the pinned Z3 they agree with Boogie's spellings: the residue modulo `2^N`, and the unsigned natural value, respectively. The emitted Dafny wrapper remains a separate function, with its existing triggered range and equality axiom handled by the ordinary axiom path. |
| `ext_rotate_left`, `ext_rotate_right` | At power-of-two widths, B3 reduces the unsigned count modulo the width and combines two opposite logical shifts by OR. A raw use at another width is unsupported. Dafny already emits a body with two shifts for those widths. |

The allowlist checks the attribute and both the declared and call-site sorts.
Additional rejected attributes, unexpected arities, unknown operators and
mismatched signatures fail closed. The worker also checks the signatures before
producing solver expressions. Other shifts, signed operators and indexed
builtins are outside the allowlist.

For the portable rotate encoding, let `r = n mod N`. Both `r` and `N - r` fit a
word of width `N`. When `r > 0`, the two shifts place disjoint pieces of the word
at the destination bit positions, wrapping bits past the end. When `r == 0`,
one shift retains the word and the other shifts by `N`, producing zero. This
implements the same total operation at the widths where Dafny emits the
extended Z3 builtin. See [the native rotation fix](../bitvector-rotation-soundness.md)
for the reason those builtins are restricted to power-of-two widths.

Dafny's shift, divisor, conversion and rotation checks remain ordinary
obligations. The SMT operations are total and add no assumptions about their
operands. The arithmetic operators and the unsigned conversion wrapper are
interpreted as in a model of the pinned encoding. B3 adds no theory axiom.

`Bv0` expands to Dafny's prelude synonym `int`. Its literals are integer zero
and its operations have inline zero or Boolean bodies. They lower through the
existing integer and function-definition paths. B3 rejects a raw Boogie
bitvector type of width zero, so no SMT BV0 is emitted.

### Definition visibility

Dafny uses ordinary Boogie function arguments and axioms for fuel and reveal
permissions. Recursive calls consume the emitted layer argument, and the
definition axiom retains its layer, reveal and can-call guards. Revealing an
opaque function supplies the translated reveal lemma's facts, such as its fuel
equations, or the translated side effect of a statement expression. In a scope
that only provides a member, the translator can omit its definition entirely.
B3 lowers these expressions and ordinary calls as before. The translation emits
a Boogie hide or reveal command only in a body with hiding. A reveal of a labeled
assertion also emits the corresponding ordinary path assumption.

At the P7 baseline, a reachable Boogie hide or reveal command rejected the
implementation and push and pop had no effect. A hideable axiom could still
enter the background through B3's broad mention rule even when native Boogie
had no incoming edge for it. For example, a raw `hideable axiom f() == 42`
with no trigger, owner, `{:include_dep}` or `{:keep}` could prove
`assert f() == 42` in B3 only. This is a difference in proof strength. The axiom
was already a premise of the source Boogie program. The pinned parser
represents axiom hiding as the `hideable` keyword (`Axiom.CanHide`) and the
function exception as `revealed function` (`Function.AlwaysRevealed`).
`{:hidden}` has no visibility meaning in that version. B3's attribute checks
reject it as an unknown attribute.

A source census of the P7 baseline found no hide statements in the 50-case
acceptance corpus. Five cases mention reveal and four of those mention opaque
definitions. Their native and B3 verdicts already agree. Among direct verifier
lit runs, eight sources use wildcard hide syntax and five use named hide
syntax. Two more files resolve only. The compiler and persistent translation
harnesses each have one additional named-hide fixture. These counts bound the
lit impact. For example, `revealMethods.dfy` stops in resolution, whereas
`revealFunctions.dfy` emits wildcard hiding and lexical scope commands. Some
files need independently unsupported flags or features. Wildcard and named
hiding with lexical restoration therefore rank first. Reveal-only bodies
already use the fuel and permission path.

**The availability rule.** A check records the current wildcard default and
the set of functions that differ from it. The entry state reveals everything.
A named command edits one exception, a wildcard sets the default and clears the
exceptions, a push saves the current state and a pop restores it. Prelude
functions marked always revealed stay available. The pinned
[reveal-state analysis](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/VCGeneration/Prune/RevealedAnalysis.cs)
and [pruner](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/VCGeneration/Prune/Pruner.cs)
operate at native split granularity. B3 checks one obligation at a time.
As with a native isolated assertion, the roots for hideable declarations come
from the paths that reach that check, through its condition. A later command
and an arm cut off by a return or a literal false predicate contribute no
roots. The pruner's dependency graph and graph traversal are reused on those
roots and its keep roots. A hideable axiom can enter through an available function edge or through
a constant or keep root. At a joint trigger, the graph traversal tests every
parent, so all function parents of the edge must be revealed. A declaration
can have more than one incoming route. Hiding a function leaves its symbol,
non-hideable axioms and ordinary path facts available.

**Declaration pruning.** With no hide/reveal commands, the roots are the
symbols used by the lowered implementation before any axioms are lowered, and
every function is revealed. With hide/reveal commands, the per-check roots and
mask above apply. Boogie's graph bounds both hideable and non-hideable axioms.
It has edges for declaration ownership, triggers and explicit dependencies
such as `{:include_dep}`. A mention alone does not make a ground type axiom
reachable through every symbol in that axiom. For example, a subset check
using `$Is` does not thereby see the type axiom of an unrelated constant.
That axiom would expose the constant's symbol and could pull in its definition,
including during verification of the constant's own initializer.
A datatype witness under `--member-invariants` has the same shape
([issue 764](https://github.com/erniecohen/dafny/issues/764),
[issue 765](https://github.com/erniecohen/dafny/issues/765)): its type axiom
`$Is(witness, T)` and its definition stay out of the check of the witness
against the invariant, and out of every check that does not read the witness,
so the check cannot follow from the axioms it is meant to justify.
`git-issue-764.dfy`, `git-issue-765.dfy` and
`B3LoweringTests.AWitnessCheckDoesNotAdmitTheWitnessAxioms` cover it.

The graph filter runs before the relevance and specialization fixpoint.
The fixpoint may drop additional axioms and may specialize only the
reachable ones. The roots are computed from B3's lowering of the body, so
they can differ from those of a particular native split after passification.
The hidden `--legacy-b3-axiom-selection` option restores the previous B3
candidate selection for comparison and migration.

**Solver isolation.** The mask is applied before the axiom lowering and
specialization fixpoint. A hideable axiom also cannot justify the identity
shortcut, which would otherwise put its equality into every occurrence of the
function. Each obligation already sends a separate program to a newly launched
worker with a new solver. Only the immutable source dependency graph is cached
across obligations. Earlier checked assertions can still be learned on the
paths where they occurred, so a later query can use the proved assertion
without gaining the definition at a new argument. The change adds no axiom.

**Joins and loops (P8 M2).** The pinned pruner runs its analysis
(`RevealedAnalysis`, through `Pruner.GetLiveDeclarations`) on the blocks of a
split. Splits are made after `PrepareImplementation` has cut the back edges
(`ConvertCfg2DagStandard`) and passified the implementation, which keeps the
visibility commands. So the analysis runs on an acyclic graph. A loop head's
remaining predecessors come from before the loop. Its state is therefore the
state on entry, and the analysis needs no iteration around the loop. The
maintenance checks moved to the end of the body see the body's final state.
B3 follows that graph:

- **A loop** starts its body, and leaves under the negated guard, with the state
  on entry. What the body does reaches only its own checks, the maintenance
  checks, and the paths that leave it by a `break`.
- **A join** is the end of an `if` whose branches both fall through, the block
  after a loop, entered under the negated guard and by each `break`, and a label
  that a `goto` names, entered by falling through and by each jump. Each check
  after it uses, element by element on the scope stack, what every incoming path
  reveals. Its roots are the union of the incoming paths' roots, as before.
- **Stacks of different heights** at a join stay unsupported. The pinned merge
  then reads the top of an empty stack and fails (see "Unbalanced scopes" below).

The pinned merge (`RevealedAnalysis.MergeStates`) takes a union: a function
revealed on one incoming path is revealed after the join. B3 does not use it,
because the pinned analysis does not compute that union reliably below the top
of the stack. It propagates a state only when the top of the stack changes
(`StateEquals` compares tops), and it visits nodes in stack order. Suppose a
join is first reached from one branch only, and then a `push`, a `hide *` and a
`pop` follow. When the other branch arrives, the state after `hide *` has the
same top as before, so it is not propagated. The `pop` still exposes the first
branch's state. So the state at a later check can depend on the visit order.

What B3 uses is a lower bound for every order. Write `meet` for what every path
reveals, element by element. Every state the pinned analysis stores at a command
reveals at least the meet over the paths reaching it. This holds by induction
over the analysis's steps, for four reasons:

- the entry state is the same;
- each update is monotone in what is revealed (a named `reveal` adds a function,
  a named `hide` removes one, a wildcard is constant, and `push` and `pop` copy
  or drop elements);
- the merge of two states reveals at least what both reveal (it takes the union
  when the defaults agree, and otherwise the state whose default reveals);
- a state that is not propagated keeps an earlier stored state, which is also
  such a bound.

A split of an isolated assertion keeps the paths to its assertion. Its meet can
only reveal more. So the state B3 records at a check is a lower bound of the
state the pinned analysis stores at that command. B3 is weaker where the union
matters. In `hide *; if (*) { reveal f; } assert P(f)`, native Boogie proves
`P(f)` and B3 does not. The controls record each such case.

**Splits (issue 760).** The pinned pruner does not use the state at a command.
`Pruner.GetRevealedState` folds the states of every assertion of a split with
the same merge, starting from a state that hides everything, and the definitions
the fold hides are pruned from the whole split. When the defaults differ, the
merge keeps the state that reveals by default and drops what the other one
reveals. So it is not monotone: an argument that reveals more can make the result
reveal less. In

```dafny
hide *; reveal f; assert f(1) == 2; reveal *; hide f; assert y == y;
```

the fold of the two states hides `f`, and native Boogie fails the first
assertion, which its own state would prove. The checked ensures are one more
assertion of the split: Boogie asserts them once, in the exit block that every
return goes on to, in the state merged over the returns. A path that a literal
false ends, including a cut back edge, is made a return before the exit block is
made, but with `/removeEmptyBlocks` (the default, which Dafny keeps) Boogie
prunes the infeasible edges again after passification, and the path no longer
reaches the exit block.

Which assertions share a split depends on the options (`ManualSplitFinder`,
`Split.DoSplit`). By default one split holds the whole implementation.
`/vcsSplitOnEveryAssert` (`--isolate-assertions`, or `{:isolate_assertions}`,
which Dafny emits as `{:vcs_split_on_every_assert}`) gives each assertion a split
of its own with only the paths to it, and gives the jump from each source
`return`, or one marked `{:isolate}`, its own split for the ensures. The implicit
return at the end of the body is not from the source, so its ensures share a
split with every return that is not isolated. `{:isolate}`, `{:split_here}`,
`{:focus}`, `{:start_checking_here}` and the cost-based splits of
`/vcsMaxSplits` and `/vcsMaxKeepGoingSplits` give splits that each hold a subset
of the assertions, on a subset of the paths.

B3 checks one obligation at a time, and makes a definition available at a check
only if its own state reveals it and native Boogie reveals it in every split that
can hold the check:

- Under split-on-every-assert, each check uses its own state. The ensures after a
  return that Boogie does not isolate use their own state met with the meet over
  every return.
- With one split for the whole implementation, and every recorded state exactly
  the one the pinned analysis stores (no join of differing states, no arm that
  the infeasible-edge pass cuts, so no check that Boogie does not have), B3
  replays the fold over the states of the checks other than the ensures and the
  states at the returns. Merges of the same set are independent of order.
- Otherwise B3 uses the meet over all of those states. Every split folds the
  states of a subset of the assertions, each at least B3's state there, and a
  merge reveals at least the meet of its arguments, so the fold reveals at least
  the meet of B3's states, whatever the split. This is the bound for any
  combination of the options above.

The result is always met with the check's own state, so the rule only removes
availability: a definition B3 uses at a check is available there natively, for
every split that holds the check, and B3 adds no axiom and no assumption. B3 is
weaker than native Boogie where the fold is a union of hiding states (after
`hide *; reveal f; assert A; hide f;`, native Boogie proves `f`'s definition at a
later assertion, and B3 does not), wherever it bounds instead of replaying, and
where the ensures after the end of the body share a split with a return that
Boogie isolates. Without `/removeEmptyBlocks` (not reachable from Dafny under
B3, which rejects `--boogie`), B3 also folds the state at the end of each path
that a literal false ends. The hidden option `--legacy-b3-check-visibility`
restores the state at the check alone, for comparison and migration only.

**Unbalanced scopes (P8 M3).** Two shapes have no native result to match. At a
join of stacks of different heights, the pinned merge (`RevealedAnalysis.Merge`)
recurses down both stacks and calls `Peek` on the shorter one once it is empty,
which throws. The analysis reaches that merge in every visit order, because each
predecessor's first out state is stored and schedules the join again. After a
`pop` of the root scope, the stack is empty and the next command's update throws
"Unbalanced use of push and pop commands"; a block's transfer command always
follows, so this also happens in every order. Native Boogie therefore stops with
an exception instead of a verdict, and B3 reports both shapes as explicit
unsupported results.

`Pruner.GetLiveDeclarations` runs the analysis on every split whenever pruning is
on, not only in bodies with a `hide` or `reveal`. So B3 tracks scope depths
whenever pruning is on and the implementation has a `push` or a `pop`, and the
two shapes are unsupported there too. Dafny emits balanced scopes (a `pop` for
each enclosing scope at a `return` or `break`), so its programs do not meet
either shape. In a body without a named or wildcard command, every state reveals
everything, so tracking the depths changes no mask and no obligation. With
infeasible-edge pruning off, the edges out of a literal false arm stay in the
native graph, and B3 keeps them in its joins too.

**Imported and opaque definitions (P8 M3).** Dafny translates a definition from
another module, an `opaque` function and a `{:opaque}` function into the same
Boogie forms: a function, its definition axioms with their reveal and fuel
guards, and, in a body with hiding, named `hide` and `reveal` commands on the
function. Module refinement, an opened or qualified import, and an abstract
import change only how the source names the function, not the Boogie program's
shape. A `reveal` in a lemma and one in a method are the same command. So the
availability rule above covers every cell of the matrix, and no cell needs a
separate case. A control
(`B3BackendTests.ImportedDefinitionVisibility`) checks the cells: an imported
function declared `opaque`, `{:opaque}` or transparent; used from a lemma and from
a method; imported directly or through a refined module; opened or qualified;
abstract or concrete. Each member has a positive control (a reveal proves the
definition), a reachable `assert false` after it, negative controls (a hide, and
a wrong value), and a context-leakage control (a reveal in an inner block does not
reach a check after a hide). Native Boogie and B3 fail the same assertions in
all 48 members.

Visibility with native declaration pruning or infeasible-edge pruning disabled
remains an explicit unsupported result. The correspondence here is to native
availability per split (see "Splits (issue 760)" above), with B3's existing
lowering of assumptions, terms and control flow. Native split-specific declaration
relevance after passification, and the union at joins wherever it is
order-independent, remain follow-up work.

### Reasons and losses

A condition that cannot be lowered says why, naming the first construct the fragment
lacks: a global variable of a sort that is not modeled, an unmodeled type, an undetermined type variable, a rejected
attribute, or an expression or operator the lowering does not know (a read of a
polymorphic map, an unsupported lambda, a malformed bitvector expression, a quantifier over types outside a
top-level axiom). An unsupported check reports
it, as in `its condition is outside the supported fragment: the global variable r: the
type bv0, which is not modeled`.

Each obligation's lowering also records every assumption, axiom and function
definition it leaves out, with its place and that reason
(`B3LoweredObligation.Losses`). The tests check that a lost builtin, attribute or map
read is recorded.

### Loops

[P6](https://github.com/erniecohen/dafny/issues/123), milestone 1. Dafny translates each
loop to a Boogie `while` whose guard is `true`, with its own guard tested in the body
by `if (!guard) { break; }`; `for` loops, alternative loops and body-less loops take the
same form. B3 lowers such a `while` as the pinned Boogie verifies it, without B3's own
`loop` statement. Boogie turns the `while` into a head block holding the invariants, a
body block entered under `assume guard`, and an exit block under `assume !guard`; the
end of the body jumps back to the head, and a `break` jumps past the loop
([BigBlocksResolutionContext](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/AST/StructuredBoogie/BigBlocksResolutionContext.cs#L406-L478)).
It then prunes: a block holding a literal `assume false` or `assert false` reaches no
successor
([PruneUnreachableBlocks](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/Core/AST/Implementation.cs#L1049-L1096)),
and the exit block of a loop whose guard is Boogie's own `Expr.True` object starts with
exactly that, because `Expr.Not(Expr.True)` is the literal false. Last, it cuts each
back edge that survives
([ConvertCfg2DagStandard](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/VCGeneration/Transformations/RemoveBackEdges.cs#L78-L313)).
B3 follows that cut. `Source/DafnyDriver/B3/B3LoopCuts.cs` computes it with Boogie's own
graph code (`Graph.ComputeLoops`, its back edges and natural loops) on Boogie's own blocks,
which Boogie builds from the structured statements when it builds the implementation, pruned
as `PruneUnreachableBlocks` prunes them; it changes nothing in them:

- **Entry:** each checked invariant is checked before the loop, in order, and then
  assumed, as any checked assertion is (`LoopInitAssertCmd`). A free invariant is not
  checked.
- **Head:** every variable assigned in the natural loop is havocked, and the where
  clause of each is assumed, as for any havoc. Then every invariant, checked or free, is
  assumed in order; a checked one loses its attributes there, as natively.
- **Body:** under `assume guard`, the body; a `break` leaves the loop through a B3 label
  (`exit`). An iteration that falls off the end of the body checks each checked
  invariant again (`LoopInvMaintainedAssertCmd`), and the path ends there, as under
  Boogie's `assume false`. B3 ends it with `return`: B3 verifies each branch of a choice
  with the whole rest of the program as its continuation, so a path that merely assumed
  `false` would still be explored through everything after the loop, once per path
  through the body.
- **Exit:** under `assume !guard`. A guard that cannot be lowered leaves both choices
  open. A loop whose guard is the literal `true` is left only by a `break`.

The natural loop is the set of blocks from which a back edge can be reached without
passing the head. So what a path that always leaves the loop assigns (before a
`break`, a `return` or a literal `assume false`) is not havocked, natively or here; a
nested loop's body is in the outer loop when it can get back to the outer back edge.
What is assigned includes a call's outputs and its callee's `modifies`. If no back edge
survives the pruning (every path through the body returns, breaks or reaches a literal
false), Boogie cuts nothing: the head is straight-line code, so each checked invariant
is an ordinary assertion, reported as one, a free one an assumption, and nothing is
havocked.

Each failing invariant is reported as Boogie reports it: "this loop invariant could not
be proved on entry" or "... maintained by the loop", with the invariant's own
description as a related message. Dafny's termination and frame checks are assertions in
the body, and the loop's frame and termination facts are free invariants, so they are
checked and assumed as Boogie checks and assumes them.

Four rules keep B3 from exploring paths Boogie never builds, or that decide nothing, since B3 verifies each branch
of a choice with the rest of the program as its continuation, with no join. A block
holding a literal `assume false` or `assert false` ends its path with `return`, as
Boogie's pruning ends it: what follows it is not checked natively either. And an `if`
whose branches hold nothing but comments, which Dafny's well-formedness checks leave in
numbers, is left out: it means only `assume guard` or its negation. Before these rules a
loop with well-formedness checks in its invariants, such as `MMM` in the corpus case
`git-issue-6158`, did not finish within the harness's limits.

The other two rules ([issue 793](https://github.com/erniecohen/dafny/issues/793))
apply to the emitted program of each obligation (`B3DeadCode`):

- Where no check can be reached any more, the path ends. Each program has one
  obligation's check, and B3 would otherwise take every path through the code after it,
  asking the solver nothing. A resource limit did not stop that, and a method with seven
  assertions of the shape `forall x :: true || Q(x)` did not finish.
- A path ends where it enters the arm of an `if` or loop whose guard is a constant that
  excludes it, by its literals and Boolean connectives alone, as in `if (!true)`. The
  goals after such an arm have contradictory assumptions, so they hold. The arm is kept
  where the check has no other path to it, since an obligation without goals is not
  proved.

The first rule sends the solver exactly what it was sent before. The second drops whole
goals and leaves the others unchanged. Neither helps with paths *before* a check that
the program can take: `n` branches on conditions that are not constant have up to
`2^n` paths. Where there are too many, they are joined (see "Path expansion and joins").

Options that change how Boogie treats loops are not modeled: under `/loopUnroll`,
`/kInductionDepth` (also the `{:kInductionDepth}` attribute, which is rejected as unknown),
`/extractLoops`, `/alwaysAssumeFreeLoopInvariants` or `/noPruneInfeasibleEdges`, an
implementation with a loop is unsupported.

#### Gotos

P6 milestone 2. Dafny translates a `break` or `continue` statement, and a break out of a
labeled block, to a `goto` forward to a label of an enclosing statement list: `after_N`, the
block after the loop or the labeled block, or `continue_N`, the block in the loop's body
that holds its termination checks. Boogie's blocks jump to the block of the label. B3 lowers
such a `goto` as an `exit`: each block of a statement list that a `goto` names, other than
the first, closes a B3 labeled block that opens at the start of the list, so the jump leaves
it and control continues with the named block. A `goto` with several labels is a choice of
exits. A block that control reaches neither by falling through nor by a jump is not
emitted, as Boogie removes it (Dafny leaves a `pop` after each of its gotos).

The cut follows from Boogie's graph, as above: a `continue` jumps to a block in the body,
which falls off the end of the body to the head, so it ends in the maintenance check and the
cut; a path that jumps out of a loop (a `break` of an enclosing loop, or a `continue` of it
from an inner loop) does not reach that loop's back edge, so what only it assigns is not
havocked at that loop's head, but is at the head of the loop it continues.

B3 lowers the structured statements, so the graph must agree with them: every head Boogie
finds must be the head block of a `while`. Two shapes break that, and an implementation with
either is unsupported:

- **A `goto` to an earlier label**, or into a nested statement: a jump back makes a back edge
  to a block that is not a loop head, whose leading assertions Boogie would treat as
  invariants; a jump into a nested statement has no `exit` that reaches it.
- **A `break` whose loop ends an enclosing loop's body through an `if`.** Boogie's `break`
  jumps to the loop's semantic successor (`BigBlock.SuccessorBigBlock`). When the loop is the
  last statement of a branch of an `if` that is itself the last statement of an enclosing
  loop's body, that successor is the enclosing loop's own statement, whose block holds the
  commands before the enclosing loop (Boogie inserts an empty block only when the inner loop
  is directly the last statement of the body). The break then re-runs those commands, and
  makes their block a second loop head, which havocs what its loop assigns before them and
  checks the enclosing loop's invariants on entry again. Dafny emits this shape for a loop
  that ends a branch of an `if` that ends a loop body with no termination checks
  (`decreases *`). The structured reading would differ in both directions: it checks the
  invariant on the break path, which natively ends there, and it proves an invariant on entry
  that natively fails after the havoc. So B3 does not lower it.

An irreducible graph, which Boogie would split first, is unsupported too.

Still outside (later milestones of P6): a labeled Boogie `break` (not emitted by Dafny), the
two shapes above, and a loop with `yield`s.

#### Path expansion and joins

The [B3 resolver](../../../ThirdParty/B3/src/Ast/StmtResolver.dfy) turns an
`if` into a `Choose` with a guard assumption on each arm. In
[the verifier](../../../ThirdParty/B3/src/Verifier/Verifier.dfy),
`Process` handles `Choose` by appending the rest of the statement list to
each arm and processing it with that arm's context. A labeled block puts the
remaining statements in `BlockContinuations`. Its implicit fallthrough and
each explicit `exit` invoke those statements with the arriving context and
variable incarnations. The label shares syntax. Each arrival still starts a
separate traversal of the suffix, so a check has a goal for each path to it, and
`n` branches in a row give it `2^n`.

[Issue 806](https://github.com/erniecohen/dafny/issues/806) joins the paths
(`B3Joins`), where an obligation has more goals than `--b3-join-threshold`. `B3Joins` counts
the goals without taking the paths. It rewrites the emitted body, after `B3DeadCode`, into one without
branches or labels, so B3 itself is unchanged. For

```text
x := 0
if b { x := 1 } else { assume c }
check x == 0 ==> c
```

it emits, with shorter names here,

```text
x := 0
val old := x
var p1: bool  var p2: bool
assume p1 ==> b
assume p2 ==> !b
x := 1
val x1 := x
x := old
assume p2 ==> c
var p: bool
assume p ==> p1 || p2
reinit x
assume p1 ==> x == x1
assume p2 ==> x == old
check p ==> (x == 0 ==> c)
```

- Each arm and each join has a fresh Boolean, its *path predicate*. Every assumption
  is made, and the check asked, only under the predicate of its place. An arm's predicate implies
  that of the place before the branch, and the arm's guard. A join's predicate implies
  that one of its edges was taken. These are implications, not equivalences.
- Assignments need no predicate, since each arm's values have names of their own. An arm starts
  with the values from before the branch.
- A variable whose value differs between the edges and that a later line mentions gets a new
  arbitrary value at the join, equal to each edge's value under that edge's predicate.
- The end of a labeled block is a join too, with an edge for each `exit` to it and one
  for its own end. A path that returns has no edge. A join with one edge adds nothing
  but that edge's values, and code that no edge leads to is dropped.
- Where several implicit returns lead to one postcondition's check, the check is repeated under the
  label of each, for the paths on which that return was the last. So a failure
  still names a return, and the number of goals is the number of returns.

No failure is lost: given an execution that violates the check, let the predicates along
its path be true and all others false, and every assumption holds while the check fails. None is
made up: where the check's predicate is true, so is that of some edge into each join
before it, with that edge's guard, assumptions and values, which together are one path of the
program. In particular an assumption in one arm says nothing about the others, so
contradictory arms do not make a later check vacuous, and values from different
arms do not mix. The `old` values, loop cuts and havoc need nothing special: they are ordinary
assignments by the time the body is rewritten.

A joined check is one harder question in place of many easy ones. It can be undecided where every
separate goal is proved. The program is not tried again in the other form.

The default threshold is 4. It was chosen by solving every obligation with several goals, in the four
programs of issue 806 and in the acceptance corpus, in both forms, up to about a thousand goals, and comparing
resource units. The outcomes were the same in every pair. With two goals the joined form costs about as much as the
expanded one, and nearly half of the obligations get dearer; with three or four it saves about a tenth; from
five on it costs about half in the geometric mean. A few obligations
with many goals still cost up to about twice as much joined. Lower thresholds would save another two percent
of the total. So an obligation with at most 4 goals keeps the program it had, character for character, and
the obligations too large to expand, up to hundreds of millions of goals, are all decided.

In the acceptance corpus, joining everything (threshold 0) changes one verdict: B3 then proves the invariant of
`git-issue-6158.dfy` at line 40 on entry, which native Boogie fails. The two programs are
equivalent there, as the obligation has one path. Its assumptions are contradictory in both, and natively: the translation
assumes `lsb#canCall(j)` for every `j`, outside the guard `0 < j` of the quantifier that it rewrote for a
trigger. Whether the solver finds the contradiction depends on its random seed. The default threshold leaves
this obligation as it was.

B3 calls offer a different boundary. They check a declared precondition and
use the postcondition; they do not infer a summary from the paths that reach
a label. Splitting with calls would require generating and checking
summaries before relying on them, including how each incoming state
establishes the summary and which successors it can reach. Dropping incoming
facts to make a smaller summary can lose proofs.

The [acceptance corpus](acceptance/README.md) covers `LoopTrue` and
`LoopFalse`, as well as `test` in `git-issue-697h` and `MMM` in
`git-issue-6158`. To measure path expansion, count terminal syntactic paths
through each emitted obligation program, including paths that terminate
before its check. Count visits to the check separately and compare with
the number of solver queries. Native Boogie verifies a graph in batches,
so the number of its batches is a different quantity. Compare Z3 resource
units using native `ResourceCount` and the sum of the cumulative B3
`rlimit-count` at the last check of each solver session. On a timeout,
the observed checks and resource units bound the completed work from below.

### What is lost, and where

Each loss only weakens what the solver may use. It can make a check fail that
natively verifies, never the reverse.

| Lost | Effect on Dafny programs |
| --- | --- |
| A builtin interpretation | An assumption that uses it is dropped; a check that uses it is unsupported. |
| A rejected or unknown attribute | As listed under "Attributes and builtins". |
| Instances of an axiom over types at types no call in use determines | What such an instance says about the program's other symbols is not used. An axiom with no instance at all is recorded. |
| Specialization past its bounds | The obligation is unsupported, never truncated. |
| The identity of a quantifier bound by a `let` | Each use of the variable is a copy of the quantifier, and two copies are related only by instantiating them. So `var b := forall c :: 5 / z == c; b \|\| !b`, whose quantifier has no trigger, fails. Two quantifiers written out fail natively too. |
| Global variables of sorts not modeled | A check that reads one is unsupported; an assumption that reads one is dropped. (Dafny's heap is modeled since P5.) |
| Polymorphic map types (`<a>[Field a]a`) | A check over one is unsupported; an assumption over one is dropped. |
| A type variable at `bv0` | The instance is not modeled: a check that needs it is unsupported, an axiom instance over it is dropped and recorded. |
| Extensionality of maps | Not part of the pinned encoding either, so nothing is lost against native Dafny. |
| Equality of alpha-equivalent lambdas where B3 does not share Boogie's templates: under `/freeVarLambdaLifting`, inside a declaration B3 specializes over types, and for the few bodies whose template B3 does not reproduce | Native Boogie merges them, and there B3 gives each occurrence its own function. Elsewhere they share one function, as natively (see "Lambdas"). |
| The bounds Boogie infers at a loop head | Native Dafny runs Boogie's interval analysis, which adds, for instance, `0 <= j` for an `int` that starts at 0 and only grows. B3 knows about a loop only what its invariants, free or checked, and the where clauses of its variables say. So a loop without that invariant can lose a proof that needs the bound. The loop's own index often keeps it: with `decreases n - i`, Dafny's free termination invariant implies `0 <= i`. Writing the bound as an invariant restores it. |
| A definition revealed on only some paths into a join | Not used after the join, where native Boogie's merge can make it available (see "Definition visibility"). |
| A definition revealed by a hiding state at one assertion of a split | Used only at checks whose own state reveals it, where native Boogie's fold of hiding states makes it available to the whole split; not used at all where B3 bounds the fold instead of replaying it (see "Splits (issue 760)"). |
| A free `requires {:always_assume}` that reads a wildcard argument | Dropped and recorded; native Boogie fails on it with an internal error. Dafny's translation has no wildcard. |

Two things make the slice say *unsupported*, never verified:

- **The implementation contains a construct outside the fragment:** a labeled
  `break`, a `goto` or `break` of a shape listed under "Gotos", a loop under an option
  listed under "Loops", a call to a polymorphic or
  inlined procedure, or any other command. The whole implementation is unsupported.
- **A checked site's condition cannot be lowered.** That obligation is unsupported.
  So is the implementation, unless another obligation fails.

## Verdicts and reports

An implementation is verified exactly when it was lowered and the worker proved every
obligation. A failed obligation is reported in Boogie's native form: an assertion
"might not hold", or a postcondition or precondition with its related location,
including `--show-proof-obligation-expressions`. Inside the fragment, a run's report
is the native report, byte for byte; the tests compare the two.

A postcondition is reported at its return. Where control falls off the end, that is the
return Boogie's structured translation synthesizes for the path
([GotoSuccessor](https://github.com/erniecohen/boogie/blob/11a0df7ba28204bb5ba9546cd5076e2ffa9db192/Source/Core/AST/StructuredBoogie/BigBlocksResolutionContext.cs#L594)):
after a last loop, the loop; after a `break` out of a last loop, the `break`; after a
last `if` without an `else`, the `if`; after a last simple block, the closing token of
its statement list. When paths that fall off at different tokens all reach the end, the
slice checks the postcondition once, and a failure is reported at the return of a path
that failed it (see "Postcondition diagnostics" below). Without that information, as
when the labels do not fit in the request, it is reported at the first of them.

B3 runs Z3 with model-based quantifier instantiation off. A counterexample whose goal
mentions a quantified axiom therefore comes back `unknown`, not `sat`. Boogie reports
an undetermined result that is not a timeout or a resource limit as a failure that
"might not hold". The slice does the same.

A timeout, a resource limit, a worker failure, an unsupported construct or a
cancellation is reported at its site, and is never success. Z3 can exhaust the
resource limit before the check, at a `push` or an assertion of the setup. It then
answers that command with exactly `(error "<position>: max. resource limit exceeded")`.
Under a limit the run configured, the worker reports that answer as out of resource, and
the session stays ended. Any other error, a truncated or malformed reply, or that reply
without a configured limit is a tool error. The CLI counts it the way
it counts a native non-success outcome.

The B3 broker retires an obligation's solver session after a check reaches a
limit or the solver reports cancellation. It preserves the interrupted goal's
outcome and restarts in a fresh process before the next goal. The replacement
must acknowledge the byte-identical preamble and context. After two restarts per
obligation, any goals following another interruption are recorded as
inconclusive. Other obligations use their own sessions. An incomplete-quantifier
result can leave the session usable, and the broker continues submitting goals in
that case. A limit exhausted at the goal's own `push` or assertion is that goal's
resource limit, and also retires the session; one exhausted at a command of the
setup, or while the context is replayed, ends the broker, and the obligation is out
of resource. Neither yields a proof. The native backend uses Boogie's prover and
never goes through this broker.

## Structured logs

`dafny verify --verification-backend b3 --log-format <configuration>`
supports `csv`, `trx`, `json`, and `text`. Each requested log covers the
whole run. CSV and TRX default to distinct files under `TestResults`.
JSON and text default to the console. Any format accepts
`LogFileName=<path>` after a semicolon. B3 requires a new file at that path, in an existing
directory. An unknown format or key, an empty name, an existing file, a missing directory and
two logs with one file name are refused with exit 1 before anything is verified. Other failures
to write a log, such as a missing permission or a file created during the run, fail the run at
its end, and an existing file is never overwritten. `TestRunDirectory` is accepted and has no
effect: `LogFileName` gives the whole path.
For a B3 invocation, the log includes implementations verified while building project dependencies, at any depth.
These builds share the invocation's log files. Each row names its backend (`b3` or `boogie`).
The top-level JSON `backend` remains `b3`.
A B3 dependency of a native invocation keeps its own existing B3 log behavior.

Each selected implementation has one row. Its name is the same qualified
implementation name as in the native log, including its correctness or
well-formedness suffix. It includes the source path, line and column.
For B3, elapsed time covers lowering, waiting for worker capacity and running the
obligations. A definite failed obligation makes the implementation `Failed`.
Otherwise the first non-proof obligation determines its status. An implementation
rejected during lowering is `Unsupported`. `Inconclusive` denotes a solver
`unknown` result. The console continues to report such sites as assertions
that might not hold. Unsupported, inconclusive, timeout, resource exhaustion
and worker errors all produce a nonzero verification exit.

`ResourceCount` sums the final cumulative Z3 `rlimit-count` from each
obligation's solver session, counting each session once. Like a native
assertion-batch count, this measures solver work in Z3 resource units. The
B3 count includes setup and repeated work in separate sessions. Native
Boogie attributes solver work to its own assertion batches, and can reuse
solver setup. The counts can therefore differ even for the same source.
The B3 implementation total is unavailable if it has no solver sessions or
if any of its obligation counts is unavailable. A Boogie row uses the native
implementation outcome (such as `Correct`), elapsed time and reported resource total
when available. The shared log contains implementation summaries. Per-batch details
and random seeds are unavailable for its rows.

- CSV carries the usual display name, outcome, duration, resource count and
  random seed columns, followed by backend, source, line and column. Missing
  values read `unavailable`.
- JSON has a `backend` field and a `verificationResults` array. Each row has
  `name`, `source`, `line`, `column`, `outcome`, `runTime`, `resourceCount`,
  `backend`, `randomSeed` and `vcResults`. Missing values are `null`.
- TRX uses the standard pass/fail result for test tools and records the measured
  duration and any available start and end timestamps. Its output records the
  backend, verification outcome, source location and resource count, with
  `unavailable` for missing metrics.
- Text prints the implementation name, backend, location, outcome, duration and
  resource count.

## Command and project options

The [option inventory](options.md) lists supported and rejected settings and
the scope of resource, time and concurrency limits. B3 rejects raw Boogie
overrides before the native option parser runs. Requests for native proof evidence,
and the commands that cannot run on B3, produce a diagnostic and a nonzero exit status.

`build`, `run`, `test` and `translate` take the shared translation of the program they
compile and verify it with B3, in place of the native verification of their pipeline. The
selection, the accounting of implementations, the diagnostics and the summary are those
of `dafny verify`, and `--log-format` writes the [B3 logs](#structured-logs). Compilation
follows only a run in which every selected implementation is verified. No native
verification task or prover is created, and a B3 non-success is never replaced by a
native result.

A project dependency (a project file passed to `--library`) is verified before Dafny builds
its library, with its own effective backend ([options](options.md#project-dependencies)): an
explicit command-line choice, otherwise the dependency's project file, otherwise native
verification. Under B3 its build is the build of a `--target lib` program: the dependency's
effective options pass the gate of the invoked command, B3 verifies its translation, and the
library is written only when every selected implementation is proved. The library records the
solver, as natively, and no backend. Any other outcome fails the build with an error naming
the dependency; there is no native fallback.

## The language server

The language server verifies each project with the backend its effective options select,
chosen as for `dafny verify` ([options](options.md#commands-and-projects)). A B3 project's
modules are prepared by the shared translation and verified by the worker, with the B3
work items in place of native tasks: the IDE publishes their diagnostics through the
backend-neutral path and their status through the usual verification status. The native
evidence the IDE also shows, the line status, the verification details on hover,
counterexamples and proof-dependency warnings, needs native assertion batches, so a B3
project disables them or refuses the request, and says which. A cancelled B3 run leaves its
symbol stale, as a native one does. A verification requested before the cancelled run has
ended is queued and starts after it, so a symbol has at most one worker at a time. A change
to the project file starts a new project whose first compilation is fresh: the previous
project and its running verification are retired, so a verdict of the other backend never
arrives afterwards.

No verification result cache can answer a request of the other backend. B3 work is never
cached; the native caches that the language server keeps (`--cache-verification`) and the
options of the persistent caches are rejected with B3, as for `dafny verify`. The persistent
module cache is keyed by a module's native translation and stores native tasks and results,
so the preparation pipeline consults and writes it only for a native request: a request
names its backend, and any other backend bypasses the cache. The in-process translation
cache stores translations, not verdicts, and is shared.

## Limits of the slice

- Each obligation is one worker process: correct, but slow for large methods.
- Counterexample models, proof dependencies and verification caching are unsupported, in the
  CLI and in the IDE.
- Polymorphic maps and procedures, backward `goto`, and a type variable at `bv0` remain
  outside the fragment.
- A request is at most 16 MiB, the worker's frame. An obligation whose B3
  program, with the axioms relevant to it, does not fit is reported unsupported. It is
  never truncated or split.

**Postcondition diagnostics** use the original Boogie return transfer. When several
implicit returns share a B3 check, empty labeled blocks identify the corresponding
paths. The worker associates the label with the existing solver goal and returns
the ID of a failed path. This leaves the postcondition checks and their solver
contexts intact, except where the paths are joined, which repeats the check for each
implicit return (see "Path expansion and joins"). When several paths fail the same check, the backends can select
different failing paths. An elided no-op conditional shares one goal across its arms.

## Tests

`Source/DafnyB3.Test/B3BackendTests.cs` runs the built driver out of process:

- **Positive:** provable methods verify. They cover branches, early returns, a
  function with its definition axiom, a call with a `nat` argument, and `%` and `/`
  through the prelude.
- **Negative:** a false postcondition fails at the return, with the `ensures` as its
  related location. A failing precondition fails at the call, with the `requires` as
  its related location. A reachable false assertion fails. Failures through an early
  return, a call's havocked output, `x := *` and a havocked `nat` are also caught.
- **Vacuity:** `assert false` fails, and is proved only after `assume false`.
- **Agreement:** native and B3 share a golden diagnostic for tests with the same failing return path.
- **Unsupported:** a loop that ends a branch of an `if` that ends a loop body with no
  termination checks (see "Gotos") is explicit non-success, and a break out of a labeled
  block, a `goto`, verifies; beside them, a heap update and its frame check verify (P5 M2). A broken worker is a tool error.
- **Frames, well-formedness and overrides (P5 M2):** Dafny's modifies and reads frames
  (assignments and calls inside and outside a frame, `forall` statements, sets of
  objects, `fresh`, `unchanged`, a reads frame, a two-state function, `assert false`
  after a framed update), ill-formed and well-formed `requires`, `ensures` and function
  preconditions, and overrides with a weaker postcondition, a stronger precondition and
  neither: the B3 report is the native report, byte for byte.
- **Accounting:** one verdict per selected implementation, also with `--filter-symbol`.
- **Native prover:** the prover substitution described above.
- **Options:** the option checks.
- **Compiling commands (P9 M3):** `build`, `run`, `test` and `translate cs` prove a
  correct program and compile it, and fail a false postcondition with exit 4 and compile
  nothing, each with the native report byte for byte. A worker that fails every obligation
  stops a correct program, and one that proves every obligation lets a false one through:
  B3's verdict decides, not a native one. A program outside the fragment shows the override
  matrix: a project's choice holds, a CLI choice overrides it both ways, and the JSON log
  names the backend that ran. Each class of native-only option is rejected on these commands,
  as is a library with a modular termination record.
- **Project dependencies (P9 M5):** the inheritance matrix, a command-line choice of
  `boogie`, `b3` or none against a dependency's project choice of `boogie`, `b3` or none,
  plus a B3 root project over an unset dependency and a native root project over a B3 one,
  with a dependency that only native verification proves: the B3 builds fail with B3's
  diagnostic and write no library, the native ones succeed, and `--dont-verify-dependencies`
  verifies neither. A dependency of a dependency keeps its own choice, and the command line's
  holds at every depth. A correct dependency selecting B3 builds, the root verifies against
  it, and its library's manifest is the native one; a false lemma fails the build, as
  natively, and writes no library; a worker that fails every obligation stops the correct
  dependency, and an explicit command-line worker overrides the dependency's. The gate
  rejects native-only options from the command line, from the root project and from the
  dependency's library options, an unknown project key and a missing
  worker, and the modular termination library is refused. The legacy CLI still refuses a B3
  dependency.

`Source/DafnyLanguageServer.Test/B3/B3LanguageServerTest.cs` runs the language server in
process with the B3 worker and the pinned Z3 (P9 M4):

- **Positive, negative and vacuity:** in a B3 project, a provable method has no
  diagnostic, a false postcondition and `assert false` fail, and an edit gives the fresh
  verdict.
- **Backend switch:** a method that hides definitions around a loop verifies natively and
  is unsupported under B3. Changing the project file from B3 to native and back flips which
  verdict arrives, and the native line status is cleared under B3.
- **Precedence and rejection:** an explicit server selection overrides the project file; a B3
  project without a worker reports the reason on the project file and verifies nothing,
  while the same document fails natively; a server without B3 rejects a B3 project.
- **Disabled features:** the project warning names them, hover shows no verification
  details, and a counterexample request is refused.
- **Cancellation and supersession:** cancelling a running B3 symbol leaves it stale without
  an error, a verification requested while the cancelled one is still ending runs after it
  and can itself be cancelled or retired while queued, and a project change retires a
  running B3 verification, which then publishes no verdict.

`Source/DafnyDriver.Test/B3IdeVerificationBackendsTests.cs` checks the server's precedence
and the gate on project options, and
`Source/DafnyCore.Test/Verification/PersistentCacheBackendTests.cs` is the cache's key
collision control: after a native request has published a module under its translation key,
a B3 request for the same module neither reads nor writes the persistent module cache.

`Source/DafnyLanguageServer.Test/B3/B3LanguageServerTest.cs` runs the language server in
process with the B3 worker and the pinned Z3 (P9 M4):

- **Positive, negative and vacuity:** in a B3 project, a provable method has no
  diagnostic, a false postcondition and `assert false` fail, and an edit gives the fresh
  verdict.
- **Backend switch:** a method that hides definitions around a loop verifies natively and
  is unsupported under B3. Changing the project file from B3 to native and back flips which
  verdict arrives, and the native line status is cleared under B3.
- **Precedence and rejection:** an explicit server selection overrides the project file; a B3
  project without a worker reports the reason on the project file and verifies nothing,
  while the same document fails natively; a server without B3 rejects a B3 project.
- **Disabled features:** the project warning names them, hover shows no verification
  details, and a counterexample request is refused.
- **Cancellation and supersession:** cancelling a running B3 symbol leaves it stale without
  an error, a verification requested while the cancelled one is still ending runs after it
  and can itself be cancelled or retired while queued, and a project change retires a
  running B3 verification, which then publishes no verdict.

`Source/DafnyDriver.Test/B3IdeVerificationBackendsTests.cs` checks the server's precedence
and the gate on project options, and
`Source/DafnyCore.Test/Verification/PersistentCacheBackendTests.cs` is the cache's key
collision control: after a native request has published a module under its translation key,
a B3 request for the same module neither reads nor writes the persistent module cache.

`Source/DafnyDriver.Test/B3LoweringTests.cs` runs hand-written Boogie through the
lowering, the worker and Z3, for what Dafny's translation never emits:

- a call output is not constrained by the where clause of the caller's target, but is
  constrained by the callee's;
- an axiom whose antecedent cannot be lowered is dropped whole;
- `{:identity}` without a defining body or axiom is not trusted;
- canonical names are injective: four constants that collide under a naive mangling,
  or when `$` is not escaped, keep their own values; a type, a constant, a function
  and a local may share a Boogie name;
- congruence holds over a nominal sort, and fails without its premise;
- sorts are not merged: the lowered text declares each, and a single-element axiom
  about one type proves nothing about another;
- a synonym is expanded;
- a type constructor with arguments, a `{:builtin}` type and every global are not
  modeled, so checks over them are unsupported;
- a program over the frame limit is unsupported, with its size;
- each honored or ignored attribute in the table, on a place where it occurs, keeps a
  true check verified and a false one failing, natively and under B3;
- a rejected or unknown attribute on each place it can occur fails closed as listed,
  and the loss of an assumption is recorded;
- a builtin is never the identity; `{:selective_checking}` only makes B3 stricter; an
  `{:ignore}` axiom is used by neither;
- an unknown construct fails with its name;
- every operator over `int`, `bool` and a nominal sort, with a true and a false check;
- a multi-term trigger stays one pattern: with one of its terms present, neither
  native Boogie nor B3 proves the instance, and the axiom is not even relevant;
- a call of an inline function is expanded in terms and triggers, nested, at each type and without
  capture; a trigger whose expansion is no pattern is dropped; axioms are chosen as before the
  expansion, under each legacy setting; and the expansion is bounded and leaves cycles alone;
- relevance follows Boogie's pruning: a `uses` axiom of a function in use is included,
  a triggered axiom whose trigger is not in use is not, nested triggers included;
- visibility masks cover named and wildcard updates, scopes, equal branch joins, and return paths;
  differing joins at an `if`, at a goto's label and after a loop's breaks, and loops, have
  positive, negative and context-leakage controls, each with a reachable false assertion after
  the join (P8 M2). Where native Boogie's union proves a check that a path hides, B3 fails it.
  Controls compare failure sites with native isolated assertions, exercise direct definitions,
  constant edges, keep roots, joint triggers, and polymorphic instances, and interleave an
  unrestricted proof with a restricted counterexample. The Dafny lit regression checks
  opaque reveal, pop restoration, learned facts, and a reachable false assertion.
  Splits (issue 760): every visibility control also checks that B3 proves no
  obligation that native Boogie fails with its default split. Further controls
  compare each obligation with native Boogie's default split and with isolated
  assertions: a later state that reveals by default hides a definition from the
  whole split, at an assertion and at the ensures after a return; folds of hiding
  and of revealing states; a join, a split attribute and the split options, where B3
  bounds the fold; paths a literal false or a cut back edge ends, with and without
  `/removeEmptyBlocks`; split-on-every-assert by option and by attribute; and the
  opt-out. `git-issues/git-issue-760.dfy` has the reviewed reproductions as negative
  controls (they verify under `--legacy-b3-check-visibility`), vacuity controls and
  positive controls, with the same failures natively and under B3.
- the map controls listed under "Maps", and the controls listed under "Polymorphism"
  and "Lambdas";
- lost assumptions and axioms are recorded with their place and reason;
- loops (P6): an invariant established and maintained proves what follows with the
  negated guard; a `break` leaves with what held there; what only an exiting path
  assigns, before a `break` or a literal `assume false`, is not havocked; a call in the
  loop havocs its frame and the head assumes the global's where clause; a free invariant
  is assumed at the head and never checked; a loop with no surviving back edge is
  straight-line code; nested loops; a `return` inside a loop. The negative controls fail
  an invariant on entry and when not maintained, read only the negated guard and the
  invariant after the loop, havoc what the loop assigns (also through a nested loop and a
  call), and fail `assert false` after a loop that can exit. The failing invariant has its
  native kind, and a labeled `break` is unsupported, as is any loop
  under the options listed under "Loops". What a literal `assume false` leads to is not
  an obligation, and an empty `if` is left out;
- gotos (P6 M2): a goto skips the rest of its list; gotos out of an `if`, out of a loop and
  out of two loops; a `continue` reaching the back edge; a `continue` of an outer loop not
  havocked by the inner one; a goto with two labels; Dafny's break out of a labeled block.
  The negative controls carry only what held at the jump, check the invariant on a
  `continue`, havoc what each loop's own back edge reaches (and what a `continue` of the
  outer loop assigns, at the outer head), take either label of a two-label goto, and fail
  `assert false` after a goto. The lowered text closes each region before its label and
  havocs per loop. A backward goto, irreducible flow, a goto into a nested statement and
  a break whose successor is an enclosing loop's statement are unsupported; for the last,
  native Boogie both proves an invariant the structured reading breaks and fails one it
  proves.
- the acceptance of P5 and P6 ([issue 122](https://github.com/erniecohen/dafny/issues/122),
  [issue 123](https://github.com/erniecohen/dafny/issues/123)), each a good and a bad program:
  a free `{:always_assume}` ensures or requires written after a checked one is not a
  hypothesis of that check, and the implementation's free requires is assumed on entry and
  gives no more; a simultaneous assignment reads every value before it assigns; an earlier
  failing call requires, or invariant on entry, stays in the verdict when a later check is
  proved from it; no branch drops a failing path (the then arm, the else arm, each arm of an
  else-if chain, a nested arm, a guarded arm, one label of a goto); a rarely reached assertion
  (one iteration of a thousand, three nested arms) is checked; a free invariant is assumed at
  the head only, not before the loop, at the entry check or at the back edge; a global the body
  assigns is havocked at the head; and the postcondition is checked at an end reached by a goto
  (also one only the goto reaches) or a break (also out of a `while (true)`).
- joined paths ([issue 806](https://github.com/erniecohen/dafny/issues/806)): every control that compares the
  verdicts of the two backends runs B3 a second time with all paths joined. Beside them, 200 branches in a row have one
  goal; which values go together after a join, what only one arm assumes, and which way a loop or a block
  was left stay known, each with a false variant and a reachable `assert false`; a failing postcondition is
  reported at the native return; and up to the threshold the program is the same, character for character.

`Source/DafnyDriver.Test/B3JoinsTests.cs` compares the joined form with the paths it stands for, without a solver.
An interpreter runs both over small domains, on written and on generated bodies with nested branches, choices, labels, jumps, returns
and return labels. The check must fail in the joined form exactly where it fails on some path, and with the same labels.

`git-issue-123-b3-branches.dfy` is the Dafny counterpart, run natively and under B3 against
one expected report: `if *` and `if case` failing in one arm, a rarely reached assertion, a
labeled-block break that breaks the postcondition, and termination of a loop, of a method, of
a function and of mutual recursion, each with its good counterpart.

Each of the `B3LoweringTests` controls above runs on native Boogie too, with its default options but Dafny's type
encoding (`/typeEncoding:a`), and the same Z3,
and the two verdicts must agree, except where the lowering is expected to be weaker
(the dropped axiom) or unsupported, or where the pinned native Boogie cannot run the
program (the `{:builtin}` type).

`B3BackendTests` also covers `let`, conditionals and quantifiers over datatype
values on real Dafny, with the native report byte for byte, and the nominal sorts: datatype values,
references, sequences, characters and `ORDINAL` give the native report byte for byte;
`assert false` fails with their axioms in context; and `A(n) != B` verifies, as natively,
since unique constants are distinct, while two values of the datatype may still be equal.
`B3LoweringTests` checks unique constants on hand-written Boogie: distinct within a type,
not for constants that are not unique, not against a variable, `assert false` still fails,
and one numbering function per sort in the lowered text.

The P5 M3 lit regression runs the same file with default Boogie and with B3.
Both must prove the heap comprehension postcondition after an update and the
termination of a recursive function over a sequence of objects. Both must report
the missing update to the ghost field, the reachable false assertion after a
call, and the recursive call on the unchanged sequence. The Boogie-level
controls exercise maximal hole size, argument order, distinct predicate bodies,
and the free-variable lifting option.

The mutation run changes one site of the lowering, the names, the verdict, the
selection or the option checks at a time. Each change must be killed by a failing test.
`Scripts/b3-backend-mutations.py` applies the mutations, runs `B3LoweringTests`,
`B3BackendTests` and then the framing's `TransportTests` after each, and restores the
tree. The pattern of each mutation must occur exactly once in its source file, which
`.github/review/test_b3_backend_mutations.py` checks without a build.
[Issue 806](https://github.com/erniecohen/dafny/issues/806) adds 29 to the joins, each with its narrowest control:
a predicate, a guard, an edge or an equality dropped, swapped or made unconditional; an arm that starts with the
last arm's values; a live variable taken for dead; an exit without an edge, or a return with one; a return label
dropped, swapped or out of order; and the threshold ignored or the goals miscounted.
[Issue 792](https://github.com/erniecohen/dafny/issues/792) adds one or more at each place that passes on a
quantifier's weight, from the lowering through B3's parser, resolver, substitution and printer: the weight
dropped, constant, or taken from the quantifier inside. Others write the default, drop a zero, accept a weight out of
range, make `weight` a reserved word, or drop or keep a lambda's weight against the lifting in use.
[Issue 788](https://github.com/erniecohen/dafny/issues/788) adds seven, each with its
narrowest control: an identity never kept where a trigger needs it; the trigger of the literal
axiom without `Lit`, which matches every call; the second round dropped; the previous round's
program not used beyond the bounds of specialization; an erased identity not a root of the declaration
graph; and an identity kept for a reflexive axiom, or for a trigger with other symbols out of use.
[Issue 783](https://github.com/erniecohen/dafny/issues/783) adds five, each with its
narrowest control: a quantifier over no variables emitted as a binder, for either kind and for
`exists` alone, replaced by a constant, or its body lowered apart from the binding around it;
and a map type without indexes modeled. P9 M5 adds fourteen at the sites of the project dependency's build, each with its narrowest
control: the dependency left unconfigured, the command line's choice unrecorded or ignored, the
dependency's project choice ignored, a B3 choice inherited from the root project, the legacy refusal
replaced by native verification, the dependency's worker ignored or overriding the command line's,
the gate bypassed, blind to the root project's options, blind to the dependency's own, or given the
root project, the solver left unconfigured, and the library's solver unrecorded. It replaces the
mutation of the former refusal. Those fourteen were run: all are killed. P9 M4 adds twenty-one at the sites of the language server and the cache, each with its
narrowest control among the tests above: the project's selection ignored, the gate, the
native-only server options and the solver configuration bypassed, an explicit server
selection ignored by the backend choice or by the project's options, an explicit native
selection that keeps the project's worker, the server command rejected, a rejection's error
or the disabled features' warning dropped, a native-only server that verifies a B3 project
natively, the native compilation used for B3, the B3 diagnostics dropped, the native gutter
and hover kept, counterexamples answered, a cancellation not stale, a superseded run kept,
the persistent cache's backend guard dropped, the request's backend not passed on, and the
B3 request named native. It moves the command-gate mutation to its new site. Those twenty-two were run: all are killed.
[Issue 789](https://github.com/erniecohen/dafny/issues/789) adds thirteen, each with its
narrowest control: calls of inline functions never expanded, or kept at the top of a trigger; the
formals swapped; a comparison with a literal kept at the top of a pattern, or stripped in every
term; a pattern with a Boolean operator, a lone variable or a missing bound variable emitted; the
expanded function or its type instance not recorded for the choice of axioms; the body or the
arguments of an expansion unbounded; and a cycle expanded. Those thirteen were run: all are killed.
[Issue 785](https://github.com/erniecohen/dafny/issues/785) adds three: a run requested while the
cancelled one is ending lost, started before that one has ended, and counted as ended before
it. Those three were run: all are killed. P9 M3 adds seventeen at the sites of the compiling commands: native verification kept, the
commands rejected, translate left without the options, a failure compiled, diagnostics dropped,
capacity per module, a non-proof and a timeout counted as verified, a preparation failure verified
and left silent, a failed or incomplete work item verified, the native logger used, the log dropped, a
log error ignored, a recorded library accepted, and progress accepted. It moves the command-gate
mutation to its new site. Those eighteen were run: all are killed. P5 M2 replaces `old` allowed in a lambda in a program with globals by four: a
global not captured, a global under `old` captured at its current value (`old` not
entered), the old capture passed the current value, and the lifted body reading `old` in
the current state. For P5 M2 those four and the nine earlier mutations at the sites it
touches (the M5 lambda mutations, globals unmodeled, the entry and call `old`, and the
check itself) were run: all 13 are killed. P5 adds twelve: globals left unmodeled, entry old read as the current state, the
frame not havocked, the callee's `old` read as the entry state, and as the state after
the call, a frame global's where clause not assumed, the targets assigned before the
`ensures` are assumed, a callee output's where clause assumed before the `requires`
(the premature assumption above), a havoc's where clauses assumed between its
variables, a `free call` checking its `requires`, and assuming them, and a map location
assignment skipped. It changes two: the targets not assigned the outputs (the old
"outputs kept"), and the `requires` check of a call, which a free call now skips. For P5
those fourteen and the ten earlier mutations at the sites P5 touches (the returns, the
entry `requires`, the free `ensures`, the callee's where clauses, havoc, unexpressed values,
`old` in a lambda, rejected variables and the check itself) were run: all 24 are killed.
P5 M4 adds nine at the wildcard sites: the
checked `requires` checked one by one, the existential made `true`, the other arguments
not read in it, a wildcard not bound by it, the `requires` not assumed after it, a free
call assuming none of them, the wildcards' values not read after the check, a wildcard
not arbitrary (zero), and an always-assumed free `requires` assumed over a wildcard. It
moves the `requires` check mutation to its new site. Those nine and the eleven earlier
mutations at the call's sites (the check itself, an unlowerable site kept silent, the
`requires` check, the free call's checks and assumptions, the outputs, the callee's where
clauses, the frame's havoc, the callee's `old`, the premature where clause and the order
of targets and `ensures`) were run: all 20 are killed. P6 M1 adds twenty-four, for
loops: the entry check, the maintenance check, the entry check reported as an assertion,
the havoc, its where clauses, the head's assumptions, a free invariant not assumed and
checked, the cut back edge kept, the guard dropped, a break falling through, a loop left
only by a break, the loop options ignored in the lowering and in the backend, a cut never
and always made, the havoc of blocks that do not reach the back edge, pruning ignored, a
break and a return that stay in the loop, an inner loop's targets not collected, and
every exit pruned; and two for the pruning rules: a pruned path explored, and an empty
`if` emitted. Those twenty-four and the eight earlier mutations at the sites it touches
(the check itself, an unlowerable site kept silent, the early and final returns, havoc,
the guard, the else branch and an unsupported implementation verified) were run: all 32
are killed. P6 M2 replaces the ten cut mutations with ten at the new sites: the cut never
made, pruning ignored, every block and no block havocked, a back edge to a block that is
not a loop head accepted, irreducible flow accepted, a goto's exit dropped, its target left
unreached, only its first label taken, and its region closed one block late. Those ten and
the fourteen earlier mutations at the sites it touches (the check itself, an unlowerable
site kept silent, the early and final returns, an unsupported implementation verified, the
entry and maintenance checks, the havoc and its where clauses, the cut back edge kept, a
break falling through, a loop left only by a break, a pruned path explored and an empty
`if` emitted) were run: all 24 are killed. P8 M2 replaces the rejections of differing
joins, loops and gotos under visibility, and the whole-stack join check, by sixteen
mutations at the new sites: the then-branch state discarded, or taken alone, at a join;
joins left untracked; each of the four cases of the meet given a union or one side;
stacks of different heights accepted; equal stacks recognized by their tops; only the top
met; a loop left with the body's final state; breaks, a goto's jumps, or the fallthrough
into its label left out of the join; and the roots of a join taken from one path. Those
sixteen and four earlier mutations at the sites it touches (the else inheriting the
then-branch's state or roots, the then-branch's roots lost, and an empty `if` skipping
scopes) were run: all 20 are killed. Issue 760 adds twenty-four mutations
(`visibility-split-*`): the split rule ignored, the check's own state dropped, each
case of the merge changed, the ensures left out of the fold or folded without a checked
ensures, a return, a literal false or a cut back edge left unrecorded, the cut ends
always or never folded, `/removeEmptyBlocks`, the split options, the isolation option
or attribute, or the split attributes ignored, every return or the end of the body
treated as isolated, a source return treated as shared, and a fold replayed over
inexact states or after a join of differing states. With the two earlier mutations at
the call site it changes (pruning and infeasible-edge pruning bypassed), all 26 are
killed. The rest were last run in full at M5. M5 adds four: a lifted function without its captures as
parameters, the lambda axiom's trigger dropped, occurrences merged by body text, and
`old` allowed in a lambda in a program with globals; its review adds a fifth, a lifted
lambda keyed without the types it was lowered at. The review of M4 adds three: the
carrier collapsed into `int` and `bool`, the reverse cast law added, and a map over a
type variable at `int` modeled. M4 adds five: the reverse box law added, an instance of an
axiom over types dropped, the depth bound removed, `{:identity}` applied at every
instance, and instances keyed without their types. Raising the worker's frame to
16 MiB adds two: the reader's bound dropped, and the writer's. M3 adds
nine: R0 dropped, R1's guard dropped, R1's disjunction made a conjunction, a
consequence of extensionality added (writing back what was read leaves a map
unchanged), the result left out of a map sort's signature, select and store swapped,
a trigger made relevant by any one of its symbols, nested triggers ignored, and `uses`
axioms ignored. M2 adds
thirteen: a builtin trusted as the identity, a builtin lowered as uninterpreted, an
unknown attribute ignored, the builtin row ignored, a rejected assumption kept, a
rejected check lowered, a rejected axiom kept, a rejected implementation verified, a
rejected quantifier lowered, a rejected variable modeled, a multi-term trigger split,
a `let` with a bare right-hand side, and a lost assumption left unrecorded. (Removing
the global guard was not among them: until P5 no global entered an environment, so the
guard was a second line of defense. P5's "globals left unmodeled" now covers it.) M1 adds
nine: a non-injective escape, `$` kept unescaped, constants named as functions, a
skipped synonym expansion, every sort merged into `int`, every sort merged into one,
type-constructor arguments ignored, a `{:builtin}` type modeled, and an oversized
program sent to the worker. Dropping the
havoc of a call's outputs is equivalent on Dafny's translation, which always calls
into a fresh `$rhs` temporary; the Boogie-level call-output control kills it.

P7 M3 replaces the four mutations that collapsed or modeled a type variable at `real` or a
bitvector, whose sites it removes, with thirteen: a type variable at `real`, and at a
bitvector, given the native sort instead of the carrier; a map over a type variable at
`real`, and at a bitvector, modeled; the reverse law added at `real`, and at the
bitvectors; the left-inverse law dropped at `real`, and at the bitvectors; the casts of
different widths merged; the casts of `real` named as those of `int`; an argument, and a
result, of a call left uncast; and the bitvector sorts not recognized as castable. It
moves the M4 mutations "carrier collapsed" (now at `int` and `bool` only) and "reverse
cast law added" to their new sites. Those thirteen and the three M4 carrier mutations
(the two moved and "a map over a type variable at `int` modeled") were run: all 16 are
killed.

P7 M4 removes the three mutations that modeled a map over a type variable at `int`, at
`real` and at a bitvector, whose site it removes, and adds seven at its new sites: the
definition of the map's select by its carrier view dropped, and that of its store; the
view's R0 unguarded; the view's R1 dropped; an index left uncast at a view access; a map
at a native type variable reported unsupported again; and a lambda's axiom not read
through the view. Their controls are the M4 controls under "Polymorphism", semantic ones
first, and the cast controls now run them too. All seven are killed, and the restored
tree passes.

The acceptance audit of P5 and P6 adds twelve mutations (prefix `accept-`), each run with its
narrowest new control: a free always-assumed ensures, and requires, assumed before the checked
ones; the implementation's free requires not assumed; a simultaneous assignment made one target
at a time; the verdict read from the last obligation only; a nondeterministic `if`'s else arm
dropped; the last arm of an else-if chain dropped; a guarded `if`'s then arm made vacuous; a free
invariant assumed on entry, and at the back edge; a global the loop assigns not havocked; and a
jump to a label at the end of the body dropped. All twelve are killed (the last only after its
control gained a program whose end only the jump reaches), and the restored tree passes. The
nondeterministic-else mutation also changes the report of `git-issue-123-b3-branches.dfy`.
