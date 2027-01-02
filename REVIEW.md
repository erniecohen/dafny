# review/4.11.0: Dafny 4.11.0 with soundness fixes

This branch is Dafny 4.11.0 (tag `v4.11.0`, commit `fcb2042`) with fixes for
eight soundness issues filed against dafny-lang/dafny, one commit per fix, and
it builds against Boogie 3.5.5 with a fix for a ninth, filed against
boogie-org/boogie.  Since `4.11.0+fcb2042d.review.256a1ab3` it also has fixes
for twelve issues filed here: one more soundness fix, crash and non-termination
fixes, a diagnostic fix and an auditor fix, one pull request each (below).
A build of it reports the version `4.11.0+fcb2042d.review.d2070b81`, and the tag
of the same name with a `v` marks it: `v4.11.0+fcb2042d.review.d2070b81`.

It is the shipped line.  Improvements go to the branch `dev`, which follows
upstream's `master`, and come back here only after they pass the tests.

Where the fork is going is in [`ROADMAP.md`](ROADMAP.md); the work itself is in
[the issues](https://github.com/erniecohen/dafny/issues).  How to work here, for
anyone, human or AI, is in [`AGENTS.md`](AGENTS.md).

## The fixes

| fix | test and release note | issue | what it changes | kind |
|---|---|---|---|---|
| `b6116c9` | (upstream's, in the fix) | [#6366](https://github.com/dafny-lang/dafny/issues/6366), fixed upstream by [#6367](https://github.com/dafny-lang/dafny/pull/6367) after 4.11.0 | An automatic induction hypothesis, and the range of a forall call statement, assume their call permissions only under the bound variables' type antecedent.  Upstream's commit, cherry-picked with its author. | weakens only |
| `cf5fdba`, refined by `5fc27c0` | `b7231f8`, `f102115` | [#6531](https://github.com/dafny-lang/dafny/issues/6531) | The equality axiom of a datatype with a single constructor gets the antecedent `Ctor?(a) && Ctor?(b)` in its direction "equal fields imply `Dt#Equal`", which ranged over every datatype value.  The other direction, "`Dt#Equal` implies equal fields", holds of every value, since `Dt#Equal` is equality, and stays unguarded.  `cf5fdba` guarded both directions; `5fc27c0` guards only the false one, as the pull request [dafny-lang/dafny#6540](https://github.com/dafny-lang/dafny/pull/6540) does, because guarding both made some proofs that compare tuples hundreds of times dearer. | weakens only: it still only adds a guard, now to one direction of the axiom |
| `f621876` | `251fbd1` | [#6537](https://github.com/dafny-lang/dafny/issues/6537) | Membership in `Map#Items` and `IMap#Items` gets a first conjunct: the item is a pair. | **asserts** that every item is a pair |
| `007b409` | `9e7df43` | [#6533](https://github.com/dafny-lang/dafny/issues/6533) | The assumption after a forall statement that assigns to the heap puts the bound variables' type antecedent outermost, around the call facts of its range. | weakens only |
| `5ecb3b4` | `c0713af` | [#6532](https://github.com/dafny-lang/dafny/issues/6532) | `BplForallTrim` keeps a bound variable whose type may be empty, under an `exists` guard, instead of dropping it.  Also substitutes the type arguments in the call facts of a constant field's right-hand side, which the first change exposed. | weakens only |
| `2ce2b7a` | `ca79a16` | [#6534](https://github.com/dafny-lang/dafny/issues/6534) | Deletes the unguarded `$Box($Unbox(x): T) == x`. | **asserts** `$IsBox`-guarded inverses for `ORDINAL` and `Field`, and `$IsBox` of the value a field holds in the heap |
| `b0f99c7` | `d67ac3e` | [#6535](https://github.com/dafny-lang/dafny/issues/6535) | `Map#Elements(Map#Glue(a, b, t)) == b` becomes pointwise inside the domain `a`; the same for `IMap#Glue`. | weakens only |
| `7512bd5` | `0861414` | [#6536](https://github.com/dafny-lang/dafny/issues/6536) | The guard of the ORDINAL `(o - m) + n` axiom, `n <= ORD#Offset(o) + m`, becomes `m <= ORD#Offset(o)`. | **asserts**: the axiom now also applies where it is true and did not before (`m <= Offset(o) < n - m`) |
| `a48933e` | `3ff7e36` | [boogie-org/boogie#1168](https://github.com/boogie-org/boogie/issues/1168) | Dafny builds against Boogie `3.5.5-review.37e4435d`, Boogie 3.5.5 with the fix (below).  Under the arguments type encoding, which Dafny uses, Boogie no longer emits the reverse casts `B_2_U(U_2_B(x)) == x`, no longer retypes a quantifier's `int` or `bool` variables to `U` for its triggers, and passes a value of a built-in type to a `U` position as a cast. | weakens only: it removes axioms, and the cast rewrites a term to one of the same value |

Issue numbers are dafny-lang/dafny's, except boogie-org/boogie#1168.  "Weakens
only" means that the fix removes an axiom or an assumption, or puts a guard on
one.  "Asserts" means that it also states a fact that was not stated before;
those parts are the ones a reviewer should check.  Each commit message says
what its fix changes and why.

## The fixes since 256a1ab3

Each is one squash-merged pull request here, with its regression test
`git-issues/github-issue-<issue>.dfy` and its release note
`docs/dev/news/<issue>.fix` in the same commit.  Issue numbers are this
repository's.  A crash, non-termination or diagnostic fix changes only programs
that crashed, hung or were diagnosed; it changes no verdict of a program that
already worked, as `AGENTS.md` requires.

| fix | issue | what it changes | kind |
|---|---|---|---|
| `36811f3` (#52) | [#40](https://github.com/erniecohen/dafny/issues/40) | Cloning a such-that assignment with missing bounds inside a `match` case no longer crashes the resolver. | crash |
| `8ef1431` (#53) | [#41](https://github.com/erniecohen/dafny/issues/41) | Allocating an object with a named constructor inside a `match` case no longer crashes the resolver. | crash |
| `d7b2b63` (#54) | [#42](https://github.com/erniecohen/dafny/issues/42) | Ghost inference covers locals initialized by `decreases to` and `nonincreases to` expressions, which crashed the resolver. | crash |
| `da1d421` (#55) | [#35](https://github.com/erniecohen/dafny/issues/35) | The auditor no longer reports bodyless instance members of traits as missing-body assumptions; static members and explicit assumptions are still audited. | auditor output |
| `64e5544` (#56) | [#46](https://github.com/erniecohen/dafny/issues/46) | Selecting a static member of a bitvector-based newtype under `--type-system-refresh` and `--general-newtypes` no longer crashes the resolver. | crash |
| `3ab6f38` (#57) | [#37](https://github.com/erniecohen/dafny/issues/37) | Type errors involving ambiguous arrow types show arrow syntax instead of internal type names. | diagnostic text |
| `cc10f9a` (#58) | [#43](https://github.com/erniecohen/dafny/issues/43) | An undeclared destination of a `:-` statement is reported instead of crashing, in both resolvers. | crash |
| `d24ac25` (#59) | [#45](https://github.com/erniecohen/dafny/issues/45) | The refreshed resolver resolves a datatype's signature before matching a qualified constructor's arguments, which crashed. | crash |
| `b796eff` (#60) | [#25](https://github.com/erniecohen/dafny/issues/25) | Refining a module with a `:|` whose constraint calls a function no longer crashes: the substituted trigger keeps its parsed form and heap label. | crash |
| `7959732` (#61) | [#39](https://github.com/erniecohen/dafny/issues/39) | The receiver of a static call written through an object, as in `(assert false; c).f()`, is checked inside a `match`, a quantifier, a set or map comprehension and a lambda, as it is elsewhere; cloning and substitution dropped it. | **soundness**, weakens only: it restores well-formedness checks and asserts nothing |
| `9af9f84` (#62) | [#44](https://github.com/erniecohen/dafny/issues/44), program (a) | A cyclic type synonym used by a later datatype or codatatype is reported instead of making the resolver run forever. | non-termination |
| `b97a6fe` (#64) | [#26](https://github.com/erniecohen/dafny/issues/26) | The existence check of a `:|` that binds many variables no longer overflows the stack: a long disjunction is balanced, and at most 20,000 partial guesses are kept. | crash; weakens only, since a dropped disjunct only strengthens the check |

The fix for #39 moves one verdict of the suite, `dafny2/SnapshotableTrees.dfy`,
from 102 to 103 verified with the same errors: a `reveal` inside a `match` case
now has its receiver checked, which adds one proved assertion batch.  No other
fix moves a verdict of the suite or of the standard library.  #63 moved a test
input under `Inputs/` and changed no product file.

## Self calls in a function's own postcondition ([#166](https://github.com/erniecohen/dafny/issues/166))

A function's own postcondition is checked under a call-permission premise that keeps the
self-call allowance: a self call `F(i)` contributes `i == i || F#canCall(i)`, so the check
cannot assume F's own, unproved, contract.  Two call sites dropped the caller's options under
default options and assumed an unconditional `F#canCall(i)` instead: the body of an exact let,
and the application of a `seq(n, init)` initializer.  So
`ghost function F(i: int): int ensures var unused := 1; F(i) == 0 { 1 }` verified, as did
`ensures seq(1, j => F(i))[0] == 0`, and a lemma then proved `false`.  The fixes, in
`Source/DafnyCore/Verifier/BoogieGenerator.LetExpr.cs` (`LetCanCallAssumption`) and
`BoogieGenerator.ExpressionTranslator.cs` (`CanCallAssumption`, the `SeqConstructionExpr`
case), pass the caller's options at both sites, without the arrow allocation facts that those
sites omitted before.  Their kind is **weakens only**: the assumed premise becomes the existing
allowance, and no fact or axiom is added; `--consistent-obligation-checks` is unchanged.  The
third site of the same shape, a constant field's right-hand side, cannot carry such a self
call: the resolver rejects the cycle it needs.  The regression is
`git-issues/github-issue-166.dfy`, which runs the issue's program, nested, used and pattern
exact lets, the `seq` initializer, valid contracts and a false control under all four
combinations of `--type-system-refresh` and `--additional-axioms`; the release note is
`docs/dev/news/166.fix`.  No verdict of the suite or of the standard library moves.

## Bitvector rotations ([#147](https://github.com/erniecohen/dafny/issues/147))

Z3 5.1.0 composes the counts of nested `ext_rotate_left`/`ext_rotate_right` modulo `2^W`
instead of modulo `W`, which is unsound when the width `W` is not a power of two: Dafny
4.11.0 with Z3 5.1.0 proves `x.RotateRight(a).RotateLeft(b) == 4` for `x == 1 as bv3`,
`a == 3`, `b == 0`, where the value is 1.  The fix, in
`Source/DafnyCore/Verifier/BoogieGenerator.cs` (`AddBitvectorRotateFunction`), defines
`LeftRotate_bvW` and `RightRotate_bvW` by shifts at positive widths that are not powers of
two, and keeps the native operators at width 0 and at powers of two.  Its kind is **asserts**: at
those widths it drops `ext_rotate_*` and asserts the definition by shifts as the meaning of the two
function symbols, which a reviewer must check.  The argument,
the regression `git-issues/github-issue-147.dfy` (with `github-issue-147-emission.dfy`), the
validation and the cost are in
[`docs/dev/bitvector-rotation-soundness.md`](docs/dev/bitvector-rotation-soundness.md); the
release note is `docs/dev/news/147.fix`.

## Opt-in statement-expression conclusions ([#96](https://github.com/erniecohen/dafny/issues/96))

`--statement-expression-conclusions` (default false; also `statement-expression-conclusions =
true` in `dfyconfig.toml`) is a completeness option.  In the condition of an `assert` statement,
it translates a Boolean statement expression `S; E` under quantifiers and connectives as
`C ==> E` (`C && E` at negative polarity), `C` being the statement's conclusion.  Before, only
`S; E` at the top of the condition got `C`, so `assert forall n: nat :: assume false; false`
failed.  Its kind is **neither**: it adds no axiom and no assumption, and replaces the checked
condition by one with the same value wherever the condition's well-formedness check, made just
before in the same state, has established `C`.  It applies only in the current heap: not inside
`old`, `old@L`, `unchanged` or `fresh`, lambdas, set and map comprehensions, let-such-that and
binding-guard if-then-else, nor to an assert statement inside a statement expression.  The
first version of the pull request also rewrote quantifiers under `old` and proved
`ensures false`.  Postconditions, invariants, preconditions and inlined function bodies are not
rewritten.  `docs/dev/statement-expression-conclusions.md` has the argument and the exclusions.
With the option off, the Boogie program is unchanged and no verdict of the suite or of the
standard library moves.  The regression is `git-issues/github-issue-96.dfy`; CI's job
`Statement-expression conclusions (opt-in, #96)` runs its fixtures with the option on and off.
The release note is `docs/dev/news/1371.feat`.

## Opt-in call facts in quantified checks ([issue 196](https://github.com/erniecohen/dafny/issues/196))

`--quantified-check-call-facts` (default false; also `quantified-check-call-facts = true` in
`dfyconfig.toml`) is a completeness option.  A function's definition axiom is guarded by its
`#canCall`, and for a quantified condition the call facts are assumed as a separate quantifier
with the condition's triggers.  When the solver simplifies the checked instance until no trigger
term remains (`abs(l[i] - l[i]) <= d` becomes `abs(0.0) <= d`), that quantifier never fires and
the definition is lost.  With the option, where a method's postcondition is checked at the exit
of its implementation, or the condition of an `assert` statement after its well-formedness
check, a positive universal quantifier `Q = forall b :: T(b) ==> P(b)` is checked as
`forall b :: CC(b) ==> T(b) ==> P(b)`, `CC(b)` being the body of the call-fact quantifier
assumed just before (type antecedents of `b` imply the call facts of the range and the term),
and `Q` itself is assumed afterwards, as before.  Its kind is **neither**: it adds no axiom and
no assumption, since the assumed `forall b :: CC(b)` and the checked quantifier together imply
`Q`.  Loop invariants, function postconditions, preconditions, quantifiers proved by induction,
quantifiers Dafny splits by trigger and conditions rewritten by
`--statement-expression-conclusions` are not affected, nor is anything under
`--consistent-obligation-checks`.  With the option off, the Boogie program
is unchanged and no verdict of the suite moves.  With it on, no verdict of the suite moves, and
2.7% of its declarations change resource count (most within 5%, a few by up to about 3x).
The regression is `git-issues/github-issue-196.dfy`: the issue's program and its variants, with
and without the option, under both resolvers, and negative and `assert false` fixtures.  The
release note is `docs/dev/news/196.feat`.

## Declared lambda preconditions under `--additional-axioms` ([#97](https://github.com/erniecohen/dafny/issues/97))

Dafny's `RequiresN` schema for a lambda value gives only the sufficient direction of its declared
precondition, `r[heap, args] ==> RequiresN(..., HandleN(h, r, rd), args)`, so
`const f := (x: int) requires p(x) => x` could not prove `f.requires(x) ==> p(x)`.  With
`--additional-axioms`, `LambdaCanCallAssumption` (`BoogieGenerator.ExpressionTranslator.cs`) adds,
beside a source lambda's existing guarded facts and under the same family, formal type and
allocation, good-heap and formation-heap guards, plus guards on its captured values and heaps,
`RequiresN(...) <==> Range`, triggered only on the requires selector.  It binds the same variables
as the existing quantifier, including the selector type variables that `--heap-free-lambda-facts`
introduces.  Its kind is **asserts**: the necessary direction is a new fact.  It holds in the model
that interprets `RequiresN` of a handle as exactly its stored precondition map, which satisfies
the native schema and its frame and arrow-type schemas, and in which the stored map
`FormalTypes && (CanCall(range) ==> Range)` equals `Range` under the guards
([`docs/dev/additional-axioms.md`](docs/dev/additional-axioms.md#declared-preconditions-of-source-lambda-values-97)).
With the option off the translation is unchanged.  The regression is
`git-issues/github-issue-97.dfy`: the issue's program, positive, negative and `assert false`
fixtures under both resolvers and both settings of the option, and with `--heap-free-lambda-facts`;
the release note is `docs/dev/news/97.fix`.  With the option on, two standard-library rows move under
Z3 5.1.0 (`Sequences.Elements` well-formedness to out of resource, `DecodeValidPartialsFrom2PaddedSeq`
well-formedness to correct); the commit that updates their expected verdicts gives the counts.
With the option off, no verdict of the suite or of the standard library moves.

## Rank of arrow-typed datatype fields under `--additional-axioms` ([issue 326](https://github.com/erniecohen/dafny/issues/326))

The existing field rank axioms put the elements of a `seq`, `set` or `multiset` field and the keys
and values of a `map` field below the constructor value, but nothing related an application of a
function-typed field to it, so `function Count(o: Ord): nat` over
`datatype Ord = Zero | Succ(Ord) | Lim(f: nat -> Ord)` failed its termination check at `Count(f(0))`.
With `--additional-axioms`, `AddArrowFieldRankAxioms` (`BoogieGenerator.DataTypes.cs`) adds, for
a field of type `A -> T`, `RANK(ApplyN(.., h, f, bx..)) < DtRank(#C(..f..))` under
`$IsGoodHeap(h)`, `$Is(f, TotalFuncN(..))` and the arguments' types, for a datatype,
type-parameter, `seq`, `map` or `imap` result, triggered on the application and the constructor
term; for `A --> T` the antecedent also has `RequiresN`.  `~>` fields and codatatype fields get
nothing.  Its kind is **asserts**.  The model is the well-founded (possibly infinitely branching)
tree model with ordinal ranks that the existing `imap` field axioms already need
([`docs/dev/additional-axioms.md`](docs/dev/additional-axioms.md#rank-of-arrow-typed-datatype-fields-326)),
which also lists each circular-construction route and why it is rejected.  With the option off
the translation is unchanged.  The regression is `git-issues/github-issue-326.dfy`: the issue's
program, positive and `ensures false` fixtures under both resolvers and both settings, and one
fixture per circular route, with a false-derivation attempt, with the option on.  The release
note is `docs/dev/news/326.feat`.

## Opt-in matching-loop detection through existential witnesses ([issue 202](https://github.com/erniecohen/dafny/issues/202))

Matching-loop detection (`TriggerMatch.CouldCauseLoops`) ignores a term of a quantifier's body
that matches a trigger term up to one variable for another, so that `forall x, y {a(x, y)} ::
a(x, y) == a(y, x)` is not a loop.  It treated `p in s` in `forall q | q in s :: exists p :: p in s
&& q < p` the same way, but `p` is skolemized at each instance of the universal, so each instance
yields a fresh `sk(q) in s` that matches the trigger `q in s` again.  With
`--detect-witness-matching-loops` (default false; also `detect-witness-matching-loops = true` in
`dfyconfig.toml`), `WitnessVariables.Of` collects the variables of the quantifiers nested in the
body that are skolemized when the quantifier is instantiated (an existential in positive position,
a universal in negative position, both where the position is mixed), and
`ExpressionEqModuloExpressionsNotInvolvingBoundVariables` no longer counts a match that puts one of
them in the place of a trigger variable as harmless.  Its kind is **neither**: it changes only
which automatically selected triggers are reported or rejected, as the existing detection does, and
adds no axiom.  With the option off, `WitnessVariables.Of` returns null and the comparison is
unchanged.  The regression is `git-issues/github-issue-202.dfy`: the issue's reproducer, the same
loop through a negated universal and through a negated existential, a quantifier where a
non-looping trigger is preferred, and three nested quantifiers that are not loops and get no
warning.  The release note is `docs/dev/news/202.feat`.

## Opt-in inlined-body call permissions ([issue 198](https://github.com/erniecohen/dafny/issues/198))

A checked call `F(args)` of a function with a body is split into one assertion per checked
conjunct of the inlined body, `F#canCall(args) ==> F($LS($LZ), args) || c`, with
`{:subsumption 0}`.  A call in a later conjunct, such as `b.scoped(n)` in
`a.scoped(n) && b.scoped(n)`, unfolds only under its `#canCall`, which the definition axiom
supplies only under the guard `a.scoped(n)` at the caller's layer `$LZ`, where it does not unfold.
So `size(Bin(op,Var(0),Var(1)),[x,y])` with `requires t.scoped(|s|)` was proved only when an
unrelated term unfolded the first conjunct, and which of two equivalent declarations failed moved
with their order.  With `--inlined-body-call-permissions` (default false; also
`inlined-body-call-permissions = true` in `dfyconfig.toml`), `InlinedBodyCanCall` (`BoogieGenerator.SplitExpr.cs`)
puts the body's `CanCallAssumption` at the conjuncts' layer `$LS($LZ)` as each checked conjunct's
antecedent.  Its kind is **neither**: the antecedent is the existing definition axiom of `F` at the
same `args` and `ly := $LS($LZ)`, and each assertion is already guarded by `F#canCall(args)`, so it
assumes nothing new
([`docs/dev/additional-axioms.md`](docs/dev/additional-axioms.md#call-permissions-of-the-checked-conjuncts-of-an-inlined-body-198)).
It has its own option, not `--additional-axioms`: under the shared option it moved one suite
program and three Z3 5.1.0 standard-library rows from verified to out of resource, and raised the
library's resource count by about 3%, so no gate runs with it on.  The option is tested before
anything is built, so with it off the translation is unchanged.  The
regression is `git-issues/github-issue-198.dfy`: the issue's forms and their variants in two
declaration orders under both resolvers, and a precondition and an `assert false` control that must
still fail.  The release note is `docs/dev/news/198.feat`.

## Datatypes and the traits they extend in one decreases order ([issue 317](https://github.com/erniecohen/dafny/issues/317))

A trait that does not extend `object` had no order in `decreases` clauses, so in a datatype that
extends it, `decreases this` could not be compared with `decreases this` of a trait member called
on a trait-typed field, and the termination check was `assert false`.  With the new option
`--trait-rank-decreases` (`BoogieGenerator.Decreases.cs`), the values of such traits join the
structural-rank family of sequences and inductive datatypes through `BoxRank`:
`CompatibleDecreasesTypesForComparison` accepts the pairs, `RankFunction` returns `BoxRank`, and
`ComputeLessEq` compares two trait values by `BoxRank`.  The comparison takes its types from the
callee's decreases expressions as translated, since a trait-typed formal can receive a datatype
argument.  It is a change to the language's termination order, so it has its own option, and it
has no effect with `--legacy-decreases-order`.  With `--additional-axioms`, a trait-typed field of
an inductive datatype constructor gets the type-parameter field axiom
`BoxRank(field) < DtRank(#C(..))` (`BoogieGenerator.DataTypes.cs`); its kind is **asserts**.  The
model interprets `BoxRank` of a boxed datatype value or sequence as its rank and of any other
value as `0`; every rank axiom holds there, and the comparisons are ordinal comparisons of that
rank, a well-founded component pair that the existing tuple argument lifts
([`docs/dev/design/317-datatype-trait-decreases.md`](docs/dev/design/317-datatype-trait-decreases.md),
which also covers cycles through two datatypes and implementations by classes and codatatypes).
Inference is unchanged: a trait member without a `decreases` clause still needs `decreases this`.
With both options off the translation is unchanged.  The regression is
`git-issues/github-issue-317.dfy`: the issue's program, positive, false-control and downcast
fixtures with each option off and on, trait-value pairs with the option on, and the positive file
under `--legacy-decreases-order`.  The release note is `docs/dev/news/317.feat`.

## Review follow-up (https://github.com/erniecohen/dafny/issues/23)

The glued-map elements guard now uses the glued map's domain. The domain axiom
makes this equivalent to the old guard on the input domain; no new fact is
asserted. Both the core and generated preludes use it. The datatype-equality
refactor selects the existing trigger and body in one conditional, preserving
the asymmetric guard. Its equivalence is checked by comparing the generated
Boogie on suite samples with one fixed prelude.

The `github-issue-23-*` regressions cover the reviewer-supplied Box/Unbox
contradiction, ORDINAL subset inverse, undefined ORDINAL subtraction, empty-type
lambda, generic constant initializer and simplified glue example, in both
resolver modes. They also retain the exact `Pos`/`F` lambda cost example.
Unlike the older reviewed implementation, the finite-support repair
(https://github.com/erniecohen/dafny/commit/854f5a65a50658c8c415629d67d0b1bd34860fed)
uses `LambdaCanCallAssumption`, which
exports source lambda facts under the formal type and allocation guards and
matches them at the source family's selectors. At `f(5)` the actual argument
satisfies `Pos`; it need not have a declared witness to instantiate those facts.
This is a difference between encodings, not evidence that a `witness *` type is
always inhabited. The `ViaLambda` negative control keeps the empty-domain case.

`.github/workflows/issue23.yml` records a CI-only A/B probe: one fixed baseline
binary and the same source inputs with only the two prelude guards changed,
Z3 5.1.0, the suite's normal 16M limit and the library's own limits with
`/deterministicLiteralHashes:1 /restartProver`. Full source, per-VC logs and
verdicts are retained. Probe completion alone is not an acceptance gate: its
recorded exits, verdict differences, resource counts and exact Boogie comparison
must be inspected alongside the normal review gates.

## Compatible decreases comparison ([issue 264](https://github.com/erniecohen/dafny/issues/264))

The default termination check now lifts compatible strict/weak component orders
right to left, with TOP padding. A fractional real decrease or an equal
sequence/datatype rank cannot discard an increasing suffix. Numeric lower
bounds are inside the component relations, retaining negative terminal values.
Calls, loops, overrides, termination-ordering expressions, and the experimental
modular global/callback checks share the construction. No new primitive axiom
is added; the loop's assumed weak summary follows from the component laws, and
the changed induction hypotheses follow from the well-founded strict lift.
The [soundness argument](docs/dev/decreases-order.md) covers each component
family and the lift.

This soundness fix ships enabled by explicit owner decision. The hidden
`--legacy-decreases-order` switch restores the former, unsound translation for
comparison and migration. `--modular-termination` remains opt-in. The regression
is `git-issues/git-issue-264.dfy`. Actions records default/legacy verdict and
resource comparisons for the suite and standard library, and byte identity
between the pre-fix product and candidate legacy mode. The [comparison results
and proof annotations](docs/dev/decreases-order-results.md) list every changed
declaration outcome and explain the baseline updates.

## Boogie

Boogie's unguarded reverse casts,
[boogie-org/boogie#1168](https://github.com/boogie-org/boogie/issues/1168), are
fixed in Boogie.  The public fork [erniecohen/boogie](https://github.com/erniecohen/boogie)
carries the fix on its branch `review/3.5.5`, which is v3.5.5 with the fix commit
(its message says what changes and why the result is sound), its tests, and CI
that runs Boogie's own test jobs and packs Boogie's NuGet packages.  The same fix
is offered to Boogie's master as
[boogie-org/boogie#1169](https://github.com/boogie-org/boogie/pull/1169).

This branch targets that fork's package revision `3.5.5-review.45a4b7fb`.  The fork's
`REVIEW.md` says what it changes and how its version is computed.  Besides that fix, it brings:

- **Printer fixes, on by default**, so that a printed program (`--bprint`, which is
  Boogie's `/print`) parses back into the program that was printed.  The printer
  keeps the parentheses that its parser needs
  ([#180](https://github.com/erniecohen/dafny/issues/180)): it printed
  `a && (b && c)` as `a && b && c`, which parses as `(a && b) && c`, and
  `2 * (3 div 2)` as `2 * 3 div 2`, which means `(2 * 3) div 2`.  It writes
  `hideable` before a hideable axiom, which Dafny's function and constant
  definition axioms are
  ([#182](https://github.com/erniecohen/dafny/issues/182)); without it, `hide`
  pruned nothing in a printed program, which could then prove what Dafny does not.
  And it writes the attributes of an if command and of an assignment, such as
  `{:allow_path_isolation}` and `{:id}`
  ([#183](https://github.com/erniecohen/dafny/issues/183)).  Only printed text
  changes: Dafny sends the solver what it sent before.
- **Options that are off by default**, and that Dafny does not set:
  `/deterministicLiteralHashes:1`, `/printDefinitionAxiomsInPlace`, `/verifyAsTasks`
  and `/structuralLiterals`.  The fork's `REVIEW.md` describes them.
- **A fix to a prover's cached background**
  ([#241](https://github.com/erniecohen/dafny/issues/241)): a `Reset` after a
  `FullReset` sent the first context's background instead of the current one's.
  Dafny's task pipeline targets the prover for every split and never reaches that
  path, so its queries do not change.
- **Two more options that are off by default**, `/cacheUsedTypes` and
  `/lockFreeExpansion` ([#241](https://github.com/erniecohen/dafny/issues/241)),
  which take work out of setting up a prover for each split and change no byte
  that the solver gets.  On Std with 4 cores they cut CPU by 13.7 to 16.4% with
  a no-op solver and wall time by 8.6 to 9.4% with Z3 4.12.1, with the same
  verdicts.  Pass them with `--boogie "/cacheUsedTypes /lockFreeExpansion"`; a
  program that loads the standard library cannot yet, because its `.doo` records
  the `--boogie` options it was built with and refuses others.
- **`/cacheBackground` and `/scheduleByImplementation`, off by default**
  ([#241](https://github.com/erniecohen/dafny/issues/241)).  Under
  `/cacheBackground`, a prover whose next split has the same pruned declarations,
  in the same order, seed, type encoding types and SMT options as the context it
  holds restarts that context instead of setting it up again; each solver gets the
  same commands in the same order, so resource counts do not change.
  `/scheduleByImplementation` lets an implementation's splits run one after the
  other on one prover, so that more contexts are restarted; it changes which
  solver process verifies which split, so resource counts can differ.
- **Canonical native-result map payloads**, on by default
  ([#284](https://github.com/erniecohen/dafny/issues/284)): the same-index
  read-over-write axiom requires a native payload's box/unbox round trip to
  preserve the stored value. This weakens the inconsistent row without adding
  an axiom. The hidden `--legacy-noncanonical-map-payloads` switch restores the
  old row for comparison and migration.
- **A pooled-solver idle-handshake repair**, on by default
  ([#287](https://github.com/erniecohen/dafny/issues/287)): a healthy solver no
  longer gets retired merely because its idle handshake exceeds 100 ms. The
  default safeguard is 300 seconds; dead or broken transports still retire
  promptly. No verification condition changes, but retaining physical solvers
  changes their pooled history and can change later batches' resource counts
  and outcomes at a resource limit. No fixed RU decrease is promised.
  Restart-per-batch measurements should be unaffected by that history change;
  native pooled runs can move. Boogie's hidden `/legacySolverIdleTimeout:1`
  restores the old deadline for comparison, passed through Dafny's `--boogie`.

`a48933e` made this branch build against the fork's packages, at
`3.5.5-review.37e4435d`.  It now builds against `3.5.5-review.45a4b7fb`:

- `Source/DafnyCore/DafnyCore.csproj` names `Boogie.ExecutionEngine`
  `3.5.5-review.45a4b7fb`, and `dotnet-tools.json` names the `boogie` tool at the
  same version;
- `nuget.config` adds a local package source, `Binaries/boogie-packages`, and maps
  every Boogie package to it and to nothing else, so a missing package stops the
  restore instead of falling back to nuget.org's 3.5.5;
- `Scripts/fetch-boogie-packages.sh` downloads the 14 packages from the release
  into that folder and checks each against `Scripts/boogie-packages.sha256`, which
  is the release's `SHA256SUMS`.

The move from `37e4435d` to `a7d160a7` is a product change, and so a new version.
It moves no verdict of the suite or of the standard library.  Its test,
`git-issues/github-issue-182.dfy`, prints a program that uses `hide *` and verifies
the printed program with Boogie, which now reports the error that Dafny reports,
where it used to verify the program.  Its release note is
`docs/dev/news/boogie-printed-programs.fix`.

The move from `a7d160a7` to `c5a9f2ef` is also a product change.  Its test,
`git-issues/github-issue-241-split-setup.dfy`, verifies a program with every
assertion its own split, with and without both new options, and requires the same
report and the same SMT-Lib text sent to the solver.  Its release note is
`docs/dev/news/241-boogie-split-setup.feat`.

The move from `27e27ebc` to `bdb7f929` is a product change, and so a new version.
It brings the repairs for `/typeEncoding:m`
([#281](https://github.com/erniecohen/dafny/issues/281)), from
[erniecohen/boogie#7](https://github.com/erniecohen/boogie/pull/7).  Boogie's
monomorphizer now drops a quantifier that binds nothing, as the other encodings do, and
keeps the `hideable` mark when it splits or instantiates an axiom; its pruning treats
`reveal` of a declared function as revealing that function's instances.  The release also
carries [erniecohen/boogie#10](https://github.com/erniecohen/boogie/pull/10), which
changes only a test of Boogie's.  `/typeEncoding:a`, the default, sends the solver the
same text as before.  Its tests are `git-issues/github-issue-281-empty-quantifier.dfy` and
`git-issues/github-issue-281-hide.dfy`, each run under `:m` and `:a` against one
expected output.  Its release note is `docs/dev/news/281-typeencoding-m.fix`.

The move from `bdb7f929` to `dcd726f6` is a product change, and so a new version.
It brings `/cacheBackground` and `/scheduleByImplementation`, from
[erniecohen/boogie#6](https://github.com/erniecohen/boogie/pull/6); with both off, the
solver gets the same text as before.  Its test,
`git-issues/github-issue-241-cache-background.dfy`, verifies a program with every
assertion its own split on one core, with and without `/cacheBackground`, and requires
the same report and, from the CSV log, the same outcome and resource count for every
check.  Its release note is `docs/dev/news/241-boogie-cache-background.feat`.

**To build this branch, run `sh Scripts/fetch-boogie-packages.sh` once first.**
CI does so in every job that builds.

The move from `dcd726f6` to `a38b89f9` adopts
[erniecohen/boogie#14](https://github.com/erniecohen/boogie/pull/14).
Pass `--boogie "/typeEncoding:m /monomorphicSharedLiterals:1"` to preserve the
existing shared Boolean constants during monomorphization. Their built-in Boolean
type needs no instantiation. Passification can then recognize equal incoming
definite-assignment trackers at joins. This adds no axiom, assumption or asserted
fact. It defaults to 0, retains ordinary cloning for other expressions, and is
ignored by the arguments and predicates encodings. It is opt-in because changing
proof contexts and names can increase as well as decrease solver costs.
The prover-interface option inventory includes `CoreOptions.MonomorphicSharedLiterals`.

The complete commit range between those release tags is:

- `83733108`: split canonical map rows by native result sort
  ([erniecohen/boogie#12](https://github.com/erniecohen/boogie/pull/12));
- `7b17437c`: revert that split
  ([erniecohen/boogie#13](https://github.com/erniecohen/boogie/pull/13));
- `32b013b1`: add the opt-in shared-Boolean policy, its controls and documentation
  ([erniecohen/boogie#14](https://github.com/erniecohen/boogie/pull/14)).

The intermediate `5d9897bc` release was withdrawn because the split's apparent
benefit came from renaming later symbols, rather than useful instantiations of
the split rows, and the renaming also caused resource regressions. PR 13 explains
the renaming controls. Its revert restores the entire `Source` tree of the
`dcd726f6` release. The `a38b89f9` release retains that revert: its map-encoding
source is identical to `dcd726f6`. The shared-Boolean policy changes only the
monomorphizer and its option interface; it does not reintroduce the map-row split.
The regression is `git-issues/git-issue-281-shared-literals.dfy`; the release note
is `docs/dev/news/281-shared-literals.feat`.

The move from `a38b89f9` to `76ad65b4` adopts
[erniecohen/boogie#16](https://github.com/erniecohen/boogie/pull/16):
`CheckerPool.Release(Program)`, which makes the idle checkers last set up for a program
forget it and drop their prover's managed context, including the VC variables the
translator keeps for every program it has translated.  The solver process is sent nothing
and gets the same commands with or without a release.  It adds no option and changes no
output.  `Compilation.ClearModuleCache` calls it once a module is reported, so that a
one-shot run does not keep every finished module alive through the checkers
([#241](https://github.com/erniecohen/dafny/issues/241), F4).  The complete commit range
between those release tags is:

- `6a393d66`: CI on self-hosted runners, skipping draft pull requests
  ([erniecohen/boogie#15](https://github.com/erniecohen/boogie/pull/15)); no product file;
- `a93a02c8`: `CheckerPool.Release(Program)`, its tests and documentation
  ([erniecohen/boogie#16](https://github.com/erniecohen/boogie/pull/16)).

The regressions are `MemoryReleaseTests` and
`git-issues/github-issue-241-release-verified-modules.dfy`; the release note is
`docs/dev/news/241-memory-release.fix`.

The move from `cd626498` to `9cf256f5` is a product change, and so a new version.  The
complete commit range between those release tags is:

- `8c00149c`: a change to CI only
  ([erniecohen/boogie#22](https://github.com/erniecohen/boogie/pull/22));
- `29519340` and `8765f036`: lambda lifting lists the holes in quantifier and let
  attributes ([#796](https://github.com/erniecohen/dafny/issues/796),
  [erniecohen/boogie#23](https://github.com/erniecohen/boogie/pull/23)), and keeps an
  expression whose type arguments mention a bound type variable
  ([#797](https://github.com/erniecohen/dafny/issues/797),
  [erniecohen/boogie#24](https://github.com/erniecohen/boogie/pull/24));
- `19c052c3`: a solver that is slow to accept a check gives a time-out, where it crashed
  Boogie ([#805](https://github.com/erniecohen/dafny/issues/805),
  [erniecohen/boogie#25](https://github.com/erniecohen/boogie/pull/25));
- `13bfb464`: running tasks finish when a scheduler is disposed, where the process could
  crash at its end ([#881](https://github.com/erniecohen/dafny/issues/881),
  [erniecohen/boogie#26](https://github.com/erniecohen/boogie/pull/26));
- `6001782a`: ports of three upstream fixes
  ([#1070](https://github.com/erniecohen/dafny/issues/1070),
  [erniecohen/boogie#27](https://github.com/erniecohen/boogie/pull/27)).

The first fix of lambda lifting repairs a soundness fault that the default options reach.
An attribute with a literal argument, such as `{:weight 3}`, on a quantifier inside a
comprehension or lambda shifted the values of the captured variables, and Dafny proved
false assertions.  The second needs a lambda that binds a type variable, which we have not
seen Dafny produce.  Neither adds an axiom or an option: each changes which expression a
parameter of a lifted lambda stands for, and only for the lambdas that were lifted wrongly.
The test is `git-issues/git-issue-796.dfy`, and the release note is `docs/dev/news/796.fix`.

The last fix also repairs a soundness fault that the default options reach.  Boogie infers
intervals for the variables of a program with a loop and assumes them at loop heads.  For
`x * y` with two negative lower bounds it took the product of those bounds as an upper
bound, so a method that requires `-3.0 <= x` and `-3.0 <= y` could promise `x * y <= 9.0`,
and a call with 4.0 and 4.0 proved `false`.  The change only removes or guards inference
rules: it asserts no new fact.  A proof that relied on such a bound now needs a loop
invariant.  There is no option that restores the old rules or turns the inference off.
The solver's input changes in one more way: the declaration of `real_pow` comes two lines
later in the preamble, because it is now also there in the modes that lacked it, where
`**` crashed.
The test is `git-issues/github-issue-1070.dfy`, and the
release note is `docs/dev/news/1070.fix`.

The move from `9cf256f5` to `45a4b7fb` is a product change, and so a new version.  It adds
one commit, `6aed3ba3` ([#1082](https://github.com/erniecohen/dafny/issues/1082),
[erniecohen/boogie#28](https://github.com/erniecohen/boogie/pull/28)), which repairs a
soundness fault that the default options reach.  Dafny gives each result of a method a
`where` clause that states its type.  Boogie assumed those clauses before it checked the
method's precondition, and about the state at the start of the caller.  So a call to a
method that returns a value of an empty type proved its own precondition, and a method that
creates an object could promise that one was allocated before.  Boogie now assumes the
clauses only after the call.  The change only removes assumptions: it asserts no new fact.
There is no option that restores the old order.
The test is `git-issues/github-issue-1082.dfy`, and the release note is
`docs/dev/news/1082.fix`.

## Tests, release notes and the manual

Each fix after the first has a follow-up commit, as in upstream's pull
requests:

- a regression test, `Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-<issue>.dfy`
  with its `.expect`, named as upstream's own fix for #6366 named its test;
- a release-note fragment, `docs/dev/news/<issue>.fix`, as `docs/dev/README.md`
  describes.

For boogie-org/boogie#1168, `3ff7e36` adds the test
`git-issues/boogie-issue-1168.dfy` and the release note
`docs/dev/news/boogie-1168.fix`, named by description, since the issue number is
Boogie's.

For #6531, #6532, #6533, #6534 and #6535 the regression tests include source
programs that prove `false` under the old encoding and are refused now. In
`github-issue-23-box-bad.dfy`, `Opt<int>` and `Opt<bool>` share the datatype sort;
three distinct integer payloads are unboxed as booleans, and the unguarded
Box/Unbox inverse identifies two of their boxes. The guarded inverse also has
preservation tests for field values and `set<ORDINAL>` subset membership, and a
vacuity control. For #6536, the undefined constant expression `((0 as ORDINAL) - 1) + 1`
reaches the solver: the old axiom proved its postcondition despite its
well-formedness error, whereas the corrected guard rejects both. The existing
defined-arithmetic tests still verify. For #6537 the test checks facts about
items that 4.11.0 did not prove. For boogie-org/boogie#1168 the test checks proofs
about values read from arrays, sequences, maps, fields and sets, which relied on
the reverse casts: they verify under 4.11.0 and with the fix, and fail when the
reverse casts are dropped without the fix's casts.
Boogie's own tests for the fix, on its branch `review/3.5.5`, include the issue's
program, on which Boogie 3.5.5 proves `assert false`.

Three of upstream's tests record the verifier's resource counts in their
expected output (`dafny0/CoinductiveProofs.dfy`, `dafny0/SubsetTypes.dfy`,
`dafny1/SchorrWaite.dfy`).  The fixes for #6534 and #6536 move those counts,
though not any verification result, and `7b6dba7` updates the expected outputs.
The Boogie fix moves those counts again, and `74581b2` updates them the same way.
Otherwise upstream's own harness gives the same outcome with and without the
eight Dafny fixes for every test under `dafny0` to `dafny4`, `git-issues` and
`logger` (run with the C# backend only).

The Boogie fix changes how much work some proofs take.  Upstream's harness was
run for it on the tests named in `.github/review/regressions.d/` only, not on every
test.  There it cost one proof in `dafny4/GHC-MergeSort.dfy`, which was already
dear, and `cf5c56e` repairs it with one assertion, as upstream's own fix for #6366
added hints to that file.  In the suite, at its resource limit, it moves the
verdicts of a few programs, none by a new error: `15d1b11` updates the expected
verdicts, and its message says why each one moved.

The refinement of the fix for #6531, `5fc27c0`, moves no verdict of the suite
and none of the resource counts those three tests record, and `git-issue-6531`
is still refused.

None of the fixes changes the Reference Manual or the command-line help.  They
change the verifier's encoding, not the language or its options, and where the
manual speaks to the point (`m.Items` is a set of pairs; `o - m` is defined only
when the offset of `o` is at least `m`) it already says what the fix makes the
verifier know.  Each follow-up commit gives its fix's reason.

## The version, and how to check it

Since 2026-11-14 the hash covers every product file, those the fork added as well as
those v4.11.0 already has, and leaves out the paths that are not product (tests,
`docs`, `.github`, `friction` and the documents at the top of the tree):

    git diff --no-renames --abbrev=7 v4.11.0 HEAD -- . \
      ':(exclude)Source/IntegrationTests' ':(exclude,glob)Source/*.Test/**' \
      ':(exclude,glob)Source/*.Tests/**' ':(exclude)docs' ':(exclude).github' \
      ':(exclude)friction' ':(exclude)REVIEW.md' ':(exclude)ROADMAP.md' \
      ':(exclude)AGENTS.md' ':(exclude)CLAUDE.md' | sha256sum

`.github/review/version.sh` computes it.  The earlier hash, of
`git diff --diff-filter=M`, saw only files that v4.11.0 already has, so a change
confined to a file the fork added kept the version: two different products were
both `4.11.0+fcb2042d.review.e35c4989`.  The versions below were computed the
earlier way.

`d2070b81` is the first 8 hex digits of the sha256 of the change that the
product commits make to files that v4.11.0 already has:

    git diff --diff-filter=M --abbrev=7 v4.11.0 b97a6fe | sha256sum

`b97a6fe`, the fix for #26, was the last product commit for that release.
At that release, `.github/review/base` named `ada0d09`, the same product tree
on that pull request's branch before it was squash-merged; the two give the same hash.  Before the twelve fixes since,
the version was `256a1ab3`, as follows.

`256a1ab3` is the first 8 hex digits of the sha256 of the change that the
product commits make to files that v4.11.0 already has:

    git diff --diff-filter=M --abbrev=7 v4.11.0 5fc27c0 | sha256sum

`5fc27c0` is the last product commit, the last commit that changes a file
the build compiles; here it is the refinement of the fix for #6531, which came
after `a48933e`, the commit that moves Dafny to the fixed Boogie.  Before them,
the line was `4.11.0+fcb2042d.review.c47a78b3`, whose last product commit was
`7512bd5`, the last of the eight fix commits; that build was first named by
applying the eight fixes to a fresh repository of v4.11.0's tree with
`git apply` and hashing `git diff`.
That diff leaves out the files the fixes add, which stay untracked, and
abbreviates object ids to 7 digits; the command above computes the same thing
from a clone of this repository that has the tag `v4.11.0`.  (In a very large
clone git may lengthen an abbreviation that would be ambiguous; a shallow fetch
avoids that.)

**The version names the product, the source that is compiled.**  The commits
after `b97a6fe` add or update tests, release notes, documents and CI.  They
change no product file, so the version stays.  The rule on this branch:

- a changed product tree gets a new version and a new tag, derived from HEAD;
- any other commit keeps them.

The product is everything outside `Source/IntegrationTests/`, the unit-test
projects (`Source/*.Test/` and `Source/*.Tests/`, which no release ships; left out
since 2026-11-16), `docs/`,
`.github/`, `friction/`, this file, and the other documents at the top of the
tree: `ROADMAP.md`, `AGENTS.md` and `CLAUDE.md`.
`.github/review/base` names the upstream tag in its first word.
Its historical second word is optional and ignored; the existing two-word file
is retained for compatibility with older tooling. No product change needs to
restamp it. CI's `.github/review/version.sh` hashes the product diff from that
tag to HEAD. When HEAD has the same product tree as the former stamped commit,
the diff and version are byte-identical. Reverting to an earlier product tree
restores its version; an existing release tag is never moved or reused.

A depth-1 checkout is sufficient: the script fetches the upstream tag at depth 1
with retries, and `git diff` needs the two endpoint trees, not their ancestry.
It no longer fetches the historical product commit.

A release binary built from the tag prints the version with `dafny --version`.
It is built with `-p:SourceRevisionId=fcb2042d.review.d2070b81`.  The version
names the Boogie packages by their version, and `Scripts/boogie-packages.sha256`
names their bytes.

## Friction cases

To assess an encoding change's proof cost across many namings, use the opt-in
[`seed-sweep.py`](.github/review/seed-sweep.md) review tool. It reports per-member
success fractions, resource-unit quantiles and unpaired distribution verdicts,
retaining every run rather than judging a change by one seed.

`friction/` holds small Dafny programs that show where a proof is much harder
than it should be, as candidates for fixes here and as regression checks once
fixed, and tips: workarounds for non-obvious blockers that are accepted as
they are.  Its runner, `friction/run`, checks every case against a given
Dafny binary.  `friction/README.md` describes the cases and how to add one.
The directory belongs to this fork's line only; it is not product, and pull
requests to upstream, which branch from `master`, never carry it.

## CI

`.github/workflows/review.yml` replaces upstream's workflows on this branch and
on `dev`, which exercise every compiler backend.  On this branch it fetches the
Boogie packages, builds Dafny, runs the programs of Dafny's own test suite that
verify (under `LitTest/dafny0` to `dafny4`, `git-issues` and `hofs`) at a resource limit
of 16,000,000 with Z3 5.1.0, taken from Z3's public GitHub release by checksum,
and reports each program's verdict.  It verifies Dafny's standard library,
`Source/DafnyStandardLibraries`, as the library's Makefile's `verify` target does,
once with Z3 5.1.0 and once with the Z3 that the tree's own tests expect (4.12.1 on
this branch), and reports each declaration's verdict.  It also runs the tests named in `.github/review/regressions.d/` in
upstream's own harness.  On a tag it attaches self-contained binaries for `linux-x64` and `osx-arm64`
to a GitHub release, with their sha256 sums.  The `osx-arm64` binary and the release
itself are built on the self-hosted Apple-silicon pool (label `fork-ci`); Linux x64
is cross-published there, with Linux execution qualified downstream.
The framework-dependent build, artifact reports and portable regression tests
also use this pool, together with JavaScript runtime tests, resolver matrix and unit tests,
finite-support controls, statement-expression controls and verification-batch controls. The test `dafny0/CoinductiveProofs.dfy` declares macOS
unsupported because its expected resource counts differ, so it stays in a
separate Linux job that is explicitly skipped until a Linux self-hosted runner is
available. `.github/review/regression-filter.py` partitions the
standing manifest without dropping or duplicating entries. Each test has its own
fragment under `.github/review/regressions.d/`, mirroring its path relative to
`TestFiles/LitTests/LitTest` with `.txt` appended. The fragment contains that one
test path (or harness class selector), optionally with comments and blank lines.
Independent test additions therefore do not edit a shared list or allocate sequence numbers. Fragments are
read in sorted path order for deterministic filters; the harness receives an OR
filter, so manifest order does not prescribe test execution order.
The portable regressions run in four shards, the jobs "Regression tests (upstream
harness, shard N of 4)". `regression-filter.py portable --shard N --of 4` gives a
shard's filter: a deterministic greedy balance by the relative weights in
`.github/review/regression-weights.tsv` (a selector without a row gets the median
weight, so a new fragment needs no row; `regression-filter.py weigh LOG...` refreshes
them from job logs). Selectors that contain one another, and so match each other's
tests, share a shard. The job's other unit tests and controls run in shard 0 only,
which the weights' `@controls` row accounts for. Each shard first runs
`regression-filter.py check-shards 4`, which fails unless the shards are disjoint and
their union is the whole portable partition (`test_regression_filter.py` checks the
same). The job "Regression tests (upstream harness)" keeps the required check's name:
it needs every shard and fails unless all succeeded, and it is skipped with them when
a tree's verification is reused. The separate
`regressions-linux` list still selects the Linux partition. Every
self-hosted job has an explicit repository/event guard: only pushes, manual
runs, or pull requests whose head repository is `erniecohen/dafny` are admitted.

CI verifies a git tree once.  Both `review.yml` and `obligation-proofs.yml` start with
a job `tree` that takes `git rev-parse HEAD^{tree}` (for a pull request, the tree of the
merge commit that is checked out) and looks for the artifact `verified-<workflow>-<tree>`,
which a run leaves when all its verification jobs succeeded.  It reuses the marker only if
its run, in this repository on a head of this repository, is of the same workflow, has
completed, and succeeded (`.github/review/tree-reuse.py`, tested by `test_tree_reuse.py`).
Then the verifier jobs skip, and the step summary of `tree` links the run it reused.  So the
push of a squash-merge commit whose tree the pull request already verified, and the release tag of
a tree that a push already verified, do not verify again; on a tag, only the build and the
binaries run.  The job `verdict` is the aggregate result: it succeeds when every job
succeeded or was skipped for reuse, and a release requires it.  A pull request reuses only pull
request runs, a manual run on a branch and a pull request from a fork never reuse, and a tree that
differs only in `.github/review/base` is a different tree, because the upstream tag
is a version input. The full-tree reuse key remains conservative even when only
the ignored historical second word changes. Markers are kept for 90 days; without
one everything runs.
Fork pull requests skip these jobs. The obligation-proof matrix, resolution-only
census and pipeline probe have separate hosted fallbacks for other events,
including the obligation matrix's weekly schedule.

The suite verdict gates (all shards, additional axioms off/on) and the Z3
4.12.1 library gates use the guarded Mac pool. Their fixed-source verdicts
matched hosted Linux; the owner approved their measured resource differences
on 2026-11-11. The library job reads the build's harness solver version and
admits only 4.12.1 to that pool; a future harness solver stays hosted until
separately qualified. Z3 5.1.0 library gates remain on Linux because
`Std.Arithmetic.DivMod.LemmaMultiplyDivideLe` changes from `OutOfResource` on
Linux to `Correct` on macOS at the library's existing 1,000,000 RU limit.

Each suite/library job records per-program totals, maximum batch RU,
every batch's resource use and applicable limit, and actual solver binary and
archive hashes in its verdict artifact. Job summaries list every batch using
at least 75% of a finite limit, including overruns. A program's total can span
multiple batches and is never compared with a single batch's limit. Literal
member-level limits (both attribute syntaxes), legacy limits, and resource-limit
multipliers are accounted for; unsupported limit syntax is reported rather
than guessed. These observations do not add resource thresholds to the gates.

A manual `review.yml` run with `platform_parity: true` builds both platforms
at the dispatch's exact commit, runs every suite shard with additional axioms
off/on, and verifies the library under both solvers in both modes. It records
regression and resolver test results too. The `platform-parity-report`
artifact compares verdict columns, resource counts, proof batches, coverage
and job wall times; missing observations are incomplete evidence. Further
platform migrations with resource-only differences require an owner decision;
verdict differences retain the corresponding Linux gate. The frozen
repeated-default-comparison experiment stays on Linux because it pins a Linux
runtime and measures that environment. Self-contained `linux-x64` binaries
also stay on Linux for their execution smoke test.

Jobs in the shared pool set `DOTNET_PROCESSOR_COUNT=4`; suite shards use four
single-core verifier processes and library jobs use `--cores 4`. This bounds
ordinary .NET scheduling to four processors per runner. Every job that can
use the Mac pool first sets its own ephemeral `Runner.Worker` and initial shell
to nice 10, before checkout; subsequent actions and verifier processes inherit
that niceness. The step verifies both values and never changes the listener,
runner installation or service configuration. The test runsettings
limit xUnit to two concurrent tests, since each lit test normally uses two
verifier cores. Solver
archives for both platforms and harness versions 4.12.1 and 4.16.0 are pinned
in `.github/review/setup-z3.sh`. CI installs Java explicitly, and the shared
framework-dependent artifact launches its managed assembly through `dotnet`
on either operating system. No product source or verdict baseline changes.
Published builds normalize source paths, and archives omit Apple metadata and
extended ZIP attributes.
See https://github.com/erniecohen/dafny/issues/256.
`.github/review/release-macos.sh` remains as a manual fallback.

### Release tags

A tag's release build runs the workflows of the tagged commit, and with them the
`self-hosted-job` action that those workflows pin. A tag is never moved, so a tag on an
older commit keeps an older admission action: its jobs may never claim priority after a
long wait, or may compute their expected peak again on every poll and so keep a core busy
each while they wait ([issue 1140](https://github.com/erniecohen/dafny/issues/1140)).

The task `release-tag` of `maintenance.yml` therefore refuses a commit unless its workflows
pin the same action as those at the head of `review/4.11.0`. A tag that is pushed by hand
starts the release build too, and nothing can check it in time. Before you push one, run

```sh
python3 .github/review/release-tag-pins.py COMMIT
```

in a clone of this repository, with the script from the head of `review/4.11.0`. It exits
with 1, and says why, if the commit must not be tagged. It changes no branch or tag.

If it refuses a commit:

1. Look for a later commit of `review/4.11.0` that has the current pins and for which
   `.github/review/version.sh` prints the same version. If there is one, tag that commit.
2. Otherwise the product has changed since. Make a branch from the commit, and in
   `.github/workflows` replace each `self-hosted-job` step by the one that the same
   workflow has at the head of `review/4.11.0`: the pin, and the inputs that the newer
   action needs. Change nothing else. Run `review.yml` on the branch. The task `release-tag`
   accepts only commits of `review/4.11.0`, so push the tag by hand, after the check above.

The version stays the same in both cases: `version.sh` leaves `.github` out of the hash.

### Run pull-request checks locally

From the repository root, use Python 3.11 or newer:

```sh
python3 .github/review/local-checks.py list
python3 .github/review/local-checks.py run runtime-verify runtime-format stdlib --dry-run
python3 .github/review/local-checks.py run verdicts stdlib axiom-resources --out out/pr-checks
```

The list names the jobs and steps behind each check and gives the reason for
each CI-only step. The runner reads the workflow commands and runs checks
sequentially. A dry run prints the commands without executing them or creating
output files.

Supply a published build with `--dafny PATH/TO/Dafny.dll` (default
`out/dafny/Dafny.dll`). The test commands use the checkout's .NET SDK,
dependencies, and test assemblies. Build the assemblies needed by
`--no-build` steps beforehand. The lit and obligation tests use the harness's
own build and solver paths. The runner stages its selected solvers in
`Binaries/z3/bin` and checks any binaries already present there for equality.

By default, solver setup uses CI's checksum-pinned installer. `--z3 PATH`
supplies Z3 5.1.0. Repeat it as `--z3 VERSION=PATH` to supply the harness
solver as well. Add matching `--z3-archive VERSION=PATH` inputs to preserve
archive provenance for overridden solvers in `axiom-resources`. That check
reads the outputs from `suite` or `verdicts`, and from `stdlib`, under the
same output directory. Use a fresh `--out` for each source and toolchain
combination. The local solver platform can affect resource counts and verdicts.

For the dispatch-only decreases-order comparison, run `decreases-order`
and `decreases-stdlib`, then `decreases-report` with the same output
directory. `decreases-identity` also needs `DAFNY_BASELINE` to name the
absolute path of the matched pre-fix executable. Its exit status follows the
identity comparison.

### Expected verdicts

`.github/review/expected-verdicts.tsv` holds the verdict the suite expects for
each program: its exit code, the verifier's summary line (proofs verified,
errors, proofs out of resource) and the lines with errors.  The job `Verdicts`
fails when any verdict changes, or a program is added or removed.  A program's
time and the resources its finished proofs use are not part of its verdict, so
a change in them alone does not fail it; a proof that stops finishing within
the resource limit does.

To change the file on purpose:

1. Push the change.  The job `Verdicts` fails and lists each program whose
   verdict moved, with the expected and the new verdict.
2. Take `expected-verdicts.tsv` from that run's artifact `verdicts-off` (or write it
   with `python3 .github/review/lit-verdicts.py expected verdicts.tsv`), and
   replace `.github/review/expected-verdicts.tsv` with it.
3. Commit it on its own.  The commit message must say, for each program whose
   verdict changed, why: which change made a proof finish or stop finishing,
   or that the program itself changed.  A verdict is never updated without a
   reason on record.

### Expected standard-library verdicts

`.github/review/expected-std-verdicts-z3-5.1.0.tsv` and
`expected-std-verdicts-z3-4.12.1.tsv` hold the verdict the job `Standard library`
expects for each of the library's declarations under that Z3: its outcome
(`Correct`, `Errors`, `OutOfResource`, ...), and for each part of the run (the
library, and its target-specific files for each target language) the exit code,
the summary line and the lines with errors.  They are updated as the suite's
expected verdicts are, from the run's artifact `std-verdicts-off-z3-<version>`, with a
reason for every row that changes.

The library runs with its own resource limits and without a time limit, in
Boogie's default declaration order, as upstream verifies it.  Dafny does not
verify the library again when a program uses it (`--standard-libraries` loads its
prebuilt binary), so these verdicts say whether the library's proofs still go
through on this line, not whether a program that uses the library verifies.  Not
all of them do, and most of those that do not are Z3 5.1.0's: unmodified 4.11.0
verifies every declaration with Z3 4.12.1, and leaves 29 unverified with Z3 5.1.0,
27 of them because a proof runs out of its resource limit.

Boogie's default order sorts declarations by a content hash that, for numeric
literals, came from .NET's process-randomized hashing, so a proof close to its limit
could change its verdict between runs of the same tree
([#186](https://github.com/erniecohen/dafny/issues/186)).  The job therefore
verifies the library part with `--boogie /deterministicLiteralHashes:1`, the same
normalization with deterministic literal hashes, and the expected files were
recorded under it.  It also passes `/restartProver`, which gives each proof batch a
fresh solver process: under Z3 5.1.0 (with `--cores 4`) a batch's resource count depended on which
batches the reused process had checked before it (one batch,
`MulInternalsNonlinear.LemmaMulIsAssociative`, moved by up to 0.17%), so the
resource fingerprint took 7 distinct values in 12 runs
([#30](https://github.com/erniecohen/dafny/issues/30)).  In 6 runs with it and 12 without (Z3 5.1.0,
axioms off), that count was the only difference, and no verdict differed.  The
gate's resource counts are therefore measured under `/restartProver` and are not
those of a user's run, which reuses processes; the `process-history` workflow
(weekly, and on demand) verifies the library three times without it and reports the
distinct count vectors and each differing declaration's spread and distance to the
limit.  The target-specific parts cannot take Boogie options, which
must equal those the library's binary was built with; all 82 of their declarations
verify (`Correct`) in every expected file.  Their counts are in the resource
fingerprint, and so still reuse processes, but none of them differed in the 12 runs
without `/restartProver`.  The suite already runs with
`/normalizeDeclarationOrder:0`, on which `/deterministicLiteralHashes:1` has no
effect; it also reuses a process within each program (`--cores 1`), but its gate
compares verdicts only, and its counts were not measured for this.


### Additional axioms enabled

The suite and source-library gates also run with `--additional-axioms`, using
separate expected verdicts and recording paired OFF/ON resource counts. See
[the standing axiom CI documentation](docs/dev/additional-axioms.md#standing-ci-for-the-shared-option-50)
for scope, retained negative/vacuity controls, resource-order caveats and the
scratch-only baseline-capture procedure. The OFF verdict files remain unchanged.

## Guarded character representations

The character reverse round trip is restricted to `$Is(ch,TChar)`, and character
membership is defined by a valid integer value and a successful reverse round
trip. The valid-integer forward round trip is unchanged. Redirecting character
types retain their parent membership requirement, including in visible-type
obligation checks. The hidden `--legacy-unguarded-char` option restores the old
translation for comparison and migration.

This only weakens the old conjunction of character axioms: the old unconditional
reverse round trip and universal membership imply all three repaired clauses.
For a concrete model of the repaired character fragment, take the erased carrier
to be the integers, both character conversions to be identity, and membership
to be the existing valid-range predicate. The range is the BMP in the legacy
character mode, and Unicode scalar values in Unicode mode. The carrier remains
infinite; invalid raw values need not be characters. The executable model in
`git-issues/Inputs/issue-284-char-model.smt2` checks this interpretation and typed
negative contexts in both modes. It models this fragment, not the entire Dafny
prelude or Boogie encoding.

The four character-range lemmas, checked subset introduction, a failing false
assertion, and Unicode surrogate exclusion are regression controls. See
https://github.com/erniecohen/dafny/issues/284 for the scope and the original
inconsistency argument.

The accompanying library proof changes establish padding-prefix and sequence
decomposition facts explicitly, use existing encoding identities while keeping
bitvector definitions opaque, and separate parser and encoding proof steps.
They preserve the specifications and existing resource limits. Every additional
assertion and lemma call is verified; they introduce no axiom or assumption.

## User-written `{:auto_generated}` and `{:opaque_reveal}` ([issue 325](https://github.com/erniecohen/dafny/issues/325))

Dafny marks the declarations it generates, such as the reveal lemmas of opaque members, with
`{:auto_generated}` and `{:opaque_reveal}`, but a user can write those attributes too. Three
places read the attributes as proof that Dafny generated a declaration. The library printer left
every `{:auto_generated}` member out of a `.doo`, so a user-written member that shadowed an
imported name disappeared and a client proved `false` from the stored contracts. The trait check
let a class leave a `{:opaque_reveal}` trait lemma unimplemented, so a call to it assumed its
postcondition. The auditor did not report `{:axiom}` or `{:verify false}` beside
`{:auto_generated}`. All three now ask `Declaration.IsGeneratedByDafny`: the attribute and an
origin that only Dafny makes. Its kind is **weakens only**; no fact or axiom is added, and a
program that does not write these attributes is unchanged. The hidden
`--legacy-auto-generated-attributes` option restores the old behaviour of all three for comparison
and migration. The regression is `git-issues/github-issue-325.dfy`; the release note is
`docs/dev/news/325.fix`.

## Constants read before `new;` ([issue 339](https://github.com/erniecohen/dafny/issues/339))

The resolver let the first division of a constructor body read any `const` field with an
initializer, on the premise that such a constant does not depend on the object.  It can:
`const s: D := t` reads the field `t`.  The verifier translates the read as the constant's
function of `this`, whose definition axiom equates it with the initializer on the fields' final
values, while before `new;` a field still holds a value that can change, so `t := One(s)` made
`s == t` and `t == One(s)` both hold and proved `false`.  `CheckDividedConstructorInitVisitor` now
reports a read of `this.c` before `new;`, in any context, when `c`'s initializer mentions `this`,
explicitly or implicitly (another field or constant of `this`, an instance function, `this`
itself).  An initializer that reads another constant mentions `this` itself, so no closure is
needed.  Its kind is **weakens only**: it rejects programs and adds no fact or axiom; a program
that does not make such a read is unchanged.  The hidden `--legacy-first-phase-const-reads`
option restores the old rule for comparison and migration.  The regression is
`git-issues/github-issue-339.dfy`; the release note is `docs/dev/news/339.fix`.

## Functions that read the heap, stored inside datatypes ([issue 479](https://github.com/erniecohen/dafny/issues/479))

`HigherOrderHeapAllocationChecker` rejects storing, in a field or an array element, a value whose
type contains a function that reads the heap (`~>`).  Otherwise the function could read itself
through the field and apply itself, and applying a function value gets no termination check.
`ContainsRead` looked only at the type and its type arguments, so `datatype W = W(f: () ~> bool)`
passed as reading-free, and storing `W(knot)`, where `knot` reads the field, proved `false` under
both resolvers.  `ContainsRead` now also searches the constructor arguments of inductive and
coinductive datatypes (tuples among them), and the base types of newtypes and subset types, with
the type arguments substituted.  It stops at arrow types, whose base is the reading arrow, and at
the types of classes, traits and type parameters.  It searches each declaration once.  Since the
type arguments of every occurrence are searched where they occur, a recursive or non-regular
datatype ends the search.  Its kind is **weakens only**: it rejects programs and adds no fact or
axiom.  Among the test suite's files that mention `~>`, it changes resolution only in its regression
and in two inputs of `git-issues/github-issue-326.dfy`, `route-subset` and `route-tilde-field`.
Those inputs store such a function in a datatype to test the rank axioms of arrow-typed fields, and
they now run under the legacy option.  It changes no resolution in the standard library (its
sources, `modular-termination`, `orders` and its examples).  The hidden `--legacy-reading-functions-in-datatypes` option restores the old check for comparison and
migration.  The regression is `git-issues/github-issue-479.dfy`; the release note is
`docs/dev/news/479.fix`.

## Conversions to a newtype with an inferred base ([issue 495](https://github.com/erniecohen/dafny/issues/495))

A newtype declared without a base type, `newtype Y0 = six | Yes(six)`, gets its base by inference;
when `Yes` takes a `NewSix`, the base of `Y0` is the newtype `NewSix`.  A conversion to `Y0` checked
`Y0`'s own constraint but not `NewSix`'s, while every value of `Y0` is assumed to satisfy both: the
newtype keeps the resolver's type proxy as its base, and the walk up the chain of base types in
`CheckResultToBeInType_Aux` did not look through it.  So `3 as Y0` checked `Yes(3)` and never
`6 <= 3`, and a method returning `3 as Y0` with `ensures y as int == 3` proved `false`.  The same
gap covered literals of the newtype and conversions from `int`, `real` and bitvector values.  The
walk now strips the proxy first, so the base's constraints are checked as they are for an explicit
base, under both resolvers.  Its kind is **weakens only**: it adds proof obligations and no fact or
axiom; a program in which no base type is inferred translates exactly as before.  The hidden
`--legacy-inferred-newtype-base-conversions` option restores the old check for comparison and
migration.  The regression is `git-issues/github-issue-495.dfy`; the release note is
`docs/dev/news/495.fix`.

## `allocated` in lambda expressions ([issue 457](https://github.com/erniecohen/dafny/issues/457))

A function, a constant or a redirecting type could not depend on the set of allocated references,
but a lambda expression in a method could mention `allocated(c)`.  The verifier translates a
lambda's body, precondition and reads clause in the heap the lambda is applied in, so its value
depended on that heap's allocation state, while the frame axiom of its arrow equates its values in
any two heaps that agree on its reads frame.  With an empty reads frame, `(x: int) =>
allocated(c)` applied after `c` was allocated proved `false`.  `BoundsDiscoveryVisitor`, which
already rejected quantifiers that depend on the allocation state inside a lambda, now also reports
`allocated(...)` in a lambda's body, precondition or reads clause, under both resolvers, unless it is
inside an `old` (or `old@L`) expression within that lambda; an `old` around the lambda does not
count, since the lambda is still evaluated in the heap it is applied in.  Its kind is **weakens
only**: it rejects programs and adds no fact or axiom.  The hidden `--legacy-allocated-in-lambdas`
option restores the old rule for comparison and migration.  The regression is
`git-issues/github-issue-457.dfy`; the release note is `docs/dev/news/457.fix`.

## What a lemma call in a `forall` statement concludes ([issue 813](https://github.com/erniecohen/dafny/issues/813), [issue 814](https://github.com/erniecohen/dafny/issues/814), [issue 815](https://github.com/erniecohen/dafny/issues/815))

`TrForallStmtCall` exports the postcondition of the lemma that a `forall` statement calls, and makes
the induction hypothesis of a lemma.  It translated the whole fact in one pair of states, the state
after the statement and the state before it.  Three things were wrong, and each proved `false`.

- **813.** For a two-state lemma, `old` in the postcondition is the previous state of the call: the
  state at the label of `L@A(..)`, or else the old state of the caller.  It was the state before the
  statement.  `old` in an argument of the call was also read there, for every lemma.  Now the
  postcondition is translated in the states of the call, and the arguments in those of the caller.
  When the postcondition mentions its previous state, the fact is built from the declared
  postcondition and the translated arguments, since the rewritten quantifier has the arguments
  inside the postcondition's `old` and no longer tells the two apart.
- **814.** The check of the call assumes that the bound variables are allocated, unless their bounds
  make this needless.  The exported fact did not say so.  Now it does, under the same condition.
- **815.** No check of the call precedes the induction hypothesis, so for a two-state lemma it now
  requires what a call requires: the receiver and the parameters that are not `new` are allocated in
  the old state, and the `new` ones in the current state.

Its kind is **weakens** for 814 and 815, which add antecedents to an assumed fact, and **corrects** for
813, which replaces an assumed fact by the one that the check of the call justifies.  No axiom is
added.  The hidden `--legacy-forall-call-conclusions` option restores the old translation for
comparison and migration.  The regression is `git-issues/github-issue-813.dfy`; the release notes are
`docs/dev/news/813.fix`, `814.fix` and `815.fix`.

## What bound variables range over inside `old` ([issue 816](https://github.com/erniecohen/dafny/issues/816), [issue 817](https://github.com/erniecohen/dafny/issues/817), [issue 815](https://github.com/erniecohen/dafny/issues/815))

The well-formedness check of a quantifier or comprehension assumes that the bound variables are
allocated in the state of evaluation.  The translation leaves that out when the bounds imply it, as
`o in s` does.  In a previous state they do not, since `s` may hold objects that were allocated later.
So inside `old`, the translation had objects that nothing was checked for, and proved `false`.  Now
`ExpressionTranslator.FreeOfAlloc` keeps the antecedent there for every type that may show references.

- **816.** This covers quantifiers, set and map comprehensions, direct membership in them, their call
  facts (CanCall), the parts that a quantifier is split into, and lambda bodies inside `old`.
- **817.** The existence check of a let-such-that expression has to find an allocated witness.  The
  axiom for the chosen value translates the condition by the rule of the place of the expression, so
  resolution records whether that is inside `old` (`LetExpr.InOld`), and the let functions take the
  previous heap as an argument when a bound variable in the condition depends on it.
- **815.** The induction hypothesis of a quantifier inside `old` has the same antecedent.  In the
  current state it needs none, since the decrease of the bound variables implies it.

Its kind is **corrects**: the value of `old(set o | o in s)` changes, to leave out the objects of `s`
that are not allocated in the old state, and so does the condition of a let-such-that expression that
has such a comprehension.  The other changes add antecedents to assumed facts, or a conjunct to a
check.  No axiom is added.  The hidden `--legacy-old-state-domains` option restores the old
translation for comparison and migration.  The regression is `git-issues/github-issue-816.dfy`; the
release notes are `docs/dev/news/815.fix`, `816.fix` and `817.fix`.

## Override checks in refining modules ([issue 404](https://github.com/erniecohen/dafny/issues/404))

A refining module could strengthen the contract of a trait member, or refine an abstract type into
a class that extends a trait, while it inherited the overriding class member unchanged.  The
override check asserts at the overriding member's origin, which the refining module inherits, and
asserts at inherited origins become assumes, because the base module made them.  So the check
against the new contract was never made, and a call through the trait proved `false`.  Even had it
been made, the pipeline never scheduled a copied member's tasks.  `BoogieGenerator.MustReverifyInheritedOverrideCheck`
now decides when a refining module makes the override check of an inherited member itself: unless
the base counterpart of the member overrode the same member, unchanged (the base counterpart of the
overridden member, or the overridden member itself when it lies outside the refining module).  So a
changed overridden member, a new extension, and a replaced abstract import are checked, and a pair
the module inherits unchanged is not checked again.  Such a check asserts at the inherited origin,
reports the refining module as a related location, and is verified with the refining module even
when the base comes from a library; the pipeline schedules that task, and no other, of the copy.
In the IDE the copy shares the navigation range of the base member, so `IdeState` keeps the tasks of
each `ICanVerify` at a range apart, and the base member's own errors stay shown beside the check.
Its kind is **asserts more**: it rejects programs, by checking an obligation the old rule skipped,
and adds no fact or axiom; a program whose refining modules change no override pair is unchanged.
The hidden `--legacy-elided-override-checks` option restores the old rule for comparison and
migration.  The regression is `git-issues/github-issue-404.dfy`; the release note is
`docs/dev/news/404.fix`.

## Calls added by a statement skeleton ([issue 412](https://github.com/erniecohen/dafny/issues/412))

A refining method that uses a statement skeleton (`...`) inherits the parent's body, and the verifier
assumes, rather than proves again, what that body established, including its postconditions.  That is
sound only if the added statements cannot change state the parent module knows about.
`RefinementTransformer.CheckIsOkayUpdateStmt` enforced this for the left-hand sides of assignments and
for `new` with an initializer that modifies more than `this`, but not for calls: a call parses as an
update statement and becomes a `CallStmt` only during resolution, so the `CallStmt` case of
`CheckIsOkayNewStatement` never sees one.  `...; Set2(c);` after a body that ensures `c.f == 1` let the
refined method ensure `c.f == 2` as well, and a caller proved `false`.  The post-resolution check now
walks the resolved statements and rejects any call (other than the initializing call of a `new`) to a
method or ghost method with a nonempty `modifies` clause, with the error `ref_invalid_call_modifies`.
Its kind is **weakens only**: it rejects programs and adds no fact or axiom.  No program in the suite or
the standard library makes such a call (every refining program in both was resolved with the check), so
the fix costs no proofs.  Still, as for every soundness fix, the hidden
`--legacy-skeleton-modifying-calls` option restores the old rule for comparison and migration.  The regression is
`git-issues/github-issue-412.dfy`; the release note is `docs/dev/news/412.fix`.

## Statements, labels and local types kept by a statement skeleton ([issue 822](https://github.com/erniecohen/dafny/issues/822), [issue 823](https://github.com/erniecohen/dafny/issues/823), [issue 824](https://github.com/erniecohen/dafny/issues/824))

The verifier assumes, rather than proves again, what an inherited body established when a statement
skeleton refines it.  That is sound only if the merged body still contains the inherited statements, with
their names and types unchanged.  Three faults in the merge broke this, each with a method whose verified
postcondition was false at run time:

* `MergeStmtList` dropped the inherited statement in the place of a new `for` loop, `if` or `while` with
  cases, or label on its own (issue 822).  That rule was meant for a label on its own that repeats an inherited one.
  Now only such a label replaces an inherited statement, and every other new statement is added.
* A merged block, `if` or `while` lost the inherited label, and so did `assert ...;` (issue 823).  The refining module
  could then declare the label again elsewhere, and `old@L` or `reveal L` in the inherited code
  referred to the new label.  The merged statement now has the labels of both statements, so a second
  declaration is the existing error "label shadows a dominating label".  `assert ...;` cannot declare a label.
* A refined local variable could have another type than the inherited one, wider, narrower or unrelated
  (issue 824).  A declaration without a type now gets the type written in the inherited declaration, so
  the new value is checked against it.  Other types are compared after resolution
  (`RefinementCaptureCheck.SameType`, which maps declarations to their counterparts in the refining
  module), and a difference is the new error `ref_mismatched_local_variable_type`.

The kind of all three is **asserts more**: they keep statements, labels and types, whose checks are then
made, and reject programs.  They add no axiom.  Two existing tests are affected.
In `dafny1/SchorrWaite-stages.dfy`, `label BeforePush:` had silently removed the inherited statement
`stackNodes := stackNodes + [t];`, which is now there again, and the module still verifies.
`dafny4/ClassRefinement.dfy` refined a variable of the inferred type `set<Counter?>` with one of type
`set<object>`, which is now rejected, so the test declares the type in the base module.  The hidden options
`--legacy-dropped-inherited-statements`, `--legacy-lost-refined-labels` and `--legacy-refined-local-types`
restore the three old rules for comparison and migration.  The regressions are
`git-issues/github-issue-822.dfy`, `-823.dfy` and `-824.dfy` with their inputs; the release notes are
`docs/dev/news/822.fix`, `823.fix` and `824.fix`.

## Postconditions of iterators with trivial bodies ([issue 826](https://github.com/erniecohen/dafny/issues/826))

`AddIteratorImpl` emits the Boogie implementation of an iterator only if `assertionCount` is positive.
`AddIteratorProc` added the checked postconditions to the procedure without counting them, so an
iterator whose body has no other obligation, such as `iterator Empty() ensures false { }`, was not
verified, while its clients assumed the postcondition of `MoveNext`.  The postconditions are now added
with `AddEnsures`, which counts them, as `AddMethod` does.  `--consistent-obligation-checks` was not
affected, since it asserts the postconditions at the end of the body.
Its kind is **asserts more**: it emits an implementation that was omitted, and adds no fact or axiom.
The hidden `--legacy-unchecked-iterator-postconditions` option restores the old rule for comparison and
migration.  The regressions are `git-issues/github-issue-826.dfy` and its positive input; the release
note is `docs/dev/news/826.fix`.

## Iterators that refine an inherited iterator ([issue 821](https://github.com/erniecohen/dafny/issues/821))

`RefinementTransformer.MergeIterator` had three faults.  It gave the merged iterator a refined origin,
which marks a declaration as an unchanged copy of the base's, so `dafny verify` never scheduled it: not
even `assert false` in the body of a refining iterator was reported (the compile commands, which verify
the whole Boogie program, did report that one).  It cloned the inherited `ensures` and `yield ensures`
clauses with inherited origins, which are assumed rather than checked, even when the base iterator has
no body and so nothing had proved them; a body `{ }` under an inherited `ensures false` let a client
prove `false`, under every command.  Third, a refining iterator without a body shared the base's body
instead of cloning it with inherited origins; resolving the body twice made the verifier crash.
A fourth fault was behind these: a yield statement took the origin of its `yield ensures` checks from
the statement, so a clause that the refining module adds was assumed, not checked, at an inherited yield.
The merged iterator now has the refining declaration's own origin, as a merged method does; the
inherited clauses are checked when the base has no body, by the rule `CloneMethod` uses for methods
(where the reproducer was already rejected); an inherited body is cloned, with or without the legacy
option; and a yield checks each clause unless the clause itself is inherited.  When the base has a body, its
clauses stay assumed: the base proved them, and a statement skeleton cannot change state that the base
knows about ([issue 412](https://github.com/erniecohen/dafny/issues/412)).
Its kind is **asserts more**: it adds assertions and adds no fact or axiom.  The alternative, rejecting a
body for an iterator that inherits postconditions, would make such iterators impossible to implement
in a refinement.  The hidden `--legacy-unverified-refining-iterators` option restores the old rule, except for
the crash, for comparison and migration.  The regressions are `git-issues/github-issue-821.dfy` and its positive input;
the release note is `docs/dev/news/821.fix`.

## Inherited constructors of classes with new fields ([issue 411](https://github.com/erniecohen/dafny/issues/411))

A refining module may add a field to a class whose constructor it inherits unchanged.  The copied
constructor cannot assign the new field, and its body's definite-assignment check for the field,
at `new;` or at the end of the body, is not at an inherited origin, so it survives as an assert.
But the pipeline never scheduled a copied member's tasks, so `dafny verify` never checked it, and
a read of the uninitialized field proved `false` (the compile commands, which verify the whole
Boogie program, did report it).  `BoogieGenerator.MustCheckInheritedConstructorFields` now decides
when a refining module verifies an inherited constructor: when the constructor has a body and the
module adds an instance field that is subject to definite-assignment rules (one that the base
class's constructed object lacks).  `MustVerifyCopy` joins it with issue 404's
`MustReverifyInheritedOverrideCheck`, and the pipeline schedules the body task of such a
constructor the way it schedules a reverified override check (`IsReverifiedInheritedCheck`).
Every other assert of the copied body stays where refinement put it: asserts at inherited origins
are assumed.  The field checks assert at the base's origin, since a copied `new;` is inherited,
with the refining module as a related location.  A module that adds no such field, or that
declares the constructor itself, gets the same Boogie program as before.
Its kind is **asserts more**: it rejects programs, by verifying an existing assert the old
pipeline skipped, and adds no fact or axiom.  It costs no proof: the inherited body cannot assign
the new field, so a check it adds fails unless the body cannot reach `new;` or its end, and in the
test suite it adds a check only to its regression.  Still, as for every soundness fix, the hidden
`--legacy-inherited-constructor-fields` option restores the old rule for comparison and migration.
The regression is `git-issues/github-issue-411.dfy`; the release note is
`docs/dev/news/411.fix`.

## Replacements that depend on a client ([issue 405](https://github.com/erniecohen/dafny/issues/405))

A module `R` that replaces a replaceable module `F` could import a client `C` of `F`.  The module
graph the resolver checks for cycles has the edges `C -> F`, `R -> F` and `R -> C`, and is acyclic.
But in the compiled program every use of `F` is a use of `R`, so `C` and `R` depended on each other.
A call from `R` into `C` and a call from `C` into `F` each go to an imported module, which the
termination checks take to be lower in the module order, so neither was checked: a lemma cycle
through the two modules proved `false` with no assumption in the program, a function cycle
overflowed the stack, and two datatypes could each need a value of the other.
`ReplacementDependencyChecker`, run by `ProgramResolver` once every module has resolved, identifies
each replaceable module with the modules that replace it and requires the dependencies to stay
acyclic.  A module depends on the modules it imports, on those nested in it and on the one it
refines; the dependency of `R` on `F` by `replaces` is the identification itself and is not counted.
It reads the resolved program, where an import names the module at the end of its path, because the
resolver's own graph names the first component, in which an import of `A.B` depends on all of `A`.
The error is reported at the `replaces` clause and shows a shortest path, such as
`FooImpl -> Bar -> Foo`.  Its kind is **rejects more**: it rejects programs and adds no fact or
axiom; a program without such a replacement, and every program without a replacement at all, is
unchanged.  The hidden `--legacy-replacement-cycles` option restores the old rule for comparison
and migration.  The regression is `git-issues/github-issue-405.dfy`; the release note is
`docs/dev/news/405.fix`.

## Type parameters stored in memory ([issue 481](https://github.com/erniecohen/dafny/issues/481))

`HigherOrderHeapAllocationChecker` rejects storing a value whose static type contains a function
with read effects (`~>`) in a mutable field or an array element.  In generic code that static type
is a type parameter, so a generic class could store a `() ~> bool` in a field of type `T`, the
stored function could read itself, and a program proved `false`.  The new
`HigherOrderHeapAllocationCheckerGeneric` runs right after it and infers, for each type parameter of
the module, whether its values may be stored in memory: it occurs in the type of a mutable field of
its class, trait or iterator; a store (an assignment or call result into a mutable field, an array
element or a multi-dimensional array element, or an array initializer) has a value type that
mentions it; or it occurs in a type argument passed, anywhere in its scope, to a type parameter that
may be stored (explicit and inferred type arguments, expression types, `extends` clauses, datatype
constructor arguments, newtype and synonym right-hand sides).  Arrays are not stored by fiat: an
array's writes are stores in whatever code makes them.  Instantiating a stored type parameter with
a type that contains a reading function, through datatypes, newtypes and synonyms, is an error that
names the field or store that makes it stored.  The inferred reason is part of the declaration's
interface: the cloner copies it, so it survives export sets and abstract imports, whose signatures
drop bodies, and a `.doo` library is resolved from its source with its bodies.  An overriding
member, or a declaration in a refining module (bodiless trait methods, and classes and other
declarations of abstract modules), may store a type parameter only if the member it overrides, or
the declaration it refines, may.  A base without a body that must allow a store declares its type
parameter with the new characteristic `(!reads)`, spelled like `(!new)`; it is allowed only on a
type parameter, and is the only marker the rule adds.
Its kind is **rejects more**: it adds no fact or axiom, and changes no Boogie program it accepts.
In a resolution screen of the 3,053 other `.dfy` files of the test suite it rejects
no program that was accepted; the only negative test whose output changes is `Landin/Knot8.dfy`,
which gets a second error at the instantiation.  The standard library resolves with no error under
both resolvers.  Still, as for every soundness fix, the hidden `--legacy-generic-function-stores`
option restores the old rule for comparison and migration.  The regression is
`git-issues/github-issue-481.dfy`; the release note is `docs/dev/news/481.fix`.

## Termination of inherited calls in new cycles ([issue 409](https://github.com/erniecohen/dafny/issues/409))

A call between two members of one strongly connected component (SCC) of the call graph gets a
termination check.  A refining module that gives a body to a member without one can close a cycle
through a call it inherits: in the base the callee did not call back, so the base made no check,
and in the refining module the check's origin is inherited, so `Assert` made it an assume.  Lemmas
proved `false`, and compiled methods recursed forever.  The rule follows the design in
https://github.com/erniecohen/dafny/pull/397 (`docs/dev/design/xmod-recursion.md`, section 2.5 and
milestone P2): `BoogieGenerator.InheritedRecursionUnchanged` holds for an SCC when every member has
a counterpart in the refinement base, all in one module, each member's decreases clause is the
counterpart's, copied by the refinement (all its expressions at inherited origins), and every call
between two members is a call between their counterparts in the base's call graph.  The last
condition makes the counterparts strongly connected in the base, so the base placed the inherited
call in one SCC and checked it against the same decreases clauses.  Comparing only the caller and
the callee with the base's SCCs is not enough when a third member joins the cycle.  An inherited
termination check (and the coarse `IsNonRecursive` check) whose SCC fails the test is wrapped in
`ForceCheckOrigin` and asserted, at the base's origin with the refining module as a related
location.  `MustCheckInheritedTermination` decides which copies hold such a call: a member, an
iterator (whose calls are MoveNext's) or a by-method body, copied from the base, recursive in a
changed SCC.  `MustVerifyCopy` and the pipeline schedule them as for issues 404 and 411
(`IsReverifiedInheritedCheck`), with function well-formedness and iterator bodies now marked too,
also when the base comes from an included file or a library; every other assert of a copied body
stays assumed.  A refinement that adds no body to a recursive SCC gets the same Boogie program and
the same tasks as before, with one exception: when the base inferred an empty decreases clause, because
no parameter's type was then decreasable, the refinement infers it again, and a refinement that gives
such a type a definition gets a longer clause.  The SCC then counts as changed, and its intra-SCC
calls are checked against the new clause.  With an empty clause the base can have proved only calls
that need no decrease, such as a function's reference to itself in its own postcondition, so these
checks hold where the base's did.
Its kind is **asserts more**: it rejects programs, by checking an obligation the old rule
assumed, and adds no fact or axiom.  In the test suite it adds three tasks outside its regression,
and all of them verify.  One is in `git-issues/github-issue-404.dfy`, whose module `Decreases` closes a cycle
through an inherited call that decreases, so the new check holds.  Two are in
`cloudmake/CloudMake-ParallelBuilds.dfy`, where `M1.Union` and `M3.GetCert` mention themselves in their
postconditions and their refinements define the opaque `State` and `Path`, which re-infers their empty
decreases clauses.  The hidden `--legacy-inherited-termination-checks` option
restores the old rule for comparison and migration.  The regression is
`git-issues/github-issue-409.dfy`; the release note is `docs/dev/news/409.fix`.

## Functions stored in objects that call back ([issue 453](https://github.com/erniecohen/dafny/issues/453))

`HigherOrderHeapAllocationCheckerConstructor` rejects an assignment to a field whose value's type
has, left of an arrow, the object's type or a trait type, so that a function the object stores
cannot be applied by a function of the object to the object itself: applying a function value gets
no termination check, and the two functions would be a cycle.  A stored function cannot read the
heap (`HigherOrderHeapAllocationChecker`), but it can reach the object through its argument without
reading it: through a datatype constructor's argument, a tuple component, a constant of a class or
trait, or the base of a newtype.  The check looked only at the type and its type arguments, so
`const g: Box -> nat` with `datatype Box = Box(c: C)` proved `false`.  So did a function stored in
another object whose argument reaches that object, a function inside a stored datatype value, and a
class or trait with a permissive (`!T`) type parameter instantiated with the type of the object
that stores the instance.  `HigherOrderHeapAllocationCheckerConstructor.Reach` now follows, left of
an arrow, the arguments of datatype constructors, the constants of classes, traits, datatypes and
newtypes (with those of parent traits), and the bases of newtypes, substituting type arguments.  It
fails at the object's class, with any type arguments, at a trait type, and at an abstract type,
which a refining module or an export may give such a definition.  Elsewhere in the stored value's
type it looks for function values in the same declarations, and it takes the type arguments of a
trait type or an abstract type to be left of an arrow, because an implementation or definition may
store a function of them.  A type parameter is not followed: an instance of a generic class is
checked where it is stored, with the type arguments substituted.  Mutable fields are not followed,
since a function without a `reads` clause cannot read them.  A nested datatype, such as
`N<A> = Leaf(a: A) | Node(n: N<seq<A>>)`, makes a larger instantiation of its declaration at each
step, so the search expands a declaration again, in the same position, only at an instantiation
that is not larger.  At a larger one it searches the type arguments alone, as if left of an arrow;
the expansion in progress searches the rest of the declaration.  So the search ends.  It is
conservative there: a nested datatype instantiated with the object's class, such as `N<C?>` stored
in a field of `C`, is rejected even when it holds no function.  Under `--modular-termination`, a
bounded value ([issue 266](https://github.com/erniecohen/dafny/issues/266)) is exempt as it is in
the old check: its top-level arrow is not searched, but its order type and its function's parameter
and result types are, where the bounded type is.  A cycle through bounded values cannot form.
Applying one is checked to run under a bound strictly below the global bound of the code that
applies it, and its function is checked to run under the value's bound.  So the bounds strictly
decrease along any chain of applications through bounded values, and they are well founded.  In
`github-issue-266-m2.dfy`, `C.f` (global bound 1) applies `cb: bounded<nat, Stored.T -> int>`
with bound 0 to `this`.  The function `cb` holds runs under bound 0, so it cannot call `f`.
Raw functions inside a bounded type are applied without a bound, so a function on a datatype that
holds the object, returned by a bounded function, is still rejected.
Its kind is **weakens only**: it rejects programs and adds no fact or axiom.  It changes no
resolution outside its regression in the test suite, the standard library (its sources,
`modular-termination`, `orders`) or the standard library's examples.  The hidden
`--legacy-stored-function-callbacks` option restores the old check for comparison and migration.
The regression is `git-issues/github-issue-453.dfy`; the release note is `docs/dev/news/453.fix`.

## Variables of possibly empty types ([issue 818](https://github.com/erniecohen/dafny/issues/818))

A variable has a value of its type only if the type has values.  For a type that may have none, such
as `type Empty = x: int | false witness *` or a type parameter without `(00)`, that is a fact to be
established: by checking what the variable is given, or by taking a branch.  The translation assumed
it earlier in five places, and the checks after each were vacuous, so `false` was provable:

- The body of a `forall` expression in a specification is checked for local copies of the bound
  variables, whose types were assumed in the straight-line code.  For a possibly empty type the
  check and the assumption of the body are now guarded by the type antecedent
  (`CheckWellformedAndAssume`).  The quantified expression is assumed after that, as before.  An
  `exists` expression is unchanged, because what is assumed there implies a value.
- A pattern declaration `var (a: T, b) := E;` assumed the types of its variables before checking `E`
  against them.  For a possibly empty type the assumption now follows the checks (`TrStmt`).
- The check of a parameter's default value assumed the type of that parameter, through the `where`
  clause of the well-formedness procedure.  For a possibly empty type the clause is omitted and the
  assumption follows the check of the default value (`CheckDefaultValues`).  A default value may
  mention other parameters, so such a parameter is checked before the default values that mention
  it; default values cannot be cyclic.  This covers methods, functions, iterators and datatype
  constructors.
- A binding guard `if x: T :| P(x)` gave `x` a `where` clause, which also holds outside the branch.
  For a possibly empty type its type is now assumed in the branch
  (`IntroduceAndAssignExistentialVars`).
- The specification of a method was checked with the `where` clauses of its out-parameters.  For a
  possibly empty type the clause is omitted and the assumption is made for the post-state.
  Functions already did so for a named result.

"Possibly empty" is `!Type.IsNonempty`, as in `BplForallTrim`; it includes class types, since no object need
exist.  The translation of variables of any other type is unchanged.  Its kind is **weakens only**:
each change removes an assumption or moves it behind a check or a guard, and adds no axiom.  The
hidden `--legacy-assumed-inhabitants` option restores the old translation for comparison and
migration.  The regression is `git-issues/github-issue-818.dfy`; the release note is
`docs/dev/news/818.fix`.

## Functions without parameters in their own checks ([issue 819](https://github.com/erniecohen/dafny/issues/819))

`F#canCall(args)` says that the caller has established what is needed to use `F(args)`; the
definition and the postcondition of `F` are available under it.  For a function value, it follows
from the precondition: `F#requires(args) ==> F#canCall(args)`, a quantifier with the trigger
`F#requires(args)`.  Only the axiom about the precondition of the function value `F` gives such a
term.  For a function with no parameters (value, type, receiver or heap), there is nothing to
quantify over, and the fact held everywhere.  In the checks of `F` itself, where the precondition is
assumed, `F#canCall()` followed, so the postcondition was an assumption of its own proof, and
`ensures false` verified.  Dependency pruning hid the fault unless the precondition contained a
quantifier, whose trigger brings the axioms in.

For these functions the fact is now an axiom of the function value, with the trigger
`Requires0(.., $heap, F#Handle(..))`, as it is in effect for a function with parameters
(`GuardsNullaryCanCall`).  Its kind is **weakens only**: the same implication, instantiated in fewer
places.  The hidden `--legacy-unguarded-nullary-can-call` option restores the old translation for
comparison and migration.  The regression is `git-issues/github-issue-819.dfy`; the release note is
`docs/dev/news/819.fix`.

One recorded result depended on the fault.  `git-issues/git-issue-744.dfy` shows that
`--legacy-b3-axiom-selection` misses two of its errors, a wrong `BadResult(): L { [] }` among them.
It misses them because of this fact, and now reports them; that run therefore also uses
`--legacy-unguarded-nullary-can-call`, and its expected output is unchanged.

## Calls in a quantifier that trigger selection changed ([issue 847](https://github.com/erniecohen/dafny/issues/847))

Assuming or asserting a formula also assumes `F#canCall(args)` for its calls, under the guards the
calls have in the formula.  The well-formedness check justifies these facts, and it is made for the
formula as written.  Trigger selection can change a quantifier afterwards.  To break a matching loop
it names a term: `forall j :: 0 < j ==> F(j) <= F(j + F(j))` becomes
`forall j, t :: t == j + F(j) ==> 0 < j ==> F(j) <= F(t)`, where `F(j)` has lost its guard.  It also
merges the parts of a split quantifier that have the same triggers, which can move a part ahead of
one that guards it.  The facts were computed from the result, so `F#canCall(j)` was assumed for every
`j`, and with it the postcondition of `F` outside its precondition.

A quantifier that trigger selection makes now records its source: the range and the term as written,
and the equations that define the new variables (`QuantifierSource`).  The facts are computed from
the source, under the equations, with the triggers and variables of the changed quantifier
(`ComprehensionBodyCanCalls`).  This holds for assertions, specifications, function bodies, induction
hypotheses and `forall` statements that call a lemma.  The quantifier itself is translated as before.
Where the change cannot remove a guard (a named term without calls, such as `j + 1`, and no part
moved), the output is the same as before.

Its kind is **weakens only**: the same facts under more antecedents.  The hidden
`--legacy-rewritten-quantifier-can-calls` option restores the old translation for comparison and
migration.  The regressions are `git-issues/github-issue-847.dfy` and
`RewrittenQuantifierCanCallTests`, which looks at the facts in the generated program, since whether a
wrong fact proves `false` depends on the terms the solver happens to have; the release note is
`docs/dev/news/847.fix`.

`git-issue-6158.dfy`, where upstream found the fault with an older solver, was in the wishlist with an
expected output that says it verifies.  With Z3 5.1.0 it does not, before or after this change: the two
invariants that should fail do.  It cannot be proved through this fact any more, so it is now in
`git-issues` and expects these errors.

## Declared characteristics of subset types ([issue 820](https://github.com/erniecohen/dafny/issues/820))

`type S(0) = x: B | P(x) witness W` declares that `S` is auto-initializable, and `(00)` that it is
nonempty.  A module that imports `S` opaquely has only the declaration.  It was compared with the
base type `B`, but whether `S` has a value, and a compiled one, is up to its witness clause: with
`witness *`, `(00)` let a client prove `false`, and `(0)` let compiled code use 0 as a value of
`x: int | x > 5`.  The resolver now also rejects `(0)` and `(00)` with `witness *`, and `(0)` with
`ghost witness` (`CheckDeclaredWitness`).  With any other clause the verifier checks a value of the
right kind against the constraint.  The comparison with the base type is unchanged, as are type
synonyms, whose right-hand side has the witness, and types with member invariants, whose
characteristics are computed from the witness (issue 105).

Its kind is **weakens only**: it rejects programs and adds no fact or axiom.
The hidden `--legacy-unchecked-declared-witnesses` option restores the old rule for comparison and
migration.  The regression is `git-issues/github-issue-820.dfy`; the release note is
`docs/dev/news/820.fix`.

## Opt-in inherited trait axioms ([issue 89](https://github.com/erniecohen/dafny/issues/89))

A bodiless trait lemma marked `{:axiom}` is already an assumption for every caller that holds a
value of the trait type, yet each class that extends the trait had to repeat it, with another
`{:axiom}`.  Under `--inherited-trait-axioms`, default off, a non-static, bodiless, ghost trait
member with `{:axiom}` (a lemma, two-state lemma, ghost method, ghost function or predicate, or
two-state function or predicate; not an extreme one) is a trait axiom, and
`ModuleResolver.ProcessInheritedTraitMembers` no longer asks the classes, datatypes and newtypes
that inherit it to implement it.  The parser records on each trait member whether its file was
parsed under the option (`MemberDecl.DeclaredUnderInheritedTraitAxioms`), and the cloner and the
refinement transformer keep that flag, so the status of a member is fixed where it is declared: a
library built with the option keeps its trait axioms, one built without it has none, and the
option must agree between a library and its client.  Under the option, `{:axiom}` on a bodiless
compiled or extreme trait member is an error unless the member is `{:extern}`.  A refinement
keeps an inherited axiom, may give it a body or strengthen it, and may not add `{:axiom}` to a
bodiless trait member of the module it refines (`RefinementTransformer.KeepTraitAxiomStatus`).
The verifier is unchanged: no axiom, no fact and no obligation is added or removed, since the
trait member's specification was already assumed at every call and an inherited member has no
override check to skip.  `dafny audit` reports each trait axiom, and each type that inherits one
without overriding it.  Its kind is **accepts more, opt-in**: with the option on, programs that
were rejected for a missing implementation are accepted, on the strength of an assumption the
program states and the audit lists; with the option off, the member flag is never set and every
verdict and resource count is as before.  The option does not depend on the resolver, and the
regression runs under both.  The regression is `git-issues/github-issue-89.dfy`; the release note
is `docs/dev/news/89.feat`.

## Opt-in added parents in a refinement ([issue 88](https://github.com/erniecohen/dafny/issues/88))

A refining module could give a type a parent trait only by refining an abstract type into a class;
`trait T ... extends S { }` was a parse error.  Under `--refinement-extends`, default off, the
grammar of a class and of a trait accepts an `extends` clause after `...`, and
`RefinementTransformer.MergeClass` puts the parents of the refined declaration first and the added
ones after them (`TopLevelDecl.ParentTraitsFromRefinementBase` records how many were inherited, so
that the printer, and with it a `.doo` library, writes only the added ones after `...`).  The
merged declaration is then an ordinary declaration of the refining module with those parents, and
every existing rule for an `extends` clause applies to it: cycles, type arguments, one
instantiation per generic parent, cross-module parents, members that a class must implement,
members that may not be redeclared, and the cardinality admission of general traits.  One rule is
new: a refinement may not make a trait a reference type (`ref_added_parent_makes_reference_type`),
because a module that imports the base abstractly may have declared a datatype below the trait.

What makes the feature sound is that the obligations an added parent creates are checked in the
refining module although the text they are checked at is inherited, and those checks are the
fixes of [issue 404](https://github.com/erniecohen/dafny/issues/404) (override checks of members
that become overrides), [issue 411](https://github.com/erniecohen/dafny/issues/411) (definite
assignment of the parent's fields in inherited constructors),
[issue 409](https://github.com/erniecohen/dafny/issues/409) (termination of inherited calls that
the new overrides put on a cycle), [issue 410](https://github.com/erniecohen/dafny/issues/410) (a
member of the parent capturing a name in inherited text) and
[issue 408](https://github.com/erniecohen/dafny/issues/408) (an abstract import bound to a module
that adds a parent).  The change adds no check of its own for them and must not be used without
them: with their `--legacy-*` opt-outs, the regression's `WouldBeBad` methods prove `false`.  The
verifier is unchanged: an added parent yields the axioms that the same parent yields on a new
declaration, and no axiom of the base is removed or weakened.  Its kind is **accepts more,
opt-in**: with the option off the new grammar branch reports a parse error, no merged declaration
changes, and every verdict and resource count is as before.  The option does not depend on the
resolver, and the regression runs under both.  The regression is
`git-issues/github-issue-88.dfy`; the release note is `docs/dev/news/88.feat`.

Two neighbouring cases needed no change to the product, only regressions. Under the default
trait-extension termination rules, also selected explicitly by `--modular-termination`,
the added parent meets the existing rules where a new declaration would:
the bound of an inherited member that becomes an override is compared with the parent's, an
inherited call that the new overrides put on a cycle is checked, and an inherited member that
becomes an implementation of a member of another module that has no bound must be a leaf
(`git-issues/github-issue-88-modular-termination.dfy`, each case beside a one-module control with
the same verdict). The fix for [issue 493](https://github.com/erniecohen/dafny/issues/493)
also checks an inherited body's calls against a bound acquired from an added parent, even
when its local call-graph component is unchanged. `git-issues/github-issue-88-inherited-bounds.dfy`
covers that route under both resolvers, with the default and explicit modular rules; the legacy
elision makes its `WouldBeBad` method prove `false` again. Compiled generic diamonds, inherited
constructors, fields and default methods, and parents added directly to a class are covered by
`git-issues/github-issue-88-runtime.dfy` for C# and JavaScript, with a failing false control.
These regressions change no product file. Datatypes, codatatypes and newtypes keep the grammar they had,
`datatype D extends S ...`, which needs no option, and the same default-on fixes cover the parents
they add: override checks at inherited members, termination, name capture, the cardinality
admission, and trait axioms under `--inherited-trait-axioms`
(`git-issues/github-issue-88-value-types.dfy`).  The legacy resolver has no conversion from a
datatype or a newtype to a trait, so the cases that upcast run under the new resolver only.
Member invariants use the inherited-conjunct checks described in the member-invariant implementation.

## Comparing crossed component types ([issue 47](https://github.com/erniecohen/dafny/issues/47))

With `--type-system-refresh`, `==`, `!=`, `in`, `!in` and prefix equality required, in their final
check, that one operand's type be a supertype of the other's, so `(Number, Integer) == (Integer,
Number)`, with `Number` and `Integer` subtypes of one trait, was rejected, though inference had
already found the two comparable and the legacy resolver accepts it.  The check now also accepts
two types with the same type constructor whose arguments agree exactly at each non-variant
parameter and are comparable, recursively, at each co- or contravariant one.  Such types have a
common supertype and a common subtype, built argument by argument, so a value can belong to both
and the comparison is meaningful.  It is a **false-rejection fix** of the refreshed resolver: it
accepts more programs and adds no fact or axiom; the legacy resolver and `as`/`is` are unchanged.
The regression is `git-issues/github-issue-47.dfy`, with negative controls that are still
rejected; the release note is `docs/dev/news/47.fix`.

## Match inference on by default ([issue 48](https://github.com/erniecohen/dafny/issues/48))

With `--type-system-refresh`, resolving a pattern whose type was not yet known solved the type
constraints with default decisions, which gave a pending literal elsewhere in the enclosing
expression, such as the `0` of an earlier `if x == 0 then Some(0)`, the type `int` before the
declared result type `Option<int32>` could give it `int32`.  `--conservative-match-inference`,
which propagated without decisions first, fixed this for a match source of unknown type, and is
now **on by default**; `--conservative-match-inference:false` restores the earlier inference.  It
also now decides without default decisions that an identifier without arguments in a pattern is a
bound variable when, after propagation, its type has a subtype that is not a datatype, or advice
that only a number, `bool` or `char` type satisfies; a datatype has no subtypes but itself, so the
identifier cannot be a constructor.  That fixes `var d := Some(0); match d case Some(n) => ...`
too.  It is a **false-rejection fix** of the refreshed resolver: it adds and removes no type
constraint, only defers default decisions, so a literal's newtype constraint is still checked by
the verifier, and a value already of type `int`, of another newtype or of `bool` is still
rejected.  The legacy resolver ignores the option.  When a pattern does not match its source, the
default decisions are made before the error is reported, so that the message names the types
they give.  The regression is `git-issues/github-issue-48.dfy`; the release note is
`docs/dev/news/conservative-match-inference-default.fix`.

## Printing the resolved program ([issue 441](https://github.com/erniecohen/dafny/issues/441))

Four printing tests had fallen behind the fork.  Three are printer output that the fork changed on
purpose, so their `.expect` files are updated.  The comment `// bitvector types in use` lists the
widths that the translator declares: in increasing order, and including the bit length of a width
that a shift lowers to (`bv67` adds `bv7`).  `git-issues/git-issue-1665.dfy` prints the
module-qualified names generated for `:-` and gives an untyped case variable the type of the match
source, `nat`.  One was a bug: under `--type-system-refresh`, the published `_System` lost each
`bvN` declaration with its `RotateLeft` and `RotateRight`, because the dependency-local translation
inputs recorded a bitvector type's width but not its declaration, so `--rprint` no longer listed
them.  `ModuleTranslationInputs` now records the name too.  `dafny0/BitvectorsMore.dfy.refresh.expect`
had been rewritten to the broken output when dependency-local translation became the default; it
now lists the declarations again, as 4.11.0 did.  Its kind is **no effect on
verification**: the translator does nothing for these declarations, the solver input of each of the
four tests is byte-identical with and without the change, under both resolvers, and so is compiled
output.  The four tests are now in `.github/review/regressions.d/`; the release note is
`docs/dev/news/441.fix`.  The fifth test of the issue, `dafny0/Superposition.legacy.dfy`, is left
to [issue 436](https://github.com/erniecohen/dafny/issues/436).

## Yield parameters checked after grounding constructors ([issue 445](https://github.com/erniecohen/dafny/issues/445))

The resolver checked that the type of each yield parameter supports auto-initialization in
`ResolveIteratorSignature`, while `ResolveTopLevelDecls_Signatures` was still resolving the module's
declarations in source order.  No datatype had a grounding constructor yet, so `Type.GetAutoInit`
followed its fallback, the first ghost constructor or else the first constructor, and the
constructors of a datatype declared after the iterator, or inherited by a refining module, still had
unresolved types.  So a recursive first constructor made a datatype with values look empty, a false
rejection or, before [issue 413](https://github.com/erniecohen/dafny/issues/413), a stack overflow;
an unresolved type crashed the resolver; and a first constructor with a compilable value hid a
grounding constructor without one, as in `datatype D<T> = C1(t: T) | C2(s: S)` with `S` declared
`witness *`.  The compiler initializes a yield parameter with the default value of its type, made
with the grounding constructor, so the compiled iterator left such a parameter null, and a verified
program printed `null` or threw a `NullReferenceException`.  The check now runs in
`ResolveTopLevelDecls_Core`, right after `SccStratosphereCheck` has found the grounding
constructors, so it agrees with the compiler and with the checks of class fields and of `(0)` and
`(00)` type arguments.  Ghost yield parameters are checked the same way, as ghost fields are, and,
like the other checks in that block, the check is skipped when the module already has errors.  Its
kind is a **crash and false-rejection fix**, and, for the null values, a soundness fix that **weakens
only**: it rejects programs whose compiled iterator could read a value it never initialized, accepts
only programs whose yield types have a default value the compiler makes, and adds no fact or axiom.
The hidden `--legacy-early-yield-parameter-check` option restores the old check at its old place,
crashes included, for comparison and migration.  The regression is
`git-issues/github-issue-445.dfy`; the release note is `docs/dev/news/445.fix`.

## Functions stored through every left-hand side ([issue 483](https://github.com/erniecohen/dafny/issues/483))

`HigherOrderHeapAllocationChecker` rejects storing a value whose type contains a function with
read effects (`~>`) in memory, so that such a function cannot read itself.  It looked only at a
`SingleAssignStmt` whose left-hand side is a `MemberSelectExpr` (a field) or a `SeqSelectExpr` (a
one-dimensional array element).  A multi-dimensional array element (`MultiSelectExpr`) is memory
too, and a method call (`CallStmt`) stores its out-parameters in its left-hand sides, which may be
fields, array elements or an iterator's yield parameters.  Through either, a function could read
itself, and a program proved `false` under both resolvers.  The checker now treats a
`MultiSelectExpr` left-hand side like the other two, and checks each left-hand side of a call that
is a memory location against the type of the corresponding out-parameter, with the call's type
arguments substituted.  Like the plain assignment, which looks at the type of its right-hand side,
the call is rejected only if the value it stores may contain a reading function, so storing a
`Pack<() -> bool>` result in a `Pack<() ~> bool>` element is still accepted.  The other ways to
write memory were already covered: a multi-assignment, a `forall` statement and `:-` resolve to
`SingleAssignStmt`s; an array initializer makes an array whose type contains `~>`, and storing that
array is rejected; `:|` supports only local variables; and a constructor's first phase cannot
assign a `const` field through a call.
Its kind is **rejects more**: it adds no fact or axiom and changes no Boogie program it accepts.
In a resolution screen of the other 3,056 `.dfy` files of the test suite, no file changes its exit
code or its errors, and the standard library resolves with no error under both resolvers.
Still, as for every soundness fix, the hidden `--legacy-function-store-locations` option restores
the old check for comparison and migration.  The regression is `git-issues/github-issue-483.dfy`;
the release note is `docs/dev/news/483.fix`.

## Abstract imports bound to non-refinements ([issue 408](https://github.com/erniecohen/dafny/issues/408))

A module `C refines B` may say which module stands for `B`'s abstract import `import X : A`,
and the language requires that module to refine `A`: `B`'s proofs were made from `A`'s contracts,
and `C` inherits them as assumptions.  `RefinementTransformer.PreResolve` accepted any module
declaration in that place without a check (`CheckIsRefinement` is reached only for declarations
written with refining notation, which an import never is), so `import X = Other`, where `Other`
merely has members with `A`'s names, proved `false`.  The transformer now requires the module that
the new declaration denotes to be `A` or to reach `A` along its chain of `refines` clauses.  An
alias is followed to the declaration it names, and an abstract import, including an alias of
another module's abstract import, stands for its original target, not for its signature facade.
The check runs only where an inherited abstract import is overridden, after the overriding
declaration has been resolved.  Its kind is **weakens only**: it rejects programs and adds no
fact or axiom; a program whose bindings refine their targets is unchanged.  The hidden
`--legacy-unchecked-import-binding` option restores the old rule for comparison and migration.
It does not check that an export set of the binding reveals what the import's own export set
does; the import's facade is resolved from the target's signature, and a binding through a
narrower export set is caught where an inherited member is missing.  The regression is
`git-issues/github-issue-408.dfy`; the release note is `docs/dev/news/408.fix`.
The rule is nominal, as in the design drafts of [PR 401](https://github.com/erniecohen/dafny/pull/401)
and [PR 397](https://github.com/erniecohen/dafny/pull/397).  The reference manual had said the
binding must "adhere" to the target, and its example bound `import A = Implementation` where
`Implementation` did not declare `refines`; no structural check of that kind ever existed.  The
change updates `docs/DafnyRef/Modules.md` §4.6, `docs/DafnyRef/Refinement.md` §10.2,
`docs/HowToFAQ/FAQImportAbstractModule.md` and `docs/HowToFAQ/onepage.md` to the nominal rule
and adds `refines Interface` to the example; `docs/OnlineTutorial/Modules.md` already had it.

## Names captured in inherited code ([issue 410](https://github.com/erniecohen/dafny/issues/410))

A module `R refines B` gets clones of `B`'s declarations and resolves them again in its own
scope.  A declaration that `R` adds, or a module that `R` binds to an abstract import, could
capture a name that the inherited text used: a function or type with the name of one from an
opened import, a nested module, a class member hiding a module-level constant, a member of an
added parent trait, a local variable of a statement skeleton, or a constant or constructor that
turns a pattern variable into a pattern.  The inherited proofs are assumed in `R`, so they then
held of the new meaning, and `R` proved `false`.  The fix is the exact resolution-stability check
that section 4.3 of the refinement design draft
([pull request 401](https://github.com/erniecohen/dafny/pull/401)) defines and its open question
2 recommends.  The refinement cloner records each inherited occurrence of a name (an identifier,
a qualified name, a type name, a pattern identifier) with the node it was cloned from, and after
`R` is resolved, `RefinementCaptureCheck` requires each one to denote the counterpart of what it
denoted in `B`: the clone or refinement of a declaration of `B` or of a module nested in it; the
clone of a local binder, or the local of `R` that a statement skeleton merged with it; the same
declaration through an import that `R` keeps; the declaration of the same name in the module
bound to an abstract import, which must refine its target; a member of the same name in the
counterpart of its type, or a member that overrides it, including a member of a type synonym
that refines an abstract type (`--synonym-refines-abstract-type`).  A pattern identifier keeps its
kind.  A default `decreases` clause needs no check: `R` inherits the clause that `B` inferred, so
defining a parameter's abstract type does not change it.  The error names the captured name and
both declarations.  Its kind is **weakens only**: it rejects programs and adds no fact or axiom;
the check only reads the resolved program, so an accepted program gets the same solver input.  It
rejects one program of the suite, `exports/OpenImportRefined.dfy`, whose `RefinedF` proved
`false` through a captured `f`; its harmless twin `Refined`, where `type T = int` captures the
`T` of an opened import that is also `int`, is rejected too, because the rule compares
declarations, not their expansions.  The hidden `--legacy-inherited-name-capture` option restores
the old rule for comparison and migration.  The regression is `git-issues/github-issue-410.dfy`;
the release note is `docs/dev/news/410.fix`.

## Renaming in a refinement ([issue 106](https://github.com/erniecohen/dafny/issues/106), [issue 107](https://github.com/erniecohen/dafny/issues/107))

`--refinement-renaming` is an opt-in feature: stages 1 to 3 of the refinement design draft
([pull request 401](https://github.com/erniecohen/dafny/pull/401), sections 2.3 to 2.5).  A
declaration of a refining module `R` may rename the type parameters, the out-parameters, the
result and the local names of the in-parameters of the declaration of `B` that it refines, by
position.  With the option off, the name-agreement errors are those of 4.11.0, and nothing else in
this change is reached.

*Labels.*  A `Formal` has a `Label`, the name a named argument uses.  It is the parameter's name
in the first declaration of the chain, and both resolvers bind named arguments by it, so no call,
inherited or not, is affected by a renaming.  The label is derived where a formal is copied under
a different name, and so follows every later copy.

*The renaming.*  The refinement cloner copies `B`'s declaration under a map from `B`'s binders to
their new names.  It renames by what `B` resolved each name to, not by spelling: a name segment
or type name that `B` resolved to a renamed binder gets the new name, and no other occurrence is
touched.  The copy is then resolved in `R` like any inherited code.

*Why it is sound.*  The copy must mean what `B`'s text meant.  The check of
[issue 410](https://github.com/erniecohen/dafny/issues/410) already requires every inherited
occurrence to denote the counterpart of what it denoted in `B`; three clauses extend it to
renamed binders.
(1) The counterpart of a renamed binder of `B` is exactly its renamed copy in `R`, and a renamed
copy is the counterpart of nothing else.  This rejects a new name that an inner binder of the
inherited code captures, and a new name that captures an inherited use of another variable,
constant or type.  (Without a renaming, 410 accepts any parameter of the same name, which is not
enough here.)
(2) A renamed occurrence that `R`'s resolver does not resolve itself (because a desugaring
resolves a copy instead) is an error, where 410 skips an unresolved occurrence.
(3) An inherited occurrence that `B` left unresolved and that spells an old or a new name of a
renaming in force is an error, since the map cannot tell what it refers to.
Since the argument rests on the 410 check, the option is rejected together with
`--legacy-inherited-name-capture`.  Its kind is **weakens only** for the verifier: it adds no fact
or axiom; under the option, a renamed declaration is verified as the alpha-variant that the
cloner wrote.

*Signature agreement.*  Counts, modifiers and type characteristics are compared as before.  The
types of the parameters and the result type are first compared as text, after `B`'s side is put in
`R`'s names, as without the option.  Under the option, a type that is spelled differently is not
an error yet: the refinement transformer hands the spelling to the merged declaration
(`MethodOrFunction.RefinementDeclaredTypes`).  The resolver resolves it in the scope of the
merged signature, and once all signatures of `R` are resolved it compares the spelling with the
type the merged declaration has, by `Type.Equals` with constraints kept: type synonyms are
expanded, a subset type or newtype equals only itself, and so does a type that `R` sees as
opaque.  A mismatch is the error of the textual comparison, reported before any body is resolved.
The comparison is not part of the soundness argument.  The merged declaration takes every
parameter and result type from `B`, also where `R` names a result that `B` leaves unnamed, so
`R`'s spelling occurs nowhere in the resolved program and the comparison decides only which
spellings are accepted.  Type-parameter bounds and the types of constants and fields are still
compared as text: a refining `const` keeps its own declaration, so for it the comparison would
decide which type the program has.

*Not renamable.*  An iterator's signature can only be repeated with `...`.  The type parameters of
an abstract type with members that a type synonym refines (`--synonym-refines-abstract-type`) keep
their names.  A label has no syntax of its own: a refining declaration cannot rename it, and the
printer prints local names.

*Three copies made once.*  A field and an array allocation each cloned their explicit type twice,
for a syntactic and a working slot that the parser fills with one object; the resolver resolves
one, so the other copy could not be checked by clause (2).  The copy constructors now keep them
one object, as the parser does.  A `match` pattern's type annotation was not cloned at all: the
copy shared the type object that `B` had resolved, so a pattern inherited by `R` kept a type of
`B`, and the resolver crashed or reported a mismatch whenever that type is a type parameter or a
type that `R` refines.  It is now cloned and resolved in `R`.  This last change is not behind the
option; it turns a crash or a spurious error into an accepted program.

The regression is `git-issues/github-issue-106.dfy` with its inputs; the release note is
`docs/dev/news/106.feat`; the manual's section is "Renaming parameters and type parameters".

## Copying imports ([issue 107](https://github.com/erniecohen/dafny/issues/107))

`--copy-imports` is an opt-in feature: stages 4 and 5 of the refinement design draft
([pull request 401](https://github.com/erniecohen/dafny/pull/401), sections 3.2 to 3.5).  It adds one
declaration, `import [opened] X := Q` with an optional export suffix, which gives the importing
module `M` a copy of `Q` named `X`.  With the option off, the parser does not accept the
declaration, and nothing else in this change is reached.

*What a copy is.*  The parser builds a nested module `X` of `M` that refines `Q` and has no
declarations of its own, marked as a copying import.  Everything after that is the existing
machinery of refinement: the refinement transformer clones `Q`'s declarations into `X`, and the
resolver, the translator and the compilers see an ordinary module.  So the types of `X` are new
types, and its functions get the bodies of `Q`, by the rules that already hold for
`module X refines Q { }`.  No axiom is added, and a program without the declaration gets the
same solver input.

*What differs from a written-out refinement.*
(1) The default export set of `Q` is the default export set of the copy and takes the copy's
name, also where another export set extends it.  (A written-out refinement keeps it as a
non-default set called `Q`.)  `Q` may therefore not have another export set with the copy's name.
(2) The name `X` gives the default export set, or the sets named after the backquote; the
signature it gives is kept on the declaration and is used for `X.a`, for an alias `import A = M.X`
and for an export of `M` that provides `X`.
(3) A copy of an abstract module is abstract, and a compiled module may not have one.
(4) An `{:extern}` declaration of `Q`, or `Q` being `replaceable`, is an error: the first would
give two Dafny declarations for one thing of the target program, and the second is already an
error for a written-out refinement.

*Copies in a refining module.*  When `M'` refines `M`, the transformer does not clone `M`'s copy
`X` (which would give `M'` the types of `M.X`) but declares a new copying import of the same
module, with the same export suffix.  That module is not a declaration of the program's module
graph, so `M'` resolves it itself, before its own declarations, and hands its signature to the
program with its own. `M'` may instead rebind `X` with `import X := Q2`, where `Q2` is the
previous copied target or refines it transitively. The test is against the preceding step, so a
later rebinding cannot go backwards or sideways in the target's refinement chain. An alias,
abstract import, literal module or other declaration is rejected: it would lose the freshness
that inherited distinctness proofs require. The new import must keep `opened` and every
explicitly named export set, and may add export sets.

The inherited code of the importing module is not verified again, so what the rebound copy may
change must be checked.  The inherited-name check of issue 410 checks the inherited text against
the rebound copy; in particular, an abstract type made into a datatype cannot turn an inherited
pattern variable into a constructor.  The override check of issue 404 is made again for each
inherited class that extends a trait of the copy, so a specification that the new target
strengthens is checked, and a trait member that it adds must be implemented.  Under
`--member-invariants` (issue 105), the new target may add invariants to a type of the copy.  The
verifier treats a rebinding as it treats an abstract import bound to a refinement
(`BindsAbstractImport` in `BoogieGenerator.InheritedInvariants.cs`): at an inherited site that
converts to a type of the copy, only the conjuncts of the first declaration that the type refines
are taken as checked, and the others are checked.  That is conservative.  It is the only verifier
change; no axiom or assumption is added.  With the option off the parser still rejects copying
imports, so none of this is reached.

The rebinding regression is `git-issues/git-issue-107-rebind.dfy`, with accepted chains, fresh
identities, nested and opened copies, export sets, generic declarations, an implemented inner
abstract import, rejected bindings and captures, a trait member that the new target adds, and
failing identity and vacuity controls under both resolvers.  Its input
`git-issue-107-rebind-invariants.dfy` has counterexamples for invariants that the new target adds
(also through a nested rebound copy) and for strengthened trait specifications, with positive and
vacuity controls.  Its release note is `docs/dev/news/107-rebind.feat`.

*What is deliberately unknown.*  An abstract import `import A : B` inside `Q` stands for an
unknown refinement of `B`.  Each copy gets a signature of its own for it, so nothing relates
`X.A` to `Q.A` or to `Z.A`.  Through `import I : M`, the copy `I.X` is likewise an abstract
signature: `I` may be any refinement of `M`, each of which has copies of its own, so the types of
`I.X` are known neither to be those of `M.X` nor to differ from them.  The controls of the
regression test fail in both directions.

*Binding an abstract import.*  A copying import in a refining module may take the place of an
abstract import `import A : B` that the module inherits, as a nested module may.  The rule of
https://github.com/erniecohen/dafny/issues/408 applies to it unchanged: the copy refines the
module it copies, so `import A := R` is accepted when `R` is `B` or refines it, and is otherwise
the error `a module (A) can only be replaced by a refinement of the original module`.  The
regression test has both cases.

*Proof cost.*  The verifier does not verify the members that a refining module inherits
unchanged, so a copy adds no proof, with one exception.  The checks that a refining module makes
again for an inherited member are those of https://github.com/erniecohen/dafny/issues/404 (an
override whose overridden member is not the one the refined module checked),
https://github.com/erniecohen/dafny/issues/411 (a constructor of a class to which the module
added a field) and https://github.com/erniecohen/dafny/issues/409 (the termination of a group of
recursive members that the module changed).  A copy has no declaration of its own, so the last
two do not apply to it, and the first applies in one case: `Q` has a copying import `Y`, and a
class of `Q` extends a trait of `Y`.  In a copy `X` of `Q` the trait belongs to the new copy
`X.Y`, which is not the module that `Q` checked the class against, so the check of each override
is made again, once for each copy of `Q`.  The same check is made for a written-out
`module X refines Q { }`.  It is redundant, because `X.Y` and `Q.Y` copy the same module, and it
is kept because the rule that makes it is the simple one.  The regression test has six copies of
a module with a lemma, six copies of a module with an override, a constructor and a recursive
function, which add no proof, and four copies of a module of the excepted kind, which add one
proof each.

*Libraries.*  The option is recorded in a library, and a library built with it is loaded only
under it, with the error `--copy-imports is set locally to False, but the library was built with
True`.  The text of a library that uses the declaration does not parse without the option.

The regression is `git-issues/github-issue-107.dfy` with its inputs; the release note is
`docs/dev/news/107.feat`; the manual's section is "Copying imports".

## Variance of constrained types ([issue 491](https://github.com/erniecohen/dafny/issues/491))

A subset type or newtype may declare a covariant or contravariant type parameter
only when its constraint respects that direction. Previously the resolver checked
only its base type. A universal quantifier over a covariant parameter could then
hold vacuously for an empty type, fail at a supertype, and still authorize an
unchecked conversion between those instantiations. Passing the result to a
formal parameter exposed the false constraint as an assumption.

The resolver now applies the shared `TypeParameterPolarity` analysis from member
invariants to each constraint, independently of the base-type check. It reports
the conflicting occurrence, including through generic calls. Unavailable bodies
are mixed; visible recursive callees use the existing least-fixpoint analysis.
The check does not alter the resolved program, and adds no fact or axiom: its kind
is **weakens only**. The hidden `--legacy-unchecked-type-variance` option bypasses
this check for comparison and migration, leaving member-invariant variance and
the existing base-type rules unchanged.

For a fixed value, covariance of the base type and monotonicity of its constraint
together imply covariance of the constrained type: membership in the smaller
base and truth of its constraint imply membership in the larger base and truth
of that instantiation's constraint. Contravariance reverses both implications.
Non-variant parameters need neither implication. The analysis is conservative:
a mixed occurrence rejects declared variance even where a more detailed semantic
argument might establish it. Such a declaration can use a non-variant parameter.

The regressions are `git-issues/git-issue-491.dfy`,
`git-issues/git-issue-491-newtypes.dfy` and
`git-issues/git-issue-491-positive.dfy`. The negative controls prove `false` under
the legacy option; the positive controls retain reachable failing assertions.
The release note is `docs/dev/news/491.fix`.

## Explicit prefix-lemma calls across modules ([issue 471](https://github.com/erniecohen/dafny/issues/471))

An explicit call `Lib.M#[k](args)` uses the prefix lemma's `CoCall` procedure.
That procedure is declared when translating the associated least or greatest
lemma, rather than when translating the prefix lemma alone. The caller now
references that associated declaration for ordinary imports as well as calls
within a recursive module group. The call target, arguments, preconditions,
postconditions and termination checks are unchanged. This is a crash fix: it
adds no axiom, fact or check, and needs no legacy option.

The regression `git-issues/git-issue-471.dfy` covers the reported program,
least lemmas with ordinal and natural-number indices, greatest lemmas,
same-module calls and concrete witnesses. `git-issue-471-controls.dfy` checks
that false assertions after those calls and unmet prefix preconditions still
fail. Both files run with both resolvers, with additional axioms, and with
consistent obligation checks. The release note is `docs/dev/news/471.fix`.

## Recursive newtype-to-trait casts (https://github.com/erniecohen/dafny/issues/472)

The reported recursive call `(this as T).F(n - 1)` already verifies after the
boxing repair in the member-invariants change
(https://github.com/erniecohen/dafny/commit/1e370470c9). The existing
`git-issues/git-issue-105-newtype-trait-cast.dfy` regression covers ordinary
newtype-to-trait casts. It now also retains the reported function definition,
an inhabited cast-and-round-trip witness, a false assertion after a trait call,
and failed downcast, newtype-constraint and argument-constraint checks. It runs
with and without additional axioms and member invariants.
These are regression additions only: the verifier implementation, axioms and
options are unchanged. The release note is `docs/dev/news/472.fix`.

## Trait receivers in visible newtype checks (https://github.com/erniecohen/dafny/issues/516)

Under `--consistent-obligation-checks`, the visible newtype-constraint check
adapted a boxed trait receiver as if only a type parameter could need unboxing.
Substituting that receiver into an integer constraint then produced a Boogie
type error. Visible constraints and member invariants now share a representation
adapter that unboxes any source modeled as a box before substituting the value
into the base constraint. This also repairs trait-to-newtype casts with actual
member invariants. A boxed source must satisfy base membership before
the numeric constraint is checked; a true constraint alone cannot establish that
the box contains an integer. Its kind is **weakens only**: it retains the
constraint checks and adds the required base check, with no new fact, axiom or
trusted assumption. With consistent obligation checks and member invariants
off, translation is unchanged. The hidden `--legacy-boxed-newtype-obligations`
option restores the old lowering, including its missing base check, for migration
and comparison. This option is necessary for the membership repair: even when
the constraint is `true`, the old lowering accepts a trait value without evidence
that its representation belongs to the newtype's base type.

`git-issues/git-issue-516.dfy` covers the reported program, inhabited round trips,
constants with several result types, and real and bitvector bases.
`git-issue-516-controls.dfy` retains failing constraints, downcasts without
membership, and reachable false assertions. The legacy resolver's existing
rejection of these general-newtype conversions is retained too.
`git-issue-516-representation.dfy` checks a datatype behind the same trait as an
unconstrained integer newtype; its downcasts must fail even though the newtype
constraint is true. The release
note is `docs/dev/news/516.fix`. `git-issue-516-member-invariants.dfy` covers
inherited and local member invariants, a round-trip witness, and failing
downcasts, constraints, invariants and a reachable false assertion.

## Implementation resource totals

The repair for https://github.com/erniecohen/dafny/issues/659 widens Dafny's
implementation log entries and live/cached IDE aggregates to 64-bit integers.
JSON and text logs, CLI performance summaries (including rounding), and
`measure-complexity` sum per-batch counts in that type too. Per-batch counts,
verification conditions, outcomes and output field names are unchanged.
Synthetic-statistic unit and IDE tests cross `int.MaxValue` without requiring
billions of solver steps. Driving the overflow with a real-solver lit test
would require a costly and solver-sensitive workload, so the boundary cases
are unit tests of the aggregation and reporting paths. Real-verifier controls
separately retain successful proofs and rejection of `assert false`.

This line adopts [the released Boogie fix](https://github.com/erniecohen/boogie/releases/tag/v3.5.5%2Breview.1f559969),
from [the companion pull request](https://github.com/erniecohen/boogie/pull/17).
The move from `76ad65b4` to `1f559969` widens Boogie's task and sequential
implementation totals, including their text/XML consumers. Per-batch resource
counts and solver commands retain their existing types and meanings. The
14 package digests in `Scripts/boogie-packages.sha256` are the release's
published `SHA256SUMS`; the fetch script checks the downloaded packages against
them. `Source/DafnyCore/DafnyCore.csproj` and `dotnet-tools.json` select
`3.5.5-review.1f559969`.

The release tag contains `a996d624` (job admission, CI only), `86f643c0`
(the resource-total repair and its tests), and `11a0df7b` (job time limits,
CI only), after the preceding release.

The dependency changes no command-line or prover option input. The provenance
comment in `docs/dev/design/241-option-audit.tsv` records the adopted version;
the complete option-inventory test checks that all classifications still match.

## Wide per-batch resource reporting (issue 118)

Resource counts remain signed 64-bit integers from the native solver statistic
through the neutral metrics, CLI maximum and total, complexity ranking, CSV
property, console copies, JSON/text reports, IDE batch metrics and module-result
cache entries. Existing JSON cache integers keep their field names and schema;
32-bit entries are accepted by the widened reader. No option, axiom, proof
obligation or solver command changes. Counts in the former range keep their
numeric text. Synthetic controls exercise counts above the signed 32-bit limit
without requiring expensive proofs.

## Well-formedness of every line of a `calc` (issue 808)

Each step of a calculation assumed that its left operand is well-formed and checked
its right one, and a last branch checked the left operand of the calculation's result.
For `<==`, the left operand is the lower line, so in a calculation that concludes with
`<==` nothing checked the first line, and the steps assumed it: a function called there
outside its precondition gave its postcondition, possibly `false`. The checks now start
at the line below the last `<==` step, or at the first line if there is none. The steps
above that line go upward and the others downward, so each line is checked once,
assuming only lines that are checked closer to the start. This is a port of upstream
pull request 6785, by Fabio Madge.

The change asserts no new fact. The hidden `--legacy-calc-wellformedness` option
restores the old order. `git-issue-6784.dfy` is the upstream test; `git-issue-808.dfy`
adds the option, the legacy resolver, and controls.

## Definite assignment after `new;` (issue 809)

At `new;` a constructor's fields must have been assigned, and their
definite-assignment trackers end there. The verifier restored the set of trackers
from before the fields were added, which also dropped the trackers of the locals
declared in the first part of the body; a later read of such a local was then not
checked. Only the fields' trackers are removed now. This is a port of upstream pull
request 6773, by Fabio Madge. It only adds proof obligations. The hidden
`--legacy-definite-assignment-after-new` option restores the old rule.
`git-issue-809.dfy` rejects the reads of unassigned locals; its positive input has
locals that are assigned before or after `new;`, or never read.

## A function's own calls in its postconditions (issue 810)

While a function's postconditions are checked, a call to the function with its own
arguments must not be assumed to be defined (`F#canCall`): that triggers the
consequence axiom, which gives the postconditions being checked. The verifier
guarded such calls with a self-call allowance that each caller of
`CanCallAssumption` had to pass on, and some did not: the right-hand side of a
constant, the constraint of a `:|`, the `requires` clause in a lambda's handle, an
induction hypothesis, and the well-formedness check of a postcondition.

The translator of a function's specification now carries the allowance, and
`CanCallAssumption` uses it when it is given no options. The CanCall of a `:|`
constraint moves from the global axiom of the `:|`, which cannot tell whose
specification is being checked, to the CanCall and the well-formedness check of the
`:|` expression. This is a port of upstream pull requests 6442 and 6798, by Fabio
Madge. It differs in that this line already passed the allowance to `let` bodies and
`seq` initializers, builds a lambda's handle and its facts from one environment
(`BuildLambdaEnvironment`), and has a second splitter
(`--consistent-obligation-checks`), which takes the same translator.

The change weakens assumptions, except that the CanCall of a `:|` expression now
states its constraint's CanCall itself, which the axiom gave before. The hidden
`--legacy-postcondition-self-calls` option restores the old encoding.
`git-issue-6405.dfy` and `git-issue-6783.dfy` are the upstream tests;
`git-issue-810.dfy` adds the option, both splitters, and controls.

## Constraints of type arguments (issue 811)

Two rules lost the constraints of type arguments. The comparison of types took any two
function types of the same arity as equal inside a non-variant type argument, so an
assignment of a `Holder<int ~> int>` to a `Holder<int ~> nat>` needed no proof. And the
check of a conversion or a witness looked at the constraint of the outer type only, so
`[-1] as seq<nat>` verified. The comparison now looks at the argument and result types,
the check of a conversion asserts membership in the instantiated type, and the base
type of a generic newtype is instantiated before its constraint is checked. The
membership predicates of a type like `Wrap<int>`, for `newtype Wrap<T> = x: T | ...`,
are now stated on boxes, as their axioms are. This is a port of upstream pull request
6827, by Fabio Madge.

It differs in one rule: the check that a function stored in the heap cannot refer to
its own container still compares function types by arity, since a finer comparison
there would reject less. The box change asserts a fact that was unusable before, that
a value of such a type satisfies its constraint; the axiom that gives it is not new.
The hidden `--legacy-type-argument-checks` option restores the old checks. Type joins in
the resolver and the choice of run-time type tests in compiled code use the finer
comparison in both cases. `git-issue-6812.dfy` is the upstream test; `git-issue-811.dfy`
adds the option, the legacy resolver, and controls, and `git-issue-811-destructors.dfy`
covers shared destructors.

## The default value of a type without a `witness` clause (issue 812)

For a subset type or newtype without a `witness` clause, the verifier checks that the
zero of its ancestor type satisfies the constraint, but compiled code used the default
value of the base type, which is the base type's witness if it has one. For
`type S = x: int | x >= 0 witness 5` and `type T = s: S | s != 5`, a new `T` was 5. The
C# backend also filled a new array of a newtype without a witness with the all-zero bit
pattern, which is `'\0'` or `null` for a newtype based on `char` or a collection. The
compilers now produce the value that the verifier checks. This is a port of upstream
pull requests 6808 and 6809 (the C# arrays), by Fabio Madge, and of 6807, which 6808
needs: the type that a value has at run time lost the type arguments of a generic newtype
behind a synonym or subset type, so the generated Java named a type parameter that is not in
scope. That correction applies whatever the option says.

It differs where this line has more kinds of newtypes: a newtype that adds no
constraint and inherits the default of its base type (`--extended-newtype-bases`), or
whose header moved into its member invariants, still gets the default of its base type,
since that is what the verifier relies on. The verifier does not change. The hidden
`--legacy-default-values` option restores the old values. The Rust backend takes its
defaults from its runtime library and is not changed. `git-issue-6789.dfy`,
`git-issue-6789-cpp.dfy` and `git-issue-6710.dfy` are the upstream tests; `git-issue-812.dfy` adds the option and
controls.

## Compiled C# newtypes and multisets, and ghost witnesses (issue 842)

Three corrections of compiled code, ported from upstream. The verifier does not change, and
there is no option for the old behavior: a program whose behavior changes did not do what
was proved, or did not compile.

- **Newtypes based on collections** (upstream pull request 6837, by Adam Beneš). The C# backend
  compared every newtype with `==`, which for one based on a collection compares references.
  Two values that the verifier proves equal could compare as different when they are fields of a
  datatype, elements of a set or keys of a map. With `--extended-newtype-bases` this line already
  compared the underlying type and was right. The other backends compare such values by value.
- **Multiplicity 0** (upstream pull request 5497, by Fabio Madge). In C#, `m[x := 0]` kept an entry
  for `x`, which equality skipped but the hash code did not, so a map lookup could throw. The
  entry is now removed. The other runtimes do not have the fault: Java and Rust remove the
  entry, Python ignores it in its hash code, JavaScript and Go do not hash, and C++ has no
  multisets.
- **`ghost witness`** (upstream pull request 6828, by Fabio Madge). For a newtype with a ghost
  witness, the code generators named a `Witness` member that they declare only for a compiled
  witness, so the C#, Java, Go and C++ code did not compile; nor did that of a `bool`-based subset
  type in Java. Such a type now has the default it would have without a `witness` clause, which
  no verified program reads. It relies on the correction of issue 812.

`git-issue-6711.dfy`, `git-issue-4011.dfy`, `comp/GhostWitness.dfy` and `comp/GhostWitness-cpp.dfy`
are the upstream tests; the last uses a 16-bit newtype here, because this line's C++ backend prints an
8-bit one as a character. The `git-issue-842-*.dfy` tests add controls.

## Constraints of newtypes on constructed values (issue 839)

The verifier checks the constraint of a newtype where a value of it is built, with a
separate check for each kind of expression. `seq(n, f)`, updates of sequences, maps and
multisets, `decreases to`, `nonincreases to` and `unchanged` had no check, so for
`newtype NonEmpty = s: seq<int> | |s| > 0`, a function returning `seq(0, i => i)` as a
`NonEmpty` verified, and with it `false`. Every kind of expression is now checked unless
its case says that its result is checked elsewhere or is not constructed there. This is
a port of upstream pull request 6443, by Fabio Madge.

It differs only where this line has other cases. The early exits for conversions
(`--consistent-obligation-checks`, `--extended-newtype-bases`), the lemma result
expression and `decreases ... by` skip the check, as before, since their results are
checked elsewhere.

The change only adds proof obligations; it adds no axiom or assumption beyond the
asserted constraints. The hidden `--legacy-unchecked-newtype-results` option restores
the old rule. `git-issue-6368.dfy` is the upstream test; `git-issue-839.dfy` adds
`nonincreases to`, `imap` updates, nested updates, constraints on the elements, newtypes
over newtypes, the option, and controls.

## Reads clauses on methods (issue 840)

With `--reads-clauses-on-methods`, the parts of statements that build their own
well-formedness options were not checked against a method's reads clause: the sizes,
initialization function and display of an array allocation, the bounds of a `for` loop,
and the frames of a `modify` statement and of a loop's `modifies` clause. The
`modifies` clause of an opaque block was not checked for well-formedness at all. They are
now checked, and so is applying an array's initialization function to each index, as was
already done for a sequence's. The change adds checks and assumes nothing new. A function
whose type rules out reads, such as `nat -> int`, needs no such check, as at an
application; the check for a sequence with such a function, which could not fail, is
dropped. This is a port of upstream pull request 6446, by Fabio Madge.

The bounds of a `for` loop in a proof inside a function, constant or type are checked whatever
the options are, as upstream does and as the other expressions in such a proof always were
(issue 867). `github-issue-867.dfy` tests this. One rule differs: upstream also drops the
redundant sequence check whatever the options are. Here that needs `--reads-clauses-on-methods`, so that a program without the
option is translated as before. The well-formedness of an opaque block's `modifies` clause is checked
whatever the options are, as upstream does (see issue 849 below).
The hidden `--legacy-method-reads-checks` option restores the old checks.
`git-issue-6410.dfy` and `git-issue-6410a.dfy` are the upstream tests; `git-issue-840.dfy`
adds the option, the legacy resolver, and controls.

## Frames of opaque blocks (issues 849 and 864)

An opaque block's `modifies` clause was compared with the enclosing frame after the body,
while the frame condition assumed after the block evaluates it before the body. A body that
changed the heap or a local variable that the clause mentions could so claim, and write, a
frame outside the enclosing one, which proves `false` from the caller. The clause is now
compared before the body, as loops and `modify` statements already did, and is first checked
for well-formedness, which it was only with `--reads-clauses-on-methods`. Moving the check
also accepts a block whose body moves its clause out of the enclosing frame. That is sound:
the writes and the frame condition use the state before the body.

Before `new;`, a constructor's fields are Boogie locals, and the variables havocked after an
opaque block did not include them, so a field kept its value from before the block. The
fields that the block assigns are now havocked. No part of the change assumes a new fact.
The hidden `--legacy-opaque-block-frames` option restores all the old rules.
`github-issue-849.dfy` has the controls and, under the option, two wrong proofs.

## Scope of labels (issue 841)

`reveal L` assumes the labelled assertion `L`. It was accepted in places that control can reach
without having proved `L`: after a `forall` statement whose body declares it, after a `break` that
skips it, and, with `--type-system-refresh`, after an expression that declares it, even in another
declaration. This proved `false`. The label is now out of scope there, and after a `by` block that
declares it. The change only rejects programs; it adds no assumption and changes no verification
condition of a program that is still accepted. The hidden `--legacy-label-scope` option restores
the old scopes. This is a port of upstream pull request 6291, by Fabio Madge, with the legacy option
added.

## Frames across a yield (issue 865)

The frame conditions assumed after a loop or an opaque block rely on every heap change having
been checked against the frame. An iterator makes changes that are not: allocation adds to
`_new`; a `yield` adds to the yield-history fields and lets the caller change every object but
the iterator and those in `_reads` and `_new`. `UncheckedIteratorChanges` adds exactly these
locations to what may have changed, in both frame conditions of a loop, with or without a
`modifies` clause, and in that of an opaque block. A statement that contains neither a `yield`
nor an allocation is translated as before, as is everything outside iterators. `modify` with a
body assumes nothing afterwards, and so was not affected.

The value of `_new` that counts is the one after the statement. Only objects that are being
allocated are added to `_new`, so an object that was allocated before the statement and is in
`_new` after it was there at every `yield` between. Using the earlier value would be unsound,
since an iterator may shrink `_new`. Unless `_new` is in the frame, it is assumed that nothing
was removed from it and that only newly allocated objects were added. That follows from the old
assumption that it was unchanged, so the frame part of the change only weakens assumptions.

A `yield` also updates two Boogie variables, the yield count and the heap at the last resumption.
Boogie havocs them for a loop, but nothing did for an opaque block, so a second `yield` after
the block used stale values. They are now havocked, which again only weakens.
The hidden `--legacy-yield-frames` option restores all the old rules.
`github-issue-865.dfy` has the controls, eight wrong proofs under the option, and a run.

## Bodies of iterators (issues 875 and 886)

`IteratorDecl.Children` left out the iterator's body, so every pass that walks the tree skipped it.
`MatchFlattener` did, which crashed the verifier on a `match`. `Children` now includes the body.
The specifications are still reached through the generated members, which share them, so nothing
is visited twice. `PreResolveChildren` is unchanged. Passes that iterate over members still skip the
body: the compiler's check for a loop or `forall` statement without a body, the redirection of calls
for `--test-assumptions`, and the auditor now visit it explicitly. Issue 887 lists those that remain,
which only lose precision or warnings.

A program that is rejected as a result was accepted wrongly: one that compiles a loop or `forall`
statement without a body in an iterator, or whose refining module inherits an iterator that passes
a `bounded` callable to a method or function that has got a lower bound. The hidden
`--legacy-iterator-body-checks` option restores the old rules for these and for `--test-assumptions`.
`dafny audit` has no such option, since it only reports; a stored report can need an update.
No verification condition is changed, and nothing new is assumed. `github-issue-875.dfy` has the
controls.


## Proofs in the value of a constant (issue 896)

`ResolveClassMembers_Pass1` calls `CheckExpression` for the `SubExpressions` of each member. That
rejects a proof that contains a compiled statement, `new`, a heap update or a call of a method that
is not a lemma. `SubExpressions` leaves out the value of a constant, so such a proof was accepted there:
`const k: nat := assert false by { expect false; } -1` verified, since the verifier assumes what
`expect` tests while the compiler erases the proof. Other such proofs crashed the verifier. The value
is now checked as a function body is. The change only rejects programs; it adds no assumption.
The hidden `--legacy-unchecked-const-proofs` option restores the old rule.

Default values, constraints, witnesses and specifications were already checked. The arguments of
attributes of declarations are still not checked: they are neither verified nor compiled.
`github-issue-896.dfy` has the controls.

## The value of a constant that a refining module makes ghost (issue 1055)

A refining module can declare an inherited constant again to make it ghost. `RefinementTransformer.MergeClass` gave the
new constant the resolved value of the old one, so its names kept the meaning that they have in the refined module: with
`const x := f()`, the refining `x` was the `f()` of the refined module. Two refinements that define `f` differently, in
abstract modules that import the refined one, then proved `false`. Other programs crashed the verifier. The value is now
cloned with `refinementCloner` and resolved in the refining module, as that of an inherited constant is.

Its kind is **asserts more**: the definition of the refining constant is replaced by the right one. As for an inherited
constant, assertions in the value are proved again only if the refinement affects them. The hidden
`--legacy-ghost-refined-constant` option shares the value again. `github-issue-1055-names.dfy` has the controls and a
wrong proof that verifies under the option.

Since the check of a ghost constant makes the variables in its value ghost, sharing the value also made them ghost in the
compiled constant that it refines, whose C# code then used undeclared variables. The clone repairs that too, and the
variables of a ghost constant stay ghost, so `var x: X :| true; x` needs only that `X(00)` has a value.
`github-issue-1055.dfy` and `github-issue-1055-names.dfy` have the controls.


## Opt-in triggers in the bodies of iterators (issue 887)

`ForallStmtRewriter`, `QuantifierSplittingRewriter` and `TriggerGeneratingRewriter` iterate over
`AllCallables`, which has no iterators, and so skip the bodies of iterators. With
`--iterator-body-triggers` (default false), each also visits those bodies, through
`ModuleDefinition.IteratorBodiesForTriggers`. The specifications are shared with the
generated members and were always visited.

The part that assumes is `ForallStmtRewriter`: it fills in `EffectiveEnsuresClauses`, which the
verifier assumes after an aggregate assignment or call. Without them, it assumes only the
general description of the new heap. These clauses are the same as for a method. The other two passes only change how
quantifiers are given to the solver. With the option off, nothing changes. It is opt-in because it
changes the resource counts of existing programs and adds warnings about quantifiers without triggers.
`github-issue-887.dfy` has the controls.


## Substitution in the `reads` clause of a lambda (issue 861)

`Substituter` returned a lambda unchanged if its variables, precondition, body and attributes
did not change, and did not look at its `reads` clause. A variable that occurs only
there, as `n` in `(x: int) reads K(n, o) => 0`, was then not replaced. After a
`forall m { L(m, o); }` statement, where a postcondition of `L(n, o)` mentions this lambda,
the verifier assumed that postcondition for one unspecified `n` and every `m`, which
proved `false`. For the default value of a parameter, the variable was undeclared in the
generated Boogie program. The substituter now also builds a new lambda if the
`reads` clause changes.

This corrects formulas that the verifier assumes or checks, so it is neither only a weakening nor only a
new check. A lambda whose `reads` clause does not change under a substitution is translated
as before. The hidden `--legacy-lambda-reads-substitution` option restores the old
rule. The substituter has no options, so the resolver records the option in the
`LambdaExpr`. `github-issue-861.dfy` covers `forall` statements, default values,
receivers, both resolvers and the option.


## A multiplicity where the multiset's type is a newtype (issue 871)

The type of a multiplicity `m[x]` is `nat`, so where the context expects an integer newtype,
its constraint is checked. The refresh resolver recognized `m` as a multiset
only if its type was not itself a newtype. For `newtype Bag = m: multiset<int> | true`, `m[x]` got
the type that the context expects, for example `newtype u8 = x: int | 0 <= x < 256`, and
nothing was checked: a multiplicity of 300 was a `u8`, which proved `false`. The type is
now `nat` there as well.

This adds a check, and no axiom. A program that relied on the missing check can now fail to verify. Only the refresh resolver
with `--general-newtypes` allows a newtype based on a multiset, so nothing
changes with the default options. The hidden
`--legacy-unchecked-newtype-multiplicity` option restores the old type. `github-issue-871.dfy` covers
assignments, arguments, results, arithmetic, newtypes and subset types of such a newtype, and the option.

## The state of a revealed assertion (issues 850 and 876)

`reveal L` assumes the assertion that `L` names. The verifier translates that assertion
a second time, with copies, made at the assertion, of the heap and of the variables in
it. Three parts of the state were wrong:

- Out-parameters were not copied. After `r := 0; assert L: r == 0; r := 1;`, `reveal L`
  assumed `1 == 0`. Now every mutable variable is copied (850).
- `old` denoted the copied heap, not the old state of the method, so
  `c.f := 1; assert L: old(c.f) == 0; reveal L;` assumed `1 == 0`. The same went for
  `fresh`, `unchanged` and calls of two-state functions, which use the old state (876).
- `assigned(x)` depends on a Boolean that the verifier keeps for each variable and, before
  `new;`, for each field. For a local variable the translation crashed, since the copy of
  the variable had no such Boolean; for an out-parameter or a field, it used the current
  value. The Booleans that the assertion mentions are now copied too.

The assumed fact is now the one that the assertion proved; nothing new is assumed. The
in-parameters of methods, functions and iterators, the state of iterators, `old@Q`, bound
variables and the variables of patterns were already treated correctly, and fields cannot
be read before `new;`. The hidden `--legacy-label-state` option restores the old rules,
except that `assigned(x)` does not crash. `github-issue-850.dfy` has the programs and
controls, and `github-issue-850-legacy.dfy` tests the option.

## The old state in a new heap (issues 877, 882 and 883)

A translator for expressions has a heap and an old heap. If the old heap is not given, it is
`old(H)` for the heap `H`. That is right for `$Heap`. If `H` is a local variable of Boogie,
then `old(H)` is `H` itself, so `old` denotes the wrong state. Three places made
a translator for a local variable without giving the old heap:

- The check of a lambda expression, in an arbitrary heap (877). `c.f := 1;` followed by
  `() requires c.f == 1 reads c => P(old(c.f) == 1)` passed the check of `P`'s precondition,
  where `old(c.f)` is 0. The value of the lambda expression already used the right state.
- The updates of a `forall` statement, which are stated about a copy of the heap (882).
- The frame condition that is assumed after an `opaque` block with a `modifies` clause (883).

`fresh`, `unchanged` and calls of two-state functions and lemmas use the old state, so they
were wrong too. `old@L` names its heap and was correct. These places now use
`ExpressionTranslator.InHeap`, or give the old heap explicitly. A translator that is given
another `reads` or `modifies` frame also keeps its old heap; it used to drop it, which would undo
the fix for lambda expressions. Use `InHeap` when a translator for another heap is needed.

The check of a lambda expression now asserts the right facts, and the assumptions after `forall`
statements and `opaque` blocks are the ones that were checked; there are no new axioms. The
hidden `--legacy-old-in-new-heap` option restores the old rules. `github-issue-877.dfy` has the
programs and controls, `github-issue-877-frames.dfy` those in which a frame mentions `old`,
which only the legacy resolver allows, and `github-issue-877-legacy.dfy` tests the option.

## `old` in the postconditions of an iterator (issue 884)

The caller of `MoveNext` assumes the `ensures` clauses of the iterator with `old` denoting the
state before that call, and so do the `yield ensures` clauses and the check that the clauses are
well-formed. The end of the iterator's body was checked with `old` denoting the state at the
start of the iterator. An iterator that yields could thus prove `ensures old(c.f) == 0` and give
its caller a false fact. The same went for `fresh`, `unchanged` and calls of two-state functions.

The body is now checked with `$_OldIterHeap`, the state after the last `yield` or, before the
first `yield`, after the havoc at the first call. This variable is now an out-parameter of
the Boogie procedure, so that the `ensures` clauses of the procedure can mention it. With
`--consistent-obligation-checks` the same state is used in the assertions at the end of the body.
The caller is unchanged and there are no new assumptions: the fix changes what is checked. The
other clauses of iterators (`requires`, `yield requires`, `reads`, `modifies`, `decreases`)
cannot contain `old`.

At the head of a loop that yields, nothing relates `$_OldIterHeap` to the current heap, except
that allocated objects stay allocated. This was already so for `yield ensures`. A body that needs
more must leave the loop with a `break`. The hidden `--legacy-iterator-ensures-state` option restores the
old check. `github-issue-884.dfy` has the programs and controls, `github-issue-884-consistent.dfy`
tests the other form of the check, and `github-issue-884-legacy.dfy` tests the option.

## The validity of a finished iterator (issue 1092)

`MoveNext` requires `Valid()`, ensures it only if it returns `true`, and ensures the `ensures` clauses
if it returns `false`. The body was checked for these clauses in a state in which `Valid()` could
still hold, so `ensures Valid()` or `ensures unchanged(this)` let the caller call `MoveNext` on a
finished iterator, which does nothing, and assume the `ensures` clauses again.

At the end of the body (an iterator has no `return` statement), the verifier now copies the state to
`$_FinishedIterHeap`, in which `this._finished` has an arbitrary value. The field is a ghost field of the
iterator that no program can name; it is not among the members of the class. Its only axioms are those
of every ghost field. A clause that may depend on the validity of an iterator is checked in this state,
and every other clause in the final state of the body, as before. The caller is unchanged, and nothing is
assumed except that the copy is a well-formed heap, as after every update.

Why this is enough. `Valid()` has no definition; all that is known about it is its frame, which contains
all fields of `this`. Read it as the old meaning together with `!this._finished`, let the constructor
clear the field, and let `MoveNext` set it exactly when it returns `false`. In this model:

- the frame axiom of `Valid()` holds, since the field is in the frame;
- the constructor and a `MoveNext` that returns `true` give a valid iterator, and nothing that a
  program can say in between sets the field;
- the `ensures` clauses hold when `MoveNext` returns `false`, since the body proves them for every value of
  the field, and so for `true`;
- `Valid()` is false of a finished iterator, so no verified program calls `MoveNext` on one.

This does not depend on how a clause reaches `Valid()`: directly, or through a user's predicate, a
function value, a two-state function, an alias of `this`, or `unchanged` of a set that contains `this`.
The assumption that a clause may still use is what holds in the old state, such as `old(Valid())`, which is true.

A clause is checked in the final state only if its value cannot depend on the field, so that it has the
same value for every value of the field. `MayDependOnIteratorValidity` decides this conservatively. The
clause, and the bodies of all functions that it uses directly or indirectly, must not use a function that
has no body and reads the heap (`Valid()` is one), apply a function value, or use `unchanged`. Everything
else in a clause reads fields that a program can name. The bodies are used even if they are opaque or not
exported, since they determine the value of the function in any case. Without this distinction, true clauses such as `ensures n.Valid()` for a linked data structure `n` failed: the verifier
can't tell that the iterator is not in `n.Repr`, so the frame axiom doesn't relate the two states.

What it costs: a clause that does depend on such a function, for example `ensures j.Valid()` for another
iterator `j`, needs the frame axiom of the function, so the verifier must know that `this` is not in its
`reads` clause.

`Valid` as a function value had the type `() -> bool` where the iterator was not yet resolved, since its
`reads` clause is only filled in after that. Under the legacy resolver, and in
`--consistent-obligation-checks`, the value was then assumed to read nothing, which proves `false`.
`FunctionValueMayRead` gives it the type `() ~> bool` (issue 1097, `github-issue-1097.dfy`).

The hidden `--legacy-finished-iterator-validity` option restores the old output.
`github-issue-1092.dfy` has the programs that must fail, `github-issue-1092-positive.dfy` those that must
verify, `github-issue-1092-consistent.dfy` the check by assertions, and `github-issue-1092-legacy.dfy` tests
the option.

## Statements in lambda expressions and quantifiers (issues 885, 890 and 891)

`Substituter` replaces the bound variables of a lambda expression or a quantifier before the
body is checked. In the statements of the body (in `by` proofs and `calc` hints):

- An `opaque` block became an ordinary block, so its `ensures` and `modifies` clauses were not
  checked, and its body was visible after it (885).
- A `for` loop was replaced by an empty statement, so neither its body nor its invariants were
  checked and its effects were lost (890). For a loop without a body, the variables that it may
  change were lost.
- `:-`, `break` and `continue` crashed (891).
- The attributes of the cases of an alternative statement were lost, and those of the cases of a
  `match` statement were not substituted.

All these are now substituted. More is checked, and nothing new is assumed except the
clauses of opaque blocks and loops, as elsewhere. The hidden `--legacy-statement-substitution`
option restores the old rules for opaque blocks and loops; the resolver records it in the
statement, since a substituter has no options. `github-issue-885.dfy` has the programs and
controls, and `github-issue-885-legacy.dfy` tests the option. A new kind of statement needs a case
in `Substituter.SubstStmt`: the case for `LabeledStatement` accepts every subclass.

## Updates of an iterator's own objects (issue 889)

`MoveNext` modifies the iterator, `_modifies`, and the value that `_new` has when `MoveNext` is
called. The modifies frame of the iterator's body allows every object allocated since the start of
the iterator, so a body could remove an object from `_new`, yield, and then update it. The caller
would still know the old value.

Let H be the heap when `MoveNext` was called (`$_OldIterHeap`: the heap after the havoc at the last
`yield` or, before the first one, at the start of the body). There are two more checks in a body.

- `CheckIteratorWrite(s)`: an object that is updated was allocated at the start of the iterator (so
  the old check decides), or is in the current `_new`, or was not allocated in H.
- `CheckIteratorNewSetGrowth`: no object that was allocated in H gets into `_new`. An assignment
  could already only shrink `_new`; the same check is now made for `_new := *` in a `forall`
  statement. The new check is for calls and for `modify` statements without a body.

By the second check, an object that is in the current `_new` and was allocated in H was in `_new` in
H, so the first check is enough. No fact about H is needed at the head of a loop that yields, where
none is known. Between calls, the caller cannot change `_new`, since `Valid()` reads it. Every
update is checked where it is made, so the `modifies` clauses of loops and blocks need no check of
their own. Both checks are repeated in a refining module, since a refinement may add an assignment
to `_new` before inherited code.

Two facts are assumed so that most iterators still verify without new annotations:

- `this !in _modifies`: the constructor evaluates the clause before it allocates the iterator, and
  the resolver does not allow `this` in it.
- `_new` only grows, by newly allocated objects, in a loop in which nothing may update `_new` in
  another way (`MayUpdateNewSet`). An opaque block with `modifies this` hides whether it does so,
  and needs an `ensures` clause such as `d in _new`. A new kind of statement that can change the
  heap needs a case there. Without this, every loop without a `modifies` clause would need an
  invariant such as `d in _new`.

The hidden `--legacy-iterator-new-set` option restores the old rule and drops these facts.
`github-issue-889.dfy` has the programs that must fail, `github-issue-889-positive.dfy` those that
must verify, and `github-issue-889-legacy.dfy` tests the option.

## The index of a multiset selection (issue 895)

The verifier checked the index of `s[e]` for a sequence and of `m[e]` for a map, but not for a
multiset, since every element has a multiplicity. The index was not checked for well-formedness
either, so `e` could call the enclosing function without a termination check:

```dafny
function F(x: int): (r: nat) ensures false { multiset{1}[F(x)] }
```

Preconditions, division by zero, `reads` clauses and assertions in `e` were not checked either.
The index is now checked like any other subexpression. This only adds assertions; there are no
new axioms, and the value of `m[e]` is unchanged. Both operands of an update `m[e := n]` were
checked before. The hidden `--legacy-unchecked-multiset-index` option restores the old rule.

`github-issue-895.dfy` has a program for each kind of check and for each place where
a selection can occur, `Inputs/github-issue-895-positive.dfy` has accepted uses, and
`Inputs/github-issue-895-legacy.dfy` tests the option.

## `decreases to` over unknown types (issue 913)

A termination check may treat values of a type parameter as unordered, since that only makes the
check harder to pass. `a decreases to b` was translated in the same way, but it can be negated:

```dafny
ghost predicate P<T>(a: T, b: T) { a decreases to b }
lemma L<T>(a: T, b: T) ensures !P(a, b) {}
lemma False() ensures false { L<int>(2, 1); assert P<int>(2, 1); }
```

The same holds for abstract types that a module refines, opaquely exported types, two different type
parameters, a type parameter against a known type (these were "incompatible", hence false), and one
trait that is not a reference type with different type arguments. In an expression, such a pair is
now compared by two uninterpreted functions of the types and the values (`UndeterminedComponent` in
`BoogieGenerator.Decreases.cs`), and the comparison goes on to the next component. There are no
axioms about the functions. The two facts that are emitted, that a value does not decrease to itself
and that it nonincreases to itself, hold for every order; docs/dev/decreases-order.md has the
argument. This only removes facts. Termination checks call `ConsistentDecreasesCheck` without
`expressionForm` and are unchanged. A new kind of type whose order is not known in every scope needs
a case in `HasUndeterminedDecreasesOrder`.

The hidden `--legacy-opaque-decreases-to` option restores the old rule. `github-issue-913.dfy` and
`github-issue-913-traits.dfy` have the programs that must fail, `github-issue-913-positive.dfy` those
that must verify, and `github-issue-913-legacy.dfy` tests the option.

## The arrow type of a two-state function's value (issue 914)

A function without `requires` and `reads` clauses has a total arrow type as a value, and a total arrow
can be applied to every argument without a check. A two-state function also requires that each parameter
that is not `new` is allocated in the previous state, which the clauses do not show, so applying its
value to a new object proved `false`. `ModuleResolver.FunctionValueMayHavePrecondition` now decides for
both resolvers whether the value is partial. It is, if such a parameter's type may show references.
The receiver needs no rule, since selecting an instance two-state function checks it.

The value's precondition is stated for a current heap that succeeds the previous one. Where the two are
the same, as at the start of a method, this needs the reflexivity of heap succession, which is given
only with `--additional-axioms` (issue 94). So an application of such a value there, which used to be
accepted without a check, now needs that option (`github-issue-914-axioms.dfy`) or a direct call.

The hidden `--legacy-total-function-values` option restores the old rule. A new precondition that a
function's clauses do not show must be added to `FunctionValueMayHavePrecondition`. The tests are
`github-issue-914.dfy`, `github-issue-914-positive.dfy` and `github-issue-914-legacy.dfy`.

`{:autoReq}` adds `requires` clauses in `PostResolveIntermediate`, after the arrow types were chosen, with
the same result (issue 920). The value of a function to which the attribute applies is partial for the
same function and option. Whether a clause is added is not known then, so the verifier decides whether
the value is total. The tests are `github-issue-920.dfy`, `-positive` and `-legacy`.

## Inherited code after added statements (issue 902)

A refining module assumes the inherited assertions and postconditions. That is right only if the
statements that it adds leave alone everything that the inherited code depends on.
`CheckIsOkayNewStatement` in `RefinementTransformer.cs` rejects some statements that do not.
`MayChangeInheritedState` in `BoogieGenerator.RefinementState.cs` lists the others. If an added
statement (one whose origin is not inherited) is on that list, or if it assigns to an added field that
the inherited code may observe, `RefinementChangesState` has the whole body checked again, as for a
member that became raw (`MustReverifyInheritedCode`), with its postconditions and `yield ensures`
clauses. This holds for an inherited body without statements too, if there is an inherited
postcondition.

The list of all statement classes. A new class, or a new effect of an old one, needs a decision here.

| Added statement | Decision |
|---|---|
| `SkeletonStatement` without a counterpart, `YieldStmt` | rejected |
| `BreakOrContinueStmt` | rejected if it leaves the added code; otherwise it only changes the path through the added code |
| assignment (`AssignStatement`, `AssignSuchThatStmt`, `AssignOrReturnStmt`, also under `var`) to an inherited local variable, a parameter, a field that the refined module declares, or an array element | rejected, also if the refining module declares the variable or field again (issue 1045, below) |
| the same to a new local variable | harmless: inherited code cannot mention it (capture of a name is an error) |
| the same to a field of an imported class, or to `_new` | rechecked: inherited code can mention it |
| the same to a field that the refining module adds | rechecked only if the inherited code may observe the field, see below |
| `CallStmt` (`:=`, `:-`, `var`) of a method with a `modifies` clause | rejected |
| `CallStmt` of another method | rechecked, since it may allocate; harmless for a lemma, unless the result goes to a field |
| `new` (`AllocateClass`, `AllocateArray`) | rechecked |
| `ReturnStmt`, also the one in `:-` (issue 1031, below) | its postconditions are checked (`ReverifyPost`); no other inherited code follows it, so its assignments to out-parameters matter only there |
| `ModifyStmt` without a body | rechecked |
| `WhileStmt`, `ForLoopStmt` without a body | rechecked: such a loop stands for any change to its `modifies` clause, and to all variables that its guard and specification mention, inherited local variables and out-parameters included |
| `AlternativeLoopStmt` | always has a body |
| `ModifyStmt`, loop, or `OpaqueBlock` with a body; `ForallStmt`, `IfStmt`, `AlternativeStmt`, `NestedMatchStmt`, `MatchStmt`, `BlockStmt`, `DividedBlockStmt`, `LabeledStatement`, `BlockByProofStmt` | no effect of their own: each statement in them is judged by itself. The verifier may forget more after such a statement than the body changes. That is not a fault: what is assumed then still holds in every execution |
| `ForallStmt` without assignments (`ensures`, or a call) | harmless: the call can only be to a lemma |
| `AssertStmt`, `CalcStmt`, `HideRevealStmt`, `PrintStmt` | harmless: no change of state |
| `AssumeStmt`, `ExpectStmt`, `:\| assume` | harmless in the same sense: they only cut off executions. The assumption itself is the user's |
| `TryRecoverStatement` | made only for the generated `Main` of `{:test}` methods |

Inherited code cannot name an added field. `MayObserveAddedFields` looks for what may depend on one all the
same: a function with a `reads` clause that has no body, or that the refining module declares or gives a body; the
application of a function value that may read the heap (also in `seq(n, f)`, `f.requires` and `f.reads`); and
`unchanged`. It follows the bodies and specifications of the functions, and the specifications of the methods, that
the inherited code calls. In an iterator, and with `--member-invariants`, the answer is always yes. A new kind of
expression that depends on more of the heap than its subexpressions show needs a case there. Without this
distinction, all refinements that superpose new state would be checked twice; `dafny1/SchorrWaite-stages.dfy` ran
out of resources in one more method.

Statements that refine an inherited one have a new origin, and the same test applies to them:

- `modify ... { S }` replaces the arbitrary change by `S`, whose statements are judged by themselves.
  `modify ...;` keeps the arbitrary change, and is rechecked though it need not be.
- `while ...` on a loop without a body, if it adds no body, is rechecked. It must be if it adds an
  invariant that mentions more variables, since the loop then may change these. If it adds a body,
  the statements in the body are judged by themselves.
- `x := E` for `x := *` or `x :| P` picks one of the values that the refined module allows.

The change only adds checks: inherited assertions are asserted instead of assumed. The hidden
`--legacy-refinement-state` option restores the old rule. `github-issue-902.dfy` (allocation and
`_new`) and `github-issue-902-state.dfy` (the rest) have the programs, and their last runs test the
option. The recorded verdicts of five older
programs change. `dafny2/MonotonicHeapstate.dfy` (18 to 19 verified), `dafny2/StoreAndRetrieve.dfy` (16 to 18),
`dafny3/CachedContainer.dfy` (29 to 31) and `dafny4/ClassRefinement.dfy` (11 to 12) have bodies that are now checked
again, and all are proved. In `dafny0/Refinement.dfy` (28 to 30, with the same 13 errors) the errors of two `assert
...;` statements are now reported at the inherited assertions (lines 122 and 131) instead of at the refining
statements (198 and 204), since the inherited assertions are themselves checked.

## The return statement in an added `:-` statement (issue 1031)

`CheckIsOkayNewStatement` marks each `return` statement that a refining module adds (`ReverifyPost`), and the
inherited postconditions are checked there. The `return` in a `:-` statement does not exist yet at that point:
resolution creates it. It was never marked, so an added `var x :- Failure;` could return a value that breaks an
inherited postcondition. `AssignOrReturnStmt` now has a `ReverifyPost` of its own, which each of the two resolvers
passes to the `return` that it creates. Cloning keeps it, so a second refinement of the body checks the
postconditions there again, as it does for `return`.

Its kind is **asserts more**: it adds checks and adds no fact or axiom. The forms `:- expect`, `:- assume` and
`:- assert` contain no `return`, and need nothing. The hidden `--legacy-refined-assign-or-return` option restores the
old rule. The regression is `git-issues/github-issue-1031.dfy`; the release note is `docs/dev/news/1031.fix`.

## Assignments to a variable that the refining module declares again (issue 1045)

A refining module cannot assign to the variables of the refined module, since the inherited code after the
assignment is not checked again. `CheckIsOkayUpdateStmt` recognized them by the origin of their declaration. But
the origin is new if the refining module declares the variable again to refine it: a local variable, to give it a value
(`var x := E;` for the inherited `var x;`, `var x := *;` or `var x :| P;`), or a field, to make it ghost. Such a
variable is now treated like the others. Local variables are found in `RefinedLocals`, where the merge of the two
declarations records them, and fields by their `RefinementBase`. A constant that gets a value cannot be assigned to
in any case, and one that becomes ghost is found like a field.

The value `E` itself is allowed, since it is checked against `P`, and so is `x := E` in place of an inherited
`x := *` or `x :| P`: these merge with an inherited statement, and are not added statements. In a second refinement
the declaration is inherited, with an inherited origin.

Its kind is **rejects more**: no obligation, fact or axiom changes. The hidden `--legacy-refined-variable-assignment`
option restores the old rule. The regression is `git-issues/github-issue-1045.dfy` with its two inputs; the release
note is `docs/dev/news/1045.fix`.

## Type arguments and ghost constraints in compiled comprehensions (issue 888)

A compiled quantifier, comprehension, forall statement or such-that enumerates candidate values and
tests at run time whether each one has the type of the bound variable. `IsTypeTestCompilable`
decides whether that test, or a compiled `is`, can be made. It looked at the constraint of the tested
type itself, and it checked that the type arguments of the tested type are determined by those
of the type of the candidates. It did not check that they are the ones so determined. No target language can
tell a `set<nat>` from a `set<int>`, so no test was made, and the value of a compiled expression
could contradict what the verifier proves:

```dafny
method M(s: set<int>) requires s == {-1} {
  var b := exists x: set<nat> :: x == s;  // "false" for the verifier, "true" at run time
}
```

This does not depend on the constraint being ghost, nor on where the comprehension is. There are two parts.

- `IsTypeTestCompilable` moves the tested type up to the parent type that the candidates have, and now
  requires that the type arguments make the type of the candidates a subtype of the result.
- The bounds `x == E` and `x <= E` were taken to enumerate values of the parent type of the type of `x`.
  For `x: set<nat>`, that is `set<nat>` itself. They now also consider the type of `E`.
  This also rejects `exists x: Cell<nat> :: x == o` for a generic class `Cell` and an `o` of type `object`,
  which was true at run time for a `Cell<int>`. A bound `x in S` already was rejected in this case.
  `IteratorResolution.dfy` had a compiled forall statement of this form, and now uses another bound there.

A bound may still be used if the type arguments can be tested element by element (issue 931).
`NestedConstraintTest` makes that test, as an ordinary resolved expression, if the two types differ just by
subset types with compilable constraints inside finite sets, multisets, sequences, maps, and tuples. For
`x: set<Pos>`, where `Pos` is `x: int | x > 0`, it is `forall e: int :: e in x ==> e > 0`. `BoundedPool.IsCompilable`
asks whether the test exists, and `MaybeInjectSubsetConstraint` emits it, before the constraint of the
type of the bound variable itself, which may rely on it. There is no such test for `is`, for type arguments of
other datatypes (they can be recursive), classes, traits, and newtypes, for arrow types, for infinite collections,
or for a non-null type inside a collection: `seq<C>` is not reachable from `seq<C?>`.

A comprehension that fails both checks is an error if it is compiled, and has no restriction in ghost code. A
such-that is rejected by the compiler, as for other such-thats without usable bounds.

The issue asked whether the check of ghost constraints in `SubsetConstraintGhostChecker`, which does not
visit the members of classes, traits and iterators, is needed there. It is not, by a case split on the
bound of a variable whose own type has a ghost constraint:

- a collection: if its elements have the type of the variable, there is nothing to test. Otherwise
  `IsTypeTestCompilable` finds the ghost constraint, and the comprehension is rejected;
- an integer range, `x == E`, `x <= E` for sets, all values of `bool`, `char` or a datatype: the test starts
  from the parent type, so the ghost constraint is found, and the comprehension is rejected;
- the other bounds cannot be enumerated, and are rejected in compiled code.

This check is made for every compiled comprehension, wherever it is. So, for module-level members, the
error was a false alarm if the elements of a collection already have the type, and it is no longer
reported there. This removes an error from `GeneralNewtypeResolution.dfy`. For such a bound the code
generator called the run-time test of the constraint, which does not exist for a ghost constraint
(the C# code did not compile); it no longer does.

The hidden `--legacy-unchecked-type-arguments` option restores the old rule for type arguments.
`github-issue-888.dfy`, `github-issue-888-is.dfy`, `github-issue-888-extended-newtypes.dfy` and
`github-issue-888-such-that.dfy` have the programs that must be rejected, `github-issue-888-positive.dfy` those that must compile, with their output, and
`github-issue-888-legacy.dfy` tests the option. `github-issue-931.dfy` runs programs that need the element tests.

## Newtype values as trait values (issue 825)

Under `--general-traits=full` a newtype can extend a trait. The verifier represented a trait value made
from a newtype value by the box of its base value, so `5 as Pos` and `5 as Any` were one trait value.
The override axioms of both newtypes applied to it, and proved `false` if the overrides disagreed:

```dafny
trait Tr { function f(): int }
newtype Pos extends Tr = x: int | x > 0 witness 1 { function f(): int { 1 } }
newtype Any extends Tr = int { function f(): int { 2 } }
```

Now the box of a value of a newtype that extends a trait is `$NewtypeBox(tag of the newtype, box of the
base value)`. Every box that holds such a value has this form: trait values, values of type parameters,
heap locations, and elements of collections. The verifier now agrees with compiled code, in which
`5 as Pos as Tr` is a `Pos` and not an `Any`. The two trait values are therefore different. (Compiled code
cannot compare trait values with `==`, which is ghost.)

New axioms, declared only in a program that uses `$NewtypeBox`: its two projections, the rank of such a
box, which is that of the base value's box, and `$Unbox(bx) == $Unbox($NewtypeBoxPayload(bx))` for datatype
values, so that the rank axioms of the prelude apply to the elements of collections. For the newtypes concerned, the
axiom `$IsBox(bx, N) ==> $Box($Unbox(bx)) == bx` is replaced by one that says `bx` is the tagged box of its
payload, and `$Is` and `$IsAlloc` are stated on the tagged box. The comment at the top of
`BoogieGenerator.NewtypeTraitBoxes.cs` has the soundness argument. Whoever adds a place that boxes or
unboxes a value must pass the type of the value (`BoxIfNecessary`, `UnboxUnlessInherentlyBoxed`,
`ConvertExpression`), and not apply `$Box` or `$Unbox` directly.

The override axioms of such a newtype without type parameters are triggered by the tagged box alone. They used
to need a term `$Is(this, N)` too, which a newtype without a constraint may lack.

A conversion from a type parameter to such a newtype now also checks that the value belongs to it.
Without `--general-traits=full`, or without a newtype that extends a trait, the translation is unchanged.
The hidden `--legacy-newtype-trait-boxes` option restores the old rule.

Under `--consistent-obligation-checks`, a conversion from a trait to such a newtype now has one check, that the
trait value was made from this newtype. It replaces the separate checks of the base type and of each part of
the constraint, so it reports one error where there could be several, without the location of the constraint.
`--legacy-boxed-newtype-obligations` now has an effect on such a conversion only together with
`--legacy-newtype-trait-boxes`.

`github-issue-825.dfy` has the programs that must fail, with a vacuity control for each kind of newtype,
`github-issue-825-datatypes.dfy` has newtypes that are based on a datatype,
`github-issue-825-dispatch.dfy` has the uses that must verify, and compares them with a compiled run,
`github-issue-825-obligations.dfy` has the uses that need `--member-invariants`, with and without
`--consistent-obligation-checks`, and `github-issue-825-triggers.dfy` checks the shape of two triggers.

## Types that depend on themselves through a type argument (issue 1015)

The constraint and the witness of a subset type or newtype must not depend on the type
itself, since the values of the type are known only after both are. The resolver
enforces this with the call graph: a cycle through such a type is an error. The call
graph has an edge for each type that is written for a variable, but it had none for a
type that instantiates a generic declaration:

```dafny
type S = x: int | x > 5 && x < 5 ghost witness W()

ghost function W(): int
  ensures W() > 5 && W() < 5
{ NonEmpty<S>(); 0 }

lemma NonEmpty<X(00)>()
  ensures exists x: X :: Id(x) == x
{ var x: X :| true; assert Id(x) == x; }

function Id<X>(x: X): X { x }

lemma Bad() ensures false { var s: S :| true; }
```

`S` is empty, and the proof of `W` uses that `S` has a value, which is what `W` is there
to show. A function call and a selected member (which includes the callee of a method
call) now give an edge for each of their type arguments, and inferred types are followed
to the types they stand for. A program is newly rejected only if the constraint or
witness of a type reaches that type in this way. The hidden
`--legacy-type-argument-dependencies` option restores the old call graph. The type
arguments of a datatype value give no edge: the construction uses no other value of
those types.

## Selective checking in the audit (issue 1016)

`{:selective_checking}` assumes every assertion that no `{:start_checking_here}`
reaches, so a lemma with it can prove `false`. `dafny audit` did not list it, and a
library that contains it could get a modular-termination record. Both now treat it like
`{:verify false}`. `dafny verify` still gives no warning for `{:selective_checking}`, nor for
`{:verify false}` on a constant, a type or an iterator.

## Members that a newtype inherits from its base newtype (issue 991)

Under `--general-traits=full`, `QQ` inherits the members of `Q` here, also as its implementations of the
members of `Tr`:

```dafny
trait Tr { lemma L() ensures this is Q }
newtype Q extends Tr = x: int | 0 <= x < 100 { lemma L() {} }
newtype QQ extends Tr = q: Q | q < 50
```

The override check of `Q.L` is about trait values made from a `Q`. The trait value of a `QQ` is another value
(issue 825), for which `this is Q` is false. No check was made for it, so `(a as Tr).L()` proved `false` for an `a`
of type `QQ`. This held for every kind of member and every clause: `requires`, `ensures`, `reads`, `modifies`,
`decreases`, and the bounds of `--modular-termination`.

- **The inherited members.** `ComputeInheritedNewtypeOverrides` records, for each newtype, the pairs of an
  inherited member and the member of a parent trait that it implements. For each pair,
  `BoogieGenerator.InheritedNewtypeOverrides.cs` makes the member that `QQ` would declare to call the inherited
  one: its specification is that of `Q.L` for the receiver `this as Q`. The existing override check is then made
  for that member, and reported at `QQ`. A check per pair is needed: `Q` may be in another module, which knows
  nothing of `QQ`.
- **Type tests of `this`.** The override check of a declared member translated the trait's `this` as the value of
  the newtype, so `lemma L() ensures this is QQ` in `Tr` was accepted for `Q.L`, although a `Q` is not a `QQ` as a
  trait value. The next section has the fix, which is not specific to override checks.
- **Two new errors in the resolver**, where the check cannot be stated: `QQ` gives other type arguments to the
  trait than `Q` does, so that the inherited member does not have the type of the trait member; or one of the two
  members is not visible in the module of `QQ`.
- **Refinement.** A refining module makes the check for its copy of `QQ` if it changes either member, as for
  declared members (issue 404), and `--legacy-elided-override-checks` turns that off here too.

`{:verify false}` on `QQ` suppresses the check, and on `Q.L` it does not. A derived newtype cannot redeclare an
inherited member, so a program that is now rejected must change the contract, or not let `QQ` extend the trait.

That `Tr.F` applied to a `QQ` is `Q.F` was not known, which is only incomplete. The axiom that says so is emitted under
`--additional-axioms` (`docs/dev/additional-axioms.md`).

Its kind is **asserts more**: it adds checks and strengthens the declared members' checks. Without
`--additional-axioms`, the only new assumption is inside the added checks of functions: the result is that of the
inherited function on the same value, as the check of a declared function assumes for its own result. The hidden `--legacy-newtype-override-checks` restores the old rule.
`github-issue-991.dfy` has a program per clause and per shape of declaration, and its inputs have the positive
controls, the resolver errors, refinement, the bounds, and the axiom with its vacuity controls. The release note is
`docs/dev/news/991.fix`.

## The `this` of a trait member, for a receiver of a newtype (issue 1013)

Where the verifier or the resolver uses the body or the contract of a member at a call, `Substituter` puts the receiver
in place of `this`. For `qq.IsQ()`, with `predicate IsQ() { this is Q }` in `Tr` and `qq` of type `QQ`, that gave
`qq is Q`, a test of the representation that `Q` and `QQ` share. It is true, but `(qq as Tr) is Q` is false (issue 825).
The call itself was translated with the trait value, so `assert qq.IsQ()` proved `false`.

`Substituter` now replaces the `this` of a trait by `receiver as Tr` if the receiver has a newtype or a datatype as its
type. This is one rule for every use: the body of a function where an assertion is split; `requires`, `reads`, `modifies`
and `decreases` at calls; the bounds of `--modular-termination`; lemma calls in
expressions, in `forall` statements and in lemma bindings; `{:autoReq}`; default
values of parameters, also in compiled code; and the contract of the trait in an override check. Two uses keep `this`
unconverted:

- **The receiver of a member** (`this.IsQ()`). The translation of the member makes the conversion that it needs. A second
  one would change nothing but the terms.
- **A component of a decreases clause** (`decreases this`). It is compared with a component of the caller or of the
  implementation, which is a value of the newtype. A value of a newtype is ordered as its base type and a trait value by
  its rank, so a component of the one order never decreases to one of the other, and the trait value and the value it was
  made from determine each other. Equality of the values is thus what matters, and it is the same in both. A `this`
  inside a component (`decreases if this is Q then 0 else 1`) is converted.

A datatype needs the conversion only for a newtype that is based on it (`--extended-newtype-bases`), as for any base type;
two datatypes have different values. A receiver whose type is a trait is a trait value already. Without
`--general-traits=full` no newtype extends a trait, and nothing changes.

Its kind is **asserts more**: it adds no axiom and no assumption, and replaces a test that had the wrong value. More
negative facts verify, such as `assert !qq.IsQ()`. `TraitDecl.ValuesRecordNewtype` is the switch; it is off under
`--legacy-newtype-override-checks` and under `--legacy-newtype-trait-boxes`. `github-issue-1013.dfy` has a program per use
that was accepted, and its inputs have the uses that were rejected before, the positive controls, a compiled run, datatypes,
the bounds of `--modular-termination`, and an order given with `by`. The release note is `docs/dev/news/1013.fix`.

## `this as C` for a receiver that is not a trait value (issue 1036)

The contract of a trait member is checked against that of the override, and used at calls, for a receiver whose type may be
a datatype or a class, not the trait. In `this as C` the receiver was then translated as a value of the datatype where
Boogie expects a box, and Boogie rejected the program; likewise `this as D` for a class. `ConvertExpression` now boxes such
a receiver first. Only casts between a class and a datatype, or between two datatypes, are affected, which the resolver
accepts only through a trait, so no program that was translated before gets other verification conditions.
`github-issue-1036-overrides.dfy` has each clause of functions, methods and two-state members, with overrides that must
still be rejected.

## Datatypes whose value depends on itself (issue 1036)

`ModuleResolver.ComputeGroundingCtor` finds a constructor whose parameters all have values. It took every type that has a
witness or promises a value, such as `type S<X(00)> = s: seq<X> | |s| == 1 ghost witness Get<X>()`, to have one. But `S<D>`
has one only if `D` does, so for `datatype D = A(s: S<D>)` the answer was circular: `D` was nonempty, and
`var d: D :| true` with a lemma that descends into `d` proved `false`. If `S` is opaque where `D` is declared, a module
that knows its definition followed the grounding constructor without end, and overflowed the stack.

`CheckGroundingCtors` now looks again, and asks a value of each type argument whose type parameter is declared `(0)` or
`(00)`. A datatype keeps its grounding constructor, and so its default value, unless that depends on the datatype itself.
Then another constructor is used if there is one; otherwise the datatype may be empty, and the declaration is an error, since
`S` needs a nonempty argument. `Type.GetAutoInit` answers in the same way, and ends for every datatype. Codatatypes are
unchanged. Its kind is **asserts more**. The hidden `--legacy-circular-inhabitants` option restores the old rule for
comparison and migration. The regression is `git-issues/github-issue-1036.dfy`; the release note is
`docs/dev/news/1036.fix`.


## Members whose types are opaque where they are declared ([issue 1047](https://github.com/erniecohen/dafny/issues/1047))

The refreshed resolver computes the pre-type of a field, a formal parameter, the variable of a subset type and the base
of a newtype once, in the scope of the declaration.  Where that scope sees `M.T` only as an opaque type, the pre-type
names the opaque type, and a module that sees the definition of `M.T` could not use a `d.x` of type `M.T<int>` as an
`int`.  The type itself (`Type`) has no such problem, since it is expanded in the scope of its use.  So where the current
scope reveals a synonym that a stored pre-type names as opaque, `PreTypeInScope` computes the pre-type from the type
again.  The uses of a stored pre-type of another declaration go through it: member selection, function values, actual
arguments, out-parameters of calls and of `:-`, lemma bindings, constructor patterns, subset types and the bases of
newtypes.  The exceptions only feed constraints, which expand revealed synonyms themselves: the pre-type of an omitted
default argument, and the type arguments that `GetTypeArgumentsForSuperType` takes from the base of a newtype.  In a scope
that does not reveal the definition nothing changes, and its programs are still rejected.

It is a **false-rejection fix** of the refreshed resolver, on by default as for issue 47: it accepts more programs, which
the legacy resolver accepts, and adds no fact or axiom.  The regressions are `git-issues/github-issue-1047.dfy`, `1047a`
(negative controls) and `1047b` (newtypes and lemma bindings, also compiled); the release note is `docs/dev/news/1047.fix`.


## Distinct left-hand sides of `:-` in a copied statement (issue 1067)

`x, y :- E;` assigns to a temporary variable and to `y`, and then to `x`. So the first left-hand side is not in the
list that is checked for duplicates, and the call or update has it in `OriginalInitialLhs` instead. The field was lost
in a copy of the statement, such as the body of a case of a match statement or a statement in an expression whose
variables are substituted. And for an update (`x, x :- r, 2;`) the check got the unresolved expression, which never
matched. Both are now fixed: `Cloner` and `Substituter` keep the field, and the check uses the resolved expression.

The order of the assignments is the same in the proof and in compiled code, so no wrong result was accepted, only a
statement that the language rejects. The kind is **asserts more**: there are only new distinctness assertions, for the
copied statements and for updates. The hidden `--legacy-unchecked-duplicate-lhs` option leaves them out again. The
regression is `github-issue-1067-duplicate-lhs.dfy`; the release note is `docs/dev/news/1067-duplicate-lhs.fix`.

## Nonlinear arithmetic after a module that disables it (issue 1067)

`@DisableNonlinearArithmetic` sets `smt.arith.nl` to `false` for the implementations of a module. A solver process keeps
an option until it is set again, also after `(reset)`, so an implementation of another module that the same process
verified later had no nonlinear arithmetic either. With `--cores 1` that was every later module.

The other implementations now set the option to its value for the run (`MustRestoreNonlinearArithmetic`), but only if a
module that is verified in the same program disables it. So the solver's input for every other program is unchanged. As
the translation of a module then depends on the other modules, the answer is part of the key of the translation cache.

No obligation, fact or axiom changes. The solver can prove more in the affected modules, and what it proves no longer
depends on the order and the number of the solver processes, so there is no option for the old rule. The regression is
`github-issue-1067-nonlinear-arithmetic.dfy`; the release note is `docs/dev/news/1067-nonlinear-arithmetic.fix`.

## Allocated values for `:|` with several variables (issue 1077)

The check of `var x, c :| P;` asserts a disjunction. Each disjunct guesses values for some of the variables and quantifies
over the others, which must be allocated unless their bounds make that unnecessary. The list that says which variables
need no such condition has an entry for each variable of the statement, but it was indexed by the position among the
quantified ones. So with a guess for `x`, the variable `c` got the entry of `x`, and its quantifier did not require an
allocated value, although the value that is chosen is then assumed to be allocated. The entry is now looked up by variable.

No program is known that proves `false` through this. The kind is **asserts more**: a disjunct of an assertion can only get
stronger or, if an earlier variable needs the condition and the quantified one does not, lose a condition that its bounds
already imply. The hidden `--legacy-such-that-allocation` option restores the old lookup. The regression is
`github-issue-1077.dfy`, which looks at the generated Boogie program; the release note is `docs/dev/news/1077.fix`.


## Compiled ranges over constrained integer types (issue 1067)

For `forall i: u64 | i < n`, bounds discovery finds the bounds that the type gives and the one that the range gives. If
these are not both literals, then `BoundedPool.GetBest` keeps the first, so the compiled code looped over the whole type.
`CompiledIntegerRange` now computes the range for the compiler from all of the inequalities, and records it beside the
bounds that `GetBest` keeps. The verifier reads only the latter, so its output does not change, and the kind is **no
verdict changes**. A side of a range is replaced only if its bound was a constant and there is something better, or if its
bound can fail to evaluate and the conjuncts before it say when it does not, like the `10 / i` of
`forall i, j | 0 <= i < 3 && i != 0 && 0 <= j < 10 / i`, which divided by zero also for `int`. Other ranges compile as
before. Three properties are needed:

- **No value is missed.** Every bound is a conjunct of the range (or follows from two of them, for `i < j < n`), computed
  in `int`, so the `+ 1` for `x <= e` and terms moved across an inequality cannot overflow the type.
- **Evaluating a bound cannot fail.** A range is computed before the conjuncts are checked. A bound that is defined only
  where the conjuncts before it hold, like the `100 / k` of `i < k && i < 100 / k`, is evaluated only under the condition
  that some value satisfies those (`0 < k`), or it is not used if that condition cannot be written down.
- **The same values pass.** The whole range is still checked for each value, and the values keep their order, so `:|`
  picks the same value as before.

A side for which none of this gives a bound keeps the range of the type: for example `i` in `i < k * k` if `k: int` is
enumerated later, or `x < low || high < x`.

`ConstantFolder` now folds `s[i]` of a string only for a single character. It took `s[i..j]` for `s[i]`, and crashed if
`i` was left out. No program that reached this is known without the new calls.

The regression is `github-issue-1067-native-ranges.dfy`; the release note is `docs/dev/news/1067-native-ranges.fix`.

## Bounds that are defined under a condition (issue 1078)

The verifier checks each conjunct of a range where the conjuncts to its left hold. Compiled code evaluates the bound of a
variable before it has values for the later variables, so in `set i: nat, j: Odd | j < k && i < 100 / (k - 1)` it divided by
zero for `k == 1`, where no `j` satisfies `j < k`. The same happened for a collection, as in `k < |s| && x in s[k]`, in
the constructs that test the range only for given values of all of the variables: quantifiers, `forall` statements, `:|`,
let-such-that expressions and binding guards. Set and map comprehensions test a conjunct as soon as its variables have
values, and did so also if a conjunct to its left mentions a later variable and was not tested yet.

Where evaluating a bound can fail, bounds discovery now records with it the conjuncts to its left (`BoundDefinedness`).
Compiled code first evaluates the condition that some values of the variables without values satisfy these, here
`exists j: Odd :: j < k`, and enumerates nothing if it is false. The early test of a conjunct gets the same condition. The
verifier does not read what is recorded, so the kind is **no verdict changes**. Two properties are needed:

- **No value is missed.** If the condition is false, then no values satisfy the conjuncts to the left of the bound, so none
  satisfy the range. The condition uses conjuncts to the right only to find values to try, and only such whose evaluation
  cannot fail; it may then be false where only these exclude all values, which is also right.
- **Evaluating the condition cannot fail.** It has the conjuncts in the order in which the verifier checked them, and a bound
  in it that can fail gets a condition of its own.

A bound that cannot fail, like `n + 1` or `|s|`, or that has no condition to its left, compiles as before
(`CompiledIntegerRange.CannotFail`, which now knows more expressions). No program that compiled is rejected.

A gap remains. The condition has to enumerate the later variables. If the conjuncts to the left of the bound, and those to
the right that cannot fail, give no finite set of values for one of them, as for `j` in
`j * j < n && i < 100 / n && 0 <= j < 100 / n`, then the conjuncts that mention it are left out, and evaluating the bound can
still fail. An early test of a conjunct waits in that case.

The regression is `github-issue-1078.dfy`; the release note is `docs/dev/news/1078.fix`.


## Assigned variables after an opaque block (issue 1083)

After an opaque block, the verifier forgets the values of the variables that the block may assign, and assumes the
block's `ensures` clauses, with `assigned(x)` for each assigned variable `x` that they mention. It did not forget whether
the variables were assigned. So the block's postcondition said something about the state before the block, and
`if !assigned(x) { opaque ensures x == 5 { x := 5; } assert false; }` had no error.

The definite-assignment trackers of these variables, and of the fields that a constructor assigns before `new;`, are now
forgotten together with their values. What was assigned before the block still is after it, and that is assumed, as for
a loop. For the block, the kind is **only weakens**: the old translation kept the whole value of a tracker, of which the
new assumption is one half.

There is one addition, a free loop invariant: if an opaque block in a loop assigns a field before `new;`, a field that
was assigned before the loop stays assigned. Loops already said this for local variables. It is true because no
statement makes a field unassigned. Without it, a constructor that assigns the field before the loop would be rejected,
since Boogie no longer infers it for a tracker that the block forgets.

The other statements do not need the change. A loop already forgets the trackers of what it assigns. A `by` proof, a
`calc` hint, an `assert ... by` and a `forall` proof cannot assign a variable declared outside of them.

The hidden `--legacy-opaque-block-assignment` option restores the old rule. The regression is `github-issue-1083.dfy`; the
release note is `docs/dev/news/1083.fix`.


## Calls in the constraint of a type (issue 1067)

For `type Bits = x: int32 | AtLeast81(x)`, the verifier knew `AtLeast81(b)` of a variable `b: Bits`, but not what it
means: the definition of a function can be used only for a call that is known to be allowed (`#canCall`), and that was not
known. So `assert 81 <= b;` failed until an assertion mentioned `AtLeast81(b)`. This holds for subset types and newtypes
over numbers, `bool` and bitvectors, whose constraint `GetWhereClause` writes out. With `--additional-axioms` it now adds
the `#canCall`s of the constraint. The change ports upstream pull request 6978, which does this always.

The kind is **additional axiom**, off by default. Without the option the generated Boogie program is the same. The facts
hold because the constraint is checked to be well-formed for every value of the base type; the `$Is` axioms of subset
types already contain them. The argument is in `docs/dev/additional-axioms.md`.

**With `{:termination false}` on a trait, a type whose constraint calls through the trait can be contradictory.** The
attribute turns off the check that rejects such a circular type, and a variable of the type then gives `false`. This is so
without the option too (it is the unchecked assumption of issue 211, about which Dafny warns), but the option lets the
contradiction be found without a hint, that is, without an assertion that mentions the called function. Without the
attribute the program is rejected, and `--modular-termination` rejects it also with the attribute.

The regressions are `github-issue-1067-constraint.dfy`, `github-issue-1067-constraint-newtypes.dfy` and
`github-issue-1067-constraint-termination.dfy`; the release note is `docs/dev/news/1067-constraint-can-call.feat`.


## Shared access paths between modules

`ModuleDefinition.AccessibleMembers` maps every declaration that a module reaches to the relative name by which the module
can refer to it, and to whether the declaration is revealed. Each module had its own list of `NameSegment`s for every
entry, so the names were stored again for each path of imports. An entry is now one `AccessibleMember.Step`, which all
entries of the same import share, followed by the entry of the imported module. The kind is **no verdict changes**. It
depends on the following:

- **The same path is chosen.** The first path to a declaration is kept, unless it only provides the declaration and a later
  one reveals it. `AddAccessibleMember` decides this before it allocates anything. It reports a change in the same cases as
  before, so the rounds for modules that import each other end as before.
- **A chosen path stays as it was.** Steps and entries are immutable, and a step copies the name and the number of type
  parameters. If the entry of an imported module is replaced, the importing module keeps the path that it chose.
- **Every use gets its own expressions.** Resolution changes the expressions that a path becomes part of. So `AccessPath`
  makes new `NameSegment`s and type arguments each time. Before, some of these were shared between uses and modules.

There is no shared object for the empty path, because the persistent resolution cache assigns each object of a module's
graph to one module.

The regression is `autoRevealDependencies/shared-access-paths.dfy`; the unit tests are `AccessibleMemberTests`; the release
note is `docs/dev/news/shared-access-paths.fix`.

## Elements of an array whose type is a synonym (issue 1169, upstream issue 7089)

For `a[i] := M();` the result of the call is checked against the element type of the array. That type was taken from the
type arguments of `a`'s type as it is written. For `type Same<X, Y> = array<Y>`, the first type argument of `Same<int, nat>`
is not the element type, and in the legacy resolver's types even `type Array<X> = array<X>` could lose the check. So `-1`
could be stored in an array of `nat`, which then proves `false`. A synonym without type parameters crashed Dafny.

The type is now expanded first. The kind is **asserts more**, and nothing new is assumed. The hidden
`--legacy-heap-assumptions` option restores the old rule (but not the crash), here and in the following sections about
issue 1169. The regressions are `github-issue-7089.dfy` and `github-issue-7089-legacy.dfy`.

## Labeled preconditions of two-state declarations (issue 1169, upstream issue 7163)

`reveal P;` assumes the precondition with the label `P`. The expression was translated when the declaration was entered,
with the heap written as `$Heap`. If the `reveal` is inside `old(...)`, Boogie's `old` around the whole then also applied to
that `$Heap`. So `requires P: c.x == 1` of a two-state lemma gave `old(c.x) == 1`.

The precondition is now translated with the heaps named: the current heap of the precondition is the one on entry to the
body, and its previous heap is the one that is the parameter of the two-state declaration. The same is done for two-state
functions, where only the legacy resolver allows such a `reveal`. One-state methods and lemmas were right, since
their preconditions are about the old state. The assumption is another one, which was checked at the call; there is no new
axiom. The regressions are `github-issue-7163.dfy`, `github-issue-7163-function.dfy` and `github-issue-7163-legacy.dfy`.

## Recursion through the `decreases` clause of a method or lemma (issue 1169, upstream issue 7154)

The `decreases` clause of a function is not allowed to call a function of the same strongly connected component of the call
graph. There was no such check for methods and lemmas. So a function `F` and a lemma `L` with `decreases F(x)` could each
use the other's `ensures false`: the facts about `F(x)` were available in the clause that is there to justify them.

The `decreases` clauses of methods, constructors and lemmas now get the same check. It also covers calls in the statements
of a statement expression, such as `decreases assert A by { L(x); } x`, which were not checked in functions either, and
a function's name without arguments. The clause of a `by method` is that of its function, and is not checked twice.

The change only rejects programs; it assumes nothing. The regressions are `github-issue-7154.dfy` and
`github-issue-7154-legacy.dfy`; the rule is in the section on decreases clauses of the reference manual.

## Local variables of statements in `old` (issue 1169, upstream issue 7086)

A statement in an expression, such as `old(assert A by { var (y, z) := (c, 0); } e)`, is translated with the old heap as
its heap. What such a statement assigns to local variables by way of a pattern was assumed to be allocated in that heap.
But the values are those of the current state: `c` may have been allocated since. The assumption then contradicts
that `c` was fresh.

In such a statement, these variables are now only assumed to have their types (`AllocationOfLocals` in the expression
translator). The other local variables of these statements, which are ghost, already were.

The kind is **assumes less**. The regressions are `github-issue-7086.dfy` and `github-issue-7086-legacy.dfy`.

## When the result of a function is allocated (issue 1169, upstream issue 7155)

The consequence axiom of a function says that its result is allocated in a heap `h` if the function can be called. For a
function that reads the heap, this used `F#canCall(h, args)` only, on the ground that it says everything about the
arguments. It does not say that the arguments are allocated in `h`: for `function Id(c: Cell): Cell reads {}`, the frame
axiom relates `Id(c)` in the current heap and in an earlier one, in which `c` was not allocated. So `old(allocated(c))`
held for a new `c`, which is a contradiction.

The part of the axiom about allocation now also needs that the arguments whose types can have references are
allocated in `h`, that `h` is a good heap and, for a two-state function, that `h` is the previous heap or a successor of it.
The axiom for a function that does not read the heap had these conditions.

The kind is **assumes less**. Proofs can need more resources, as allocation must be known before the axiom applies.
In the standard library, `Seq.LemmaMapDistributesOverConcat` went over its limit, and has a simpler proof now.
The regressions are `github-issue-7155.dfy` and `github-issue-7155-legacy.dfy`.

## Overrides with a weaker precondition (issue 1169, upstream issue 7083)

The override axiom says that `J.F` and its override `C.F` are equal for a receiver of class `C`, if `C.F` can be called, or if
`J.F` can be called and the receiver is a `C`. If `C.F` has a weaker precondition than `J.F`, it can be called where `J.F`
cannot. The `reads` clause of `C.F` is compared with that of `J.F` only where the precondition of `J.F` holds. So for the
other arguments `C.F` can read more, the axiom made it equal to `J.F`, and the frame axiom of `J.F` said that its
value does not change.

If `J.F` has a precondition, the axiom now needs that `J.F` can be called. Without one, every call of `C.F` is one of
`J.F` too, and the axiom is unchanged. Checking the `reads` clause under the precondition of `C.F` instead would
reject overrides that are fine for every caller.

The kind is **assumes less**. What is lost: an assertion that mentions only `c.F(x)`, for a `c: C`, gives nothing about
`(c as J).F(x)` until that is mentioned. The regressions are `github-issue-7083.dfy` and `github-issue-7083-legacy.dfy`.

## Frame axioms and preconditions (issue 1169, upstream issue 7081)

The frame axiom of a function says that its value is the same in two heaps that agree on what its `reads` clause denotes
in the first one. If the clause depends on the heap, as in `requires c.b reads if c.b then {c} else {}`, this is right only
if the precondition holds in the first heap. Where `c.b` is false, the clause is empty, and the two heaps can differ in `c.b`
and `c.x`. The axiom only asked that the function can be called in one of the two heaps, which is enough to
make two different values equal by way of a heap in which the function cannot be called.

The axiom now also needs the precondition in the first heap if a `reads` clause depends on the heap. Otherwise
the precondition is not needed, and the axiom is unchanged. This also holds for two-state functions. The
similar fault for function values (`f.reads`) was fixed before.

The kind is **assumes less**. The regressions are `github-issue-7081.dfy` and `github-issue-7081-legacy.dfy`.

## Calls in clauses that are not known to be well-formed (issue 1169, upstream issue 7058)

The verifier may use the definition of a function only for a call that is allowed. For the functions in a `reads`,
`modifies` or `decreases` clause of a callee, this was assumed when the clause was checked at a call, which is before the
precondition of the callee is checked. Likewise for a loop: for a later invariant before the earlier ones
were checked, and for the `decreases` clause before the invariants were. For a function that is defined only under its
precondition, such as `F(x) == F(x) + 1` for `x <= 0`, that is a contradiction, from which the precondition itself
was then proved. So a method with `requires 0 < x modifies G(F(x))` could be called with `0`, which proves `false`.

For a call, these assumptions are now made under the precondition of the callee. They are needed where that holds,
so nothing that verifies depends on the rest. A function without a precondition can be called for all arguments that have
the types of its parameters; `CanCallsHoldAnywhere` finds the clauses in which only such calls occur, and for those the
assumption is made as before. A call that a refining module inherits also keeps the assumption, since its precondition was
checked in the refined module.

For a loop, all earlier invariants would be the condition. That is expensive in some
proofs. So instead, each call in an invariant other than the first, or in the `decreases` clause, is assumed to be
allowed if the receiver is not null, the arguments have the types of the parameters (and, in `old`, are allocated in that state), as far as
this is not known from the types alone, and the precondition of the function holds (`WhereCallIsPossible`). This is so
everywhere, since a precondition is well-formed for all arguments of these types. If `CanCallsHoldAnywhere` finds that this
does not suffice for an expression, such as one with a `match` or a lambda, then the invariants are the condition.
Programs in which these clauses call no functions have the same Boogie output.

The kind is **assumes less**.
The regressions are `github-issue-7058.dfy`, `github-issue-7058-arguments.dfy` and `github-issue-7058-legacy.dfy`.

## Arguments and labels of two-state calls (issue 1169, upstream issue 7162)

In `F@L(c)`, the previous state of `F` is the one at `L`. Three places that replace the parameters of `F` in an
expression used the wrong state:

- A default value, as in `twostate predicate F(c: Cell, y: bool := old(allocated(c)))`, used the old state of the caller
  for `old`, `unchanged`, `fresh` and calls of two-state functions. It now uses the state at `L`.
- An argument is a value of the current state. If a default value has the parameter inside of `old`, as in
  `y: int := old(c.data + x)`, then the argument for `x` was evaluated in the old state. Such an argument, or receiver, is now
  bound to a variable outside of the default value, unless it is a literal, a variable or `this`.
- The same happened when the body of a two-state function was inlined. With `{ old(c.data == x) }` as the body of `Was`,
  `c.data := 8; assert Was(c, c.data);` verified if `c.data` was 7, and this proves `false`. Arguments that
  depend on the heap are now translated in the current state before they are put into the body.

An expression `var x :| P; E` also has the previous state among the arguments of the function that stands for it, and this
argument is now the state at the label too.

The assertions are now about the right states; there is no new axiom. The regressions are `github-issue-7162.dfy` and
`github-issue-7162-legacy.dfy`; the rule is in the section on default values of the reference manual.

## Characters of verbatim strings (issue 1169, upstream issue 7066)

With `--unicode-char`, a character outside of the basic multilingual plane is one `char`. In a verbatim string such as
`@"😀"` the verifier and the compilers took it as two characters, each half of a surrogate pair, so that
`@"😀" == "😀"` failed to verify. The two branches for verbatim strings in `Util` now keep such a pair together, as those for
other strings do. With `--unicode-char:false` the character is still two. No option restores the old behaviour.

The regressions are `github-issue-7066.dfy`, which also runs the program with each compiler, and
`github-issue-7066-utf16.dfy`.
