# Additional verifier axioms

`--additional-axioms` is the shared, default-off switch for approved added-fact
families in this fork. The legacy spelling is `/additionalAxioms:1`.
In `dfyconfig.toml`:

```toml
[options]
additional-axioms = true
```

CLI `--additional-axioms=false` overrides a project setting. The normal project
option machinery supplies the setting to editor verification. The option is a
process/project verification setting (`OptionScope.Cli`), not a change to the
language or a `.doo` semantic compatibility requirement. Record its value in
proof-cost comparisons. It is distinct from `--allow-axioms`.

## Current family: bounded integer/bitvector round trips

For each registered positive width `w`, exactly one new axiom is emitted:

```boogie
axiom (forall x: int :: { nat_from_bvW(nat_to_bvW(x)) }
  0 <= x && x < M ==> nat_from_bvW(nat_to_bvW(x)) == x);
```

Here `W` stands for the concrete width and `M` for the exact integer numeral
`2^w`. For `bv32`, `M = 4294967296`; for `bv64`,
`M = 18446744073709551616`. The binder and intermediate have native integer
and bitvector sorts. The bound is computed with arbitrary-precision integers.
Registered widths include those introduced by shift-amount optimization.
There is no new axiom for `bv0`, whose inline conversions return zero.

### Derivation and combination with existing families

Interpret a width-`w` bitvector by its unsigned binary value
`U_w(b) = sum(bit_i(b) * 2^i, i = 0 .. w-1)`. The trusted native integer
conversion `I_w(x)` has unsigned value `x mod 2^w`, the nonnegative remainder.
The existing wrapper bridge says `N_w(b) = U_w(b)`. Thus for
`0 <= x < 2^w`, `N_w(I_w(x)) = x mod 2^w = x`.
These are the [SMT-LIB unsigned conversion semantics](https://smt-lib.org/theories-FixedSizeBitVectors.shtml).
The new family is entailed by the existing bridge and native semantics.
If `T` is that trusted theory, `S` any other enabled family, and `A33` this
family, `Models(T union S union A33) = Models(T union S)`. This shows the
addition imposes no new model restriction in combination with `S`; it does not
prove consistency of the entire prelude or of `S`. The shared switch also exposes the closed literal identities derived below.
Those identities are entailed by the trusted literal definition, so the same
model argument applies with both additions enabled. Inventory this again when
adding another family; the instances of reflexivity of heap succession (#94)
and the application trigger for allocation (#95), below, do so.

The strict upper bound and lower bound are essential: the total native round
trip is zero at `2^w`, and is `2^w - 1` at `-1`. Native conversions being total
does not make either Dafny cast legal. All existing source fit, integrality,
narrowing, boxing and allocation checks remain intact.

### Trigger and compatibility

The single explicit pattern is `N_w(I_w(x))`, with the existing uninterpreted
wrapper outermost. It matches round-trip terms, including terms exposed by
equalities. It does not trigger on every integer conversion and does not
introduce a structurally deeper conversion in its body. The guard restricts the
conclusion, not matching; false/unknown guards are covered by SMT controls.
The new quantifier has stable profiling id
`additional_axioms_bv<W>_int_round_trip`, retained in SMT when profiling with
Boogie `/emitDebugInformation:1`. Existing triggers, declaration order,
pruning, optimizations and solver settings are unchanged. The option is checked
before constructing any new AST nodes. No modulo law, inverse family,
injectivity fact or arithmetic-operation axiom is added.

## Validation

The unchanged original reproducer is `git-issues/Inputs/github-issue-33-original.dfy`.
The integration driver `git-issues/github-issue-33.dfy` checks both resolvers,
widths, conversion shapes, negative fit checks and a live false-proof control.
The review workflow runs that driver with pinned Z3 5.1.0 (`%review-z3`).
A second permanent driver, `git-issues/github-issue-33-z3-4.12.1.dfy`, uses an
explicitly pinned 4.12.1 substitution, independent of future harness-default
changes. It gates the complete unchanged original, including `ShiftRightByZero`,
positive conversions, bitvector newtypes, and genuine negative controls in both
supported resolver modes at the same 200,000-RU cap. The literal follow-up also
has `github-issue-74.dfy` and structural translation tests for repeated, negative,
large and excluded arguments, independent modules, branches, and same-module
isolation from literals occurring only in another function body.
The issue validation workflow records measurements and actual Boogie/SMT inputs.
Its baseline is the green shipped build at `1d45201a027d46be24988fe0946c0bde80a702c9`.
The retained public artifacts contain per-VC results and commands.

### Solver boundary and stress limits

With the closed literal identities enabled, the complete unchanged original
passes end to end on pinned Z3 4.12.1 and 5.1.0 in both resolver modes at
200,000 RU. Before the literal follow-up (#74), the #73 encoding still exhausted
the cap on 4.12.1 for `ShiftRightByZero`. The first, module-wide prototype achieved this result but failed enabled-mode
acceptance comparisons below. The local revision exposes the identity only
through verification-context assumptions; its acceptance results must be
reviewed before removing the shipped #73 limitation. Arbitrary indirect goals
have no general proof-cost guarantee. The existing library/regression gates retain their
established configurations.

The generated scaling corpus verifies nesting through depth 64 and widths
through 1024. A single assertion batch combining 1000 distinct round trips
exhausts 20,000,000 units; this family does not guarantee linear total solver
cost. The negative guard mutations check explicit instances of the extracted
formula, while SAT witnesses give the wrapper its standard unsigned native
interpretation. Live Dafny false-proof controls separately audit actual matching.

### Literal identity diagnostic before #74

The SMT comparison replays the unchanged `ShiftRightByZero` implementation VC
in a fresh process for each variant. It preserves all solver options and the
20,000,000-RU cap; quantifier profiling and full statistics are observations.
The variants are the captured query, one ground instance of the existing
`LitInt` definition, a diagnostic conversion-only pattern, and one explicit
bounded round-trip instance for the actual input. The latter two variants are
measurement controls, not proposed production changes.

The [complete replay artifacts](https://github.com/erniecohen/dafny/actions/runs/37087827539)
contain input checksums, solver versions/checksums, raw stdout/stderr, complete
statistics, and per-query quantifier inventories/profiles. Both solvers replay
identical query bytes for each variant. Reported resource counts include setup
units beyond the check's cap; 4.12.1 returns `unknown` with reason `canceled` at
that cap, without a process cancellation or wall-time safety timeout.

| Query variant | 4.12.1 result / RU | 5.1.0 result / RU | Instantiations (4.12.1 / 5.1.0) |
| --- | --- | --- | --- |
| Unchanged | unknown / 20,002,972 | unsat / 21,983 | 137,612 / 74 |
| Ground `LitInt(0) == 0` | unsat / 6,657 | unsat / 6,657 | 3 / 3 |
| Conversion-only pattern (diagnostic) | unknown / 20,002,972 | unsat / 20,415 | 7 / 7 |
| Ground bounded round-trip instance | unknown / 20,002,987 | unsat / 20,430 | 5 / 5 |

Every query emits four profile records. Their instance counts sum exactly to
its `quant-instantiations` statistic. Of the captured query's 17 quantified
formulas, others have no nonzero profile record (they may have been removed by
preprocessing). The unchanged older query records 137,609 round-trip instances,
versus 41 on 5.1.0; the ground literal identity reduces that family to one on
both solvers. The other records are the function definition, existing literal
identity, and native wrapper bridge. The ground identity has three instances
total and one literal-identity checker-satisfied record. The profile fields and
exit-time emission follow [Z3's profiling implementation](https://github.com/Z3Prover/z3/blob/z3-4.12.1/src/smt/smt_quantifier.cpp#L153-L180).
The broader pattern and ground round-trip reduce instantiation counts but do
not repair the older solver's resource exhaustion.

The relevant definition is already in `DafnyPrelude.bpl`:

```boogie
function {:identity} LitInt(x: int): int { x }
```

A closed instance `LitInt(n) == n` adds no semantic assumption: substitute the
integer numeral `n` in this definition. Retaining the marker preserves the
existing literal-sensitive function encoding. The zero instance can expose the
zero shift amount and the numeric lower bound before expensive bitvector search.
The comparison demonstrates a performance effect; instantiation counts alone
do not establish the solver's internal ordering of simplification and search.

### Closed native integer literal identities (#74)

The translator inspects native function-call actuals after boxing adaptation.
Only an argument exactly `LitInt(n)`, with `n` a concrete native integer numeral,
qualifies. The original argument and all checks remain intact.

`CanCallAssumptionForVerification` augments an existing local can-call assumption
with these closed identities. The original `CanCallAssumption` is retained for
shared function-definition, consequence, let and type axioms. A collector visits
only the local source expression, including its nested expressions; it does not
visit the body of a called function. Function-call well-formedness checking also
inserts identities for the final native actuals in that implementation's local
statement builder, excluding receivers and implicit arguments.

Each emitted assumption owns its numerically sorted arbitrary-precision set.
Repeated values in that assumption are deduplicated. There is no inventory or
suppression across modules, declarations, branches or other verification
contexts: an identity emitted in one context may be absent from another. No
top-level literal identity axioms or pruning dependencies are added.

The shared option guards both collection and insertion before constructing new
identity nodes. With the option off, the existing can-call expression is returned
without collecting numerals or emitting extra commands. These are substitutions
in the trusted `LitInt` definition, not a new quantified family. Symbolic, real
and boxed arguments are excluded. Markers, the bounded round-trip formula and
composite trigger, the native bridge, pruning and solver settings are preserved.
The actual cost need not match the edited-query replay's 6,657 RU.

The issue-74 validation workflow compares the merged baseline and candidate with
the option off and on, records per-batch costs, saves actual SMT, and verifies
literal-heavy non-bitvector code. Its expected failing negative/vacuity probes
are recorded separately from the required regression gate.

### Rejected module-wide prototype

The module-wide literal implementation was rejected for merge. Its
[paired suite comparison](https://github.com/erniecohen/dafny/actions/runs/37095952540)
against merged #73 covers 1,081 programs and 7,499 proof batches. Option-off
verdicts and controlled resource counts have no differences. With the option on,
three previously valid batches exhaust the existing 16,000,000-RU cap:

| Batch | Merged #73, option on (RU) | Module-wide identities (RU) | Result |
| --- | --- | --- | --- |
| `SnapshotableTrees`, `Iterator.Push` batch 13 | 5,226,959 | 16,037,767 | out of resource |
| `Lucas-up`, `INDUCTION_EVEN_ODD` | 1,302,475 | 16,014,820 | out of resource |
| `Ackermann`, `Am` | 36,339 | 16,025,284 | out of resource |

Counters include setup work beyond the cap. Seven programs have substantial
cost increases (eight batches exceed both twice the baseline cost and a
100,000-RU increase). Three batches improve: one formerly out-of-resource
function-specification proof and two true `Gauss` assertions whose literal
encoding formerly failed to unfold the recursive function. This is not an
option-on acceptance pass, despite the probe workflow recording expected
failures and exiting zero. The required option-off CI and permanent source
regressions pass separately.

[Isolated actual-query diagnostics](https://github.com/erniecohen/dafny/actions/runs/37097153001)
keep the source, solver settings and cap unchanged. Removing only the collected
closed identities from the candidate SMT restores all three failing proofs.
All 45 selected correctness-query profiles account for their complete
`quant-instantiations` statistics. `Am` returns from 36,165 instances to the
baseline's 232; the failing `Push` query returns from 48,063 to 22,329. The
filtered fresh-process Lucas query returns from 271,403 to 18,654 instances and
1,159,912 RU (its full-program baseline above has a different cost). These
removals are causal diagnostics, not a production repair or end-to-end evidence
for a different implementation.

The same comparison verifies 2,190 source-library declarations per solver
using the library's existing limits, including its larger declaration-specific
limits. All 92 complete module translations are byte-identical in the two
option-off builds and with explicit CLI false. Option-off library verdicts have
no differences. Default-order resource counts vary in 239 declarations on
4.12.1 and 67 on 5.1.0; unchanged-build repeats vary in 238/19 and 46/41,
respectively. This is consistent with the pre-existing declaration-order
variation in [#30](https://github.com/erniecohen/dafny/issues/30), rather than a
controlled resource-equality result for those default-order runs. The controlled
suite and focused SMT comparisons above have exact resource equality.

The option-on library comparison also fails acceptance: two previously correct
declarations regress on 4.12.1 (`DivMod.LemmaHoistOverDenominator` and
`Power2.Lemma2To64`), and four regress on 5.1.0
(`DivMod.LemmaMultiplyDivideLe`, `BulkActions.ToBatchedProducer`,
`JSON.ConcreteSyntax.SpecProperties.ConcatBytes_Linear`, and
`JSON.ZeroCopy.Deserializer.Sequences.Elements`). `Lemma2To64` becomes a proof
error; the others exhaust their existing limits. These are observed paired
library differences, without the causal removal diagnostics performed for the
three suite failures. Improvements elsewhere do not make this comparison pass.

Ordinary pruning retains a closed `LitInt(n) == n` whenever `LitInt` is relevant:
the axiom's expression itself produces that dependency. Attaching it to another
function's definitions would not remove the incoming `LitInt` dependency. The
module-wide identities can therefore reach proofs with no eligible literal call
of their own. The [review decision](https://github.com/erniecohen/dafny/pull/76#issuecomment-5966298566)
authorized the local revision described above, while requiring new focused and
complete comparisons and merge review. It explicitly prohibits adding identities
to shared quantified can-call axioms. No quantified family, trigger, pruning
algorithm, solver setting or resource limit is changed by the revision.

### Local revision validation

[Focused end-to-end validation](https://github.com/erniecohen/dafny/actions/runs/37103804760)
uses the actual local implementation and checksum-pinned Z3 4.12.1 and 5.1.0.
The unchanged original verifies all 17 batches in both resolver modes at the
existing 200,000-RU cap. `ShiftRightByZero` correctness uses 6,654 RU and its
well-formedness query uses 4,413 RU in each combination. Positive conversions
and literal-heavy non-bitvector code pass; the conversion negative controls
retain 11 errors and the native literal/precondition/vacuity controls retain
three errors. Same-module isolation verifies five batches on each solver/mode.

Four permanent structural tests check both resolver modes and flag settings.
They reject closed identities anywhere in shared quantified axioms, check
ordered per-assumption deduplication, and check that other-body literals do not
enter unrelated declarations. The actual-SMT audit inspects every captured
original/isolation query: zero is available in the original; no `777` identity
from the other function body propagates; no top-level closed identity assertion
is present. Debug-free normalized logs omit VC names, so the audit does not
invent an ordinal-to-declaration mapping. Named declarations are checked by
the structural tests separately.

All three known suite failures recover their exact merged-baseline resource
counts in the focused whole-program comparisons:

| Correctness batch | 4.12.1 baseline and local (RU) | 5.1.0 baseline and local (RU) |
| --- | --- | --- |
| `Iterator.Push` batch 13 | 191,298 | 5,226,959 |
| `INDUCTION_EVEN_ODD` | 765,192 | 1,302,475 |
| `Am` | 36,503 | 36,339 |

The six library regression filters have no new incorrect/out-of-resource
outcomes on either solver under their existing project limits. This does not
claim that every filtered baseline declaration is correct: e.g. 5.1.0's existing
`LemmaHoistOverDenominator` exhaustion remains on both builds, while
`Lemma2To64` improves from exhaustion to a proved result with the local facts.

The [complete paired suite comparison](https://github.com/erniecohen/dafny/actions/runs/37104365416)
checks 1,081 programs and 7,499 batches on Z3 5.1.0. Option-off verdicts and
controlled counts are identical. There are no enabled verdict regressions or
improvements. One program retains two substantial enabled cost increases,
which both finish within the unchanged 16,000,000-RU cap:

| `MinimumWindowMax` correctness batch | Merged #73, option on (RU) | Local identities (RU) |
| --- | --- | --- |
| 116 | 2,257,780 | 5,387,699 |
| 133 | 2,911,555 | 9,776,756 |

[Required scratch CI](https://github.com/erniecohen/dafny/actions/runs/37104086114)
passes the regression harness, resolver matrix, suite verdict gate and both
source-library verdict gates. The [completed paired library comparison](https://github.com/erniecohen/dafny/actions/runs/37104365416)
checks 2,190 declarations on each solver at the existing project and declaration
limits. Neither solver has a new enabled verdict failure. On 4.12.1,
`LemmaIndistinguishableQuotients` and `LemmaMultiplyDivideLt` improve to proved
results, leaving all 2,190 declarations correct in this run. On 5.1.0,
`Lemma2To64` improves to a proved result; other pre-existing failures remain.
These are observed end-to-end improvements, not causal edited-query diagnostics.

All 92 library module translations are byte-identical with the option off,
including explicit CLI false, and there are no option-off verdict differences.
The default-order B/O resource counts match on 4.12.1 and differ in 82
5.1.0 declarations. Unchanged-build repeat controls differ in 48/47 declarations
on 4.12.1 and 8/98 on 5.1.0. These default-order counts retain the known #30
variation; the controlled focused and complete-suite comparisons establish
exact option-off input/count equality separately. The remaining enabled cost increases and completed library
results are submitted for merge review; this revision is not yet merged.
No existing proof source, expected-verdict file or resource limit is changed.

### Isolated 1,000-term performance characterization

The [reviewer diagnostic artifacts](https://github.com/erniecohen/dafny/actions/runs/37087827539)
replay each captured stress query in a fresh process, retaining complete
exit-time profiles. The grouped case has two queries: well-formedness is UNSAT
at 637,151 RU on both solvers; correctness exhausts the unchanged cap at
20,034,410 RU on both. The resource counter includes query setup; the cap remains
20,000,000. All profile instance counts agree with full solver statistics.

| Grouped correctness profile | 4.12.1 instances | 5.1.0 instances |
| --- | --- | --- |
| Bounded round-trip family | 4,434 | 4,415 |
| Existing native wrapper bridge | 4,434 | 3,986 |
| Existing literal identity | 1 | 1 |
| Total | 8,869 | 8,402 |

Each of the three records has maximum generation 0 and maximum cost 1. The
input contains 15 quantified formulas; the other formulas have no nonzero
exit-time record. These counts characterize this input and cap, not a general
complexity bound. Fresh-process solver statistics report `:max-memory` values of 696.89
(4.12.1) and 730.88 (5.1.0), separately from the earlier command's GNU-time RSS
measurement.

The isolated comparison keeps the exact 1,000-term source (SHA-256
`aa7b4ea46e5caa7a22ba7b9dfe20dae4de0ddc92dbeb2b6e2e86e0f493a4f1e4`).
It adds `--isolate-assertions` and selects the first and last contract locations,
lines 3 and 2001. These are universal contracts for arbitrary inputs, with the
original 1,000 range preconditions; no source workaround or concrete witness is
introduced. [Paired fresh-process replays](https://github.com/erniecohen/dafny/actions/runs/37090094354)
use identical captured SMT bytes on both solvers and include numbered solver-log
files created when the prover restarts. All eight queries are UNSAT, and every
profile accounts for the full `quant-instantiations` statistic.

| Isolated query | 4.12.1 RU | 5.1.0 RU | Instances, both solvers |
| --- | --- | --- | --- |
| First contract, well-formedness | 352,410 | 352,410 | 1 |
| First contract, correctness | 123,113 | 123,256 | 3 |
| Last contract, well-formedness | 3,566,824 | 3,566,519 | 1,999 |
| Last contract, correctness | 3,287,068 | 3,287,245 | 2,001 |

First correctness has one instance each from the round-trip family, wrapper
bridge, and literal identity. Last well-formedness has 999 family, 999 bridge,
and one literal instance; last correctness has 1,000 family, 1,000 bridge, and
one literal instance. All records have generation 0 and cost 1. The final
isolated correctness VC still contains all 1,000 round trips: earlier contracts
are assumptions and only the selected contract is checked. It is therefore not
a one-variable replacement program.

This is a focused performance characterization of **two of the 1,000 contracts**
(four queries per solver), not a completed isolated proof of the whole stress
file. A full 2,000-query isolated sweep reached its 2,400-second wall-time safety
cap on each solver; its partial output is retained and further replay of that
partial sweep was stopped. It supplies no whole-file green result. The
20,000,000-RU per-query limit was not raised, and the failed grouped case is not
made into an acceptance gate or used to redesign the axiom family.


## Heap succession is reflexive at two-state function values (#94)

[Issue 94](https://github.com/erniecohen/dafny/issues/94) (dafny-lang/dafny#1461):
a two-state function used as a value is applied with `Requires0`, whose axiom
needs `$HeapSucc(previous, current)`. A handle made at a method's entry has the
same heap for both, and nothing proved `$HeapSucc(h, h)`, so
`var q := p; assume q();` failed although `assume p();` verified.

With the option, `CanCallAssumptionForVerification`, which already adds the
closed literal identities below, also adds, for each two-state function that
the expression uses as a value,

```boogie
$IsGoodHeap(H) ==> $HeapSucc(H, H)
```

where `H` is the previous heap the function's handle captures, as `TrExpr` gives
it (`old($Heap)`, or the heap of `old@L` around it). These are instances of
reflexivity, local to the verification context; shared function and type
axioms do not get them. With the option off nothing is collected or emitted.

### Why not one axiom

The first version added `axiom (forall h: Heap :: { $HeapSucc(h, h) }
$IsGoodHeap(h) ==> $HeapSucc(h, h));` to the prelude under the option. In the
paired CI it made one standard-library declaration fail with Z3 4.12.1 and the
option on, `ConcatenatedProducer.Invoke` (`Std/Actions/Producers.dfy(1678,37)`,
"assertion might not hold", within its limit), in
[run 37178760521](https://github.com/erniecohen/dafny/actions/runs/37178760521).
Isolated with `--filter-symbol`: the declaration verifies with the option off,
with the option on and every member but that axiom, and with the unchanged
build; it fails with the axiom alone and the option off. That declaration makes
no two-state function value, so the local instances leave it as it was.

### Model

The argument is relative to the trusted theory `T` and to its intended
interpretation `I`, in which every symbol has its meaning in Dafny and
`$HeapSucc` denotes some relation `R`. Let `I'` be `I` except that `$HeapSucc`
denotes `R` together with `(h, h)` for every good heap `h`. No other symbol
changes: not `$IsAlloc` or `$IsAllocBox`, not the `RequiresN`, `ReadsN` and
`ApplyN` of arrow types, and not a two-state function `F`, `F#requires` or
`F#canCall`. The new instances hold in `I'` by construction. An instance of an
axiom of `T` reads differently in `I'` only where it mentions `$HeapSucc(h, h)`
for a pair not in `R`, and then it still holds:

- where `$HeapSucc` is a conclusion (the update axioms, transitivity,
  `$HeapSuccGhost`), a larger relation keeps the instance true. Transitivity
  also has it as a hypothesis: if a premise is a new pair `(b, b)`, the
  conclusion is the other premise;
- where it is the hypothesis of a property relating its two heaps, the property
  relates a heap to itself and holds: the monotonicity of `alloc`, `$IsAlloc` and
  `$IsAllocBox`, `Seq#FromArray`, and the frame axioms of functions (of two-state
  functions at a fixed previous heap) and of `ReadsN`, `RequiresN` and `ApplyN`;
- where it is the hypothesis of a property of one pair, the `#requires` axiom of
  a two-state function, `F#requires(h, h, args)` must be `F`'s precondition with
  both heaps `h`. That is what `F#requires` means at any pair of states, and the
  encoding already uses it at such pairs without `$HeapSucc`: the `Requires0` of
  `F#Handle(h, ...)` applied in `h` is `F#requires(h, h, ...)` by an axiom with no
  succession hypothesis, and a call at a method's entry evaluates `F` with
  `old($Heap)` and `$Heap` the same heap.

So the member adds no instance that is false in `I`, and makes no instance of
`T` false that was true. A proof that reaches a false conclusion with it uses an
instance of `T` that is already false in `I`.

**Arrow types.** `$IsAlloc` at an arrow type does not depend on the heap through
`alloc` only. On a good heap `h`, `$IsAlloc(f, T, h)` implies a property of
`RequiresN(.., h, f, ..)` and `ReadsN(.., h, f, ..)`, which depend on any field:
wherever the precondition holds, the reads frame is allocated in `h`. A lambda
and a function handle are allocated in `h` when what they capture is allocated in
`h` and each heap they capture is `h` or precedes it, `H == h || $HeapSucc(H, h)`.
The pairs this member adds are of one heap with itself, and the interpretation of
`RequiresN` and `ReadsN` does not change, so what it adds at arrow types is
`$IsAlloc(f, T, h) ==> $IsAlloc(f, T, h)`, for a two-state function's handle as for
any other value, and the same for the frame axioms of arrow types and for
`$IsAlloc` of values that hold arrows; in the rules for captured heaps a new pair
`(H, H)` says what `H == H` says. The control `ArrowAllocation` in
`git-issues/Inputs/git-issue-1461-negative.dfy` uses the allocation of a handle
whose precondition and reads frame depend on the heap, with the instance in
play, and `assert false` still fails.

An earlier version of this note interpreted `$HeapSucc(h, k)` as inclusion of
the allocated references and said that `$IsAlloc` depends on the heap through
`alloc` only. That is false at arrow types. Until the fix for
[#132](https://github.com/erniecohen/dafny/issues/132), `$IsAlloc` at an arrow
type was defined by the precondition and reads frame, and its monotonicity failed
for pairs of heaps that `T` itself relates. Without the option and without
two-state functions, Z3 4.12.1 and 5.1.0 proved `ensures false` here, in both
resolver modes, as does upstream `master`:

```dafny
class C {
  var x: int
  constructor () {}
  method Set5() modifies this ensures x == 5 { x := 5; }
}
method M(c: C) requires c.x != 5 modifies c ensures false {
  label L:
  c.Set5();
  label K:
  var n := new C();
  var f := () reads c, (if c.x == 5 then {n} else {}) => 0;
  assert old@L(allocated(f));
  assert !old@K(allocated(n));
  assert old@K(n in f.reads());
}
```

At `L` the reads frame of `f` is `{c}`, so `f` was allocated there. The call makes
`$HeapSucc(L, K)`, and monotonicity made `f` allocated at `K`, where its reads
frame holds `n`, which is not allocated until after `K`. That defect was in `T`
and did not depend on this member, which neither repaired nor extended it: the
pairs it adds relate a heap only to itself. With the fix, `f` captures `n`, so it
is not allocated at `L`, and the first assertion fails
(`git-issues/github-issue-132.dfy`).

Before #81, every good update was a succession step, and with extensional heaps
an instance of the monotonicity of `alloc` was false in `I` (#81's restoring
write). The accounting above holds either way; this member builds on #81 because its
Boogie control checks #81's scenario with the instance.

The encoding already relies on reflexivity in its intended interpretation. A
two-state lemma's implementation assumes `$HeapSucc(previous$Heap,
current$Heap)`, but a call does not check it, and at a method's entry it passes
`old($Heap)` and `$Heap`, which are the same heap. The case `CallAtEntry` in
`git-issues/Inputs/git-issue-1461-positive.dfy` verifies with the option off.
Such a proof is sound only in an interpretation in which `$HeapSucc(h, h)` holds.

### Combination with the other members

The bounded round trips and the literal identities are entailed by the trusted
theory `T`, and they do not mention `$HeapSucc`; the application trigger below
adds no formula, and the instances it makes do not mention `$HeapSucc` either. So
the accounting above is the same with all members enabled: their instances read
the same in `I` and `I'`.

### Controls

`git-issues/git-issue-1461.dfy` runs the issue's program with the option off (it
fails) and on (it verifies), positive cases (three of them fail with the option
off), and vacuity controls in which a two-state function value is used and
`assert false` and two false assertions about the value must fail, in both
resolver modes. In one of them, `ArrowAllocation`, the value's precondition and
reads frame depend on the heap; `allocated(q) && q.requires()` verifies with the
option (its `q.requires()` fails without it), and `assert false` fails after an
allocation and a write that change both. A Boogie part appends procedures to the
program emitted with the option and assumes the instance at every heap they
make: in #81's scenario, where under the monomorphic encoding
(`-typeEncoding:m`) the restoring write gives back the original heap, and after
an allocation, `assert false` still fails, under that encoding and Dafny's.

## Allocation of function results at their applications (#95)

[Issue 95](https://github.com/erniecohen/dafny/issues/95) (dafny-lang/dafny#1416):
`assert forall o: O | o in F() :: allocated(o)` failed. A quantifier over
references ranges over allocated ones, and the translation omits the `$IsAlloc`
conjunct of a bound variable whose range is a collection (bounded pools with
the virtue `IndependentOfAlloc_or_ExplicitAlloc`), since the members of a
collection value are allocated. The existing alloc consequence axiom of `F` says
so, but its only pattern is `$IsAlloc(F(args), T, $Heap)`, which nothing
mentioned; `assert allocated(F());` made the program verify.

With the option, that axiom gets a second pattern, at the function's
applications, for a function that reads no heap and whose parameters, receiver
included, hold no references (their `$IsAlloc` antecedent is `true`):

```boogie
// existing axiom, unchanged
forall $Heap, args :: { $IsAlloc(F(args), T, $Heap) }
  F#canCall(args) && $IsGoodHeap($Heap) ==> $IsAlloc(F(args), T, $Heap)
// added pattern
{ F(args), $IsGoodHeap($Heap) }   // { $IsGoodHeap($Heap) } if F(args) has no bound variable
```

The second form is for an application without arguments, layer, reveal or type
parameters, such as the issue's `f()`: a multi-pattern with a closed term is not
used by Z3, and an earlier probe with `{ f(), $IsGoodHeap($Heap) }` left the
issue's program failing. These are the functions whose result's allocation cannot
come from their arguments, as in the issue.

No formula changes, so the models are the same and no soundness argument is
needed beyond the existing axiom's: every new instance is an instance of it.
The cost is in instances: one for each pair of an application term and a
good-heap term in a verification condition.

### Why not every function

The first version added the pattern to every such axiom: `{ F($Heap, args) }`
for a function that reads the heap, and the pair pattern for any function that
does not. In [run 37180256455](https://github.com/erniecohen/dafny/actions/runs/37180256455)
three standard-library declarations that verify with the unchanged build ran out
of their limits with the option on: `MappedProducerOfNewProducers.Invoke` and
`UnicodeEncodingForm.PartitionCodeUnitSequenceChecked` (Z3 4.12.1) and
`BulkActions.ToBatchedProducer` (Z3 5.1.0). Isolated with `--filter-symbol`,
all three verify with the pattern disabled and #94's instances kept; dropping
the pattern for functions that read the heap, or whose parameters may hold
references (type parameters among them), restores each of them.

`git-issues/git-issue-1416.dfy` runs the issue's program and positive cases
(results that are sets, sequences, maps and datatypes, of recursive functions,
and in a state after an allocation; a heap-reading function, which needs no new
instance) with the option off (5 of them fail) and on (they verify), and vacuity
controls in which the instances are in play and `assert false`, a membership, an
inclusion and a bound on a field must fail, in both resolver modes.

## Override axioms at the call layer (#103)

[Issue 103](https://github.com/erniecohen/dafny/issues/103) (dafny-lang/dafny#5652):
a datatype `C` in module `Mb` extends a trait `A` of module `Ma` and overrides its
bodyless `ghost predicate has`. Proving the inherited `p(d) == forall b :: has(d, b)`
with `forall b ensures this.has(r, b)` failed; writing `(this as A).has(r, b)` in
the ensures clause made it verify. In one module, it verifies without the cast.

The trait's `has` is not fuel-aware there (it is bodyless, and not in a recursive
cluster with `C.has`), while `C.has` is. The override axiom then cannot bind a
fuel variable, and uses the literal layer `$LZ`:

```boogie
// existing axiom, unchanged
forall this, d, b :: { A.has($Box(this), d, b), $Is(this, C) } { C.has($LZ, this, d, b) }
  C.has#canCall(this, d, b) || (A.has#canCall($Box(this), d, b) && $Is(this, C))
  ==> (A.has#canCall(...) ==> C.has#canCall(...)) && A.has($Box(this), d, b) == C.has($LZ, this, d, b)
```

A call with default fuel is at layer `$LS($LZ)`, and so is the fact
`forall b :: C.has($LS($LZ), this, r, b)` that the forall statement gives, with that
term as its trigger. From the goal `A.has($Box(this), r, b0)` the axiom yields
`C.has($LZ, this, r, b0)`, which matches neither that trigger nor the fuel axiom's
`{ C.has($LS($ly), ...) }`. With the option, a second instance of the same axiom is
emitted for such a pair, with `$LS($LZ)` in place of `$LZ` in both its trigger and
its body. In one module the trait function is fuel-aware and the existing axiom
binds the fuel, so nothing is added there.

**Derivation.** The fuel axiom of `C.has`, `C.has($LS($ly), x) == C.has($ly, x)`,
at `$ly := $LZ` turns the existing axiom's conclusion into the new one. The new
axiom is a consequence of existing axioms, so it removes no model.

**Cost.** One more quantifier per such override. The issue's program costs 25,591
resource units (3 verified, 1 error) without it, and 27,912 (4 verified) with it
(Z3 5.1.0). In the standard library with the option on and Z3 5.1.0,
`Std.Producers.ConcatenatedProducer.Invoke (correctness)` goes from out of resource
to verified, so the run goes from 7591 verified, 2 errors, 19 out of resource to
7593, 2, 17 (2 of 2,197 rows; `Producers.dfy(1678,37)` and `(1680,20)` drop out);
no other row of either standard-library gate, or of the suite with the option on,
moves.

**Controls.** `git-issues/github-issue-103.dfy` runs the issue's program without the
cast with the option off (1 error) and on (verifies, in both resolvers), and the
same program with `assert false` after the proof, which must still fail.

## Functions that a newtype inherits from its base newtype (#991)

[Issue 991](https://github.com/erniecohen/dafny/issues/991): under `--general-traits=full`, `QQ` inherits `Q.F` as its
implementation of `Tr.F`:

```dafny
trait Tr { function F(): int }
newtype Q extends Tr = x: int | 0 <= x < 100 { function F(): int { this as int } }
newtype QQ extends Tr = q: Q | q < 50
lemma Plain(q: QQ) { assert (q as Tr).F() == q as int; }
```

The override axiom of `Q.F` is about trait values made from a `Q`, and no axiom is about those made from a `QQ`, so
the assertion fails. With the option, the override axiom is emitted for `QQ` too, with the inherited function applied
to the converted receiver:

```boogie
forall $fuel, this :: { Tr.F($fuel, $Box(this as QQ)) }
  Tr.F#canCall($Box(this as QQ)) && $Is(this, QQ)
  ==> (Tr.F#canCall(...) ==> Q.F#canCall(this as Q)) && Tr.F($fuel, $Box(this as QQ)) == Q.F($fuel, this as Q)
```

It is the axiom of a declared override (if `QQ` has type parameters, `$Is(this, QQ)` is in the trigger too), with two
differences. `Q.F#canCall` is not an alternative antecedent, because
it says nothing about membership in `QQ`. There is no trigger on the term `Q.F`, because that term does not mention
`QQ`: it would create the trait terms of every derived newtype. If `Tr.F` has no fuel parameter and `Q.F` does, the
second instance of #103 is emitted too.

**Derivation.** `Tr.F` on a value of `QQ` runs `Q.F` on its base value: compiled code dispatches so, and the
override check of issue 991 establishes the contract of `Tr.F` from that of `Q.F` under this reading. The trait value
of a `QQ` is tagged with `QQ` (issue 825), so it is not the trait value of a `Q` or of another newtype, and no other
override axiom is about it. In a model without this axiom, `Tr.F` can be redefined at those values as the right-hand
side says; the redefinition keeps every other axiom, because `Tr.F` is constrained there only by its contract, which
the check has proved. Termination of the definition follows from the `decreases` part of that check.

**Cost.** One more quantifier for each inherited function of a newtype that extends a trait of its base newtype. A
program without one is not changed. The three positive lemmas of the regression test cost 11,316, 15,610 and 11,736
resource units with the axiom (Z3 5.1.0); without it they fail, at 10,773, 15,188 and 11,247.

**Controls.** `git-issues/github-issue-991.dfy` runs `Inputs/github-issue-991-axiom.dfy` with the option off (each
lemma fails) and on (a plain, a heap-reading and an opaque function verify), and in both cases `assert false` after a
use of each axiom must fail.

## Call permissions of the checked conjuncts of an inlined body (#198)

https://github.com/erniecohen/dafny/issues/198. With
`datatype T = Var(i: nat) | Bin(op: Op, a: T, b: T)`, a member predicate
`scoped(n)` that is `a.scoped(n) && b.scoped(n)` on `Bin`, and
`function size(t: T, s: seq<int>): int requires t.scoped(|s|)`, the calls
`size(Bin(P,Var(0),Var(1)),[x,y])` and `size(Bin(op,Var(0),Var(1)),[x,y])`
are both well formed, but exactly one of them failed its precondition, and which one
moved with the surrounding declarations.

A checked precondition `F(args)` of a function with a body is split by inlining
that body (`TrSplitFunctionCallExpr`, `BoogieGenerator.SplitExpr.cs`). Each checked
conjunct `c` of the body becomes its own assertion

```boogie
F#canCall(args) ==> F($LS($LZ), args) || c    // c translated at layer $LS($LS($LZ))
```

and the splits carry `{:subsumption 0}`, so an earlier one is not assumed while a
later one is checked. In the second conjunct `b.scoped(n)`, the call unfolds only
under `scoped#canCall(b, n)`. The only source of that is the definition axiom
instance at `args`, whose body is translated at the caller's layer `$LZ`:

```boogie
// existing definition axiom of F, unchanged
forall ly, args :: F#canCall(args) ==>
  CanCallAssumption(BODY, ly) && F($LS(ly), args) == BODY(ly)
```

and `CanCallAssumption` of `a.scoped(n) && b.scoped(n)` is
`scoped#canCall(a, n) && (scoped(ly, a, n) ==> scoped#canCall(b, n))`. At
`ly := $LZ`, `scoped($LZ, a, n)` cannot be unfolded, and the split that proves
`a.scoped(n)` is not available. So the second conjunct was proved only when an
unrelated term in the same verification condition happened to unfold the first;
reversing the conjuncts moves the failure to the new second one.

This member has its own default-off option, `--inlined-body-call-permissions` (also
`inlined-body-call-permissions = true` in a project file's `[options]`), not the shared
`--additional-axioms`, because of its measured cost (below). With it, each checked
conjunct gets the body's call permissions at the layer of the conjuncts as an antecedent:

```boogie
F#canCall(args) ==> F($LS($LZ), args) || (CanCallAssumption(BODY, $LS($LZ)) ==> c)
```

where `c` is translated at `$LS($LS($LZ))`, as before.  `CanCallAssumption(BODY, $LS($LZ))`
contains `scoped($LS($LZ), a, n) ==> scoped#canCall(b, n)`, whose guard unfolds. The body
is the same type-specialized, prefix-substituted body the definition axiom uses. When its
call permissions are `true` nothing is added. The option is tested before anything is
built, so with it off the Boogie program is unchanged. Its kind is **neither**: it adds
no axiom and no assumption, and weakens a checked assertion only by an antecedent that the
existing axioms already imply.

**Derivation.** The antecedent is the first conjunct of the existing definition axiom of
`F` instantiated at the same `args` and at `ly := $LS($LZ)`, and each assertion is already
guarded by `F#canCall(args)`. So the assertion with the antecedent follows from the
assertion without it and the existing axiom: no new fact is assumed, and no model is
removed. The antecedent can only make an assertion easier to prove when it is a
consequence of what is already known.

**Cost.** The antecedent is added to every checked conjunct of every inlined body whose
call permissions are not trivially `true`, so the verification conditions of such
callers change, not only those that failed. Measured in CI (Z3 5.1.0 for the suite and both Z3
versions for the standard library, resource units) by putting the change behind the shared
option, so that the paired runs with `--additional-axioms` compared the family with and without
it: with the option off, every count of the suite and of both library gates was identical. With
it on, the suite's matched valid batches went from 1,060,715,235 to 1,041,521,618 (-1.8%; 772 of
8,121 batches moved, by -85% to +71% per program), and `dafny1/SchorrWaite-stages.dfy`
`M2.SchorrWaite (correctness)` went from verified to out of resource. The standard library went
up 3.5% (Z3 4.12.1, no verdict moved) and 3.1% (Z3 5.1.0), where `Std.Base64.EncodeDecodeValid`,
`Std.Collections.Seq.MergeSortedWith (well-formedness)` and `Std.Collections.Seq.SortedUnique`
went from verified to out of resource. Four regressed verdicts and no improved one is a
performance effect that would change what the shared option proves, so the member has its own
option, and the gates' expected verdicts are unchanged. A cheaper variant, giving each conjunct
only the permissions of the conjuncts before it, is not explored.

**Controls.** `git-issues/github-issue-198.dfy` runs, with the option on and in both
resolvers (and once also with `--additional-axioms`), the issue's two forms and their three-child, reversed-conjunct, method and
lemma variants (`Inputs/github-issue-198-forms.dfy`), the same declarations in reverse
order (`Inputs/github-issue-198-reversed.dfy`), and two controls that must still fail
(`Inputs/github-issue-198-controls.dfy`): a term with a leaf `Var(2)` against a
two-element sequence, which must fail its precondition, and a lemma that calls `size`
and then asserts `false`. With the option off, four or five of the fifteen positive
declarations fail, depending on the other options.

## Standing CI for the shared option (#50)

The review workflow runs the existing suite plan with the shared option both
OFF and ON under checksum-pinned Z3 5.1.0. It likewise runs the source standard
library in both modes under Z3 4.12.1 and 5.1.0. The existing OFF expectations,
program options, declaration order, resource caps and safety timeouts remain
unchanged. An ON verdict is checked against its own file:

- `.github/review/expected-verdicts-additional-axioms.tsv`;
- `.github/review/expected-std-verdicts-z3-4.12.1-additional-axioms.tsv`;
- `.github/review/expected-std-verdicts-z3-5.1.0-additional-axioms.tsv`.

Missing files, added/removed programs or declarations, and changed verdicts fail
the gate. The existing regression harness still checks the retained #33/#74
positive, negative, vacuity and local-identity isolation controls in both resolver
modes. These controls are needed alongside the suite: passing existing proofs
alone does not establish consistency.

Each suite shard retains commands, diagnostic output and per-batch JSON logs.
The resource report joins OFF and ON batches by program, declaration and VC
number, preserving unmatched entries. It retains every observed outcome/count
and shows the largest increases in the job summary. Source-library resource
counts are declaration totals in the existing runner's TSV files. They retain
the known default-order variation described above and in #30; the paired
observations do not claim exact controlled library resource equality. Costs have
no new pass/fail threshold. In particular, #78's accepted `MinimumWindowMax`
outliers remain nonblocking. No axiom, proof source or verification limit changes.

`additional_axioms_probe=true` is a workflow-dispatch input restricted to
`scratch/` branches. Only the new ON comparisons then record differences and
exit zero, retaining candidate expected files in comparison artifacts. OFF
comparisons remain strict. A successful probe is not an acceptance run: inspect
every difference, document its reason, commit ON expectations separately, and
run ordinary strict CI before proposing the change. Future snapshot changes
follow the same reviewed-verdict policy as the OFF files.

## Call permissions after assign-such-that (#36)

With the shared option, after the actual left-hand variables are havoced, the
translator assumes `CanCallAssumption(constraint)` before assuming the constraint.
This supplies local instances of existing call permissions, rather than a new
function definition or quantified axiom. It uses the original can-call builder,
so no literal or heap-succession member is additionally invoked at this site.
With the option off the builder is not called and the emitted statement list is
unchanged.

### Derivation

The existing translation checks the constraint's well-formedness on fresh,
arbitrary copies of every simple left-hand variable. Inside that check it assumes
only the copies' type antecedents, then checks function preconditions, reads
permissions and other definedness obligations along the constraint's evaluation
paths. These obligations must hold for every tuple satisfying those type
antecedents, independently of which tuple will be selected. For each evaluated
function application those checks justify the existing function `#canCall`
permission; for a higher-order application they establish its `RequiresN`.
After the actual variables are havoced, their existing type antecedents are
assumed. Substituting those actual values for the arbitrary copies therefore
justifies the same can-call facts. Non-simple left-hand locations, allowed only
with `:| assume`, are already havoced before the well-formedness check and are
unchanged between it and this assumption. The heap and other variables likewise
remain unchanged.

`CanCallAssumption` preserves implication, conjunction, disjunction and
conditional evaluation guards. It does not grant permission to a call on a
branch whose guard is false. A precondition occurring later in a conjunction
cannot justify an earlier partial call. The new assumption follows both the
well-formedness check and the existing existence check; it does not assume that
an empty type has an inhabitant or that an impossible constraint has a witness.
A failed check still fails verification. Predicate opacity, fuel and reveals
continue to control whether a permitted call's body is available.

The argument is relative to the trusted well-formedness and function-definition
encoding. Each permission is a local instance justified by those checks, so
combining it with bounded round trips, literal identities, reflexive heap
succession and result-allocation instances introduces no additional semantic
restriction. The new permissions can expose more existing definition instances
and change proof costs, which is why they share the default-off option.

### Controls

`git-issues/github-issue-36.dfy` retains the original program and exercises
compiled and ghost statements, multiple and existing left-hand variables,
heap-reading predicates, guarded partial predicates and higher-order calls.
Negative cases retain failures for missing preconditions, missing witnesses,
opaque definitions, inactive disjunction/conditional branches, a wrong selected
value, and `assert false` after the predicate has been triggered. Both resolvers
run with the option off and on under pinned Z3 5.1.0 and 4.12.1.

## Call permissions of a type's constraint (#1067)

For a variable of a subset type or newtype over a number, `bool` or bitvector type, the translator assumes the
type's constraint itself, where other types get a symbolic `$Is`. With the shared option it also assumes
`CanCallAssumption(constraint)`, so that the bodies of the functions that the constraint calls are available. The place
is `GetWhereClause`, which serves parameters, locals, fields, quantified variables and function results. The change
ports upstream pull request 6978. With the option off the emitted program is unchanged; types with member invariants
(#105) had this conjunct before, in both modes, and get it once.

### Derivation

The well-formedness of a constraint is checked at the declaration for every value of the base type, so each call that
the constraint evaluates satisfies the precondition of its function, for any value. That check justifies the
`#canCall` facts, under the guards that `CanCallAssumption` keeps. For a subset type the same fact is already an axiom:
its `$Is` axiom gives the base type, the `#canCall`s and the constraint for every value of which `$Is` holds. The where
clause states the same for a value that is not boxed. An ill-formed constraint is reported at its declaration. Opacity,
fuel and export sets limit what a permitted call shows, as before.

The definition of a function can be used for a value only if it is not circular. A constraint that reaches its own type
through calls is rejected: in a module by the resolver, as a circular dependency, and across modules by the rule that
an implementation of a member of another module's trait is a leaf or has a global bound.

`{:termination false}` on the trait turns the second check off, and Dafny warns that calls through it are not checked.
Then a type whose constraint calls through the trait can be contradictory: `x is T` may mean that `x` is not a `T`.
Such a program proves `false` also without the option, which is the unchecked assumption of #211, but there a proof must
mention the called function. With the option the variable of the type is enough. `--modular-termination` rejects the
program in both cases.

### Controls

- `git-issues/github-issue-1067-constraint.dfy`: subset types over `int`, a newtype, `bool` and bitvectors, type
  parameters, functions with preconditions, opaque, unexported and refined functions. Each positive fails without the
  option. `assert false` fails in each family, also after the constraint is mentioned, and in the case that the
  constraint does not evaluate a call.
- `git-issues/github-issue-1067-constraint-newtypes.dfy`: the same for newtypes over `bool` and bitvectors and with type
  parameters, which need the refreshed resolver.
- `git-issues/github-issue-1067-constraint-termination.dfy`: a type whose constraint depends on the type through a
  dispatched call is rejected.

The first two run with the option off, and with it on under pinned Z3 5.1.0 and 4.12.1.

## Loops that leave the heap unchanged (#1133, #1134)

A call of a lemma assigns `$Heap` in the generated Boogie program, since every procedure for a Dafny declaration
modifies it. The free postcondition of the lemma, `$Heap == old($Heap)`, takes that back after a call, but not at the
head of a loop, where Boogie forgets the value of every variable that the loop assigns. What is assumed there instead
comes from the enclosing modifies clause. In a function, constant or type clause there is none, so a loop that calls a
lemma forgot the whole heap. In a method with a modifies clause it forgot the locations of that clause.

With the shared option such a loop gets a free invariant, `$Heap == $LoopHeap$...`, where the new variable is `$Heap`
just before the loop. It is emitted by `AddLoopHeapFrame`, only if the Boogie loop assigns `$Heap`. A loop of a lemma or
of another method that modifies and allocates nothing already has invariants that say so, and does not get it, except
inside `old`. With the option off the emitted program is unchanged.

### Derivation

The invariant is added only if no statement in the loop can change the heap. `HeapChangeVisitor` decides that from the
resolved statements of the loop, including those in its guard, specification and body, at any depth, also inside
expressions. It accepts these, and rejects a loop that has anything else:

- an assignment to local variables, except of `new`;
- a call of a lemma whose results go to local variables. A lemma does not even allocate. A ghost method with an empty
  modifies clause may allocate, so its calls are not accepted;
- a statement that only contains others, and a loop. So a `forall` statement that calls a lemma is accepted, and one
  that assigns is not, because of the assignment in it.

By induction on the iterations, the heap at each arrival at the head of the loop is then the heap before the loop. The
generated program says the same: each accepted command either does not assign `$Heap` or has the postcondition of a
lemma, and an accepted inner loop has this invariant itself. So for a loop with a body the invariant would also pass as
a checked one, which was tried on the tests below. It is free because the check adds nothing.

**The resolver is not relied on.** Functions, constants and type clauses are not supposed to contain a statement that
changes the heap, but the resolver does accept `c.f := L();` for a lemma `L` in them. The check of the statements is the
same as in methods, so a loop with that assignment gets no invariant.

**A loop without a body** stands for a loop with any body that its context and specification allow. In a method, that
body may change what the modifies clause permits, so neither such a loop nor a loop that contains one gets the
invariant. A function, constant or type clause has no modifies clause, and an omitted body can neither assign nor
allocate there. Such a loop gets the invariant, unless a statement in its guard or specification may change the heap, or
it has a modifies clause, or a statement around it has one. The resolver rejects these two kinds of modifies clauses at
present, so no test can show that exclusion.

**An iterator** can be resumed in another heap, at `yield`. No loop of an iterator gets the invariant.

**Inside `old`**, the translation sets `$Heap` to the old heap for the statements, and back afterwards. The invariant is
about `$Heap` itself, so it relates the old heap to the old heap.

### Controls

- `git-issues/github-issue-1133.dfy`: functions, two-state functions, `old`, constants, and each clause of a type or
  parameter that can contain a statement. A constant or type clause cannot read a field, so its test calls a function
  that depends on the heap. In each context there is an assertion that needs the invariant, which fails without the
  option, and an `assert false` that fails with it.
- `git-issues/github-issue-1134.dfy`: the same for methods and a lemma, and one declaration for each excluded kind of
  statement, for loops without a body, and for iterators. The assertion after each of these fails with the option.
- `LoopHeapFrameTests` counts the invariants in the generated program. It has the loops that assign the result of a lemma
  to a field in a function, constant or type clause, for which Boogie rejects the program.

The first two run with the option off, and with it on under pinned Z3 5.1.0 and 4.12.1 and both resolvers.

## Body permissions of heap-free lambdas in every heap (own option)

This member has its own default-off option, `--heap-free-lambda-facts` (also
`heap-free-lambda-facts = true` in a project file's `[options]`), not the shared
`--additional-axioms`. In the shared option it made the regression test of issue 100
run out of its 16,000,000-unit limit with that option on (`wfi` in
`issue100-original.dfy`, both resolver modes). That proof search diverged before
#160's guards narrowed the lambda permissions that reach it. An axiom whose measured
performance effect is a problem gets its own option (`AGENTS.md`). With the option
off, nothing changes.

The finite-support repair (#160) guarded the permissions (`F#canCall`) that a
lambda exports for the calls in its body. They hold only for formals allocated in
a good heap that is the current heap or one of its successors, and they are
reachable only through `ApplyN`, `ReadsN` and `RequiresN` patterns on that lambda
family, at the lambda's own type arguments. Since the allocation repair (#137), an
arbitrary function value is not provably allocated. Together, these lose facts
that are true:

- `rank := (a: int) => 7 - Idx(a)` into `int -> nat` fails. Membership in an arrow
  type quantifies over every good heap, and the subset check applies the lambda at
  `int -> nat`, while the patterns are typed `int -> int`. So `Idx` never unfolds.
- `seq(n, i requires 0 <= i < n => F(i))` into a sequence of a subset type fails the
  same way, and so does an existential over a function witnessed by a lambda.
- `forall o :: fam(o).step(s, t, s') <==> ...` cannot be proved for
  `fam := (o: nat -> int) => Src(AtOracle(x, o))`. The permission for
  `Src(AtOracle(x, o))` needs `o` allocated, and an arbitrary function value is not.

With `--heap-free-lambda-facts`, a lambda is *selected* when it has no reads clause and its
requires and body use nothing that observes the heap or allocation. The excluded
constructs are:

- `old`, `unchanged`, `fresh` and `allocated`;
- a mutable field, an array element, or a heap-reading or two-state function;
- an arrow with read effects, applied, or as the initializer of `seq(n, f)`;
- a statement expression;
- a quantifier or set/map comprehension binding a type that may contain references,
  a nested lambda, or an assign-such-that `var x :| ...`.

Quantifiers and set/map comprehensions whose bound types cannot contain references
can be selected recursively: their ranges, terms (including map keys) and
attributes must also observe neither the heap nor allocation. This includes
`forall` and `exists`, nested quantifiers, datatypes without references and
type parameters declared `(!new)`. It does not classify
a quantifier as independent of allocation merely because its source range is
finite. Selection also requires recognized bounds metadata preserving the
original bound type: allocation-free and collection pools retain that source
type, while Boolean, character, integer and finite-datatype pools retain their
source kind. Unknown pools and expression-only bounds remain excluded. The
lambda's own parameter types may contain references.

For a selected lambda:

1. `CheckWellformed` havocs the lambda's heap and assumes only that it is good. It
   does not assume that the heap is the current heap or a successor of it. The
   formals are havocked with their type antecedents only, not their allocation
   (`NOALLOC`). This only removes assumptions from a check.
2. The permissions that `CanCallAssumption` emits for the lambda keep #160's
   quantifier, its family equality and its `ApplyN`/`ReadsN`/`RequiresN`
   patterns. Two things change:
   - the guard is only the formals' types and a good heap, without their
     allocation and without heap succession;
   - the patterns take their type arguments as bound variables, so they match an
     application of the family at any arrow type (a subset check at `A -> nat` of a
     lambda typed `A -> int`) and at any heap, `$OneHeap` included. #160's pattern
     on the handle, a good heap and the formals' boxes, for a body with a total
     datatype destructor, is omitted: Boogie requires every pattern to mention every
     bound variable, and that pattern cannot mention the type arguments.

   ```boogie
   (forall fam, ly, h, x, T0, T1 ::
      { Apply1(T0, T1, h, AtLayer(fam, ly), x) } { Reads1(...) } { Requires1(...) }
      fam == <this lambda's family> && $IsBox(x, T) && $IsGoodHeap(h)
        ==> canCall(range)[x, h] && (range[x, h] ==> canCall(body)[x, h]))
   ```

   The facts are still reached only where the lambda's family is applied. An
   earlier draft exported them as a separate quantifier with the solver's own
   triggers, the form they had before #160. Then permissions for every argument of
   a recursive callee were matched wherever such a permission term appeared, and the
   regression test of issue 100 ran out of resource with the option.

### Derivation

Every permission here is a local fact justified by a well-formedness check. This
is the same basis as the existing lambda permissions and as the call permissions
after assign-such-that (#36).

- In the trusted encoding, a call's permission is assumed only where a check
  proved the callee's precondition at those arguments and heap. The definition
  axiom guarded by the permission then holds in the intended interpretation `I`,
  because a function's definition holds wherever its precondition does.
- For a selected lambda, step 1 proves every precondition along the evaluation
  paths of the range, and of the body under the range. It proves them for every
  good heap `h` and every value `x` of the formals' types. It does so in the
  formation context: the captured values and the path condition at the lambda.
- Step 2 is emitted by `CanCallAssumption` of the same expression, in the same
  context, and asserts exactly those permissions, wherever the family is applied. That is how the existing guarded
  facts correspond to the existing check. No permission is claimed at a heap or an
  argument that the check did not cover.
- So every instance of the new formula is a permission whose precondition holds in
  `I`. The member restricts models no further than the existing permissions do.

**Selection is only for completeness.** It picks the lambdas for which the stronger
check is expected to succeed. A body that observes the heap or allocation could need
the assumptions that step 1 drops. Selecting it would turn a well-formedness check
that passes today into one that fails. The soundness of step 2 rests on step 1,
whatever the selection is.

- A copy of a lambda with its free variables substituted can only lose selection.
  Substitution adds subexpressions and removes none. Such a copy exports no more
  than the guarded facts.
- If a selected lambda's well-formedness really does need the dropped assumptions,
  its check fails under the option. That is a verdict change, and the option-on
  expectations record it.

### Relation to the repairs it builds on

- **#160.** Its guard exported permissions "only under the premises used during
  source well-formedness". That is the principle used here: a selected lambda is
  checked under fewer premises, so it exports correspondingly more. Lambdas that
  are not selected are unchanged.
  - The counterexamples of #82 concern finite images (`Set#FromBoogieMap`), not
    permissions. This member changes no footprint and no set or map membership: a
    selected lambda's constant-empty footprint is defined exactly as #160 defines
    it.
  - #82's lambda allocation control (`Inputs/git-issue-82-lambda-alloc-negative.dfy`)
    has a reads clause and is not selected. `git-issue-82.dfy` runs it with the
    option.
- **#137.** Its counterexample made a function value allocated through its reads
  frame. This member does not touch `$IsAlloc` at arrow types, the allocation of
  lambda values (`LambdaAllocation`), or any heap relation. Dropping the formals'
  allocation from a check is a removed assumption, and a permission states nothing
  about allocation. #132's original and negative programs still fail with the
  option (`git-issues/lambda-facts-every-heap.dfy`).
- **The members of the shared option**, with which it may be combined.
  - The round trips, literal identities and allocation patterns mention no
    permission. The reflexive heap-succession instances do not constrain the heaps
    here, which are only assumed good.
  - #36's permissions are justified the same way, by a check.
  - So the accounting is the same with the shared option on.

### Controls

`git-issues/lambda-facts-every-heap.dfy` runs in both resolver modes, with
`--heap-free-lambda-facts` off and on.

- The positive program fails without the option and verifies with it. It covers
  the subset arrow, a compiled variant, `seq(n, f)` into a subset sequence, the
  existential witness, and the family with an arrow-typed formal.
- The negative program fails in all four runs. Each method has one obligation that
  must fail, with the facts in play:
  - `assert false`, and a wrong value of the lambda;
  - a body whose callee's precondition fails, checked by the stronger
    well-formedness check;
  - a wrong `requires` claim;
  - a family vacuity check, and a wrong step;
  - the allocation, before its creation, of a lambda that captures an object
    created later.
- #132's original and negative programs are run with the option on, and still
  fail.

## Declared preconditions of source lambda values (#97)

The native `HandleN` selector schema exposes only the sufficient direction:
`r[heap, args] ==> RequiresN(types, heap, HandleN(body, r, reads), args)`.
A source lambda's map additionally guards its range by the range's call
permissions. Consequently the existing schema cannot recover the range from a
stored lambda's `requires`, even for a range such as `x > 0`.

With the shared option, `LambdaCanCallAssumption` adds the necessary direction
only to the existing facts for that source lambda family value:

```boogie
SourceFamilyEquality(F) && FormalTypes(args) && FormalAllocation(args, H)
  && GoodHeap(H) && FormationHeapSameOrSucceeds(H) && ValidCaptures(H)
==> (RequiresN(types, H, AtLayer(F, L), args) <==> Range(H, args))
```

This is schematic: the emitted formula retains the existing family equality,
type substitution, captured environment, old heap, layer and actual heap
expressions. A heap-independent definition's existing `$OneHeap` placeholder
handling is preserved. The existing source range call-permission facts remain
available independently of the range's truth value. The new consequence matches
only existing requires selections. Under `FormalTypes`, a true `Range` makes
the stored map `FormalTypes && (CanCall(range) ==> Range)` true; the native
selector already gives the sufficient direction. The equality therefore adds
only the necessary direction. The original reads, requires and apply
selector patterns for child permissions remain unchanged. The global `HandleN`, frame, allocation,
subtype and boxing schemas are unchanged. The option is tested before adding
the new fact, and the original early return remains unchanged when disabled.

### Source model and combination

The justification is relative to the intended typed source interpretation.
A source lambda has its declared precondition, reads frame and body, with its
formal arguments and captured environment substituted. For each typed,
allocated formal tuple in a good heap at or after formation, lambda
well-formedness checks the range before assuming it for the body check.
The range therefore denotes a boolean at that tuple. Interpret the source
lambda's domain selector as that declared boolean. The new implication follows
from this interpretation, while the existing sufficient direction continues
to hold. This is an additional source-semantic fact; it is not derivable from
the current one-way backend selector equation.

Interpret a handle as a tuple of its body, precondition map and reads map.
For a source lambda the stored precondition map is
`FormalTypes && (CanCall(range) ==> Range)`. Under the formal and capture guards,
the existing source range-permission facts supply `CanCall(range)`, so this
map equals `Range`. Both selector directions then hold. Family equality
identifies the family value, including its captures and layer; extensionally
coincident source families may have the same value. In the tuple interpretation
their precondition maps agree, so the new facts remain compatible.

Formal type and allocation guards exclude arbitrary boxed backend values.
The new fact additionally requires every captured reference-bearing value and
receiver to have its source type and be allocated in the selected heap. Each
captured previous or labeled heap must be good, and the selected heap must be
or succeed it. This is needed when a heap-independent returning function uses
`$OneHeap` as a translation placeholder. A missing captured heap disables the
new fact. These guards retain the source interpretation of `old`. Existing
frame obligations check the range's reads against the declared footprint, so
equal permitted heaps give equal range booleans. Existing result-type and
allocation obligations continue to apply only where the precondition holds.
No witness for an empty formal type is introduced and no fact asserts the
precondition itself.

The bounded bitvector round trip and closed literal identities keep their
existing interpretation. Heap-succession reflexivity leaves every domain
selector unchanged, and its additional reflexive frame instances compare the
same range at the same heap. Result-allocation trigger instances add no new
formula. Such-that permissions keep their checked source preconditions;
recovering a necessary lambda precondition grants no new call permission.
These observations explain the combination with the shared families relative
to their existing intended model arguments. They do not prove consistency of
the whole verifier theory.

### Combination with `--heap-free-lambda-facts` (shipped line)

On `review/4.11.0`, `--heap-free-lambda-facts` (its own option, above) exports
the facts of a lambda that `LambdaFactsInEveryHeap` selects in any good heap,
without the formals' allocation, and binds the selectors' type arguments as
quantified `Ty` variables (`typeBinders`) instead of the lambda's own types.
The new quantifier reuses the same `familyGuard` and the same binder list,
`typeBinders` included, so it has no free type variables and matches exactly the
requires selections that the existing quantifier matches. It is sound at every
type argument: the native schema's right-hand side `r[heap, args]` does not
mention the selector's types, and in the tuple interpretation above
`RequiresN(types, heap, HandleN(h, r, rd), args)` is `r[heap, args]` at every
`types`. The lambda's range is then checked in an arbitrary good heap without
formal allocation (`CheckWellformed`), which is exactly the premise under which
that option's existing range call-permission facts are exported, so the stored
map still equals `Range` under the guard. The capture guard adds allocation of
the captured values in the selected heap; a lambda that this option selects
reads no heap, so the guard only narrows the fact. The regression runs the
original, negative and `assert false` fixtures with both options on.

### Validation boundary

The retained issue driver must cover both resolvers, option OFF/ON, stored,
local, returned and nested lambdas, generic and subset formals, captures,
receiver captures, heap changes, previous heaps, and a declared false range. Calls outside the
range and inhabited `assert false` controls must still fail. Acceptance also
requires exact-source CI and complete OFF suite/library verdict and controlled
resource equality. A diagnostic wrapper that records expected failures and
exits zero is not that acceptance gate.

## Rank of arrow-typed datatype fields (#326)

https://github.com/erniecohen/dafny/issues/326. For a field `f` of an inductive
datatype constructor `C` whose type is the total arrow `A0, ..., An-1 -> U`, the
option adds, in `BoogieGenerator.DataTypes.cs` beside the existing field rank axioms:

```boogie
forall params, t0..tn: Ty, h: Heap, bx0..bxn-1: Box
  { ApplyN(t0..tn, h, params_f, bx0..bxn-1), #C(params) }
  $IsGoodHeap(h) && $Is(params_f, Tclass._System.___hTotalFuncN(t0..tn))
    && $IsBox(bx0, t0) && ... && $IsBox(bxn-1, tn-1)
  ==> RANK(ApplyN(t0..tn, h, params_f, bx0..bxn-1)) < DtRank(#C(params))
```

`RANK` is `DtRank` of the unboxed value for a datatype result, `BoxRank` for a
type-parameter result and `Seq#Rank` for a sequence result. For a `map` or `imap`
result it is the value form of the existing map field axiom: under the domain test
on the applied map, `DtRank` of the unboxed value, triggered on that domain test and
the constructor term. For the partial arrow `-->` (`___hPartialFuncN`) the
antecedent also has `RequiresN` of the same arguments. Set, multiset and map-key
results have no axiom: their elements need equality, which no datatype with an
arrow-typed field supports, so such a result never contains the constructor's
own type. `~>` fields and codatatype fields get nothing. The option is tested
before anything is built, so with it off the Boogie program is unchanged. Its kind
is **asserts**.

### Model

Take the set-theoretic model of inductive datatypes in which a value of a
datatype whose constructors take functions is a well-founded tree, possibly
infinitely branching: a constructor applied to a total function `A -> T` has the
values of the function among its immediate subterms, and the rank is the ordinal
height of the tree. Total arrow handles that satisfy
`$Is(_, ___hTotalFuncN(..))` read no heap and have the trivial precondition, so in
a good heap `ApplyN` is the mathematical function's value at the boxed arguments;
its rank is below the rank of the constructor term that stores the function. A
partial arrow handle reads no heap either; where `RequiresN` holds the application
is a value of the stored function's graph and the same argument applies. Outside
the precondition nothing is stated. A `~>` function may read the heap, and a value
built from a heap-reading function can, through a field it reads, contain itself;
no fact is given for such fields. A codatatype has no rank.

Dafny's `DtRank` is integer-valued, and a constructor such as
`Lim(f: nat -> Ord)` has an unbounded set of subterm ranks, so the integer
interpretation needs ordinal ranks. The existing axioms already need them, by
default: `Lim(m: imap<nat, Ord>)` with `m := imap k :: Up(k)` gives the same
infinitely branching tree and verifies today. Source programs cannot state
integer facts about `DtRank`; the only uses are the strict comparisons of
`decreases` and `<` on datatype values, and those are consistent with ordinal
ranks. The new axiom adds no new shape of model to the existing one.

### Circular constructions

A cycle would need a value `v == C(..f..)` with `f(x) == v` or `f(x)` containing
`v`. Each route to one is rejected before the new fact applies:

- a function name in its own body (`Node(F)` inside `F`) is a naked function in a
  recursive setting, a resolution error, as are the same through a `const`, a
  class `const` initializer, a datatype member, a trait member and
  `--general-traits`;
- eta expansion `Node((n: nat) => F())` and dispatch through a trait both fail the
  termination check;
- a lambda that reads the heap does not satisfy `->`'s subset constraint, and a
  `~>` value coerced to `->` fails the same check; a `~>` field gets no fact, and a
  `~>` value with an empty reads clause still cannot read the object that holds
  the value under construction;
- subset types over arrows add their constraint to `->`'s, and newtypes over
  arrows are rejected;
- iterators: the yielded value and the iterator's state are heap state, so the
  lambda that would read them is not `->`;
- curried fields `A -> (B -> T)` give nothing for the inner arrow, which is a
  result of arrow type, not a datatype;
- codatatypes: no fact at all, and a datatype holding a codatatype through an
  arrow gets only the fact for the codatatype value, which no rank axiom relates
  to its own fields.

When a termination check fails, the function's definition axiom is still
emitted, and with it the existing rank axioms can prove `false` in other
declarations of the same program: `function F(): T { Node([F()]) }` does so with a
`seq` field, by default. With the option on, `Node((n: nat) => F())` behaves the
same. The program does not verify, because the termination error is reported.

A trait marked `{:termination false}` and extended in another module is not
checked for termination (https://github.com/erniecohen/dafny/issues/211). The
existing direct-field axiom then proves `false` by default, and the new axiom does
so with the option on. Both move when that issue is fixed.

### Controls

`git-issues/github-issue-326.dfy` runs, with the option off and on and under both
resolvers, the issue's program, a positive file (Brouwer ordinals with an
induction lemma, multi-argument and zero-argument arrows, partial arrows,
generic and mutually recursive datatypes, `seq`, `map` and `imap` results, a
subset type over an arrow and a `~>` variable holding a `->` field) and a vacuity
control with an `ensures false` lemma for each of those forms. With the option on
it runs one file per circular route above, each with a false-derivation attempt
that must not verify, and the seq-field baseline and the
`{:termination false}` interaction. The positive file has 19 verified
declarations with the option on and 16 errors with it off; every vacuity control
fails in both settings.

## Rank of trait-typed datatype fields (#317)

https://github.com/erniecohen/dafny/issues/317. For a field of an inductive
datatype constructor whose type is a trait that is not a reference type, the
option adds, in `BoogieGenerator.DataTypes.cs`, the axiom that a type-parameter
field already has: `BoxRank(field) < DtRank(#C(params))`, triggered on the
constructor term. The field's value is boxed, as a type-parameter field's is. Its
kind is **asserts**. It holds in the model above with `BoxRank($Box(v))`
interpreted as `DtRank(v)` for a datatype value, `Seq#Rank(v)` for a sequence
and `0` for any other value: a datatype or sequence value in the field is a
child of the constructor value, and any other value is a leaf. The fact is used
by `--trait-rank-decreases`, which makes such trait values comparable in
`decreases` clauses; without that option it relates the field to the
constructor only through a downcast (`x.next as L < x`). The argument, including
cycles through two datatypes that extend one trait and implementations of the
trait by classes and codatatypes, is in
[`docs/dev/design/317-datatype-trait-decreases.md`](design/317-datatype-trait-decreases.md).
The regression is `git-issues/github-issue-317.dfy`, whose `downcast` fixture
runs this axiom alone with an `ensures false` vacuity control.

## Function domains and extensionality (#374)

Since issue 716, `--additional-axioms` enables the same automatic
heap-independent extensionality rule as `--function-extensionality-axiom`.
The latter remains an independent opt-in. This changes only the option gate;
the model below covers the combined family without changing any axiom or premise.
Both options remain disabled by default, following the trial decision in
[issue 702](https://github.com/erniecohen/dafny/issues/702).

https://github.com/erniecohen/dafny/issues/374. A function value in the verifier
is a handle, and its application, precondition and reads parts are defined at every
box, not only at values of its parameter types. A lambda's application unboxes any
box to its representation type, so two lambdas over a datatype `D` that agree on
every `D` value still differ at a box of another datatype. Extensionality over `D`
contradicts that and proves `false`, even if it requires the two values to have
the same parameter type, because the existing selector axioms hold at every box.

### Encoding

With `--additional-axioms` (or `--function-extensionality-axiom`), in
`BoogieGenerator.FunctionDomains.cs`:

- A lambda's handle is `TagHandleN(d_1, ..., d_N, h, r, rd)`, where `d_i` is the
  `Ty` of its i-th parameter. Its selector axioms hold only where every
  argument `bx_i` satisfies `$IsBox(bx_i, d_i)`, and `$FunDomN(TagHandleN(...),
  bx...) <==> $IsBox(bx_1, d_1) && ...`. A handle built by `HandleN` keeps the
  original axioms. With the option off the translator does not emit `TagHandleN`,
  so the Boogie program is unchanged.
- A lambda whose parameters all have type `int`, `real`, `bool` or `ORDINAL`
  (not a subset type or a newtype of one) is built by `BasicHandleN`, with the
  same tags and domain, and without argument-domain guards on the selectors.
  Application now additionally requires the precondition, as described below. Its maps
  read each box only through an unboxing to that type, and every box unboxes to a
  value of the type, so its value at any box is its value at a box in its domain.
  Guarding these selectors costs proofs about integer lambdas: each application
  must show `$IsBox` of its argument, and that search can exhaust a proof's
  resource limit.
- A named function's `F#Handle` keeps its unguarded Apply, Requires and reverse
  axioms (its Reads axiom was already guarded), and its domain is its formals'
  types. `F` itself is constrained only by axioms guarded by `F#canCall` or by its
  formals' types, so its values outside its domain are free. Guarding these
  axioms forces each application to prove a subset-type constraint on its
  arguments. The `.requires` and `.reads` members of an arrow type are the
  exception, and their handles keep guarded selectors: their "function" is the
  Requires or Reads selector itself, which is constrained at every box. With
  unguarded selectors, `f.requires == F` for a total `f` makes `F#requires` true
  outside `F`'s domain, and so `F`'s postcondition hold there.
- `$ExactDom1(a, f) <==> (forall bx :: $FunDom1(f, bx) <==> $IsBox(bx, a))`: the
  domain is compared as a set of boxes, never as a `Ty` term. Distinct `Ty` terms
  can have the same boxes: `type MyInt = x: int | true` has a tag different from
  `TInt`, but a lambda over `MyInt` is an `int -> int`.
- For `T` among `int`, `real`, `bool` and `ORDINAL`, `$Is(f, T -> B) ==>
  $ExactDom1(T, f)`. In the verifier's model every box of the representation
  type is a value of `T`, and no Dafny type has a box set that strictly contains
  `T`'s.
- Two declarations marked `{:functionDomain "restrict"}` and
  `{:functionDomain "exactDom"}` get these axioms, and are checked to be static,
  body-less ghost functions of the default class with signatures
  `Restrict<A, B>(f: A -> B): A -> B` and `ExactDom<A, B>(f: A -> B): bool`:
  - `$FunDom1(Restrict(A, B, f), bx) <==> $IsBox(bx, A)`, and `Restrict(A, B, f)`
    agrees with `f` on `A` in application (its precondition and reads on `A` are
    already true and empty, by its result type `A -> B`, so no axiom states them);
  - `$ExactDom1(A, f) ==> Restrict(A, B, f) == f`;
  - `ExactDom(A, B, f) <==> $ExactDom1(A, f)`.
  With the option off they are opaque functions, so a program that does not
  declare them is unaffected either way.
- With `--additional-axioms`, ordinary arrow equality now triggers
  extensionality (issue 716). The original regression's `FunExt` is a trusted lemma in a
  test input; the checked explicit-call interface described below replaces
  that pattern for new library clients.
- With either `--additional-axioms` or `--function-extensionality-axiom`, which also turns the tags on, `==` and
  `!=` between total arrows of one argument translate to `$FunEq1(a, b, f, g)`
  instead of Boogie's `==`, with `$FunEq1(a, b, f, g) <==> f == g` and, triggered
  on `$FunEq1`,
  `$Is(f, a -> b) && $Is(g, a -> b) && $ExactDom1(a, f) && $ExactDom1(a, g) &&
  (forall bx :: $IsBox(bx, a) ==> Apply1(a, b, $OneHeap, f, bx) == Apply1(a, b,
  $OneHeap, g, bx)) ==> $FunEq1(a, b, f, g)`, as `Set#Equal` is used for sets.
  Its trigger is an equality between the functions themselves; an equality of
  sequences, sets or maps of functions needs the functions' equality first.

### Model

A function value of one argument is a pair of a box set `D` (its domain) and the
three maps on `D`. Outside `D`, its parts are given by a fixed extension of the
pair: at a box `b` whose unboxing to the representation type of `D`'s type,
boxed again, lies in `D`, its parts are its parts at that box; at any other box,
application is a fixed box, the precondition is false and the reads set is empty.
If `D` is the boxes of `int`, `real`, `bool` or `ORDINAL`, the first case covers
every box. `TagHandle1(d, h, r,
rd)` and `BasicHandle1(d, h, r, rd)` are `(boxes of d, the three maps restricted to
it)`; `HandleN` values keep their meaning as in the original model. The guarded
selector axioms hold by construction, and so do `BasicHandle1`'s unguarded ones,
because a lambda over a basic type is already that extension. A named function
`F` is interpreted outside its domain by the extension of the value `F#Handle`
denotes, which no axiom about `F` contradicts, since they all hold only inside its
domain; the unguarded `F#Handle` axioms then hold. `$Is(f, A -> B)` holds when application is total on `A` and maps
`A` into `B`, as before; it says nothing about boxes outside `A`. `Restrict(A, B,
f)` is `(boxes of A, f's maps restricted to it)`. If `D` is exactly the boxes of
`A`, restricting changes nothing, which is the `$ExactDom1` axiom. Two values with
the same domain whose applications agree on it are the same pair, because the
precondition of a total arrow is true on `A` and its reads set is empty. That is
the extensionality axiom, at `$OneHeap`, which is where total arrows are applied.

Application does not depend on the type arguments of `Apply1`, and a total
arrow's values do not depend on the heap. Two existing limits apply, and they
bound the argument:

- It is relative to the handles the translator emits, as the existing handle
  axioms are: a handle built from an arbitrary map can contradict the frame axiom
  with the option off.
- A lambda of an arrow type with empty reads, whose body uses `allocated`, can
  depend on the heap, which the model above excludes.

### Controls

`git-issues/github-issue-374.dfy` runs the positive program with the option off
(every `FunExt` precondition fails), with `--additional-axioms` and with
`--function-extensionality-axiom`; the negatives in
`Inputs/github-issue-374-negative.dfy` (the counterexample's full values, a
lambda over `int` viewed as `nat -> int`, a type-parameter domain, and `assert
false` after each live fact, including restrictions of datatype lambdas that differ
at a box of another datatype, equal named functions over a datatype and over
`nat`, a lambda equal to a named function, and equal lambdas over `int`) under both; and `Inputs/github-issue-374-axiom.dfy`,
whose equalities hold with either option and fail with both options off.
Every axiom above has a positive control, a lemma in these files that fails when
that axiom alone is removed: `Inputs/github-issue-374-positive.dfy` covers the
precondition and reads selectors of `TagHandle1` and `BasicHandle1` and the exact
domains of `bool` and `real`, and `Inputs/github-issue-374-axiom.dfy` that of
`ORDINAL`, which cannot instantiate a type parameter. The `{:functionDomain}` check
has a negative control, `Inputs/github-issue-374-malformed.dfy`, whose declarations
are each rejected under both options.
`git-issues/github-issue-34.dfy` (`Std.Axioms.FunctionExtensionality`) is
unchanged under both options. Under the axiom, its control that an uncalled
lemma cannot prove `f == g` becomes provable, as intended.


### Extensionality at every arity

The `--function-extensionality-axiom` translation also handles total arrows of
arity zero and arity greater than one. For arity `N`, `$ExactDomN(a_1, ..., a_N,
f)` compares `$FunDomN(f, bx_1, ..., bx_N)` with the conjunction of the `N`
box-membership predicates, universally over the argument tuple. `$FunEqN` is
Leibniz equality, just as `$FunEq1` is. Its extensionality axiom has the same
premises: both values have the total arrow type, both domains are exactly the
product of the operand's argument types, and their applications at `$OneHeap`
agree throughout that product. The two equality operands supply the trigger.
No result is asserted for partial or heap-reading arrows.

The product of basic domains (`int`, `real`, `bool`, `ORDINAL`) is exact for
any value of the corresponding total arrow type. The axiom uses a conjunction
of four-way tests on the argument types, rather than enumerating every product.
For nullary arrows the product is the singleton empty tuple, so pointwise
agreement is simply agreement of the two results. Products with an empty
component are empty: exactness compares sets of tuples, not separate type tags.
Two differently spelled products that are both empty can therefore be equal.

The model above extends componentwise. A value of arity `N` contains a domain
set of box tuples and its three selector maps restricted to that set. Canonical
extension unboxes and reboxes each component using its representation type.
`BasicHandleN`'s selectors without argument-domain guards are consistent with this extension when
every component is basic, including the empty tuple. Declared function handles
and guarded arrow-member handles follow the same rules as at arity one. Total
arrows have a true precondition and empty reads on their exact domain; pointwise
equality of results therefore identifies all three maps there. Extensionality
identifies the values without equating wider domains that merely agree on a
proper subdomain. The existing framing and variance axioms are unchanged.
This argument retains the existing restriction to translator-emitted handles.
The allocation-dependent lambda issue mentioned above was subsequently fixed
by the default checks described in `REVIEW.md`, "allocated in lambda expressions".

Both domain-tag options now emit exact-domain declarations at every arity.
`Restrict` and `ExactDom` annotations accept a total arrow with any number of
arguments, with type parameters `<A1, ..., An, B>` in that order. Restriction
uses the product of those argument types, not a tuple's datatype encoding.
The nullary domain is the singleton empty tuple; empty products compare as
sets of tuples.

### Checked explicit calls and the source library

`Source/DafnyStandardLibraries/function-domains/Functions.dfy` provides
`Std.FunctionDomains.Arity0` through `Arity4`. Each module exports `Restrict`,
`ExactDom`, `Restriction` and `Extensionality`. It is a separate, opt-in source
library: its own project enables `--additional-axioms`; it is not embedded in
the default standard-library binary. Verify it together with clients, as its
[README](../../Source/DafnyStandardLibraries/function-domains/README.md) describes.
No `assume`, `{:axiom}`, `{:verify false}` or unchecked lemma is added.

The library's `Restrict` has the checked body
`(x1: A1, ..., xn: An) => f(x1, ..., xn)`. The intrinsic accepts a body only
if it is exactly that resolved eta expansion: no precondition or reads
expression, the declared domain types in order, and exactly the corresponding
bound variables as arguments to the input function. The old body-less intrinsic
form remains supported. `ExactDom` is a compiler-defined, body-less predicate
with no source contract, interpreted by the existing exact-domain definition.
It is not a trusted source postcondition. The auditor reports zero findings for
this source library.

The new `{:functionDomain "equal"}` annotation accepts only a static ghost
predicate of two total arrows with those same type parameters, no other
specification, and the checked ordinary body `f == g`. It is not an assertion
of arbitrary source code. At a call of that predicate, an axiom derives its
truth from the same totality, exact-domain and pointwise premises used by the
automatic rule. Its checked definition then gives Leibniz equality. The
library uses `{:no_inline}` to keep the explicit predicate application in the
checked assertion, and a lemma body `assert Equal(f, g);` verifies the exported
`Extensionality` contract. With `--additional-axioms`, ordinary `f == g` also triggers the automatic
rule. The explicit-call rule still requires a call of `Equal`.

The model is the arity-general model above. A restriction's eta expansion
represents the original maps restricted to the requested product, so the
identity axiom for exact domains holds together with its checked definition.
The explicit-call axiom asserts only extensionality for those same values;
changing its trigger does not change the model. Its argument covers the earlier
axioms enabled by the shared option as well. The source `Extensionality` lemmas
require `(!new)` on domain type parameters: their pointwise quantifiers must
range over the full domain, independently of allocation. Result types remain
unrestricted. The intrinsic rule itself still checks boxed membership over the
whole product, not only currently allocated arguments.

The compiler hooks support arbitrary arities; the convenience source modules
cover zero through four. The full M1/M2 trial over the suite, standard library
and documentation, including resource-unit comparisons, remains open. Partial
and heap-reading extensionality use the separate explicit interfaces described
below. This stage does not establish default-on readiness.

`git-issues/git-issue-374-arities.dfy` covers arbitrary nullary and binary
values, a four-argument function using every basic type, subset lambdas,
named functions, datatype results, Leibniz substitution and empty products.
It verifies with either `--additional-axioms` or the standalone extensionality option. The negative input rejects
distinct functions, proper-subdomain and generic extensionality, partial and
heap-reading extensionality, and `assert false` after each live positive fact.
Both resolvers run these controls. No test adds a trusted lemma.

`git-issues/git-issue-374-domains.dfy` checks restriction, exactness and explicit
extensionality at arities zero, two and five, proper-subdomain restrictions,
empty products and basic-domain exactness. Its negative inputs retain the
wider-domain counterexample, distinguish ordinary equality from an explicit
call, and reject malformed signatures and bodies. Live nullary, binary,
five-argument, datatype and empty-domain contexts retain failing `assert false`
controls. `git-issue-374-library.dfy` verifies the source library and clients
under both options and both resolvers, audits it, and retains vacuity controls
for every convenience module.

### Pointwise agreement over domains containing references

`{:functionDomain "pointwise"}` defines a static, body-less ghost predicate
`Pointwise<A1, ..., An, B>(f: (A1, ..., An) -> B,
g: (A1, ..., An) -> B)`. It accepts no other specification, and neither a
source body, an `older` parameter, a partial arrow nor a heap-reading arrow is
allowed.
Rejecting `older` prevents an unchecked implicit allocation postcondition. The
predicate's own result must be plain `bool`, not a constrained Boolean type
that would add an implicit result postcondition. Like `ExactDom`, this is a compiler-defined predicate without a trusted source
postcondition. Its definition, triggered only by its application, is:

```
Pointwise(A1, ..., An, B, f, g) <==>
  (forall bx1, ..., bxn ::
    $IsBox(bx1, A1) && ... && $IsBox(bxn, An) ==>
      ApplyN(A1, ..., An, B, $OneHeap, f, bx1, ..., bxn) ==
      ApplyN(A1, ..., An, B, $OneHeap, g, bx1, ..., bxn))
```

There is **no allocation antecedent and no current-heap parameter**. The
quantifier covers every tuple in the mathematical product, including tuples
containing unallocated references. At arity zero it is equality of the two
nullary applications; an empty component makes it vacuously true. It does not
assert equality of function values or exactness of their domains.

The axiom has the additional antecedent `$Is(f, (A1, ..., An) -> B) &&
$Is(g, (A1, ..., An) -> B)`. This is a type condition, not an allocation
condition. In the arity-general function-value model above, interpret the
predicate at each correctly typed pair of total function values by the
formula. Its ordinary first-class function handle has that product as its
domain, true preconditions and empty reads. Outside that domain the axiom
imposes no definition, so the existing fixed extension of a handle still
supplies its selectors. In particular, quoting this predicate as a function
value does not constrain its application at ill-typed handles.

This supplies a definition in the existing model, without a new relation on
old function values or an extensionality rule. For total arrows, application
is heap-independent and total at every correctly typed tuple, so the formula
is precisely mathematical pointwise agreement. It does not extrapolate from
agreement on the currently allocated portion of a reference-containing domain.
The inner type guards are essential: application outside the argument product
remains unspecified. The arrows' result type is unrestricted; application equality is
ordinary boxed equality, with the existing typing and boxing axioms. This
argument retains the existing model's limits on translator-emitted handles
and heap-independent total arrows, and is compatible with the other families
enabled by the shared option.

`function-domains/Pointwise.dfy` supplies
`Std.FunctionPointwise.Arity1` through `Arity4`. Their `Extensionality` lemmas
require this predicate and exact domains, then prove equality by the existing
checked `Equal` call. Their conclusions follow from the previously documented
total-arrow extensionality rule with exactly its existing premises. No new
extensionality axiom or trusted source declaration is added. With both domain
options off, this definition is not emitted; the default library and programs
that do not supply this opt-in source API are unchanged.

The original `(!new)` pointwise lemmas remain useful: their ordinary `forall`
premise covers the full domain because that domain contains no references.
Dropping `(!new)` while keeping that premise would be unjustified. The new API
makes the stronger premise explicit instead.

Positive controls cover generic arguments and results, first-class predicate
values, named functions,
reference identity, datatypes and sequences containing references, mixed
products, restriction of a wider domain, empty products and allocation after
the premise is established. The intrinsic is also checked at arities zero and
five. Negative controls reject agreement only on allocated arguments, distinct
results, missing exactness, malformed intrinsic declarations, partial arrows
and heap-reading arrows. A heap-reading closure agrees with a captured snapshot
before a field update and differs afterward; their equality must fail. Live
calls in every new convenience module and an empty reference-domain product
retain failing `assert false` controls. Reference-domain vacuity controls take an
allocated reference witness, so their live contexts also cover inhabited
domains.

Partial arrows need a separate model of precondition agreement and application
outside that precondition; this total-arrow definition does not supply it.
Heap-reading arrows additionally need agreement across heaps and reads sets.
The M1/M2 resource-unit trial and precompiled-library packaging remain open.

### Explicit extensionality for partial arrows

`function-domains/Partial.dfy` adds the opt-in source API
`Std.PartialFunctionDomains.Arity0` through `Arity4`. It needs
`--additional-axioms`. Each module supplies `ExactDom`, `Pointwise`, `Equal`
and a checked `Extensionality` lemma. The compiler hooks support every arity;
ordinary equality and the automatic total-arrow rule are unchanged. This is a
partial-arrow milestone of https://github.com/erniecohen/dafny/issues/374,
based on https://github.com/erniecohen/dafny/pull/540 and through it
https://github.com/erniecohen/dafny/pull/530 and
https://github.com/erniecohen/dafny/pull/526.

Here `ExactDom` still means the declared argument product, not just the set
where the precondition holds. A wider value subsumed to a narrower arrow is
not silently restricted. `Pointwise(f, g)` means **both** agreement of the
preconditions on that whole product and agreement of results wherever the
common precondition holds. Its definition is:

```
forall bx1, ..., bxn ::
  $IsBox(bx1, A1) && ... && $IsBox(bxn, An) ==>
    (RequiresN(types, $OneHeap, f, bx1, ..., bxn) <==>
     RequiresN(types, $OneHeap, g, bx1, ..., bxn)) &&
    (RequiresN(types, $OneHeap, f, bx1, ..., bxn) ==>
      ApplyN(types, $OneHeap, f, bx1, ..., bxn) ==
      ApplyN(types, $OneHeap, g, bx1, ..., bxn))
```

This quantifies over every correctly typed tuple, without an allocation
antecedent. In the nullary case there is one tuple; two false preconditions
therefore describe the same nowhere-defined function, regardless of their
body expressions. Agreement only on the intersection of two preconditions
is insufficient. Result types are unrestricted.

The three new intrinsic names are `partialExactDom`, `partialPointwise` and
`partialEqual`. They accept only static ghost predicates with matching generic
partial-arrow parameters, a plain Boolean result and no other specification,
`older` parameters, opacity or fuel. The first two have no body. The last must
have the checked body `f == g`. At its explicit application the compiler derives
its truth from partial-arrow typing, exactness of both domains and the formula
above. The ordinary checked definition then supplies equality. No trusted
source lemma or source postcondition is introduced. The existing total-arrow
intrinsic signatures continue to reject partial arrows, and all these
interfaces reject heap-reading arrows.

#### Why the application equation changes

Previously even a tagged source lambda had a body equation at arguments where
its precondition was false. For example, two integer lambdas with precondition
`x >= 0`, and bodies `x` and `if x < 0 then 7 else x`, had different application
selectors at `-1`. Equating their handles while retaining those equations
would be inconsistent. A failed source call at `-1` does not make those Boogie
equations disappear.

Under the existing domain-tag options, the `ApplyN` equations of **both**
`TagHandleN` and `BasicHandleN` now additionally require `RequiresN`. The
precondition selector's sufficient direction and the reads membership equation
are unchanged. The argument-type guard of `TagHandleN` remains. For a total
arrow the additional premise holds everywhere in its domain, so this retains
its specified applications. With both domain-tag options off this path is not
emitted, and the original native translation is unchanged.

#### Representation and soundness argument

The total-arrow model extends as follows. At each arity, a value has a domain
`D` of boxed tuples, a precondition map `P`, a reads map `R` on `D`, and an
application graph `V` **only where `P` holds**. Heap-reading values may have
heap-indexed maps. A heap-independent partial value with exact domain `D`
has `R = {}` throughout `D`, and its `P` and valid results are independent of
the heap. Values are these mathematical tuples, rather than distinct identities
for different source expressions. Outside `D`, and for application outside
`P`, use a fixed extension of the tuple. In particular, no body value is stored
at an argument outside the precondition.

For every such model, and every pair satisfying the new premises, exactness
identifies the same `D`. The first conjunct identifies `P` everywhere in `D`.
The second identifies `V` at every point of its domain. Partial-arrow typing
identifies `R`: both are empty on all of `D`. Hence the tuples are identical,
as are all their fixed extensions. This proves Leibniz equality in every model
of this representation, without relying on how undefined application results
were chosen. It is not a claim that the new fact follows from the old,
unguarded lambda equations; those equations are precisely what must be weakened.

Compatibility with the existing encoding is checked component by component:

- **Lambda constructors.** Interpret the constructor using its tagged domain,
  the precondition and reads maps, and the body map restricted to the true
  precondition. The sufficient requires equation holds. The reads equation
  still holds on the entire declared domain. The revised application equation
  holds wherever it asserts anything, and imposes no body result elsewhere.
  For a basic domain, unboxing and reboxing extend the selectors as before;
  the application equation now applies only where the extended precondition
  holds. Source lambdas over basic types read arguments through these unboxings.
- **Named functions.** Their direct and reverse handle equations are unchanged.
  A declared function's definition and postconditions are constrained where its
  checked call permissions hold. Outside its precondition its result can be the
  fixed extension of its handle's graph; no checked source call grants a
  permission there. Outside its declared argument types the existing argument
  guards likewise leave it free. The arrow members remain a special case with
  their existing domain guards. `.requires` denotes `P`; `.reads` denotes `R`.
  For an effect-free receiver, `.reads` is total on the declared argument
  domain, including outside `P`. Partial-arrow typing makes `R` empty on that
  entire domain, so equality cannot change either member there.
- **Identity and selectors.** There is no injectivity axiom requiring distinct
  lambda maps or distinct named functions to have different handles. Equal
  tuples have equal requires, reads and valid application projections. Fixed
  extension makes congruence outside those regions consistent as well.
- **Typing and variance.** `$Is(f, A ~> B)` requires correctly typed results
  where the precondition holds. The partial subtype additionally has empty
  reads throughout `A`; the total subtype additionally has a true precondition
  throughout `A`. Restricting the argument view or widening the result view
  preserves those properties. The exact-domain premises are essential: empty
  reads and precondition agreement on a proper subdomain say nothing about
  the rest of a wider value. As with total arrows, a product of basic types
  has no proper superdomain, which justifies the additional basic-domain
  exactness instance for partial values.
- **Heaps and framing.** The existing empty-reads axioms transport requires
  between a good heap and `$OneHeap`; framing transports valid application.
  Thus the formula uses the whole heap-independent partial function, not an
  observation in just one current heap. Existing allocation consequences of
  application are guarded by its precondition. Sufficient allocation facts
  about captured values remain valid; unused captures need not distinguish
  extensionally equal values. The established restrictions on source lambdas
  observing allocation continue to apply.
- **Other intrinsic facts.** Total arrows are the special case `P = true`, so
  existing total extensionality and restrictions keep their interpretations.
  The new `Pointwise` is defined by the displayed formula on typed pairs and
  left unconstrained outside that signature, as for the total predicate. The
  new exactness predicate names the existing tuple-domain relation. No other
  family enabled by `--additional-axioms` asserts a result at a newly undefined
  application. The argument retains the existing boundary of well-formed,
  translator-emitted handles; it does not endorse arbitrary heap-dependent
  maps supplied to the native handle constructor.

This establishes the new explicit-call fact in the representation, rather than
assuming a generic extensionality theorem in the source library. A `~>` value
can retain a nonempty reads map or heap-dependent precondition, so the tuple
identification above does not apply to it. The later heap-reading interface
below instead compares all three selector maps across every translated heap.

#### Controls and limits

`git-issue-374-partial.dfy` checks the library from source, generic clients,
integer and subset domains, functions differing outside their precondition,
named functions, empty and inhabited preconditions, reference identity,
projection of the predicate, first-class predicate values and arities zero
through five. `--heap-free-lambda-facts` exposes the existing necessary
precondition facts at every heap for the subset-domain examples; the basic
integer reproducer also verifies with additional axioms alone.

The negative input retains failures for different preconditions in both
inclusion directions, overlap-only agreement, different valid results, missing
exactness, an omitted explicit call, invalid applications, heap-reading values,
and agreement only on allocated reference arguments. Live equality calls in
every convenience module retain failing `assert false` controls. Malformed
intrinsic declarations are rejected under both resolvers.

`git-issue-374-partial-probe.dfy` adds a fresh predicate and axioms asserting
that predicate at application terms outside the precondition. Interpreting the
fresh predicate as true extends **every** original model, irrespective of the
old selectors. Thus the probe adds terms but no constraint on any original
symbol. The live vacuity controls must still fail with it. Restoring an
unguarded lambda application equation makes these controls prove `false`,
which detects that mutation without making an invalid source call.

At that milestone, automatic partial-arrow equality, partial restriction helpers,
stronger source introduction rules for reference-containing preconditions,
precompiled-library packaging and the M1/M2 resource-unit trial remained open. Heap-reading
extensionality remains out of scope.

### Automatic partial equality and restriction

The next milestone depends on https://github.com/erniecohen/dafny/pull/542.
With `--function-extensionality-axiom`, `==` and `!=` between heap-independent
arrows also use `$FunEqN` when either operand is partial. Its new implication
has exactly the explicit partial rule's premises: both values have partial-arrow
types at the comparison's type arguments, both domains are exact, and
`PartialAgreement` holds over the full boxed product at `$OneHeap`. The existing
`$FunEqN <==> f == g` definition is unchanged. Mixed total/partial comparisons
are included; `~>` operands have no automatic rule. This changes no translation
when the automatic option is off. In particular, additional axioms alone still
require an explicit equality-predicate call.

`{:functionDomain "partialRestrict"}` supplies partial restriction at every
arity. It accepts only a static ghost function over generic partial arrows,
with no other specification, and the checked body
`(x1: A1, ..., xn: An) requires f.requires(x1, ..., xn) => f(x1, ..., xn)`.
The validator checks resolved declaration/parameter identities, argument order,
types and arity, and rejects a missing body. The convenience modules
`Std.PartialFunctionDomains.Arity0` through `Arity4` add `Restrict` and checked
`Restriction` lemmas. No trusted source declaration or unchecked source
postcondition is added.

In the preceding graph model, restriction takes `(D, P, R, V)` to
`(A, P|A, R|A, V|A)` for the requested argument product `A` contained in `D`.
The checked input type makes `R|A` empty. The checked lambda body supplies domain exactness and application equality
where its precondition holds, using the existing tagged-constructor equations.
Its intrinsic axioms add only precondition equality throughout `A` and identity
if `A = D`. They quantify over
all heaps and selector type indices, as the existing total restriction does.
They impose no equality between undefined application results of a restriction
and its original wider value. For equal domains the representation itself is
unchanged, so identity is valid, including undefined extensions. Empty products
and the nullary singleton use the same argument. Total restrictions retain
their existing axioms byte for byte.

These facts hold in the same representation with all existing optional axiom
families: restrict the original precondition, empty reads and defined graph,
and use the fixed extension of that new tuple outside them. Guarding the
application equation is essential; preserving raw lambda body results outside
its precondition would distinguish equal partial values. The automatic rule
adds only a new trigger for the tuple-identification argument already used by
the explicit rule. This is a written encoding argument with regression
controls, not a mechanized metatheory.

`git-issue-374-partial-equality.dfy` checks automatic equality and inequality at
arities zero through five, named/lambda agreement, empty preconditions and mixed
arrows, with both resolvers and explicit option-off controls. Its negative
input rejects differing preconditions/results, proper-subdomain agreement,
allocated-only agreement, heap-reading values and invalid calls. Live automatic
equalities at every tested arity retain failing `assert false` controls.
`git-issue-374-partial-restrict.dfy` verifies all source helpers and generic
clients, proper-subdomain restriction, idempotence and the compiler's fifth
arity. It has live vacuity, non-identity, non-totality, differing-precondition,
invalid-call and malformed-intrinsic controls. Existing partial probes continue
to exercise undefined applications without adding a constraint on old symbols.

Precompiled-library packaging and the M1/M2 resource-unit trial remain open.
Heap-reading extensionality is described below. Concrete lambda precondition
introduction still uses the existing additional-axioms and heap-free-lambda
options where those are needed; the automatic equality rule itself does not
change those introduction rules.

### Quantified preconditions over reference-containing argument types

The next source-introduction slice of
https://github.com/erniecohen/dafny/issues/374 extends the existing
`--heap-free-lambda-facts` selector, rather than adding an extensionality axiom.
For example, partial functions over `seq<Cell?>` can express equivalent
preconditions using `forall i: int | 0 <= i < |xs| :: xs[i] != null` and
`!(exists i: int | 0 <= i < |xs| :: xs[i] == null)`. With both
`--additional-axioms` and `--heap-free-lambda-facts`, their full-domain agreement
can now be established and the existing explicit partial extensionality lemma
can be called. The same selection applies to quantifiers in a lambda's body.

The justification is the existing stronger well-formedness check, not a new
unchecked premise. A quantifier over a type for which `MayShowReferences` is
false has the same typed domain in every heap: its values are allocated in
every heap, so its allocation antecedent cannot change that domain. Recursing
through its range, term and attributes excludes heap observations inside it.
The lambda is consequently checked in an arbitrary good heap with only its
formals' type membership, including when those formals contain references.
The permissions exported by the existing rule use exactly these premises.
Necessary precondition facts still use their existing capture guards, and
partial-arrow framing transports the fact to `$OneHeap`. No arrow-domain,
selector, extensionality or restriction axiom is changed. The established
domain-and-graph model and all its guards therefore continue to apply.

The existing `LambdaFactsInEveryHeap` decision is used by both checking and
export. The bounds metadata prevents an unrestricted type parameter from
gaining eligibility merely because a substituted copy uses `int`: the original
lambda did not receive the stronger check. `Substituter` preserves the source
types of allocation-free and collection pools, and preserves the recognized
scalar pool kinds. Unsupported pools are rejected conservatively rather than
inferring provenance from their substituted expressions. Substitution can only
lose eligibility. Both options remain
default-off. With `--heap-free-lambda-facts` off the generated verification
program is unchanged, including under the other function-domain options.
Reference-containing bound types, heap observations, nested lambdas and
statement expressions remain outside this stronger rule.
This is not heap-reading extensionality or automatic default-on readiness.

`git-issue-374-reference-preconditions.dfy` covers universal, existential and
nested quantifiers, captured references, datatype and `(!new)` binders,
calls inside quantifiers, and quantifiers in the body. Both resolvers check
the positives and negative controls; disabling the stronger option retains
the missing proofs. The negatives reject different preconditions, different
results, a missing explicit equality call, an invalid application and the
still-excluded reference-containing binder. Live partial and total equalities
retain failing `assert false` controls with an inhabited reference argument.
Independent C# and JavaScript execution checks the compiled quantified
precondition as well.

`FunctionDomainQuantifierTests` resolves generic quantified preconditions with
both resolvers, then applies the real type substituter. Instantiation preserves
eligibility for `(!new)` parameters and cannot grant it to an unrestricted
parameter whose original bound type remains in a collection pool.

### Allocation-independent collection comprehensions in lambdas

The same opt-in stronger source rule now selects `set`, `iset`, `map` and
`imap` comprehensions with recognized allocation-independent bound types.
For example, partial functions on `seq<Cell?>` can use equivalent preconditions
`(set i: int | 0 <= i < |xs| && xs[i] == null :: i) == {}` and
`{} == (set j: int | j < |xs| && 0 <= j && xs[j] == null :: j)` before calling
the checked explicit partial extensionality interface. Lambdas returning sets
of sequence elements can also establish full-domain agreement. The option is
still `--heap-free-lambda-facts`, default false; the explicit function-domain
interface still additionally needs `--additional-axioms`.

The soundness derivation is unchanged: binding a type whose values cannot
contain references has the same typed domain in every heap. Selection requires
the same preserved source-bound types or scalar kinds as for quantifiers;
a substituted unrestricted type parameter cannot gain an unchecked permission.
The recursive scan includes range, terms, attributes and both sides of a general
map comprehension. Nested lambdas and heap/allocation observations remain
excluded. This only broadens the selection of lambdas receiving the stronger
well-formedness check. Collection finiteness, child definedness, map key-collision
checks and result typing remain checked by the ordinary source translation,
now under the selected lambda's arbitrary good heap and without formal
allocation assumptions. Their existing checked facts justify the permissions
exported under those same premises. No collection, selector, framing, domain,
extensionality or restriction axiom changes.

`git-issue-374-comprehensions.dfy` checks finite and infinite set/map and general-map
preconditions, set-valued and map-using Boolean bodies, captured references and `(!new)`
binders with both resolvers. The negative controls retain different domains,
different results, missing explicit equality, invalid application, reference
binders and conflicting map keys. Three live total and partial equalities
retain failing `assert false` controls with inhabited reference arguments,
including a general-map body. C# and
JavaScript independently execute finite set/map comprehensions against a fixed
expected result. The real-substitution unit tests cover all three binder kinds
with both resolvers and both generic type characteristics.

Selection alone does not make all collection equivalences automatic. Empty
set-comprehension preconditions and collection-valued results have additional,
separately selected encodings described below. Precompiled API packaging and
the full M1/M2 qualification remain separate. Heap-reading extensionality is
described below.

### Explicit heap-reading extensionality (issue 374)

`function-domains/Heap.dfy` supplies `Std.HeapFunctionDomains.Arity0` through
`Arity4`. The `heapExactDom`, `heapPointwise` and `heapEqual` intrinsics support
all arities, with the same checked static-ghost signature discipline as the
partial-arrow intrinsics, using matching generic `~>` arguments. Only
`--additional-axioms` enables these facts. The separate automatic
`--function-extensionality-axiom` option is not extended to heap-reading arrows.
No source body-less lemma or source axiom is introduced; the convenience
`Extensionality` lemmas are checked from `Pointwise`, exactness and `Equal`, whose
ordinary body is `f == g`.

For types `A_1, ..., A_n, B`, `Pointwise(f,g)` means, for **every Boogie heap**
`H` and every boxed tuple `x` satisfying the allocation-independent argument
membership tests:

- `Requires(H,f,x) <==> Requires(H,g,x)`;
- `Set#Equal(Reads(H,f,x), Reads(H,g,x))`, including outside the precondition;
- `Requires(H,f,x) ==> Apply(H,f,x) == Apply(H,g,x)`.

There is no good-heap, allocated-capture, allocated-argument or successor-heap
antecedent. It is intentionally a strong sufficient condition; it makes no
claim that agreement only in observable states implies equality. In particular,
the original guarded source-lambda precondition facts alone do not cover
arbitrary heaps. The checked all-heaps source-introduction rule below supplies
a bounded extension; other valid source-level equivalences remain beyond this
interface. A current-heap quantifier cannot replace this premise: a closure
reading `c.value` and one returning a captured snapshot can agree now, with the
same declared reads set, and disagree after a write.

**Model and compatibility.** Extend the partial-arrow tuple model above to
`(D,P,R,V)`, with `P(H,x)` and `R(H,x)` indexed by every translated heap on `D`,
and `V(H,x)` stored only where `P(H,x)` holds. Use the same fixed extensions
outside `D` and outside defined applications. Exactness supplies the same `D`;
the new agreement premise supplies equal maps, so the tuples are equal. This is
Leibniz equality, independent of the static arrow view, not a new equality
relation. Results do not acquire a tag, so result covariance is unchanged.

The tagged/basic constructors and named-handle projections are compatible for
the same reasons as in the partial model: no constructor injectivity or
source-identity disequality is asserted, `Requires` construction is sufficient,
`Reads` is projected throughout the declared domain, and application equations
are guarded by `Requires`. The selector triple is now compared in every heap,
so no transport from `$OneHeap` or empty-reads premise is needed. Existing frame
axioms compare these same selector maps across successive good heaps and hence
respect tuple equality. `$Is` still checks result membership where the
precondition holds; contravariance only changes the visible included argument
product and preserves `D`. `$IsAlloc` is not defined by the reads set: capture
allocation remains a sufficient fact with the existing reads/result allocation
consequences. Identifying equal full selector graphs preserves those
consequences, including when one construction has an unused capture; no
allocation fact is inferred merely from agreement on a subset of heaps.
As above, this model concerns translator-generated, well-formed function values,
not arbitrary inconsistent raw-map arguments supplied directly to Boogie.

**Controls.** `git-issue-374-heap.dfy` checks mutable captured and argument reads,
arities zero through four, generic exact-domain use, selector projection and
equality preserved across an update, under both resolvers. Negative controls
retain different results, preconditions, reads sets and domains, current-heap
snapshot agreement, and a forbidden application. Live `assert false` controls
follow successful heap-reading extensionality and applications. Malformed
intrinsics remain rejected. Runtime comparisons use independent C# and
JavaScript closures before and after an update. The ordinary option-off
translation is unchanged because intrinsic recognition and these facts remain
inside the existing `AdditionalAxioms` gate.

### Collection-valued partial-function results

The hidden, default-off `--function-collection-results` option, together with
`--additional-axioms`, exposes native collection equality when checking the
explicit heap-independent partial-function or heap-reading `Pointwise` premise. The existing
`--heap-free-lambda-facts` option is still needed for source lambdas whose
full-domain well-formedness uses reference-containing inputs. Neither option
weakens that well-formedness obligation. For example, reordered finite-map
comprehensions and an image set unioned with the empty set can establish the
same result at every input without a separate source quantifier supplying
collection selectors. Finite/infinite sets and maps are covered. This option
does not change automatic total-function extensionality.

**Conservative encoding argument.** For each arrow arity, a fresh predicate
`$FunctionResultEqN(x, y)` is defined to be boxed Leibniz equality `x == y`.
Each native collection representation `C` receives this guarded instance:

```text
x == Box(UnboxC(x)) && y == Box(UnboxC(y)) ==>
  (FunctionResultEqN(x, y) <==> CollectionEqualC(UnboxC(x), UnboxC(y)))
```

The collection equality on the right is the existing set/map extensional
equality. If `x == y`, the unboxed values are identical and collection equality
is reflexive. Conversely, the existing native extensionality axiom turns
collection equality into native equality; congruence of boxing and the two
round-trip premises then give `x == y`. Every old model therefore extends by
interpreting the fresh predicate as equality. The guards avoid imposing any
condition on wrong-representation unboxing. All source-domain, precondition,
allocation and heap premises remain unchanged, and results are compared only
where the common precondition holds. No result fact is supplied at undefined
applications. The encoding only introduces selector terms and triggerable
instances of existing facts. It is opt-in because these terms can affect proof
costs, even though the instances are already theorems.

With the option off, the translator emits the previous boxed equality and no
new predicate or instances. With `--additional-axioms` off, the new option has
no effect. The regression has successful finite/infinite set/map equalities,
a binary captured-input case and a genuinely partial precondition. Negative
controls distinguish values, keys, sets and preconditions; two live equalities
retain failing `assert false` controls. Independent C# and JavaScript runs check
finite results. This does not make arbitrary logically equivalent
comprehensions automatic, nor remove the need to establish the full-domain
premise. Empty-comprehension preconditions use a separate selector below.

### Empty set-comprehension preconditions

The hidden, default-off `--set-comprehension-emptiness` option, together with
`--additional-axioms`, translates a supported set comprehension compared with
an empty set directly as absence of a range witness. For example,

```text
(set i: int | 0 <= i < |xs| && xs[i] == null :: i) == {}
```

can establish the same partial-function precondition as
`forall i: int | 0 <= i < |xs| :: xs[i] != null`, even when `xs` contains
references. The existing `--heap-free-lambda-facts` option is still needed for
these lambdas' full-domain facts. Finite and infinite sets, image terms,
multiple binders, either operand order, and equality/disequality are covered.
The rewrite also applies outside lambdas. It adds no axiom and does not change
function equality, domain tags or the source well-formedness rule.

**Derivation and scope.** In a well-formed comprehension `S = set x | R :: T`,
membership is `y in S <==> exists x :: D(x) && R(x) && y == T(x)`, where `D`
is precisely the translator's existing bound-variable type/allocation domain.
A range witness supplies a defined value `T(x)` and therefore a member.
Conversely, a member supplies a range witness. Thus

```text
S == {} <==> forall x :: D(x) ==> !R(x)
```

and disequality is the negation. The translator uses the original bounds,
type restrictions, allocation-independence flags, attributes and triggers.
It retains the original AST for `CheckWellformed` and `CanCallAssumption`, so
image definedness, range definedness and finiteness obligations remain checked.
An unused image term in the resulting Boolean formula is not permission to
skip its source checks.

Selection reuses `HasHeapIndependentComprehensionDomain`, including preserved
source-bound provenance. Reference-containing binders retain their old encoding;
substitution cannot newly enable a binder that lacked the stronger source
check. Finite comprehensions additionally require finite witness bounds.
Consequently their checked source facts establish the finite image without
an extra allocation-carrier premise. Finite images with unbounded witness
domains retain their existing representation, even when the image itself has
a finite carrier. Infinite sets need no finite-image materialization. This is
a bounded consequence of existing collection definitions, not a new admission
rule for arbitrary characteristic maps. Disabled or ineligible cases take the
old translation path before generating fresh variables.

`git-issue-374-emptiness.dfy` exercises equivalent universal/existential
preconditions, captured inputs, both polarities and operand orders, subtype
bounds, multiple binders and a vacuous image call. Negative controls retain
nonempty ranges, mismatching nonempty displays, different preconditions, invalid
image/range calls, and two live false assertions after successful extensionality
and inhabited applications. Both resolvers are covered. Independent C# and
JavaScript runs compare the compiled conditions and valid function calls.
Boogie oracles check that the option is inert without additional axioms, and
that the excluded binder/finite-image shapes retain their old encoding.

The emptiness rewrite itself does not strengthen heap-reading source introduction.
Without the separate checked all-heaps rule below, child permissions
still depend on the source's checked argument-allocation and formation-heap
premises, and necessary range facts retain capture guards. The all-heaps
`Pointwise` condition deliberately covers states where those premises do not
hold. Removing such guards would export facts that the existing source check
did not establish. A separate stronger check and matching capture/permission
rules are needed before that boundary can be extended; agreement over only
allocated or reachable heaps is not a substitute for the existing interface.


### Checked all-heaps source introduction (issue 374)

The missing premise is `CanCall(range)[H,x]`, together with the permissions of
reads expressions and of the body under the range, for **every** translated heap
`H` and typed argument tuple `x`. The old source check establishes these only
for good successor heaps and allocated arguments. Necessary range recovery
additionally assumes allocated captures. Those premises cannot establish the
unrestricted `HeapFunctionDomains.Pointwise` condition above.

The stronger rule uses the existing opt-in `--heap-free-lambda-facts` together
with `--additional-axioms`. For an eligible source lambda, havoc an arbitrary
heap without assuming goodness, succession, or argument allocation. Check the
reads expressions, range, body under the range, and result constraints,
all in that same arbitrary heap,
retaining the formation context and the captured values' heap-independent type
facts. Export the checked child permissions under argument type membership
alone. Reads permissions and the finite footprint view are checked before the
range and exported even where it is false, as `Pointwise` requires. Recover the
declared range under those same premises and the captures'
type membership, without a capture-allocation premise. Family equality, layer
and selector indices remain unchanged.

Derivation: the check proves `C(H,x)` and `R(H,x) ==> C_body(H,x)` for arbitrary
`H,x` under precisely these remaining premises. Interpret the source handle's
precondition map as `Types(x) && (C(H,x) ==> R(H,x))`. The checked permission
makes this equal to `R(H,x)` on the declared domain. Its reads map and defined
body map are the existing source translations, so two such lambdas can prove
all three conjuncts of `Pointwise` in the existing domain/precondition/reads/
defined-results tuple model. This introduces checked local permissions and a
source range equation, not an assertion that arbitrary heaps are good or that
captures or arguments are allocated. It does not replace the all-heaps premise
by agreement in observable states.

Selection is deliberately conservative. Reads clauses support references,
finite sets and the reference sequences and multisets described below. Infinite
reference sets and pure function-valued frames are admitted under a
heap-independent finiteness witness (issue 703, below); arbitrary non-good heaps
do not themselves supply a finite allocation universe.
The sequence-frame extension below preserves their finite collection-to-footprint
meaning while strengthening their source checks. Plain `int`, `real` and `bool` mutable
fields have total native unboxings even in a non-good heap; refined or
reference-bearing fields do not supply source membership there. Heap-independent
static calls are eligible only with reference-free source signatures and actual
arguments, so their existing argument-allocation assumptions are trivial.
Old/labeled heaps, allocation observations, nested lambdas,
statement expressions, higher-order applications and other calls retain the
old rule. Source types as well as instantiated types are inspected so generic
substitution cannot newly license a check that the original lambda never had.

Exact lets in a supported field-reading lambda's body, precondition or reads
frame use the same arbitrary-heap check. All right-hand sides, the body and
attributes must independently pass the expression filter. Nested and parallel
bindings, reference aliases and datatype patterns retain the existing evaluation
and pattern rules. Let-such-that keeps its previous guards.

The existing exact-let WF rule checks each right-hand side, its subset constraint
and its pattern before assuming the binding equality and checking the substituted
body. It explicitly discards the bound locals' type antecedent rather than
assuming it. Reusing that rule in the arbitrary heap therefore supplies neither
an unchecked subset membership nor allocation of a bound reference. In particular,
`var n: nat := c.x; n` needs nonnegativity in that same heap; a condition known
only where the lambda was formed does not suffice. Binding a reference alias
also grants no allocation premise. The existing translation substitutes the
checked right-hand sides into call permissions and values, so no new global axiom
or selector equation is needed. Both `--additional-axioms` and
`--heap-free-lambda-facts` remain required, and neither option alone changes the
arbitrary-heap treatment of these lets.

`git-issues/git-issue-374-all-heaps-lets.dfy` exercises body, precondition and
frame bindings, nested and parallel lets, patterns, reference aliases and checked
subset bindings in both resolvers, with C# and JavaScript execution. Its controls
reject invalid bindings/calls/frames, distinguish reads/preconditions/results and
snapshots, and retain live false assertions after successful extensionality.
Shape tests retain unsupported-child, attribute and source-type restrictions.

The exclusions matter: a `nat` field can contain a negative raw integer in a
non-good heap, and an unallocated reference is not an allocated captured value.
Exporting ordinary source type or allocation consequences at those states
would not be justified. No such consequence is added by this rule. A lambda
whose body needs only a current-state invariant must prove that condition again
in the arbitrary heap, or fail its stronger source check.

The regression `git-issues/git-issue-374-all-heaps.dfy` proves captured,
argument-dependent, nullable, binary, receiver, real and boolean cases under
both type-system settings, and exercises the compiled lambdas independently in
C# and JavaScript. Its negative input rejects invalid range/body/result checks,
different preconditions, reads and results, a refined-field claim, and a claim
based only on a current-state snapshot. Two live `assert false` controls follow
successful extensionality and application. Translation controls inspect the
checked heap and compare option-off and excluded source shapes. Resolver unit
tests also check that generic substitution does not broaden eligibility.

### Inductive datatype children in all-heaps source introduction (issue 374)

With both `--additional-axioms` and `--heap-free-lambda-facts`, ordinary
inductive datatype constructors, destructors and constructor discriminators
can occur inside an eligible field-reading lambda's reads expressions,
precondition or body. This includes tuples and nested/recursive inductive
values. For example, the checked permission for a preconditioned call in
`Pair(Step(c.x), 1)` can establish all-heaps agreement with
`Pair(c.x + 1, 1)` under the shared precondition `c.x > 0`. Simple constructor
identities can already prove without this extension; the added source check
supplies child-call permissions where the old conservative selection could not.

**Derivation.** An inductive constructor is a heap-independent Boogie function
of its translated arguments. Its existing well-formedness rule checks each
explicit argument and its instantiated formal's subset constraint using the
same expression translator as the enclosing lambda. A destructor is a pure
projection, and a discriminator is a pure constructor test. A destructor that
is not defined for every constructor retains the existing constructor-availability
assertion. Complete destructors retain the exhaustive constructor fact justified
by the receiver's inductive type membership. None of these operations requires
the checked heap to be good, a successor of the formation heap, or to allocate
the value or its components. Heap-independent source type membership is distinct
from allocation: captured/reference/generic components need no new allocation
premise. The arbitrary-heap lambda formal setup continues to use type membership
without allocation, including when a formal is a reference or datatype.

Selection only admits these expressions to the stronger existing source check;
it does not replace their translation or assert their well-formedness. Reads
expressions are checked before the range, and body expressions under the range,
all in the same arbitrary heap. Recursive inspection still rejects refined,
generic and datatype-valued mutable fields, reference-bearing or heap-reading
calls, and other unsupported children. In particular, a destructor of a
heap-stored datatype does not acquire a typing fact about that raw heap value.
Both option gates precede selection, so either option being off takes the
previous path without generating any new variables or obligations.

Constructors with any defaulted formal remain excluded, even when all arguments
are supplied explicitly. Existing default-expression checking relies on the
default's declaration context rather than rechecking it as an arbitrary-heap
child. Codatatype construction/projection/testing retains its separate
productivity and deferred-membership rules. Invariant-bearing datatypes retain
their raw/finished-value checks. Eligibility consults the original constructor
or member declaration, which substitution preserves, so instantiation cannot
silently remove these exclusions. No new global axiom, equality rule or
assumption about a raw heap box is introduced.

`git-issue-374-datatype-children.dfy` checks constructors, tuples, nesting,
recursive values, complete/partial destructors, discriminators, subset
arguments/results, generic/reference components, reads expressions and reference
lambda parameters under both resolvers. Negative controls retain argument
preconditions/subsets, destructor availability in the range/body/frame, reads
coverage, distinct results/preconditions/frames and snapshot disagreement.
Two live false assertions follow successful extensionality and inhabited
applications. C# and JavaScript executions compare compiled results before and
after a field update. The Boogie oracle checks the unrestricted heap domain and
absence of reference/datatype/generic allocation premises. Resolver tests cover
all selection exclusions and their preservation through substitution.

This is bounded source-introduction support. It does not add automatic
collection equivalence or admit infinite/function-valued frames, defaulted
constructors, codatatypes, member invariants, or other unsupported children.

### Immutable collection updates in all-heaps source introduction (issue 374)

With both `--additional-axioms` and `--heap-free-lambda-facts`, immutable sequence,
finite/infinite map and multiset updates may occur in an eligible field-reading
lambda's reads expressions, precondition or body. For example, a preconditioned
call in `[0][0 := Step(c.x)]` can establish all-heaps agreement with
`[0][0 := c.x + 1]` under the shared precondition `c.x > 0`. This is a
child-permission extension, not a new collection-equivalence rule.

**Derivation.** A resolved `SeqUpdateExpr` denotes one of four existing pure
operations: `Seq#Update`, `Map#Build`, `IMap#Build`, or multiset multiplicity
replacement. Its well-formedness rule checks the collection, index/key and
replacement/count using the enclosing expression translator. Sequence indices
must be in range; map/multiset keys and sequence/map replacements keep their
instantiated subset constraints; multiset counts must be nonnegative. These
checks are already emitted with the supplied translator and remain in the same
arbitrary heap. The existing permission expression is the conjunction of the
three children's permissions. No check or translation is replaced.

Sequence replacement preserves the original finite length and changes only the
selected, checked element. A finite map update adds at most one key to its finite
domain; an infinite map update needs no finiteness premise. A multiset update
changes one multiplicity to a checked nonnegative integer and therefore preserves
finite support and natural multiplicities. These operations are heap-independent
functions of well-typed collection values, keys and replacements. Reference or
generic components need type membership, not allocation in the checked heap.
No finite allocation universe or goodness/succession assumption is required.
The original source typing checks remain responsible for the input collection;
update results generalize the collection's outer constraints, and the enclosing
lambda's requested result constraints remain separately checked.

All three children must pass the existing arbitrary-heap expression filter.
A refined scalar index/replacement or a mutable collection-valued field remains
excluded: a raw value read from a non-good heap need not have its source type.
The field declaration's original type is retained by the existing filter, so
instantiating a generic field with a scalar cannot newly grant eligibility.
Heap-reading/reference-bearing calls, higher-order applications, previous heaps
and other unsupported children retain their old rules. Structural updates of
captured or parameter collections remain eligible across generic substitution.

The stronger source check still checks reads expressions before the range and
checks the body under the range, including its result constraints. Thus a true
current-state bound or multiplicity cannot license an unchecked update in another
heap, and a false precondition does not excuse an invalid reads expression.
Both option gates precede selection; either option being off follows the old
path without new variables, checks or facts. No global axiom or unchecked
membership/allocation assumption is introduced. Array assignments and datatype
updates use different AST forms and are unaffected. In particular, support for
infinite map *values* does not admit infinite or function-valued reads *frames*.

`git-issue-374-collection-updates.dfy` checks all four update forms, new map keys,
updated keys/counts, nesting, subsets, generic/reference components, reads
expressions, preconditions and lambda parameters under both resolvers. Negative
controls retain index, call-precondition, subset, multiplicity, frame and result
checks, distinct results/preconditions/reads and snapshot disagreement. Live
false assertions follow successful extensionality and inhabited sequence, map
and multiset applications. Independent C# and JavaScript runs compare updated
values across a field change. The Boogie oracle checks the unrestricted heap
domain and absence of reference/generic/collection allocation premises. Resolver
tests exercise every child position and generic substitution.

Infinite/function-valued frames, other unsupported children and automatic
completeness for general collection equivalence remain separate.

### Bitvector fields in all-heaps source introduction (issue 374)

The existing all-heaps check admits unrefined `int`, `real` and `bool` mutable
fields because their native unboxing is total even when the heap is not good.
An unrefined `bvW` field has the same property: for positive widths its unboxing
has the native Boogie bitvector sort, whose every value is a member of `bvW`;
the existing bitvector membership and allocation axioms have no heap-goodness
premise. No new membership axiom is needed. Width zero is excluded: `Bv0` is
represented by Boogie `int`, so total native bitvector unboxing does not justify
its singleton source semantics in an arbitrary heap.

It is therefore sound to admit an unrefined bitvector field to the same stronger
source check. That check still proves reads, range, guarded body and result
well-formedness in an arbitrary heap before exporting any permissions or range
equation. In particular, division, shift, conversion, null-dereference and
result constraints must still be proved there. No arbitrary raw heap box is
asserted to equal the boxing of its unboxing. The rule is about the native
field value, not representation canonicity.

Both the field declaration's original type and the selected expression's type
must normalize, retaining constraints, to an actual positive-width
`BitvectorType`. A subset type or newtype over bitvectors does not qualify; nor does a generic field that
becomes a bitvector after substitution. A non-good heap need not satisfy such
source refinements. This admission remains gated by both `--additional-axioms`
and `--heap-free-lambda-facts`, and adds no automatic equality rule or change to
the full all-heaps `Pointwise` premise.

### Allocation-independent quantifiers in all-heaps source introduction (issue 374)

The scalar-field rule above previously excluded every quantifier, so it could
not recover a lambda's declared quantified precondition at arbitrary heaps.
For example, `forall i | 0 <= i < |xs| :: xs[i] > c.x` and the negation of
the corresponding existential express the same precondition, but their source
permissions and necessary range equations retained good-heap/allocation guards.
Those guarded equations do not establish all-heaps `Pointwise`.

The extension admits only universal and existential quantifiers whose resolved
bounds pass the existing allocation-independent domain check. That check
requires both the instantiated bound type and the preserved source-bound type
to be reference-free, or a bound kind that can originate only at such a type.
The range, term, attributes and split quantifiers must recursively satisfy the
same arbitrary-heap expression restrictions as the surrounding lambda.
Reference-containing binders and unknown bound metadata remain excluded.
Collection comprehensions are covered by the extension below.

Derivation: the quantifier's typed domain is independent of allocation, so its
ordinary bound-variable allocation premise is trivial, even when the heap is
not good. Its range and term are checked by the existing quantifier
well-formedness rule in the enclosing lambda's arbitrary heap. Their checked
permissions therefore hold for every typed bound value in that same heap;
universal introduction supplies exactly the quantifier's child permissions.
The enclosing lambda then recovers its range by the existing checked rule,
with no additional good-heap, heap-succession or capture-allocation premise.
No assertion that an arbitrary heap is good and no new global axiom is needed.
Source-bound provenance prevents substitution from granting permissions that
the original generic lambda never checked.

The regression `git-issues/git-issue-374-all-heaps-quantifiers.dfy` checks
universal/existential duals in preconditions and boolean results, captured
reference sequences indexed by integers, guarded calls, multiple binders,
binary arrows and boolean domains under both resolvers. Its negative input
retains invalid quantified calls, missing frames, different preconditions,
reads and results, refined fields, snapshots and result constraints. Two live
`assert false` controls follow proved equality and valid applications.
C# and JavaScript independently exercise the compiled finite quantifiers
before and after field updates. Translation controls retain both option gates,
excluded-shape identity and the unrestricted checked heap domain.

This selection does not make arbitrary quantified equivalences automatic.
Every source and split quantifier must retain recognized bound metadata;
otherwise the previous rule is kept. Alternating nested quantifier proofs can
still require further encoding work. Broader call
and field admission, automatic heap-reading equality/restriction, precompiled
API packaging and the full M1/M2 qualification remain separate.

### Allocation-independent comprehensions in all-heaps source introduction (issue 374)

The quantified introduction rule previously rejected set and map comprehensions.
Consequently, a scalar-field-reading source lambda whose precondition uses an
empty image set cannot establish the full `Pointwise` premise, even when its
precondition is equivalent to an admitted universal quantifier. The missing
fact is the comprehension's child permissions at every heap, rather than an
extensionality axiom or a restriction of the heap domain.

The same checked rule applies to finite and infinite set/map comprehensions
whose bound domains are allocation-independent. Preserve both source and
instantiated bound types, and recursively check the range, image, general-map
key and attributes against the existing arbitrary-heap expression restrictions.
For a fixed arbitrary heap, allocation premises for reference-free bound values
are trivial. The existing well-formedness check proves the range permissions
for every such value, and the key/image permissions when the range holds.
Universal introduction supplies precisely the comprehension's child permissions
in that heap. Finite-image obligations and the general-map collision check
remain in that same heap; no finiteness or key uniqueness is assumed without
its existing check. The surrounding lambda's checked rule can then recover its
range and result equations without a good-heap or capture-allocation guard.

This extends selection, not the mathematical equality interface. It requires
both `--additional-axioms` and `--heap-free-lambda-facts`. Unknown bounds,
reference-containing source domains and unsupported child expressions retain
the conservative rule. No assertion that an arbitrary heap is good and no
new global axiom is introduced.

The regression `git-issues/git-issue-374-all-heaps-comprehensions.dfy` additionally
enables `--set-comprehension-emptiness` for the empty-image/universal comparison.
It checks finite/infinite sets and maps, general-map preconditions, guarded images,
captured reference sequences, allocation-independent generic binders and binary
arrows under both resolvers. The negative input retains invalid range, image
and key calls, insufficient frames, colliding map keys, different preconditions
and results, refined fields and snapshots. Two live `assert false` controls
follow established equality and valid applications. Independent C# and
JavaScript runs check finite set/map results before and after field updates.
Real-substitution unit tests cover all four comprehension kinds with both
resolvers and both generic allocation characteristics, including missing bounds
and excluded child expressions.

General-map domain simplification to an unrelated arithmetic formula is not
made automatic by this selection; the regression uses equivalent map
preconditions whose existing encodings suffice. Broader calls and fields,
automatic heap-reading equality/restriction, API packaging and full M1/M2
qualification remain separate.

### Sequence reads frames in all-heaps source introduction (issue 374)

The source selector above previously rejected sequence reads frames, so a lambda
with `reads [c]` could not recover its declared precondition at every heap even
when `reads {c}` supplied the same footprint. The missing premise is still the
checked child permissions and range equation under the full `Pointwise` heap
domain, rather than an extensionality axiom.

For a typed sequence `s` of length `n`, its boxed reads footprint is the set of
correctly typed reference boxes equal to `s[i]` for some `0 <= i < n`. This is
an intersection with the finite image of the `n` indices. It is therefore finite
in every translated heap, without requiring the elements to be allocated or the
heap to be good. Repeated elements do not change that image. This is precisely
the existing sequence branch of the reads-clause translation and the finite
view used by lambda selectors; no new footprint representation is needed.

The existing prelude defines `Seq#Contains(s, x)` as exactly the bounded-index
existential used by the ordinary sequence-frame translation. The selected
lambda's source frame and boxed reads footprint use that membership predicate
instead: its existing build/append/index instances expose the same relation
without relying on witness guessing. This rewrite changes neither membership
nor finiteness, adds no axiom, and is confined to eligible all-heaps lambdas.
Ordinary translations and excluded source shapes keep their original encoding.

The extension admits sequence frames only when the frame expression and every
other lambda child pass the existing arbitrary-heap expression restrictions.
The existing stronger well-formedness check checks the frame expression and
its own reads before the range, followed by the range, guarded body and result
constraints, all in the same arbitrary heap and without formal allocation.
Its checked permissions and the independently finite sequence footprint can
therefore be exported under the existing argument-type and source-family
guards, including where the precondition is false. Capture type facts, exact
domains and the complete all-heaps precondition/reads/results premise remain
unchanged. Both `--additional-axioms` and `--heap-free-lambda-facts` are required.

Infinite sets and function-valued frames need a separate argument, given in
the issue 703 section below; a heap's allocation universe is not assumed finite
here. Refined/generic or
reference-bearing mutable fields, allocation observations and unsupported calls
are not admitted by accepting a sequence frame. Substitution must not turn an
unsupported frame expression into a newly checked source expression. This
introduces no global axiom or assertion that arbitrary heaps are good.

The regression establishes the full `Pointwise` premise for captured and formal
sequence frames, duplicates and null, mixed frames, empty domains, scalar-field
quantifiers and generic unused arguments. It also compares independent C# and
JavaScript executions before and after field updates. A slice example supplies
an explicit concrete index witness to the existing slice-membership axiom;
this extension does not guarantee automatic instantiation for arbitrary slices.
Negative controls retain frame bounds, child-call permissions, exact reads,
preconditions and results, and arbitrary-heap result constraints. Two live
`assert false` controls follow successful extensionality and application proofs.
Selection tests retain unsupported child expressions after substitution. The
encoding oracle checks the unrestricted source heap and native membership in
the actual boxed footprints; disabled and excluded cases compare Boogie text.

### Finite multiset reads frames in all-heaps source introduction (issue 374)

The missing premise for a lambda with a multiset reads frame is the same
checked arbitrary-heap child permissions and range equation supplied for the
finite frames above. Accepting a bag must not assume that its elements are
allocated in that heap, or change multiplicity-sensitive results into sets.

For a typed multiset `m`, the existing reads translation selects a reference
box exactly when its multiplicity in `m` is positive. The multiset typing
predicate supplies nonnegative multiplicities. The prelude gives every multiset
a nonnegative integer cardinality and specifies that removing an element
subtracts its multiplicity while preserving other multiplicities. Removing
distinct positive entries therefore decreases cardinality by at least one at
each step: there can be at most `Card(m)` such entries. This finite-support
argument uses no heap goodness or allocation. Intersecting the support with
the typed reference boxes is finite as well. Thus the existing boxed reads view
and its finite-support fact apply in every translated heap. Multiplicity affects bag
operations and results, but only positive membership affects the footprint.
The existing multiset translation needs no replacement membership predicate.

Selection may therefore admit reference-multiset frames when the existing
arbitrary-heap restrictions accept every child. Finite set/sequence-to-multiset
formation is a pure finite collection construction: checking its argument in
the same arbitrary heap justifies its existing native translation without an
allocation premise. Its children retain the same recursive restrictions.
The source check still checks frame definedness before the precondition,
then the precondition, guarded body and result constraint in that same heap.
The exported facts retain argument typing, source provenance and the existing
option gates. Exact domains, complete all-heaps agreement, false-precondition
reads agreement and equality are unchanged; no global axiom is added.

Infinite/function-valued frames and unsupported mutable fields or calls remain
excluded. In particular, turning an unsupported field or call into a multiset
must not bypass child checking, including after generic substitution.

The regression compares multiset support with set and sequence footprints,
including duplicates, null, difference, empty preconditions, formal bags and
pure conversions. Cardinality-dependent results retain their multiplicities;
a negative equality uses the same support but different multiplicities in the
results. Frame-index and conversion bounds, invalid calls, missing reads,
nonidentical preconditions/results and arbitrary-heap result constraints stay
checked. Three live `assert false` controls follow proved equality and valid
applications, including a converted frame. Independent C# and JavaScript
executions check fixed results before and after a field update. The eligibility
tests retain child restrictions under both resolvers and generic substitution.

### Collection-valued heap-reading results (issue 374)

The heap-reading `Pointwise` premise previously compared defined results with
raw boxed equality even when `--function-collection-results` was selected.
Equivalent set/map constructions could therefore fail to establish agreement
across heaps. The same hidden opt-in, together with `--additional-axioms`, now
uses the existing `FunctionResultEqN` predicate for that conjunct too.

Derivation: `FunctionResultEqN(x,y) <==> x == y` is a definitional alias at
**every** pair of boxes. Consequently, for each heap `H` and typed argument
`a`, replacing `Apply(H,f,a) == Apply(H,g,a)` with that predicate preserves the
formula. Universal quantification over `H,a` preserves the equivalence. The
existing guarded collection instances expose native finite/infinite set/map
equality without adding a new constraint on any old symbol. The common
precondition still guards the result conjunct; undefined results are not
compared. Preconditions, reads (including outside the precondition), exact
domains and the unrestricted heap/argument domain remain unchanged.

This is an encoding extension, not an additional extensionality axiom or a
weaker agreement premise. It adds no selector, allocation, framing or source
well-formedness fact. Source lambdas reading supported scalar fields use the
checked all-heaps introduction rule above. Other source-introduction limits,
automatic total/heap-reading collection equality, heap-reading restriction,
precompiled API packaging and the full M1/M2 qualification remain separate.

`git-issues/git-issue-374-heap-collections.dfy` checks the four native collection
families, captured and reference arguments, a binary partial closure, and an
empty precondition with different unused bodies. Both resolver settings are
covered. Its negative input retains failures for different keys, values, sets,
preconditions, reads and domains, a current-state snapshot, and an invalid
application. Three live `assert false` controls follow checked extensionality
and valid applications. C# and JavaScript independently compare the compiled
closures before and after an update; a translation oracle retains byte identity
when the shared additional-axioms option is off.

### Sequence and multiset function results (issue 374)

The collection-result alias above previously supplied native instances only for
sets and maps. A source proof comparing `xs + []` with `xs`, or reordered
multiset displays, could therefore fail the explicit `Pointwise` premise even
though the native results agree. Both heap-independent partial functions and
heap-reading functions have this gap.

The same guarded rule is derivable for sequences and multisets. For either
native representation `C`, suppose `x == Box(UnboxC(x))` and
`y == Box(UnboxC(y))`. Boxed equality implies identical unboxed values. The
existing `Seq#Equal` definition is reflexive by equal lengths and equal elements
at every valid index; `MultiSet#Equal` is reflexive by equal multiplicities.
Conversely, each existing native extensionality axiom turns its equality
predicate into native equality. Congruence of boxing and the two round-trip
premises then imply `x == y`. Thus the guarded equivalence with
`FunctionResultEqN(x,y)` is already a theorem. No typing or allocation property
of arbitrary unboxed values is needed, and the guards retain the boundary
between different native representations.

Add these two instances only under `--additional-axioms` together with the
hidden, default-off `--function-collection-results` option. Interpret the alias
as boxed Leibniz equality in every existing model, as before. This preserves
all exact-domain, precondition, reads and heap quantifiers, and compares results
only where the common precondition holds. No new source-admission permission or
fact about undefined applications is supplied. Sequence order and length, and
multiset multiplicity, remain observable. The existing automatic partial
comparison, when separately selected, already shares this alias; its domain
and precondition premises remain unchanged. No automatic heap-reading equality
or restriction rule is added, and source-introduction limits are unchanged.

The regression covers reference-containing sequence inputs and outputs, captured
values, binary partial functions, heap-sensitive branching, reordered bags with
duplicates, and unequal unused results under an empty precondition. Both
resolvers retain failing order, length, multiplicity, element, precondition,
reads, snapshot and invalid-call controls, plus three live `assert false`
checks after successful equality and valid applications. Independent C# and
JavaScript executions check the same fixed results across field updates.
The option gates retain translation identity when inactive.

This supplies native selector terms, not completeness for every sequence or
multiset identity. In particular, a field-reading sequence display followed by
empty concatenation can still need additional proof structure; this change
does not broaden arbitrary-heap source facts to make it automatic.

Direct Boogie controls also check the representation boundary. With both boxing
round trips and equal unboxings, boxed equality must verify. With unequal boxes
but equal wrong-representation unboxings, `assert false` must fail. These cases
use the actual emitted prelude and function axioms, with both native families;
they exercise states that typed source function results cannot directly express.

### Collection-valued results in explicit total agreement (issue 374)

The explicit total-arrow `Pointwise` and `Equal` intrinsics still compared
applications by raw boxed equality, while partial and heap-reading agreement
already used `FunctionResultEqN`. Thus equivalent set, map, sequence or multiset
results could fail to establish total `Pointwise`, even though the existing
partial interface could establish their agreement.

Reuse the same definitional alias at the explicit total comparison site, only
under `--additional-axioms --function-collection-results`. For every pair of
boxes, `FunctionResultEqN(x,y) <==> x == y`; substitution under the existing
full-domain universal quantifier preserves that formula exactly. The guarded
native collection instances described above are already theorems of the boxing
and collection definitions. Total-arrow typing still supplies totality and empty
reads, and exact domains remain mandatory for explicit extensionality. No
allocation guard, argument domain, selector equation or extensionality premise
changes. There is no new global axiom or source-introduction permission.

The rule covers both introduction and projection of total `Pointwise`, and the
pointwise premise supplying explicit `Equal`. With either option disabled, the
previous boxed comparison is emitted. The automatic total-arrow equality rule
is unchanged; heap-reading restriction, broader source admission, precompiled
API packaging and the full M1/M2 qualification remain separate.

`git-issue-374-total-collection-results.dfy` checks all six native collection
families, captured reference inputs, arities zero, one, two and five, and
projection from `Pointwise` back to application equality. Its source interface
lemmas are checked too. Negative controls retain distinctions in set membership,
map keys and values, sequence order and length, multiset multiplicity, exact
domains, and the need for an explicit equality call. Three live `assert false`
controls follow established equality and valid applications. Independent C# and
JavaScript executions compare concrete results with fixed expected values.

### Map projections in all-heaps source introduction (issue 374)

The checked source rule also accepts the resolved built-in `Keys`, `Values`
and `Items` fields of maps and imaps. Their receiver expressions must still
pass the arbitrary-heap restrictions. The rule applies in a lambda body,
precondition or finite reads frame, under both `--additional-axioms` and
`--heap-free-lambda-facts`. Both options remain disabled by default.

For a fixed arbitrary heap, these fields translate to the existing pure
`Map#Domain`, `Map#Values`, `Map#Items` and corresponding `IMap` operations on
the translated receiver value. They have no heap parameter and observe no
allocation. Their existing mathematical interpretations are respectively the
map domain, range and set of key/value pairs. Reference-containing or generic
components are ordinary typed values, not premises about allocated objects.
Checking the receiver in that same arbitrary heap establishes its child
permissions; the ordinary member-selection well-formedness and result checks
then apply unchanged. This adds no axiom, unchecked membership fact or new
extensionality rule. It reuses the existing checked permission and range
publication for eligible lambdas.

The selector uses resolved built-in field identities, rather than source field
names. These identities do not authorize arbitrary immutable or function-valued
fields. Datatype destructors and array lengths use their separate checked rules
described here. Receiver expressions that read refined,
reference-bearing or generic mutable fields, call heap-dependent or higher-order
functions, or observe previous heaps retain the old rule. Substitution cannot
turn a previously excluded receiver into a checked one. Infinite and
function-valued reads frames remain excluded: accepting imap projections as
values does not make their potentially infinite footprints finite.

The `git-issues/git-issue-374-map-projections.dfy` regression covers all six
finite/infinite projections, nested and generic values, reference components,
preconditions, finite frames and formal map arguments under both resolvers.
It checks the compiled finite-map closures independently in C# and JavaScript
before and after a captured field changes. Its negative input retains receiver
preconditions, index bounds, reads and result constraints; rejects different
results, preconditions, frames and a current-state snapshot; and includes six
live `assert false` controls after successful extensionality and application.
The translation oracle checks that these operations and child permissions
occur in the unrestricted source-check heap without reference, collection or
generic allocation premises. Source-shape unit tests also retain the original
field restrictions through generic substitution.

### Array lengths in all-heaps source introduction (issue 374)

The checked arbitrary-heap source rule accepts the resolved built-in array
length fields, including `Length0`, `Length1` and further dimensions. It still
requires both `--additional-axioms` and `--heap-free-lambda-facts`, disabled by
default, and recursively checks the receiver against the existing source
restrictions. This rule does not select user fields by name; datatype destructors
named `Length` use the separate inductive-value rule.

Each dimension already translates to an immutable function from reference
identity to a nonnegative integer. The one-dimensional operation is
`_System.array.Length`; higher ranks have their existing dimension functions.
These operations have no heap argument. Their existing nonnegative-range
axioms quantify over references without allocation guards. In the model, an
array reference has fixed shape metadata independently of the heap containing
its mutable elements. Querying that metadata in an arbitrary heap therefore
needs neither a good-heap premise nor allocation in that heap. The element
type, including reference-containing, refined or generic element types, is
irrelevant because no element is read. This extension introduces no axiom.

The ordinary member-selection well-formedness check still checks the receiver,
non-nullness and any receiver invariants with the supplied arbitrary-heap
translator. Conditional and sequence-indexed receivers retain their branch and
bounds checks. Only after the stronger source check succeeds are the existing
local child permissions and range equation exported; no new unchecked type
or allocation fact is published. Reads expressions are checked before the
lambda range, so a nullable receiver in a reads expression cannot borrow a
non-nullness condition from that range.

The receiver restriction is essential. A raw reference-bearing mutable field
need not contain a correctly typed array in an arbitrary non-good heap.
Access through such a field, heap-dependent or higher-order calls, previous
heaps and allocation observations retains the conservative rule. Array element
reads are also unchanged. Generic substitution preserves these receiver
restrictions, while pure length queries remain eligible for any element type.

The `git-issues/git-issue-374-array-lengths.dfy` regression covers single and
multiple dimensions, nullable and generic receivers, reference/refined element
types, conditional and sequence-indexed receivers, formal arguments, ranges,
frames and result constraints under both resolvers. C# and JavaScript exercise
the same closures before and after array element and captured field mutations.
Negative cases retain null, bounds, precondition, reads and result checks;
reject unequal results, dimensions, ranges, frames and snapshots; and include
three live `assert false` controls after successful equality and application.
The translation oracle checks the unrestricted heap and absence of reference,
generic or collection allocation premises. Source-shape tests distinguish
built-in dimensions from unrelated fields and retain exclusions through generic
substitution.

### Infinite and pure function-valued reads frames in all-heaps source introduction (issue 703)

A lambda's footprint `f.reads(x)` is a finite `Set`: `Set#FromBoogieMap` of the
characteristic map of its reads clause. When the frame is an `iset`, or the
union `set x, obj | obj in e(x) :: obj` that a function-valued frame `reads e`
desugars to, the frame itself may be infinite. Its finite footprint is then
defined only where finiteness has a witness.

**Semantics.** In the finite-collection model
([finite-comprehension-encoding.md](finite-comprehension-encoding.md)),
`Set#FromBoogieMap(m)` is the support of `m` when that support is finite.
`f.reads(x)` at heap `H` is the finite set of references in the frame at
`(H, x)` whenever that set is finite. Otherwise it is a fixed finite set
determined by the characteristic map alone, which no fact observes. The verifier
states the footprint's membership exactly when finiteness has one of two
witnesses:
- a finite collection type: a reference, `set`, `seq` or `multiset`;
- for a reference `iset` or a reference image, allocation in **some** good heap.
  A good heap's allocation universe is finite. `DefineSourceFiniteImage` relies
  on the same premise, and so does the finiteness of `set o: object | true` in
  a method.

The ordinary rule witnesses an `iset` frame `S` by `$IsAlloc(S, T, H)` in the
selector heap `H`, which its guard requires to be good. The all-heaps rule has no
good heap. Admitting `iset` frames under that premise would define membership
under allocation in a heap that is not good, which is unjustified. Instead the
rule now states
`(exists h :: $IsGoodHeap(h) && $IsAlloc(S, T, h)) ==> footprint definition`.
The witness heap is shared with `DefineSourceFiniteImage` through
`AllocatedInSomeGoodHeap`. The premise does not mention `H`, so where it holds,
the definition holds in every translated heap, good or not. Where it fails, for
example at an unallocated and possibly infinite `iset` argument, nothing is
stated.

A function-valued frame `reads e` is admitted when `e` has an arrow type without
read effects (`->` or `-->`) and its argument domains are allocation-independent.
The resolver already rejects reference-containing domains
(dafny-lang/dafny#3606). The desugared comprehension then applies `e` at
`$OneHeap`, and its reference binder has a collection bound, so its
characteristic map does not depend on the heap. Its finite image is defined by
the unchanged `DefineSourceFiniteImage` premise, which was already
heap-independent. Only the comprehension that `FrameArrowToObjectSet` builds is
recognized: it is marked `{:_reads}`, its range is `obj in e(x...)`, and its term
is `obj`. The stronger check of that comprehension assumes the reference binder
allocated in the checked heap, as every comprehension check does. No obligation
of the comprehension mentions that binder, so the assumption cannot discharge a
check. Other applications and other reference binders keep their exclusion.

**What is not admitted.**
- A heap-reading function frame (`reads g` or `reads g.reads` with `g: X ~> Y`).
  Its footprint at a heap that is not good is the unconstrained selector value
  of `g` there. Inside any lambda, `reads g.reads` is also rejected by
  well-formedness, as upstream rejects it: the frame is checked before the range,
  in a havocked heap where `g.requires` is unknown. A program can instead capture
  the union as a `set` before it forms the lambda.
- An `iset` frame read through a reference-bearing field.
- Two `iset` frames over an unallocated formal written differently (`S` and
  `S * S`). Their `Pointwise` agreement stays unprovable: at an infinite argument
  the two footprints are unrelated finite views. Proving it would need an
  unbounded `Reads` representation, which this rule does not introduce. A
  derived bridge axiom (`ISet#Equal(a, b)` implies equal converted sets) would
  not help either, because handles project `Reads` by membership rather than by
  term equality.

**Classification.** This adds no prelude axiom. The one new fact is the
existing lambda footprint definition under a weaker, heap-independent premise.
It is emitted only for lambdas the all-heaps rule selects, so it requires both
`--additional-axioms` and `--heap-free-lambda-facts`. With either option off,
the translation is unchanged.

**Controls.** `git-issues/git-issue-703-infinite-reads.dfy` runs under both
resolvers, with C# and JavaScript runs of the same closures before and after a
field update. Its positive cases need the stronger rule:
- captured `iset` frames with a range or a partial call;
- `iset` frames against equivalent `set` frames;
- `iset` unions;
- a captured frame under a reference domain;
- a binary arity and a generic domain;
- pure `set`- and `seq`-valued function frames.

Its negative input rejects:
- invalid bodies and frames;
- different `iset` frames, preconditions and function frames;
- the unallocated-formal boundary;
- the heap-reading `reads g.reads` frame.

Three live `assert false` controls follow successful extensionality over an
`iset` frame, a `Pointwise` over a function frame, and footprint membership used
in a labeled earlier heap. The gating translation shows `--heap-free-lambda-facts`
alone leaves the Boogie unchanged. The excluded inputs keep their
off/on identity. The oracle checks three things:
- the unrestricted checked heap;
- the heap-independent `iset` witness;
- that the function-frame characteristic maps have no allocation conjunct and
  apply the callee at `$OneHeap`.

Source-shape unit tests cover selection and its exclusions, including that
generic substitution does not broaden it and that removing the `{:_reads}` mark
removes the selection.
