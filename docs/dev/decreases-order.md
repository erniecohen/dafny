# Consistent decreases tuples

This fixes https://github.com/erniecohen/dafny/issues/264 using the construction in
https://github.com/erniecohen/dafny/issues/211#issuecomment-6806579143.
The corrected comparison is the default, by explicit owner decision for this
soundness repair. The hidden `--legacy-decreases-order` switch restores the old,
unsound translation, including modular checks, for migration and measurement.
`--modular-termination` remains a separate, experimental opt-in feature.
No primitive axiom is added. The fix changes generated assertions, the loop
summary assumption, and the relation restricting induction hypotheses. The loop
summary uses the compatible weak tuple relation.

## Component relations

Write `s(x,y)` for new `x` strictly below old `y`, and `w(x,y)` for weak
nonincrease. Every ordinary component pair below has well-founded `s`, reflexive/transitive `w`,
`s` contained in `w`, and both absorption laws `s;w` and `w;s` contained in `s`.
The following are semantic arguments relative to the existing encodings, not
new axioms or a mechanized proof of the translator.

* **Integers:** `s(x,y) = 0 <= y && x < y`,
  `w(x,y) = x == y || (0 <= y && x <= y)`.
  Ordinary transitivity of numeric comparison proves transitivity and absorption;
  any nonidentity weak step has a nonnegative old value. A strict chain has only
  finitely many nonnegative integer values, followed by at most one negative
  terminal value. Equality at negative values is allowed; further descent is not.
* **Reals:** use the same `w`, with `s(x,y) = 0 <= y && x <= y - 1`.
  Adding a weak inequality on either side preserves the unit gap and the old
  lower bound. Each strict step spends at least one unit of a nonnegative bound;
  after at most finitely many such steps it reaches a terminal negative value.
  A fractional decrease can precede suffix progress, but cannot erase a reset.
* **Booleans, characters and bitvectors:** embed into `{0,1}`, Unicode character
  codes, and unsigned integers of a fixed bit width, respectively. Use `<` and
  `<=`. Their finite natural ranges prove all laws and well-foundedness.
  Different bit widths are incomparable. References use the Boolean nullness
  embedding (`null` below non-null).
* **Finite sets:** proper subset and subset. Transitivity and either absorption
  law follow from inclusion and a retained witness of strictness. Cardinality
  strictly decreases, establishing well-foundedness. Finite maps use their domains.
* **Multisets:** proper pointwise submultiset and pointwise submultiset. A strict
  witness remains strict through either composition; finite total multiplicity
  strictly decreases. This is the existing submultiset order, not the more general
  multiset extension of another order.
* **Sequences and inductive datatypes:** embed *all* these representations into
  the same natural-valued structural rank (`Seq#Rank` or `DtRank`), and use `<`
  and `<=` there. Equality of ranks always admits the suffix, including across
  representations. Strict rank descent is well-founded and the numeric laws
  prove absorption, even through alternating sequence/datatype representations.
* **Traits that are not reference types** (only with `--trait-rank-decreases`):
  their values join the sequence and inductive-datatype family through
  `BoxRank`, with `<` and `<=` on ranks. In the model, `BoxRank` of a boxed
  datatype value or sequence is its rank and of any other value `0`, so the
  family's laws are unchanged
  ([`design/317-datatype-trait-decreases.md`](design/317-datatype-trait-decreases.md)).
  Without the option they are an equality-only family (below).
* **ORDINAL:** ordinary ordinal `<` and its reflexive closure. Ordinal order is
  transitive and well-founded, so both absorption laws hold, including at limits.
* **Equality-only families:** infinite sets/maps, arrows, abstract values,
  values of traits that are not reference types (without
  `--trait-rank-decreases`) and coinductive datatypes have `s = false` and equivalence as `w` (domain
  equivalence for infinite maps). The laws hold
  trivially. Coinductive values are not assigned an inductive descent order.
* **TOP:** every proper value is strictly and weakly below TOP; TOP is weakly
  below only itself. No proper component is above TOP. This extends each pair
  while preserving its laws. Incompatible proper families have neither relation.

These relations are for checks, where "false" is a safe answer when the order is not known: a
component of an opaque type has `s = false` and equality as `w`. The value of a `decreases to` or
`nonincreases to` expression can also be negated, and an instance of the same expression has the
order of the actual type (https://github.com/erniecohen/dafny/issues/913). So if instantiation or a
hidden definition can decide the order of a pair, the expression uses
`s = x != y && S(T, U, x, y)` and `w = x == y || W(T, U, x, y)`, where `S` and `W` are uninterpreted
functions of the two types and the two boxed values, and `x == y` includes `T == U` if the types may
differ. Read `S` and `W` as the relations of the actual types: every pair above has an irreflexive
`s` and a reflexive `w`, so the emitted formula has the value that it has for the known types.

The private iterator yield counter retains its reverse integer comparison. This
is a productivity marker: increasing it records a yield/return from `MoveNext`,
not an infinite execution within one invocation. Between yields it is constant,
so the remaining well-founded components prove progress as usual. Its arithmetic
strict/weak pair is transitive and absorbing; its use does not assert that the
reverse order on all integers is well-founded.

## Tuple lift and call sites

After conceptual TOP padding, generate right to left:

```
L_end = false                  N_end = true
L_i = s_i || (w_i && L_(i+1))   N_i = s_i || (w_i && N_(i+1))
```

The implementation translates only the comparable shared prefix. Its terminal
Boolean is exactly the first TOP comparison (or false at an incompatible pair),
then applies the recurrence above. It never turns shared-prefix nonincrease
into permission to discard a proper suffix. Numeric lower bounds are part of
`s` and `w`; an earlier weak step cannot discharge a later lower bound.

Calls, loops (including their free summary invariant), overrides, induction,
`decreases to`/`nonincreases to`, M2 global-bound checks, and M3 callback
application/forwarding all use this helper. M2 and forwarding request weak
comparison directly; they no longer simulate it by appending a dummy component.
The old `AtMost` adapter and equality-controlled implementation are reachable
only under the hidden legacy switch.

The induction callers use the same well-founded strict relation. In particular,
a nonnegative numeric argument can admit a negative terminal induction argument;
the old induction-only lower bound on the new value excluded that case. These
additional hypotheses follow by well-founded induction on the component/tuple
rankings just described. A negative old numeric component cannot itself justify
further numeric descent. Thus the repair changes assumptions as well as checks;
its soundness claim relies on these order arguments, not just on removing facts.

### Integer tuples

A strict check at a call or at the end of a loop iteration, whose terminal value
is false and whose compared components are all int-based (without `by O`), is
emitted in the legacy shape (https://github.com/erniecohen/dafny/issues/414):
an assertion `B_k = 0 <= y_k || x_k == y_k || x_0 < y_0 || ... || x_(k-1) < y_(k-1)`
for each component, then the lexicographic `x_0 < y_0 || (x_0 == y_0 && (x_1 < y_1 || ...))`
without lower bounds. Their conjunction is the corrected `L_0`:

* From legacy to corrected: the lexicographic part gives a `k` with `x_i == y_i`
  for `i < k` and `x_k < y_k`. In `B_k` the other disjuncts are false, so
  `0 <= y_k`. That is `s_k` after equal, hence weak, steps.
* From corrected to legacy: take the least `k` with `w_i` for `i < k` and `s_k`.
  If some `i < k` had `x_i != y_i`, then `w_i` gives `0 <= y_i` and `x_i <= y_i`,
  so `x_i < y_i` and `s_i`, contradicting the choice of `k`. So `x_i == y_i` for
  `i < k`, which with `x_k < y_k` is the lexicographic part. `B_j` holds by
  equality for `j < k`, by `0 <= y_k` for `j = k`, and by `x_k < y_k` for `j > k`.

The second step uses that a weak integer step that is not an equality is
strict. That fails for reals, where `x <= y` need not give `x <= y - 1`: the
corrected order accepts a fractional decrease followed by strict progress in a
later component, and the legacy comparison does not. So real components keep
the corrected helper. A callee tuple cut short by an incompatible pair, or by
having fewer components than the caller, has terminal value false in both
shapes. Nonincrease, a TOP comparison that wins, induction hypotheses, the loop
summary, `decreases to`, overrides and every other component type keep the
corrected helper too.

Since the two shapes are the same formula, this changes no program's
correctness, only what the solver is asked. Either shape can be much harder for
the solver in a given proof context: the issue measured a single
`decreases b - a` at 33 times the legacy cost, while in the test suite the split
shape runs out of resources in two proofs that the single assertion finished.
The diagnostic changes too: a negative integer measure is again reported as not
bounded below, as it was before the corrected order.

For transitivity and absorption, choose the earlier decisive strict coordinate
of the two comparisons. Every preceding coordinate composes weakly, and the
component absorption laws preserve that strict coordinate. If neither comparison
is strict, all coordinates compose weakly. Thus the lifted weak relation is a
preorder containing strict comparison and both absorption laws hold.

For each finite program composition, tuple arity has a finite maximum. In an
infinite strict chain choose the least coordinate decisive infinitely often.
After finitely many earlier decisions, that coordinate takes only weak steps
and infinitely many strict steps. Absorption compresses the intervening weak
steps to an infinite component strict chain, contradicting well-foundedness.
This argument does not claim well-foundedness for unrestricted first-class
variable-length tuples.

## Regression and measurement boundary

`git-issues/git-issue-264.dfy` checks the varying-arity real reset, the original
proof of `false`, the equal-rank mixed override, the fixed-arity M2 reset, and
M3 callback forwarding. Positive controls cover fractional weak progress,
negative terminal values, TOP padding and an early strict step with an increasing
suffix; negative controls include a reachable `assert false`. The `laws` fixture
also verifies arbitrary real-tuple and alternating sequence/datatype-rank
absorption/transitivity, and natural-valued ranking functions for the numeric
strict relations. These focused algebraic checks do not prove translator coverage.

The Actions comparison records default versus legacy suite program verdicts,
individual declaration outcomes, proof-batch resource units, and standard-library
declaration verdicts/resources. Differences are reported by name. It also checks
old-source default against candidate legacy without normalizing solver text or
output. Expected-verdict updates are taken from the Actions artifacts in their
own commit, with a reason for each change.

The [comparison results and proof annotations](decreases-order-results.md) retain
the named outcomes, resource totals, and incomplete standard-library obligations.

The reviewed obligation-producer inventory retains all 290 groups and 589 sites,
with unchanged family classifications and per-producer counts. Optional comparison
parameters change the member keys `CheckCallTermination/14` to `/15` and
`DecreasesCheck/10` to `/11`. The termination assertion's diagnostic tuple and
M2/M3 calls change their token hashes; can-call checks and the legacy lower-bound
assertion retain their tokens. Other changes are complete-file hash updates for
the three modified verifier files. The pure strict/weak recurrence is audited by
the specialized termination argument above; it adds no assertion producer.
