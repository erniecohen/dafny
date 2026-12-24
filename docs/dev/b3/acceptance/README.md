# B3 acceptance corpus

This is milestone M6 of [work package P4](https://github.com/erniecohen/dafny/issues/121) of the
[B3 campaign](https://github.com/erniecohen/dafny/issues/116): real Dafny programs that exercise
maps, the polymorphic prelude functions, boxing and lambdas, and a harness that runs each one
under native Boogie and under the experimental [B3 backend](../backend.md), and compares the two.

The corpus does not change what B3 lowers. It is the acceptance test for each P4 milestone (M1
to M5): after each one, the harness is run again, and the support matrix shows what moved.

## The corpus

[`corpus.json`](corpus.json) lists the cases. Each has an id, a path, its categories and the
options it needs beyond the defaults.

- **Regressions.** Programs from the integration tests
  (`Source/IntegrationTests/TestFiles/LitTests/LitTest/`), unchanged and in place, with the
  options of their `RUN` line. They include the map payload regression of
  [issue 284](https://github.com/erniecohen/dafny/issues/284), the census' map case.
- **Pairs.** Small programs in [`programs/`](programs/), one per category of the plan, each with
  methods that must verify and methods that must fail: guarded boxing, map glue, tuples,
  cardinality, generic sources, nested binders and lambda state. `int-bool-control.dfy` stays
  inside the P3 fragment, so every build of the backend lowers it.

The categories are `control`, `boxing`, `map`, `tuple`, `cardinality`, `generic`, `nested` and
`lambda`; `corpus.json` describes each. A case can have several.

The default options are those of the integration tests' `%verify`, with one core, warnings
allowed and a 120-second time limit as a safety cap. Both runs of a case use the same Dafny,
the same options and the same solver.

## Running it

Build the driver and the worker (as in [backend.md](../backend.md)), then, from the repository
root:

```sh
Z3=Binaries/z3/bin/z3-5.1.0 python3 Scripts/b3-acceptance.py --output work/b3-acceptance \
  --baseline docs/dev/b3/acceptance/baseline-p3.json
```

`--baseline` compares the run with a reference run (below). `--rescore results.json` scores a
saved run again, with the current harness and `--baseline`, without running Dafny. `--dafny`, `--worker` and `--solver` override the built driver, the built worker and `$Z3`.
`--jobs N` runs N cases at once (default 2). Case ids after the options select cases. The run
writes `results.json`, the full record, and `matrix.md`, the support matrix.

It exits 1 when there is a soundness alarm or a lost failure, 2 when a case could not be compared (Dafny exited
with something other than 0 or 4 under either backend), and 0 otherwise.

## What it compares

Per-implementation outcomes come from `--pipeline-profile`, which both backends write under the
same implementation names. Per-obligation results come from the diagnostics.

Each implementation is classified:

| class | meaning |
|---|---|
| `agree-verified`, `agree-failed` | both backends give the same verdict |
| `unsupported-impl` | B3 did not lower the implementation (a goto, a polymorphic call, ...) |
| `unsupported-obligations` | B3 lowered it, but some checked condition is outside the fragment, and none failed |
| `b3-weaker` | native Boogie verifies it, B3 does not |
| `b3-undecided`, `native-undecided` | a timeout, a resource limit or a tool error on one side |
| `b3-stronger` | B3 verifies what native Boogie leaves undecided: not unsound, but reviewed |
| `missing` | the implementation appears in one run only |
| `ALARM` | B3 verifies an implementation native Boogie fails |

Each obligation native Boogie fails is classified too: `agree` (B3 fails it at the same
location), `b3-unsupported` or `b3-undecided` (B3 reports it as not proved), `owner-unsupported`
(it belongs to an implementation B3 did not lower), `unresolved` (its symbol has both a lowered
implementation and one B3 did not lower, so it cannot be attributed), and `ALARM` (B3 lowered the
implementation that owns it, and proved it). A native failure that B3 does not mention is
attributed to its symbol by a native rerun with `--filter-symbol`, only when that is needed.

## The soundness alarm

B3 must never prove what native Boogie does not. The pinned Boogie encoding is the reference
([the plan](https://github.com/erniecohen/dafny/issues/121#issuecomment-7708331403), open
question 1), and the lowering may only weaken what it assumes. So an `ALARM`, at either level,
is a soundness bug in the lowering, or a difference in the pinned semantics that must be
explained before the milestone merges.

The opposite direction is expected. The lowering drops an assumption, an axiom or a where
clause it cannot express, and a proof that needs it then fails under B3. That conservative
loss shows in the matrix as `b3-weaker`, and as B3-only failures.

**Lost failures.** Locations are not unique: at one location B3 can report one obligation as
failed and another as unsupported. If a later build proves the failing one, the native failure
at that location is still explained by the unsupported one, and no alarm is raised. So each run
is also compared with a reference run, normally [`baseline-p3.json`](baseline-p3.json): every
implementation and every native-failed obligation on which B3 agreed with native Boogie that it
fails must still fail. One that does not is a *lost failure*, and fails the run like an alarm. An
agreed proof that B3 no longer makes is a *lost proof*, a loss of completeness, and is reported.

**Negative control.** A build whose lowering assumes `false` at the start of every B3 program
proves every lowered obligation, so every failure B3 reported in the baseline must turn into an
alarm or a lost failure. This was run on the whole corpus with a local patch that is not
committed; the results are in [`baseline-p3.md`](baseline-p3.md).

The harness's own unit tests (`.github/review/test_b3_acceptance.py`) cover the classification,
both alarms and the lost failure included, on recorded output.

## Baseline

[`baseline-p3.md`](baseline-p3.md) is the matrix of [P3](https://github.com/erniecohen/dafny/issues/120)
alone, the base of every P4 milestone, and [`baseline-p3.json`](baseline-p3.json) is the same run's
`results.json`, the reference for `--baseline`. A milestone that changes the corpus's results
records its own run the same way, so the next milestone is compared with it.

The broader [differential corpus](differential.md) reuses this harness for the
P10 comparison and outcome-difference ledger.
