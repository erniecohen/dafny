# B3 acceptance baseline: P3 alone

The support matrix of the acceptance corpus ([README](README.md)) under the B3 backend of
[P3](https://github.com/erniecohen/dafny/issues/120) (PR 701, head `de126901a`), with Z3 5.1.0,
before any P4 milestone. [`baseline-p3.json`](baseline-p3.json) is the same run's record, the
reference for `--baseline`.

## Summary

50 cases, all compared; 166 implementations; **no soundness alarm**.

- B3 agrees with native Boogie on 34 implementations (24 verified, 10 failed), whose checked
  conditions are inside the int/bool fragment, and on 10 of the 40 obligations native Boogie
  fails.
- It does not lower 4 implementations (loops). In 122 more, some checked condition is outside
  the fragment, as expected of P3: maps, boxing, sequences, sets, datatypes and lambdas are all
  outside it.
- Six implementations are `b3-weaker`: native Boogie verifies them, and B3 reports a failure.
  Each is a conservative loss: the checked condition is lowered, but an assumption it needs (an
  axiom or a where clause over a type outside the fragment) is dropped. They are `TupleTrue` of
  `tuples`; `Contradiction` of `git-issue-6531`; `Contradiction.Main` of `git-issue-4224`;
  `ImapSimulator_.Valid` (well-formedness) of `git-issue-3792`; and `Tests` and
  `TestsWhereTriggersMatter` of `in-set-comprehension`. They are the first proofs P4 should
  recover.

`git-issue-3804c` is sometimes slow under B3: in two runs of the corpus, the worker kept a core
busy on one obligation until the harness's per-run cap stopped it. In the run below, it
finished and agreed with native Boogie.

## Negative control

A local patch, not committed, made the lowering assume `false` at the start of every B3
program. The whole corpus was run with that build and compared with this baseline. Every
failure B3 agreed on here was caught, and the run exited 1:

- of the 10 implementations both backends fail, 5 became alarms (`AbsFalse`, `AssertFalse`,
  `NestedFalse`, `foo` of `git-issue-1992`, `Test` of `git-issue-3804c`), and 5 lost failures
  (`IsetNegative` of `git-issue-284-map`, four of `git-issue-3059`), where B3 also reports an
  unsupported obligation;
- of the 10 native-failed obligations both fail, 7 became alarms and 3 lost failures, all three
  in `git-issue-3059`, at locations where B3 also reports an unsupported obligation.

No lost proof was reported: every implementation both verify here stayed verified.

## The matrix

Per implementation: `V=V` and `F=F` agree with native Boogie; `unsup` is an implementation B3 does not lower;
`unsup-obl` is one whose obligations are all outside the fragment; `weaker` fails under B3 what native proves
(a conservative loss); `ALARM` is verified by B3 but not by native Boogie.

| case | categories | V=V | F=F | unsup | unsup-obl | weaker | b3-undec | nat-undec | stronger | missing | ALARM | native failures: agree / unsup / alarm |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| int-bool-control | control | 1 | 2 | 2 |  |  |  |  |  |  |  | 2 / 1 / 0 |
| guarded-boxing | boxing, generic |  |  |  | 3 |  |  |  |  |  |  | 0 / 2 / 0 |
| map-glue | map, cardinality |  |  |  | 3 |  |  |  |  |  |  | 0 / 2 / 0 |
| tuples | tuple, boxing, generic |  |  |  | 2 | 1 |  |  |  |  |  | 0 / 2 / 0 |
| cardinality | cardinality |  |  |  | 3 |  |  |  |  |  |  | 0 / 2 / 0 |
| generic-source | generic, boxing |  |  |  | 6 |  |  |  |  |  |  | 0 / 2 / 0 |
| nested-binders | nested, cardinality |  | 1 |  | 2 |  |  |  |  |  |  | 1 / 1 / 0 |
| lambda-state | lambda |  |  |  | 4 |  |  |  |  |  |  | 0 / 2 / 0 |
| git-issue-284-map | map, cardinality |  | 1 |  | 1 |  |  |  |  |  |  | 1 / 0 / 0 |
| bug73 | map |  |  |  | 2 |  |  |  |  |  |  | 0 / 2 / 0 |
| git-issue75 | map | 2 |  |  | 1 |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-6537 | map |  |  |  | 2 |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-4394 | map | 1 |  |  |  |  |  |  |  |  |  | 0 / 0 / 0 |
| boogie-issue-1168 | map, tuple, cardinality | 1 |  |  | 5 |  |  |  |  |  |  | 0 / 0 / 0 |
| ironclad-map-trigger | map, tuple |  |  |  | 1 |  |  |  |  |  |  | 0 / 0 / 0 |
| bug162 | map, generic | 1 |  |  |  |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-3059 | map, cardinality, generic | 1 | 4 |  | 4 |  |  |  |  |  |  | 3 / 1 / 0 |
| bug168 | tuple |  |  |  | 3 |  |  |  |  |  |  | 0 / 1 / 0 |
| git-issue-4000 | tuple, lambda | 2 |  |  | 1 |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-276r | tuple |  |  |  | 17 |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue147 | cardinality |  |  |  | 3 |  |  |  |  |  |  | 0 / 1 / 0 |
| git-issue-2211 | cardinality |  |  |  | 3 |  |  |  |  |  |  | 0 / 1 / 0 |
| git-issue-2211a | cardinality |  |  |  | 3 |  |  |  |  |  |  | 0 / 1 / 0 |
| git-issue-4724 | cardinality |  |  |  | 3 |  |  |  |  |  |  | 0 / 1 / 0 |
| git-issue98 | cardinality |  |  |  | 1 |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-6531 | cardinality |  |  |  | 4 | 1 |  |  |  |  |  | 0 / 1 / 0 |
| git-issue-3358 | cardinality |  |  |  | 1 |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-4202 | generic, boxing |  |  |  | 1 |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-757 | generic, boxing | 2 |  |  |  |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-3995 | generic, boxing | 2 |  |  | 11 |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-4224 | generic, boxing |  |  |  | 1 | 1 |  |  |  |  |  | 0 / 1 / 0 |
| git-issue-944 | generic | 1 |  |  |  |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-945 | generic | 1 |  |  |  |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-3411 | lambda |  |  |  | 1 |  |  |  |  |  |  | 0 / 0 / 0 |
| github-issue-3797 | lambda | 2 |  |  |  |  |  |  |  |  |  | 0 / 0 / 0 |
| github-issue-4017 | lambda | 1 |  |  |  |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-3719 | lambda |  |  |  | 4 |  |  |  |  |  |  | 0 / 1 / 0 |
| git-issue-3792 | lambda, generic |  |  |  | 1 | 1 |  |  |  |  |  | 0 / 0 / 0 |
| hofs-consequence | lambda | 2 |  |  |  |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-1992 | lambda |  | 1 |  |  |  |  |  |  |  |  | 1 / 0 / 0 |
| asis-verify | lambda, boxing | 1 |  |  | 4 |  |  |  |  |  |  | 0 / 2 / 0 |
| git-issue-3804c | lambda |  | 1 |  |  |  |  |  |  |  |  | 2 / 0 / 0 |
| git-issue63 | map, tuple, cardinality |  |  |  | 6 |  |  |  |  |  |  | 0 / 0 / 0 |
| github-issue-3658 | lambda, tuple, cardinality | 2 |  |  |  |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-6158 | lambda, tuple, cardinality, nested |  |  | 1 | 2 |  |  |  |  |  |  | 0 / 2 / 0 |
| in-set-comprehension | lambda, cardinality, generic, nested | 1 |  |  | 5 | 2 |  |  |  |  |  | 0 / 0 / 0 |
| github-issue-4144 | lambda, cardinality |  |  |  | 2 |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue-697h | cardinality |  |  | 1 | 2 |  |  |  |  |  |  | 0 / 0 / 0 |
| bug166 | cardinality |  |  |  | 1 |  |  |  |  |  |  | 0 / 0 / 0 |
| git-issue129 | tuple, generic, boxing |  |  |  | 3 |  |  |  |  |  |  | 0 / 1 / 0 |

### By category

| category | cases | implementations | lowered | agree | alarms |
|---|---|---|---|---|---|
| control | 1 | 5 | 3 | 3 | 0 |
| boxing | 9 | 38 | 7 | 5 | 0 |
| map | 11 | 36 | 11 | 11 | 0 |
| tuple | 10 | 47 | 6 | 5 | 0 |
| cardinality | 20 | 70 | 14 | 11 | 0 |
| generic | 14 | 55 | 18 | 13 | 0 |
| nested | 3 | 14 | 4 | 2 | 0 |
| lambda | 15 | 41 | 16 | 13 | 0 |

### Totals

| implementation class | count |
|---|---|
| agree-verified | 24 |
| agree-failed | 10 |
| unsupported-impl | 4 |
| unsupported-obligations | 122 |
| b3-weaker | 6 |
| b3-undecided | 0 |
| native-undecided | 0 |
| b3-stronger | 0 |
| missing | 0 |
| ALARM | 0 |

| native-failed obligation | count |
|---|---|
| agree | 10 |
| b3-unsupported | 27 |
| b3-undecided | 0 |
| owner-unsupported | 3 |
| unresolved | 0 |
| ALARM | 0 |

B3-only failures (B3 fails what native proves or does not report): 8

### Why B3 did not lower

| reason | count |
|---|---|
| obligation: its condition is outside the supported fragment | 235 |
| the implementation contains a WhileCmd | 4 |

Soundness alarms: 0
