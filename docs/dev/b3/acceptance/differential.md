# B3 differential corpus

The differential runner checks native Boogie and the experimental B3 backend
on the same Dafny inputs with the same options and solver. It shares execution
and obligation comparison with [the P4 acceptance harness](README.md).

Build `Source/Dafny/Dafny.csproj` and `Source/DafnyB3.Worker/DafnyB3.Worker.csproj`
in Release from the checkout before running the comparison.
With Z3 5.1.0 selected, a full invocation is:

```sh
python3 Scripts/b3-differential.py --output work/b3-differential
```

Set `Z3` or pass `--solver` to specify the solver. `--dafny` and `--worker`
accept an assembly or executable. `-j` sets the number of programs in flight, up to
three. Each program runs its native and B3 commands sequentially. Each
command uses two verifier cores. `--case-timeout` is an outer process safety
cap. An interrupted command gives an incomplete comparison and fails the run.

## Corpus and selection

- The runner reads Dafny verification commands from lit RUN lines, including
  both applicable resolver variants. It preserves options that affect proof,
  removes compilation and evidence-output options, and uses a single solver.
  A program can have multiple distinct verification invocations.
- The `soundness` group selects the shipped fix regressions in `git-issues`.
  Invocations that exercise legacy opt-outs stay visible as distinct variants.
- The `stdlib` group verifies the main standard-library source project and
  each target-specific source group with its project configuration. Redundant
  assumption warnings are disabled on both backends so the target-specific
  tests can verify under B3.
- The `b3` group includes the fork's B3 Dafny integration tests. The vendored
  B3-language lit inputs require B3's own parser and have no native Dafny
  invocation.
- The `acceptance` group reuses the P4 manifest, including the paired
  positive and negative controls.

Use `--group` for one or more groups, `--select` for repository-relative
globs, and `--limit` for a bounded prefix of the resulting selection.
`--shard I/N` uses a zero-based stable hash partition, so the union of all
shards covers the selection once. `--list` records the plan without launching
Dafny. The plan includes excluded RUN lines and their reasons, including
commands that need generated fixtures or legacy syntax without a replayable
modern invocation. The runner does not replay the commands that build
fixtures. A RUN line whose input or `--library` file an earlier RUN line of
the same test writes, with `--output` or as the library that `build -t:lib`
writes beside its source, is excluded as needing that fixture, even if a
stale copy exists. A descriptor redirection such as `2>` ends the command.

## Classification and ledger

Both exit status and structured results are checked. A missing, empty or
truncated structured log is recorded as such in the run's
`verification_log` and is never evidence of a verdict. After a completed
process, it is an infrastructure failure. After an interruption, the
invocation is inconclusive, under the process cap rules below. When both
backends reject the input with exit code 2 and the same diagnostics, or with
the same unlocated message, the runs agree as a shared frontend rejection.
Identical command-line rejections with exit code 1 agree only when the RUN
line expects exit code 1. Otherwise they fail the run, since the runner may
have built the command wrongly.
The comparison also
looks for native failures missing from the B3 diagnostics inside an
implementation B3 lowered. For multiple invocations, a B3-only success takes
precedence, followed by a lost proof, an unsupported construct, inconclusive
verification, failure agreement, and proof agreement. The detailed result
preserves every invocation.

| Class | Meaning |
|---|---|
| `agree-proved` | Both backends complete verification successfully with matching implementation coverage. |
| `agree-failed` | Both backends report the same failures, or the shared frontend rejects the input in both runs. |
| `B3-unsupported` | B3 explicitly rejects a construct or verification option. |
| `B3-inconclusive` | An outcome is undecided, verification is interrupted, or failure evidence differs. |
| `B3 lost a proof` | B3 reports failure in an implementation native verifies. |
| `B3-only success` | B3 proves a program, implementation, or obligation where native reports a failure. |

The [ledger](differences.json) has one row per differing program. Each row
records the differing invocation numbers, classes, comparison details, an
explanation, and a reference. It is checked exactly for the selected programs.
A removed program, missing row, changed difference or resolved difference
fails the runner. A reviewed B3-only success must include a fork issue URL and
exactly match the observed variants and details. It remains visible in the
class counts and appears under `reviewed B3-only successes` in the summary.
An unreviewed B3-only success fails the run. `--stop-on-alarm` ends scheduling
after such a success and retains the results of programs already in flight.
Infrastructure failures fail independently of the ledger. A B3 tool error is
a backend defect. It fails the run unless a row with a fork issue URL matches
its invocations and details exactly. A cancellation always fails the run, and
so does an interrupted process, except as the next section allows. The current
ledger covers reviewed sample differences. Full corpus coverage is pending.

## Process cap

`--case-timeout` defaults to 900 seconds. Some invocations need more than that
under B3. [`deadlines.json`](deadlines.json) lists them, one row per program and
invocation number, each with the reason `B3 exceeds 900 s`. A listed invocation
is excused from the interruption error only when B3 alone reached the cap, after
at least 900 seconds. An interruption of native, an earlier cap, or an
interruption of an unlisted invocation still fails the run. The entry excuses
nothing else. The invocation's difference still needs its ledger row, and a
B3-only success in it still fails the run. If a listed invocation finishes, it
is scored normally, and its entry fails the run as stale. So does an entry for
an invocation that does not exist, or for a program that is no longer in the
corpus. `--deadlines` selects another list. The summary names the excused
invocations.

`programs.jsonl` is written as programs finish and includes the logs that
support each classification. `summary.json` gives the counts and errors.
Use `--rescore programs.jsonl` with the same selection to check an updated
ledger against that record without invoking either backend.
Keep these generated files out of version control.

## Measurements

The JSON output includes the reported resource units and any missing counts,
the observed process-group memory peak, and process cleanup. Add `--measure`
to observe solver and worker traffic. This mode adds process proxies and their
overhead. Native normalized input size is the UTF-8 SMT-LIB stream submitted
to its solver. B3 normalized input size is the sum of UTF-8 B3 program text in
worker requests. The JSON also records the SMT-LIB byte count and calls in both
modes of verification. These sizes describe different representations.

Worker time outside the solver estimates the sum of worker and proxy wall time
less the lifetimes of linked solver proxies. Incomplete probes have separate
counts. If a solver is killed, its observed checks and bytes are lower bounds.
Resource units come from Dafny's structured verification logs. Review those
counts alongside the observed solver calls, since a native assertion batch
can issue more than one solver query.
