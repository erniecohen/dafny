# The B3 worker

This is a milestone of [P2](https://github.com/erniecohen/dafny/issues/119). The
worker now runs the checked B3 P0 snapshot in [`ThirdParty/B3`](../../../ThirdParty/B3/README.md),
which [PR 547](https://github.com/erniecohen/dafny/pull/547) vendored. It verifies
one B3 procedure through the hardened solver session of
[solver-shim.md](solver-shim.md), and returns a structured, fail-closed result
over the transport of [transport.md](transport.md).

The fork's release zips include a self-contained worker. See the
[installation instructions](installation.md) for the bundled layout and solver.

Nothing in ordinary Dafny calls the worker. Only the experimental backend of
[backend.md](backend.md) does, and only when it is selected explicitly
(`dafny verify --verification-backend b3`). That backend lowers a small fragment of
real Dafny methods to B3. Otherwise, the worker's input is a B3 program written by hand.

```sh
dotnet build Source/DafnyB3.Worker -p:NuGetAudit=false
dotnet Source/DafnyB3.Worker/bin/Debug/net10.0/DafnyB3.Worker.dll --protocol-v2 --solver <absolute path to z3-5.1.0>
```

## What runs

The worker's build translates the snapshot to C# with this repository's own Dafny,
whenever its sources change. The translated project is
[`Source/DafnyB3.Worker/B3/dfyconfig.toml`](../../../Source/DafnyB3.Worker/B3/dfyconfig.toml).
It contains every snapshot source file except three: the command-line driver, its
standard-input helper and a developer solver test. It adds one file of the worker's own,
`B3Unit.dfy`.

The translation never verifies. A separate CI step verifies exactly that project
with Z3 5.1.0 ("The checked B3 snapshot that the worker runs verifies"). Locally it
gives 481 verified and 0 errors.

`B3SourcePolicyTests` makes three checks:

- every vendored file matches the hashes in `UPSTREAM.json`, and every snapshot
  file the worker consumes is listed there;
- nothing the worker consumes contains an assumption, an axiom, an attribute that
  turns verification off or narrows it, unchecked termination, or the pinned `Incarnations.Expect` helper of
  [issue 689](https://github.com/erniecohen/dafny/issues/689);
- the only native code is the process handle.

So no verified result rests on `Expect`. The snapshot removed the helper, and the
policy test rejects any return of it.

`B3Unit.VerifyUnit` runs the same front end as B3's driver: parse, resolve, type
check, and check static consistency. It then calls `Verifier.VerifyUnit`. That
verifies exactly the procedure named by the request, and fails if no procedure or
more than one procedure has that name. The rest of the program is the procedure's
context.

## Stack depth

B3's parser, resolver, type checker and verifier all recurse on the nesting of a
program, and two kinds of nesting grow with ordinary Dafny programs.

B3's syntax makes each `var` or `val` declaration enclose the rest of its block.
Dafny's lowering declares a B3 local for each Dafny local and for each call's
temporaries, so the recursion depth grows with the number of declarations in a
procedure, even in straight-line code. On a thread-pool thread's stack, a method
of 40 declarations and calls overflowed it ([issue 766](https://github.com/erniecohen/dafny/issues/766)).

A string literal of n characters is a chain of n sequence constructions, a term
nested n levels deep. B3's parser needs so much stack for each level that on a
thread-pool thread a literal of fewer than 100 characters overflowed it
([issue 767](https://github.com/erniecohen/dafny/issues/767)).

So the worker runs B3 on its own thread (`DeepStack.RunAsync`), with a 256 MB
stack (`B3Runner.StackBytes`), of which only the pages in use are committed. That
holds literals of thousands of characters. Making only the resolver iterative is
not enough: with that change alone, a method of 150 declarations still
overflowed, in the parser. A program deeper than the larger stack still ends the
worker process, which the client reports as a tool error, never as a proof.

## When the client goes away

On cancellation or a transport failure, `WorkerClient` closes the worker's input and
reaps it. A reusable worker gets a short grace period to stop its solver. The client
kills the process tree if the worker stays alive. A client that is itself killed cannot do that, and the worker and its solver used
to run on until the unit ended
([issue 794](https://github.com/erniecohen/dafny/issues/794)). So the client keeps the
worker's stdin open until it has the complete answer, and the operating system closes it
if the client dies.

After its request, the worker keeps reading stdin while it verifies. It cancels the run
on EOF or if it sees another request while verification is active: the worker stops its solver, writes no result, and exits 2. That holds also while B3
computes and the solver is idle. B3 cannot be interrupted there, so the worker waits two
seconds for it and then exits.

A request piped in from a file ends at once, so the worker does not verify it: run by hand,
it needs an input that stays open until it has answered.

## The patch to B3

The pinned B3 reports results only by printing. Its `reach` statements also invert
the meaning of a solver answer: a reach goal is the negation of the reached
condition, so `unsat` there means the statement is *not* reachable. A caller that
reads only the solver's answers cannot tell a proof from a failure.

Two vendored files are patched. Both are recorded in `UPSTREAM.json`, and the
printed output is unchanged.

- `RSolver.REngine` records every goal it submits, in order, with its polarity and
  B3's result (`REngine.Goals`).
- `Verifier.VerifyProcedure` returns a `UnitReport`: those goals, plus the number of
  reach statements reported as not reached. Reach goals are marked as refutations.
  `Verify` keeps its upstream behavior.

## The solver broker

The snapshot's native process handle is replaced by
[`OSProcessHandle.cs`](../../../Source/DafnyB3.Worker/OSProcessHandle.cs). B3's
request to start `z3 -in` is served by a `SolverBroker` on the worker's configured
solver. The solver is an absolute path with an explicit argument list, with no PATH
lookup. Any other request fails.

B3 checks every goal the same way: `(push)`, `(assert (not E))`, `(check-sat)`, an
optional `(get-model)`, then `(pop)`. The broker holds that push and that assertion
back until it sees the check. It then submits E through
`SolverSession.CheckGoalAsync`, which alone can answer `unsat`, and only for an
exact `unsat` to that goal in its own scope.

While the solver session is active, every other command must be acknowledged:

- options: `set-logic`, plus an allowlist of `set-option` keys that steer the
  search but not the transcript or the limits;
- scopes (`push`, `pop`);
- declarations;
- assertions.

Anything else poisons the broker, and from then on B3 gets no answer to anything.
That covers a check in any other shape, a command B3 never sends, a read without a
pending reply, and session failures other than solver interruptions. A check
that reaches a limit, or a reply that reports solver cancellation, retires the
session and preserves the interrupted goal's outcome. Before submitting the
next goal, the broker starts a new process, replays the original preamble and
client context, and requires byte-for-byte equality and acknowledgements.
Commands B3 issued during retirement are applied in order before the next
check. The broker allows two restarts per unit. After an interruption with no
restarts left, later goals receive `unknown` without being submitted. A canceled
replay consumes an attempt and leaves the goal inconclusive. A mismatch or
protocol failure during replay is a tool error. B3 only uses models in failure
messages, so the broker returns an empty model.

## The outcome

A unit is `Proved` only if all of these hold:

- the front end succeeded and B3 opened exactly one broker;
- B3's goals and the broker's goals agree one for one, in order, with B3's
  reading of each answer;
- there is at least one goal;
- every check got an exact `unsat`, and every goal got an exact answer;
- every reach statement was reached: at least one of its goals got an exact `sat`.
  A reach statement is decided per statement, not per goal. B3 submits a goal for
  it on each path that leads to it, until one is satisfiable. An `unsat` on one
  path is not a failure when another path reaches the statement.
- the session then closed cleanly: an acknowledged `(exit)`, end of output, and
  exit status zero.

Any other result is one of the following:

- `Failed`: a check got `sat`, or a reach statement was not reached on any path. A
  definite failure outranks an undecided goal.
- `Unknown`, `Timeout` or `ResourceLimit`: a goal was not decided, whatever its
  polarity. A solver interruption also makes the unit inconclusive if it
  occurs between goals.
- `Unsupported`: the unit produced no goals, so nothing was proved.
- `ToolError`: the front end failed, the two accounts disagree, the broker was
  poisoned, the session failed or did not close cleanly, or B3 halted at a
  runtime guard.

The worker's first line of diagnostics, `B3 unit <id>: <outcome>: <reason>`, is the only
one the client reports, so the reason is always one line that says what failed. When B3's
front end rejects the program, it is `B3 could not parse the program at line L, column C:`
followed by the parser's messages, or `B3 rejected the program:` followed by the
resolver's or type checker's message. The parser's own report spans several lines, with
the offending source line, which can be long, in place of the position.

The solver is trusted for its answers, and nothing else about it is trusted. The
tests show this with a solver that answers `unsat` to everything. Through the
worker, it proves a false check, as any trusted solver could. It still cannot make
a reach statement succeed, and every transcript fault in the fake-solver matrix is
a tool error or a timeout.

## Protocol version 2

[`protocol-v2.schema.json`](protocol-v2.schema.json) describes version 2. A version 2
request adds `Source`, the text of a B3 program, within the same frame (16 MiB, see `transport.md`).
Its manifest must be exactly `[UnitId]`. With `ReportProgress: true`, the
worker sends a correlated `goal-completed` frame after each solver goal exchange
returns. The frame has a null obligation, `Unknown` outcome, zero completed
obligations and no resource count. It only renews the client's inactivity
watchdog. Use a worker that supports this request field with drivers that
request progress. A request without the field gets only the two final frames.

The worker answers with one `result` and one `complete`, both with the unit's
outcome. The `result` may also carry a positive 64-bit `ResourceCount`.
The worker samples Z3's cumulative `rlimit-count` after the unit's solver
goals. It omits the field when the session cannot provide the counter.
For a failed or unknown goal with a marked implicit return, the `result` can also
carry `ReturnPath`, the zero-based index of the original return in the backend's
table. This is diagnostic metadata. The outcome comes from the same goal ledger.
After ordinary `complete` it exits 0 for a proof and 1 otherwise. A request
the worker cannot serve exits 2 with a fixed diagnostic. A request whose version
does not match the worker's mode is one such request.

`WorkerClient.VerifyAsync` returns every obligation's outcome and the
optional count. It requires a complete, correlated manifest, agreement on
the unit outcome, and a matching exit status when the worker sends `complete`.
`WorkerClient.CheckAsync` still requires a proof. Version 1 and the `--protocol-v1`
scaffold are unchanged.

When the worker retires, diagnostics including B3's printed output go to standard error. Their length is
bounded, and nothing parses them for a result. When B3 halts at a runtime
guard, the reason names the method that failed and the kind of exception, not B3's own
message, which can hold a build path. If a worker reports a tool error and no diagnostic
at all, the backend says so.

## Reusing workers

The backend gives a selected implementation one worker client and holds its
scheduler slot through worker shutdown. The worker handles one obligation at a
time. Every request starts a fresh B3 verification and solver session, with its
own source, declarations, goal scopes, diagnostics and resource counter. A
worker serves at most 32 requests. A tool error, cancellation, or solver
interruption retires it immediately, including an interruption in a unit
whose verdict is already a failed check.

The client sets an internal startup variable to ask for reuse. A worker
accepting it can send `complete-and-ready` in place of `complete` after all
request and solver cleanup succeeds. This frame has the same correlation and
accounting rules as `complete` and is valid only for a proved or failed check.
It closes the current exchange. A worker returning ordinary `complete` still
has to close stdout and exit with the matching status, so one-request workers
continue to work. Each request gets the same inactivity deadline and goal
progress renewals. An idle worker exits when its input closes.

For comparisons, set the internal environment setting
`DAFNY_B3_DISABLE_WORKER_REUSE=1` when launching Dafny to run a worker per
obligation.

## Tests

`Source/DafnyB3.Test` runs with Z3 5.1.0, from `Z3` or `Binaries/z3/bin/z3-5.1.0`.
It fails without it.

- `UnitVerdictTests`: the outcome rules, including polarity, disagreeing accounts,
  empty accounts, and undecided goals.
- `SolverBrokerTests`, against Z3: scoped goals, a popped context that must not
  prove a later goal, and every unexpected shape poisoning the broker.
- `B3WorkerTests`, end to end through the client:
  - positive controls;
  - negative controls: a false check, one failing check among proved ones, and a
    false postcondition;
  - vacuity: `check false` fails; it is proved only under `assume false`, and not
    under a satisfiable assumption;
  - reach statements in both polarities, reach statements that are never
    reached, and one that is unreachable on one branch but reached on the other;
  - unit selection;
  - front-end errors;
  - the fake-solver matrix;
  - explicit solver arguments;
  - repeated failures with a solver process tree, after which no solver process
    remains.
- `B3SourcePolicyTests`: provenance, including that every consumed snapshot file is
  listed and hash-checked, and the source policy above. The policy scans match tokens,
  not spellings: assumptions; axioms; attributes that disable or narrow verification
  (`{:verify false}`, `@Verify(false)`, `{:only}`); unchecked termination; `Expect`;
  and every form of `{:extern}`. Their own controls include lines the scan must and
  must not match.

## Assurance and limits

- B3's encoding is not shown to be sound. A `Proved` result is as good as B3's
  verifier, the solver, and the B3 program submitted.
- The worker reports the result of the requested B3 unit. The [Dafny backend](backend.md)
  tracks the source obligation associated with that request.
- The broker parses submitted terms with the shim's depth bound of 64. A deeper
  goal is a tool error, not a proof.
