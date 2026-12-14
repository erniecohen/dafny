# The experimental B3 backend

This is [P3](https://github.com/erniecohen/dafny/issues/120), the first vertical slice
of the [B3 campaign](https://github.com/erniecohen/dafny/issues/116). Real Dafny methods
go through Dafny's own translation, prelude included, are lowered to B3, and are proved
by the [B3 worker](worker.md) with the pinned Z3. The backend is experimental and
opt-in. Boogie stays the default, and nothing changes unless the option below is given.

```sh
dafny verify program.dfy --verification-backend b3 \
  --b3-worker Source/DafnyB3.Worker/bin/Debug/net10.0/DafnyB3.Worker.dll
```

- `--verification-backend boogie|b3`: the backend. The default is `boogie`.
- `--b3-worker <path>`: the worker, as `DafnyB3.Worker.dll` (run with `dotnet`) or as
  its executable. It is required with `b3`.
- `--b3-solver <path>`: the solver the worker runs. The default is the solver Dafny
  would use: `--solver-path`, else the `z3` beside Dafny, else the one on the `PATH`.

Only `dafny verify` offers the backend. The language server and the other commands
always use Boogie.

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

This is sound. Take an execution that violates some checked site, and let `k` be the
first site it violates. Every site before `k` holds on that execution, so the
execution is also an execution of program `k`, and the check at `k` fails there. So
if every program is proved, no execution violates a site.

Around the sites, the lowering keeps Boogie's meaning:

- the implementation assumes all its `requires`, free ones included, and the where
  clauses of its parameters and locals;
- each `return` checks the checked `ensures` in order, and assumes each free
  `ensures {:always_assume}`;
- a call checks the checked `requires` in order, and assumes each free
  `requires {:always_assume}`. It then havocs its outputs, assumes the where clauses
  of the *callee's* output formals and the callee's `ensures`. It never assumes the
  where clause of a caller's target, which Boogie does not assume either;
- `x := *` havocs `x`, then assumes its where clause.

## The fragment

The slice models only variables of type `int` and `bool`: parameters, outputs and
locals. Within it, the lowering covers:

- **Statements:** assignment, simultaneous assignment, havoc, assume, assert, calls,
  `if` with or without a guard, and `return`. Comments and Boogie's solver-scope hints
  (`push`/`pop`) are dropped.
- **Expressions:** literals; the arithmetic, comparison and logical operators;
  `if then else`; `let`; `old`; and `forall`/`exists` over `int` and `bool`, with their
  positive triggers.
- **Symbols:** functions and constants of those types. A function's body is lowered
  when it can be, and otherwise the function is uninterpreted.
- **Axioms:** every axiom that mentions a symbol in use, repeated until nothing new
  is added. Each axiom is lowered whole or dropped.

A one-argument function marked `{:identity}`, such as `Lit`, `LitInt` or `LitReal`,
is replaced by its argument when it does not change the type. The attribute alone
is not trusted. The program must also define the function as the identity: either
its body is its argument, or an axiom states exactly `forall x :: f(x) == x`, as
Dafny's prelude does for each of the three. That axiom is an assumption of the
Boogie program anyway.

`old(e)` lowers as `e`, because nothing the fragment models is global: in-parameters
are immutable, and `old` has no effect on locals or outputs.

Where the fragment cannot express something, the lowering only weakens what it
assumes, and never what it checks:

- an assumption, a where clause, a callee `ensures` or an axiom is dropped;
- a value is replaced by an arbitrary one (`reinit`);
- a guard becomes a nondeterministic choice;
- a function becomes uninterpreted;
- uniqueness of `unique` constants is dropped.

Every variable outside the fragment (the heap, maps, references, sequences) is left
out entirely, so no lowered expression can read it.

Two things make the slice say *unsupported*, never verified:

- **The implementation contains a construct outside the fragment:** a loop, a `goto`,
  a `break`, a call to a polymorphic or inlined procedure, or any other command. The
  whole implementation is unsupported.
- **A checked site's condition cannot be lowered.** That obligation is unsupported.
  So is the implementation, unless another obligation fails.

## Verdicts and reports

An implementation is verified exactly when it was lowered and the worker proved every
obligation. A failed obligation is reported in Boogie's native form: an assertion
"might not hold", or a postcondition or precondition with its related location,
including `--show-proof-obligation-expressions`. Inside the fragment, a run's report
is the native report, byte for byte; the tests compare the two.

B3 runs Z3 with model-based quantifier instantiation off. A counterexample whose goal
mentions a quantified axiom therefore comes back `unknown`, not `sat`. Boogie reports
an undetermined result that is not a timeout or a resource limit as a failure that
"might not hold". The slice does the same.

A timeout, a resource limit, a worker failure, an unsupported construct or a
cancellation is reported at its site, and is never success. The CLI counts it the way
it counts a native non-success outcome.

## Options it rejects

`--verification-backend b3` cannot be combined with options that need native
evidence:

- persistent translation, IDE reports and counterexamples;
- `--verification-coverage-report`;
- `--verification-cache`, whose stored results are native;
- `--translation-workers` above 1;
- `--verify-snapshots`;
- `--error-limit 0`;
- `--extract-counterexample`;
- `--filter-position`, whose positions select native splits, such as an assertion
  under `{:isolate_assertions}`. B3 work is per implementation, so a selection by
  position could silently select nothing;
- `--log-format`;
- the proof-dependency analyses: `--warn-contradictory-assumptions`,
  `--warn-redundant-assumptions`, `--suggest-proof-refactoring` and `--analyze-proofs`.

`--b3-worker` and `--b3-solver` are rejected without `--verification-backend b3`.

The worker runs as

```
--protocol-v2 --solver <solver> --goal-deadline-seconds <--time-limit, else 120> [--rlimit <--resource-limit>]
```

The worker needs a finite goal deadline of at most an hour. Without `--time-limit`
(or with 0), the goal deadline is 120 seconds; a longer limit is capped at an hour.
Each request has a deadline of ten goal deadlines plus a minute, capped at an hour.

## Limits of the slice

- Each obligation is one worker process: correct, but slow for large methods.
- There are no counterexample models, proof dependencies, verification cache or
  result logs.
- The fragment has no heap, no collections, no loops and no reals or bitvectors.
  Those are later milestones of the campaign.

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
- **Agreement:** inside the fragment, the report is the native report, byte for byte.
- **Unsupported:** a loop and a heap update are explicit non-success. A broken worker
  is a tool error.
- **Accounting:** one verdict per selected implementation, also with `--filter-symbol`.
- **Native prover:** the prover substitution described above.
- **Options:** the option checks.

`Source/DafnyDriver.Test/B3LoweringTests.cs` runs hand-written Boogie through the
lowering, the worker and Z3, for what Dafny's translation never emits:

- a call output is not constrained by the where clause of the caller's target, but is
  constrained by the callee's;
- an axiom whose antecedent cannot be lowered is dropped whole;
- `{:identity}` without a defining body or axiom is not trusted.

The mutation run changes one site of the lowering, the verdict, the selection or the
option checks at a time. Each change must be killed by a failing test.
`Scripts/b3-backend-mutations.py` applies the 25 mutations, runs `B3BackendTests` and
`B3LoweringTests` after each, and restores the tree. All 25 are killed. Dropping the
havoc of a call's outputs is equivalent on Dafny's translation, which always calls
into a fresh `$rhs` temporary; the Boogie-level call-output control kills it.
