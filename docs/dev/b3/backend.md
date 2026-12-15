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

The slice models variables of the *modeled sorts*: parameters, outputs and locals. The
modeled sorts are `int`, `bool`, and every Boogie type constructor without arguments,
after type synonyms are expanded ([P4](https://github.com/erniecohen/dafny/issues/121),
M1; see "Sorts" below). Within it, the lowering covers:

- **Statements:** assignment, simultaneous assignment, havoc, assume, assert, calls,
  `if` with or without a guard, and `return`. Comments and Boogie's solver-scope hints
  (`push`/`pop`) are dropped.
- **Expressions:** literals; the arithmetic, comparison and logical operators (the
  arithmetic and ordering ones over `int`); equality, `if then else` and `let` over
  every modeled sort; `old`; and `forall`/`exists` over the modeled sorts, with their
  positive triggers. Each trigger stays one multi-term pattern; one that cannot be
  lowered is dropped whole, which only steers instantiation. Negative triggers are
  dropped.
- **Symbols:** functions and constants of the modeled sorts. A function's body is lowered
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
are immutable, and `old` has no effect on locals or outputs. A reference to a global
variable is never lowered, whatever its type, so `old` can never reach one.

### Names

Every symbol gets a canonical B3 name, a function of its Boogie name and its kind only
(`Source/DafnyDriver/B3/B3Names.cs`). So the same symbol has the same name in every
obligation's program, whatever order the lowering meets it in.

- A type is `T.e`, a function `F.e`, a constant `C.e` and a variable of the
  implementation `V.e`, where `e` encodes the Boogie name. Names the lowering makes up,
  such as bound variables, temporaries and function formals, are `G.` followed by a
  word and a number.
- `e` keeps ASCII letters, digits and `_`, and writes every other character, `$`
  included, as `$` and four hexadecimal digits of its UTF-16 code unit. Each escape has
  a fixed width and begins with a character that is never kept, so the encoding is
  injective. Boogie names are unique within a kind, and the kinds have different
  prefixes, so distinct symbols get distinct names.
- B3 derives names of its own: `f..p` and `f..tag` for a function, and `x%n` and
  `x%old` for incarnations. A canonical name contains exactly one dot and no `%`, so it
  is never one of those, never a B3 keyword and never an SMT reserved word.

### Sorts

`int` and `bool` are B3's own. Every other modeled sort is a Boogie type constructor
of arity zero, after synonyms are expanded, such as Dafny's `Ty`, `Box`, `ref`,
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

These types are not modeled, so any variable, symbol or check that mentions one is
handled as below: a type constructor with arguments, a constructor with a `{:builtin}`
interpretation, a Boogie `datatype`, a map type (`Heap`, `ISet` and the other map
synonyms), a type variable, `real` and bitvectors.

Where the fragment cannot express something, the lowering only weakens what it
assumes, and never what it checks:

- an assumption, a where clause, a callee `ensures` or an axiom is dropped;
- a value is replaced by an arbitrary one (`reinit`);
- a guard becomes a nondeterministic choice;
- a function becomes uninterpreted;
- uniqueness of `unique` constants is dropped;
- an expression too deep to lower on the lowering's stack is treated as one the
  fragment cannot express.

Every variable outside the fragment (the heap, maps, every global) is left out
entirely, so no lowered expression can read it.

### Attributes and builtins

Every Boogie attribute the lowering meets is looked up in one table
(`Source/DafnyDriver/B3/B3Attributes.cs`, [P4](https://github.com/erniecohen/dafny/issues/121)
M2). It lists each attribute that Dafny's translation and its prelude emit, and the
ones Boogie interprets that they could carry. An attribute is *honored* (the lowering
implements its meaning), *ignored* (it only names, reports, steers the search, splits
or selects checks, or sets a limit, so ignoring it adds no fact), or *rejected*. An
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

A function with a solver interpretation (`{:builtin}` or `{:bvbuiltin}`) is rejected
this way. It is never lowered as uninterpreted, which would lose its meaning silently,
and never as the identity, even with `{:identity}`. A builtin that occurs only in
assumptions is dropped with them and recorded; one in a checked condition makes that
check unsupported. Every builtin the census finds is a bitvector operation, so all of
them wait for P7.

Ignoring an attribute can only make B3 check more than Boogie does. With
`{:selective_checking}`, for example, Boogie assumes the assertions before
`{:start_checking_here}`, and B3 checks them all. Boogie itself hides a declaration
marked `{:ignore}`, so the lowering never sees one.

| Attribute | Disposition | Effect |
| --- | --- | --- |
| `{:identity}` | honored | a call of a one-argument function is its argument, only where the program defines the function as the identity |
| `{:inline}` | honored | a function's body is its definition, as natively; a call to an inlined procedure makes the implementation unsupported |
| `{:always_assume}` | honored | a free requires or ensures is assumed only with it, as natively |
| `{:verify}` | honored | selects implementations exactly as natively |
| `{:id}` | ignored | names or reports a site; no fact depends on it |
| `{:verboseName}` | ignored | names or reports a site; no fact depends on it |
| `{:checksum}` | ignored | names or reports a site; no fact depends on it |
| `{:captureState}` | ignored | names or reports a site; no fact depends on it |
| `{:qid}` | ignored | names or reports a site; no fact depends on it |
| `{:skolemid}` | ignored | names or reports a site; no fact depends on it |
| `{:error}` | ignored | names or reports a site; no fact depends on it |
| `{:msg}` | ignored | names or reports a site; no fact depends on it |
| `{:extern}` | ignored | marks a symbol as implemented elsewhere; no verification meaning |
| `{:weight}` | ignored | steers the solver's search or instantiation; a fact never depends on it |
| `{:never_pattern}` | ignored | steers the solver's search or instantiation; a fact never depends on it |
| `{:nopats}` | ignored | steers the solver's search or instantiation; a fact never depends on it |
| `{:trigger}` | ignored | Boogie itself ignores this attribute; the patterns are the quantifier's triggers |
| `{:smt_option}` | ignored | steers the solver's search or instantiation; a fact never depends on it |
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
| `{:timeLimit}` | ignored | a per-implementation solver limit; B3 runs with the run's limits |
| `{:rlimit}` | ignored | a per-implementation solver limit; B3 runs with the run's limits |
| `{:builtin}` | rejected | a symbol with a solver interpretation that the lowering does not model |
| `{:bvbuiltin}` | rejected | a bitvector symbol with a solver interpretation that the lowering does not model |
| `{:ignore}` | rejected | its effect on what Boogie includes is not modeled |
| `{:assumption}` | rejected | an assumption variable, whose treatment is not modeled |
| `{:assumption_variable_initialization}` | rejected | initializes an assumption variable |

### Reasons and losses

A condition that cannot be lowered says why, naming the first construct the fragment
lacks: a global variable, an unmodeled type, a polymorphic function, a rejected
attribute, or an expression or operator the lowering does not know (a map read, a
lambda, a bitvector literal, a quantifier over types). An unsupported check reports
it, as in `its condition is outside the supported fragment: the global variable
$Heap`.

Each obligation's lowering also records every assumption, axiom and function
definition it leaves out, with its place and that reason
(`B3LoweredObligation.Losses`). The tests check that a lost builtin, attribute or map
read is recorded.

### What is lost, and where

Each loss only weakens what the solver may use. It can make a check fail that
natively verifies, never the reverse.

| Lost | Effect on Dafny programs |
| --- | --- |
| A builtin interpretation | An assumption that uses it is dropped; a check that uses it is unsupported. |
| A rejected or unknown attribute | As listed under "Attributes and builtins". |
| Distinctness of `unique` constants | Datatype constructors, type tags and field names are not known to differ: `A(n) != B` fails. |
| Polymorphic functions (`$Is`, `$IsAlloc`, `$Box`, `$Unbox`, `Lit`) | Where clauses that give a variable its Dafny type are dropped: a non-null reference is not known to be non-null, and a `nat` from a polymorphic source is not known to be non-negative. |
| Global variables (`$Heap` and the rest) | A check that reads the heap is unsupported; an assumption that reads it is dropped. |
| Map types | As globals: a check over a map is unsupported. |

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
- The fragment has no heap, no maps, no polymorphism, no loops and no reals or
  bitvectors. Those are later milestones of the campaign.
- A request is at most 65,536 bytes, the worker's frame. An obligation whose B3
  program, with the axioms relevant to it, does not fit is reported unsupported. It is
  never truncated or split.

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
  native Boogie nor B3 proves the instance;
- lost assumptions and axioms are recorded with their place and reason.

Each of these runs on native Boogie too, with its default options and the same Z3,
and the two verdicts must agree, except where the lowering is expected to be weaker
(the dropped axiom) or unsupported, or where the pinned native Boogie cannot run the
program (the `{:builtin}` type).

`B3BackendTests` also covers `let`, conditionals and quantifiers over datatype
values on real Dafny, with the native report byte for byte, and the nominal sorts: datatype values,
references, sequences, characters and `ORDINAL` give the native report byte for byte;
`assert false` fails with their axioms in context; and the loss of `unique`
distinctness makes `A(n) != B` fail where it verifies natively.

The mutation run changes one site of the lowering, the names, the verdict, the
selection or the option checks at a time. Each change must be killed by a failing test.
`Scripts/b3-backend-mutations.py` applies the 47 mutations, runs `B3LoweringTests` and
then `B3BackendTests` after each, and restores the tree. All 47 are killed. M2 adds
thirteen: a builtin trusted as the identity, a builtin lowered as uninterpreted, an
unknown attribute ignored, the builtin row ignored, a rejected assumption kept, a
rejected check lowered, a rejected axiom kept, a rejected implementation verified, a
rejected quantifier lowered, a rejected variable modeled, a multi-term trigger split,
a `let` with a bare right-hand side, and a lost assumption left unrecorded. (Removing
the global guard is not among them: no global ever enters an environment, so the
guard is a second line of defense, and its removal changes nothing.) M1 adds
nine: a non-injective escape, `$` kept unescaped, constants named as functions, a
skipped synonym expansion, every sort merged into `int`, every sort merged into one,
type-constructor arguments ignored, a `{:builtin}` type modeled, and an oversized
program sent to the worker. Dropping the
havoc of a call's outputs is equivalent on Dafny's translation, which always calls
into a fresh `$rhs` temporary; the Boogie-level call-output control kills it.
