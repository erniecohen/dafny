# Verification backend boundary: P1 preparation, scheduling and reporting

These are the preparation and scheduling slices of [P1](https://github.com/erniecohen/dafny/issues/118).
They introduce work, result and preparation types, the native Boogie adapter,
shared translation/preparation with capture before backend mutation, and neutral scheduling through the CLI/IDE event pipeline.
They add no backend, command-line option, axiom or proof obligation. Native
verification behavior remains the compatibility requirement.

`IVerificationBackend<TInput>` takes a backend's typed input and a cancellation
token, without requiring an `ExecutionEngine`. The Boogie implementation accepts
the existing translated `Microsoft.Boogie.Program` and owns its mutating native
preparation call. It then applies the existing opt-in result-cache wrapper, in
the same order as before. It neither translates again nor proves during preparation.

`VerificationPreparationPipeline` owns synchronized large-stack translation,
scope reset, translation-cache lookup, dependency ownership and cancellation
checks. It takes a backend factory and an optional capture callback, with no
`ExecutionEngine` argument. The callback observes the translator graph before
the backend factory runs or preparation mutates that graph. A caller retaining
the graph must copy it; this is an ordering seam, not an immutable snapshot or
a normalizer. Each backend remains responsible for checking its input.

`DafnyProgramVerifier` uses that shared path, with native printing as the capture
callback and native cache/adapter construction as the delayed factory. Printing
still precedes result-cache lookup and preparation; the Boogie engine still
resolves, typechecks and prepares the graph exactly once. Translation and backend
preparation remain under the same semaphore, including across asynchronous work.
The returned preparation and module-owned proof dependencies travel together.
Failed preparations remain explicit, and exceptions and cancellation propagate;
profiling a failed preparation does not try to enumerate its work.

## States and evidence

`VerificationOutcome` distinguishes verified, failed, inconclusive, timeout,
resource exhaustion, out of memory, cancelled, unsupported and tool error.
Only `Verified` satisfies `IsVerified`; a default-initialized outcome is tool
error. `Bounded` is represented separately:
the native API can report it, and the existing native consumer treats it as
correct. The bridge preserves that historical treatment without claiming an
unbounded proof at the neutral seam. An unrecognized native solver outcome maps
to tool error. Unknown native scheduling statuses are rejected.

Work has source and scope origins, a scope/part identity, seeded variants,
idle/cache state, cancellation and an observable status stream. The adapter
forwards native scheduling, seeding, cancellation, observable completion and
observable errors. It adds no queue or subscription. The source origins retain
their native Dafny ownership, including refinement information.

Results can carry diagnostics, optional metrics and backend-specific evidence.
Missing metrics are not zero cost. Missing diagnostics mean they have not been
materialized, rather than that the backend found no errors. In this slice native
diagnostics, models, counterexamples, assertions and logs remain in the original
`VerificationRunResult` payload and are interpreted by existing native consumers.
The payload retains object identity; no synthetic native object is constructed.

Preparation readiness is separate from proof success. A prepared module can
legitimately contain no work. A failed preparation carries a non-success outcome
and its original exception, and `GetWorkOrThrow` rethrows it. The Boogie adapter
records resolution/type/admission errors this way; cancellation and other
exceptions retain their existing exceptional completion. No empty successful
work list is substituted. The explicit native reporting bridge rejects work or results without native evidence.

## Checked result streams

Scheduling calls `IVerificationWork.TryRunForScheduling`. Its default implementation
validates each newly started backend stream before publishing a terminal result.
Progress is forwarded immediately. Exactly one `VerificationWorkCompleted`
must be followed by clean observable completion; its original result, diagnostics,
metrics and evidence are then forwarded without reconstruction. Every defined
outcome is retained, and only `Verified` denotes proof success at this seam.

Empty or progress-only completion, repeated terminal results, statuses after a
terminal result, unknown status kinds and malformed results produce a
`VerificationException` for the original work and source owner. A pending result
is discarded on observable error, retaining the original exception, including
cancellation. Holding the terminal result until completion prevents a malformed
stream from publishing a successful proof before its protocol error is observed.
This checks the stream envelope, not the truth or completeness of backend evidence.

The Boogie adapter overrides this entry point to retain the native engine's existing
publication point. Withholding native results until observable completion changes
which task log receives prover-reset commands after a query, even when the queries,
diagnostics and proof resources are unchanged. The adapter therefore preserves
native publication and completion timing. The same envelope checks run in audit mode:
the first valid result is forwarded immediately, while missing/repeated results,
trailing statuses and observable errors prevent clean closure. Publication is not
a closure certificate, so a later native error can coexist with an earlier result.
Shared scheduling contains no native type test. Alternative
backend work inherits checked completion unless its adapter explicitly overrides
the scheduling entry point. These callbacks are an implementation contract, not
a sandbox against a malicious backend.

This does not add a timeout to a stream that never closes. The separate
[P2 transport](b3/transport.md) supplies process deadlines and worker response
identity checks. Native cached completion and the native `TryRun() == null`
already-running convention retain their existing behavior. Integrating the
transport with backend reporting remains separate work.

The stream controls cover every outcome, withheld and immediate native completion, evidence identity,
errors before/after a result, cancellation, subscription isolation and disposal.
Engine-free scheduling controls reject malformed streams without publishing a
terminal result. Native lit controls cover isolated assertion batches, a failing
assertion, module windows, filters and translation caching.

## Module manifests and request accounting

After preparation, `Compilation` checks the whole module's work before refinement
and request filtering. A scope/part identity must be nonempty and unique within
that module, and every work item must have an owner in that module. The immutable
identity map is published as `ModuleVerificationWorkIdentified`. It describes the
backend's prepared work; it does not independently establish that translation or
the backend generated every required obligation.

Each selected, seeded request gets a distinct `VerificationRun`, linked to the
module manifest and published before its work starts. Seeding must preserve the
original source identity and owner. The run records its expected identities,
original result objects and original errors. Missing identities leave it incomplete;
duplicate, substituted, malformed or foreign results cannot fill the missing work.
All outcomes remain distinct. `IsComplete` describes result/error delivery, while
`IsClosed` requires closure accounting for every identity. `IsVerified` additionally
requires every result to be `Verified`, no execution errors, and complete closure
accounting. A published native result alone cannot satisfy this predicate.
Cancellation errors remain
`Cancelled`; other execution errors remain `ToolError`. Read snapshots cannot
change the ledger, and later errors remain non-success even after a result.

CLI state accepts only results recorded for its current run, once per identity.
It finishes after every selected result has been delivered, preserving the native
publication point and completion order. Late errors from an older request update
that run's ledger and cannot finish or fault a new request for the same source
identities. Synchronous start errors and status-handler errors use the existing
verification-exception path. Preparation exceptions still use the existing
internal-compilation-exception path and never publish an empty ready manifest.

The scheduler records `StreamClosed` only after clean observable completion and a
unique recorded result, or `CachedResult` when no stream starts and an already
completed cache result is delivered. These are distinct in the immutable closure
snapshot; cached delivery does not claim to audit the cache producer's past stream.
`AuditCompletion` settles when every selected identity has closed, delivered a
cached result or failed. It does not itself imply proof success; inspect the ledger.
An already-running task without a cached result remains pending, and no timeout or
liveness guarantee is added. Errors and cancellation retain their original objects
and invalidate success even after publication. Empty selected requests close immediately.

This audits stream envelopes and selected identities, not backend evidence or
translation completeness. Native publication, CLI result delivery and reporting
retain their existing timing; CLI aggregate results do not yet await this separate
audit. Propagating audited success through reporting consumers remains open.
The P2 protocol checks worker response identities separately; IDE request
correlation is described below.
Native CLI reporting retains its historical treatment of `Bounded`; the neutral
ledger never labels `Bounded` as verified.

## Neutral CLI aggregation and optional diagnostics

`CanVerifyResult.WorkResults` carries the original neutral work/result pairs at the
existing publication point, including the module-window path. CLI summaries consume
neutral outcomes and optional resource metrics. `IVerificationAssertionStatistics`
supplies assertion counts when available; missing counts or resources are reported
as unavailable when the corresponding detail is requested. The native adapter supplies
its original assertion and counterexample counts, preserving native summary arithmetic
and the historical bounded-result summary. The neutral ledger still never treats
`Bounded` as an unbounded proof.

`VerificationWorkItemResult.ReportDiagnostics` forwards materialized diagnostics by
identity or delegates lazy materialization through `IVerificationDiagnosticReporting`.
The Boogie result implements that optional capability and retains the existing native
name, token, runtime limit, model extraction and diagnostic policy. An attempt to pair
native diagnostic evidence with foreign work fails explicitly. A non-verified result
with missing, empty or warning-only diagnostics receives an error at its work origin,
even when a lazy reporter emits no error or another part already reported an error.
The native adapter explicitly retains its legacy diagnostic policy through the
reporting-only `UsesLegacyDiagnosticPolicy` capability; optional reporters default to
false. That policy also identifies the native bounded-result summary. Assertion counts
alone cannot confer that display policy, and neither capability changes proof success. Display labels do
not determine this check. No backend or new command-line option is enabled.

This is a delivery/reporting milestone, not audited CLI acceptance. It deliberately
retains publication timing: CLI aggregates do not wait for `AuditCompletion`, so a native
result may still be reported before a late closure error. Propagating that audit through
all consumers remains a follow-up. `CanVerifyResult.Results` is a temporary native
projection for loggers, dependency consumers and complexity reporting; it rejects foreign
evidence. Batch-progress descriptions and IDE model/gutter/dependency reporting retain their
native paths. Whole-program legacy execution is described below. This change does not claim that a foreign backend
can use those capabilities or the complete CLI reporting workflow yet.

## IDE request correlation

`IdeState` records `VerificationRunStarted` per source owner and selected work
identity. A new request supersedes only the parts it selects; disjoint selections,
other declarations and refinement copies at the same range remain independent.
An empty selection does not supersede existing parts. Document migration clears
request ownership together with the transition to the new document version.

Both status updates and execution errors must name the current run, its exact
source owner and one of its original work objects. A display name or equal work
identity alone is insufficient. Missing, unregistered, substituted and superseded
responses are ignored before interpreting backend evidence or changing status,
diagnostics, counterexamples, dependency warnings or mutable gutter trees. A late
error still belongs to the older run's ledger; ignoring its display event does
not convert that run to success.

Current native and cached reports retain their existing publication timing and
reporting adapters. This correlation does not make IDE status an audited closure
certificate, add a liveness guarantee, or migrate native model/gutter capabilities.
Deterministic reducer controls cover stale progress, successful and failed results,
late errors, foreign responses, overlapping and disjoint selections, separate
owners and edits. Native controls exercise current positive and negative reports
without a cache, with the task cache and with persistent module reporting.

## Compatibility and controls

The unit controls exercise all outcomes, optional evidence, immutable work
ownership, native payload identity, seeding, cache state, status order and
cancellation. Actual Boogie preparation has a valid-input control and unresolved
and ill-typed negative controls. Failed preparation must throw through the same
bridge used by the shipped pipeline. The registered lit regression contains
passing and failing assertions in multiple modules and a filtered successful run.

Engine-free preparation controls use a recording backend on actual translated
Dafny modules. They exercise capture before mutation, default/cold/warm graphs,
checksum flags, independent dependency maps, explicit failure outcomes, capture
and backend exceptions, cancellation and serialization. The native lit regression
also compares filtered output with translation caching off and on.

The serial counterfactual runner removes preparation guards, changes outcome
classification, drops seeding/cancellation/statuses/metrics/evidence, omits cache
wrapping and replaces the pipeline's prepared work by an empty list. It also
removes capture, checksum propagation, translation-cache routing, module dependency
ownership and serialization, replaces a failed backend preparation by an
empty ready result, and makes profiling enumerate failed work. Each mutated
build must compile and then fail an executing control; a compilation error does
not count. Source bytes are restored in a `finally` block:

```sh
python3 .github/review/verification-boundary-mutations.py --work work/boundary-mutations
```

Do not build or test concurrently in that checkout while mutating it. Rebuild
the integration harness afterwards to restore its copied executable libraries.

The comparison runner `.github/review/verification-boundary-parity.py` captures
raw CLI stdout/stderr, exit codes, per-procedure SMT logs and per-proof resource
counts. It compares byte hashes without normalizing CLI or SMT contents. The
corpus includes all five lit strata, native bitvectors, failed assertions, both
resolvers, additional axioms, a nonzero seed, resource exhaustion, the standard
library and all six target-specific library configurations. Run both builds from
the same source root and use the same work directory and solver:

```sh
python3 .github/review/verification-boundary-parity.py capture \
  --dafny work/before/Dafny.dll --solver "$Z3" --work work/parity --name before
python3 .github/review/verification-boundary-parity.py capture \
  --dafny Binaries/net10.0/Dafny.dll --solver "$Z3" --work work/parity --name after
python3 .github/review/verification-boundary-parity.py compare --work work/parity
```

Captures resume completed cases. Use a fresh directory after changing sources,
options, solver or binaries. Logs are hashed before temporary SMT files are
removed; the work directory retains the CLI streams and comparison receipts.
Execution receipts are evidence for a particular run, not an unbounded
equivalence proof. Full upstream harness and IDE regression results are separate
acceptance gates; this runner does not replace them.

The CLI reporting controls also run a recording verifier without native work or
result payloads. They cover every defined outcome, absent and available metrics/counts,
filtered assertion summaries, lazy diagnostics that emit no errors, and bounded display
compatibility without changing the ledger's proof outcome. The registered reporting lit
control checks native assertion counts, a failing assertion, module windows and translation
caching. The serial reporting counterfactuals exercise these controls:

```sh
python3 .github/review/verification-reporting-mutations.py --work work/reporting-mutations
```

## Whole-program legacy execution

`IVerificationProgramBackend<TInput>` is the execution boundary for consumers of
an opaque whole-program API. It returns `VerificationProgramResult`, whose status
records an execution stage and whose immutable failure counters preserve the
historical CLI acceptance predicate. `Done` can mean verification was disabled.
Neither `Completed` nor `Succeeded` claims per-task proof success, translation
completeness or audited stream closure. No task manifest is synthesized for an
API that does not expose selected work identities.

`BoogieProgramVerificationBackend` owns the native resolve/typecheck, preparation
passes and `InferAndVerify` calls formerly embedded in `DafnyMain` and the old
server. CLI preparation retains translation-error printing and reparsing, module
filename suffixes, and the snapshot program-id threshold and fallback. The server
retains direct graph resolution/typechecking without that rerun, its original
program id, null error callback and late request-id generation. Both retain the
original pass order and native whole-program execution; they do not switch to
`GetVerificationTasks` or add a scheduler. Synchronous server preparation errors
remain synchronous; inference errors retain their original exception object and
the old server's `Task.Result` aggregate wrapping.

`DafnyMain.VerifyOnce` returns the neutral result; `BoogieOnce` remains a native
compatibility facade. The deprecated CLI and synchronous build/run consume the
neutral stage fold and acceptance predicate. Existing compilation and reporting
APIs explicitly project original native evidence for their outcome and statistics;
trailers, logger callbacks, model files and dependency reporting retain their native
owners. `BoogieProgramVerificationReporting` rejects evidence from another backend
rather than manufacturing statistics. It preserves the native statistics object,
including cached and solver-exception counters that the historical acceptance
predicate does not examine.

The old server consumes `Completed`, preserving its stage-only module policy: after
a module completes verification with reported assertion failures, the server still
verifies the remaining modules. Its protocol success marker does not depend on this
result. The server regression `server/git-issue-118-legacy.transcript` has a failing
assertion in each of two modules and expects both to be reported. The CLI consumes `Succeeded`, which additionally
rejects errors, inconclusive results, timeouts, resource exhaustion and memory
exhaustion. These different compatibility policies are explicit; neither is
renamed to a verified proof result.

Native snapshot/cache arguments are unchanged. Whole-program routes do not gain
the modern opt-in task-cache wrapper or translation preparation cache in this
migration; those require task-level preparation and remain separate work. Existing
modern cache consumers keep their current execution and reporting paths.

## Remaining P1 work

`IProgramVerifier` accepts a `VerificationPreparationRequest` and returns explicit
module preparation, without an engine argument. `Compilation` has an engine-free
request-factory constructor; its existing constructor selects the Boogie request.
The native request owns snapshot flags, printing and delayed result-cache construction.

Scheduling, source ownership, refinement filtering, range grouping, seeded work,
cache completion, cancellation, profiling, pipeline events and CLI/IDE task state
use `IVerificationWork` and neutral statuses. Hidden-function metadata is obtained
lazily at the same scheduling point as before. Profiling preserves native outcome
names and metric values; absent foreign metrics remain absent. Verifier mocks use
the same interface and forward optional native reporting evidence when decorating work.

This is still a partial P1 migration. Native model/dependency interpretation, CLI loggers and IDE gutters cross
`BoogieVerificationReporting`
to the original native objects. Foreign evidence is rejected explicitly; no split,
implementation, counterexample or proof result is fabricated. This bridge is not
an implementation of alternative backend reporting. The remaining milestones are:

- Finish optional model, dependency, logger, batch-progress and gutter capabilities.
  CLI aggregate outcomes and diagnostics now have a neutral path; complete foreign
  reporting still needs the remaining capability adapters.
- Finish non-success accounting through reporting consumers, including failed
  preparation, unsupported input, cancellation and worker errors.
  The default scheduling entry point now rejects malformed completion before publishing
  a terminal result. Module manifests and request ledgers now account for prepared
  and selected work identities, observed outcomes and native stream closure.
  Reporting consumers still need to consume the separate audit before claiming
  audited completion. IDE reporting now correlates selected requests as described
  above. P2 checks worker response identities separately; its backend/reporting
  integration is outside this slice. The native adapter retains its engine's
  publication timing.
- Define wide per-batch resource reporting. Implementation totals use 64-bit
  counters, but the native per-VC maximum and some reporting projections remain
  32-bit.
- Finish neutral reporting capabilities for whole-program compatibility consumers.
  Deprecated CLI, synchronous build/run, `DafnyMain.BoogieOnce` and old-server
  execution now cross the whole-program boundary above; compilation and reporting
  retain explicit native projections. Task-level caching and closure audits are
  not supplied by the opaque native API.
- Complete opt-in translation/result-cache coverage and repeat default-Boogie
  compatibility and full harness checks after reporting migration.

No B3 worker, transport, normalization or source/model correspondence is included.
P0 bootstrap acceptance and P2 and later work remain separate.

## Resource metrics

`VerificationMetrics.ResourceCount` is an optional signed 64-bit count for one
work item. The native adapter preserves the solver's single-VC statistic without
scaling, clamping or narrowing it, including the native unavailable-statistic
sentinel. Per-scope totals sum those counts in 64-bit arithmetic. Display rounding
is applied only by the existing CLI and hover formatting options. Their rounding
arithmetic also preserves the magnitude at the signed 64-bit boundary.

The native per-VC result, console copy, CSV test property, IDE assertion-batch
metrics and persisted module task entry also use 64-bit counts. Module cache JSON
keeps its schema and numeric field names, so existing 32-bit entries remain
readable. Widening reporting does not widen resource-limit options or change
solver commands, scheduling, proof outcomes or the meaning of a cache hit.
