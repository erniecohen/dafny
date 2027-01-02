# B3 command and project options

The B3 backend is experimental and opt-in. The command and project inventory below
records the option surface of `verify`, `build`, `run`, `test` and `translate`, including hidden
options and aliases. The baseline is PR 729, and the third column gives the current
disposition. Shared behavior uses the same Dafny
input loading, frontend, translation or diagnostic path as native verification.
Normal option prerequisites still apply.

## Verification and evidence

The highest-risk gaps were raw options that can alter check selection or add
checks, scheduler and solver limits, nonlinear arithmetic and solver choice, and
requests to isolate assertions or report proof dependencies and coverage. In
particular, `--boogie` reaches a native parser that can change Dafny and Boogie
settings and load a prover plugin. B3 rejects the entire override string before
that parser runs. `--filter-symbol` is the supported source-level selection.
`--filter-position` and `--filter-position-batch` require native assertion batches.
So does `--progress Batch`. B3 supports `--progress Symbol`.

For B3, `--cores` bounds concurrent workers across modules. `--resource-limit`
is passed to Z3 for each obligation's solver session. The verification time limit
is a wall-clock deadline for each obligation's worker request, including all of
that obligation's paths. B3 accepts a limit from 1 through 600 seconds. The limit
excludes waiting for a worker slot and lowering to B3. The native backend applies
its own limits to native assertion batches. The B3 result remains a non-success
when any obligation exhausts its budget.

An attribute of a declaration replaces the option for that declaration, larger or
smaller, exactly as natively: `{:timeLimit N}` is N seconds, `{:rlimit N}` is N thousand
resource units, `{:resource_limit N}` is N resource units, and 0 is no resource limit.
`{:timeLimitMultiplier N}` multiplies the resource limit of the run if there is one, and
its time limit otherwise. A declaration can have several implementations, such as its
well-formedness and its correctness: the limit applies to each obligation of each of
them, and declarations never share a budget. B3 does not store results, so a changed
limit always takes effect. A time limit outside 1 through 600 seconds makes the
declaration's implementations unsupported, with a message that names the attribute.

B3 checks each assertion separately, so the attributes that split or select native
assertion batches have nothing to act on: `{:split_here}`, `{:split}`, `{:focus}`,
`{:isolate}`, `{:isolate_assertions}`, `{:vcs_split_on_every_assert}`,
`{:selective_checking}`, `{:start_checking_here}`, `{:vcs_max_splits}`,
`{:vcs_max_keep_going_splits}` and `{:vcs_max_cost}`. B3 accepts them and warns once for
each declaration to verify that has any, on itself, in its specification or in its body.
Like every warning, this one makes the command fail unless `--allow-warnings` is given.
The attributes still take part in choosing which
[definitions a check may use](backend.md#definition-visibility), so that B3 never uses
one that native verification hides.

B3 starts the configured Z3 with the translator's arithmetic settings for the
implementation, including module overrides in the documented range and the fork's
injectivity setting.
The existing `--b3-solver` override takes precedence over `--solver-path` and both
the shared frontend and the worker use the resulting path. Without either override,
the [bundled worker uses bundled Z3](installation.md#worker-and-solver-lookup).
An explicitly selected worker uses Dafny's normal solver discovery. Arbitrary solver flags, native verification evidence and the native verification
cache are unsupported. The [B3 log formats](backend.md#structured-logs)
report implementation results through `--log-format`. The language server writes no
verification log, so `dafny server` rejects `--log-format` with B3.

## Commands and projects

With `verify`, an explicit CLI scalar overrides the corresponding project value,
and list values are combined project-first. This also applies to a project found by
`--find-project`. An explicit CLI `--verification-backend boogie` overrides a B3
project and leaves its worker settings dormant. A worker or B3 solver supplied
directly on the CLI requires B3.

A project file can also hold options that the invoked command does not have. As natively, the
command ignores an option of another command, such as `target` or `no-verify` with `verify`.
B3 refuses the project before proving if such a key is an option of no command (natively a
warning), or if it asks for something that only native verification has: an option listed
below as "Rejected with B3", with a value other than off or empty. The same rule holds for
`build`, `run`, `test`, `translate` and `server`, and for the project file of a dependency
that B3 verifies.

`build`, `run`, `test` and each `translate` target honor the effective selection
in the same way. They verify the shared translation of the resolved program they then
compile, with the B3 worker in place of the native verifier, and compile only when every
selected implementation is verified, as natively. Their console summary and diagnostics
are those of `dafny verify` under B3, and `--log-format` writes the B3 logs. `--no-verify`
compiles without verifying, as natively, and still requires a valid B3 configuration. These
commands report no verification progress natively, so `--progress` is rejected with B3.
B3 also refuses a `--target lib` build whose library would carry a modular termination
record: that record is completed by a native verification of the stored program.

The language server (`dafny server`) chooses each project's backend in the same way. A
project file's `verification-backend`, `b3-worker` and `b3-solver` select and configure
B3 for the files of that project, and the server's own options give the default. An
explicit `--verification-backend` on the server's command line overrides every project,
as on the command line of `dafny verify`, and an explicit `boogie` leaves the projects'
worker settings dormant; an explicit `--b3-worker` or `--b3-solver` overrides theirs. Each
project is checked by the gate of `dafny verify`, with the options of `dafny server`: a
project whose selection is rejected reports the reason as an error on its project file and
verifies nothing, natively or otherwise. The server rejects `--cache-verification` with B3.
`--reuse-solvers` is an internal experiment that keeps the Boogie engine across document
versions to reduce latency at a potential cost to reliability. `dafny server` leaves it
out of its CLI and project-file options. The IDE gate rejects it if enabled programmatically
for a B3 project. Under B3 the IDE shows
B3's diagnostics and verification status. Line verification status
(`--notify-line-verification-status`) and the verification details on hover describe native
assertion batches, so a B3 project names them in a warning on its project file and shows
neither; a request for counterexamples is refused with an error that names them. A change
to a project file retires the project's running verification, so no verdict of the previous
backend arrives after the change. A server built without the B3 backend rejects a project
that selects it.

The effective B3 selection is rejected with exit 1 on `measure-complexity`,
`generate-tests` and `find-dead-code`, which verify natively. The other commands, `resolve`,
`format`, `doc`, `audit`, `extract`, `merge-coverage-reports` and the `cache` commands, have no
backend option and never verify the program, so they take a project that selects B3 as they
take any other. They need no worker or solver for it. `format`, `doc` and `extract`
still build the project dependencies of the program (see below), and refuse a dependency
that selects B3. A command added later is refused until it is classified.

### Project dependencies

A project file passed to `--library` is a project dependency: unless
`--dont-verify-dependencies` is given or the command does not verify, Dafny verifies it and
builds its library before verifying the program that uses it. Its effective backend is
chosen as follows.

- An explicit `--verification-backend` on the command line chooses, in both directions: `b3`
  verifies every dependency with B3, and `boogie` every dependency natively, whatever their
  project files say.
- Otherwise the dependency's own project file chooses, and without a choice there, the
  default, native verification. A dependency that selects B3 under a native project is
  verified with B3, and a dependency that selects nothing under a B3 project is verified
  natively.
- A dependency of a dependency is chosen for in the same way: the command line's explicit
  choice holds at every depth, and otherwise each project file chooses for its own project
  only. A project file's choice reaches neither the projects it depends on nor the project
  that depends on it.

For a dependency verified with B3, an explicit `--b3-worker` or `--b3-solver` on the command
line wins, then the dependency's project file, then the setting of the project that depends
on it. The dependency's effective options pass the gate of the invoked command, as for
`dafny verify` (above). Those are the options of the command line and of the invoking
project's file, except the library options (those a `.doo` records), which come from the
dependency's own project file. B3 verifies it as it verifies
the program of `dafny build`, and its library is written only when every selected
implementation is proved. A failure, an unsupported construct or an inconclusive result
fails the build with an error that names the dependency, writes no library, and never falls
back to native verification. B3 still refuses to build a library that would carry a modular
termination record. In a B3 invocation, `--log-format` includes implementations verified by
either backend during dependency builds. Those builds share the invocation's
[B3 logs](backend.md#structured-logs).

The library is the one native verification writes, byte for byte in its manifest, which
records the solver as natively and records no backend. Library admission is unaffected: it
compares the recorded options that change the meaning of a program, and a library's manifest
is no evidence of how, or whether, it was verified, since `--no-verify` writes an equally
admissible one. The only admission rule that depends on a verification, the modular
termination record, applies only to libraries that native verification built, because B3
refuses to build one. A prebuilt library likewise uses Dafny's existing library admission
rules, whichever backend built it.

The language server, which has no compiling command whose gate a dependency's build could
share, and legacy invocation syntax, which has no B3 selection, still reject a project
dependency whose effective backend is B3.

## Dafny option inventory

The dispositions apply when the effective backend is B3, on every command that lists the
option; `translate` takes the options of `build` other than the execution options, and those
of its target. `server` takes most options of `verify` and its own. Each option exposed by a
command that selects a backend has exactly one row, and the options rejected outright are those
of the gate: `Source/DafnyDriver.Test/B3OptionInventoryTest.cs` checks both.
Project keys use the registered option names.

| Commands that expose the option | PR 729 | Current | Options |
| --- | --- | --- | --- |
| verify, build, run, test | CLI information | CLI information | `--help` (aliases `-h`, `-?`), `--help-internal` |
| verify, build, run, test | Explicit mapping | Explicit mapping | `--b3-worker`, `--verification-backend` |
| verify, build, run, test | Not in PR 729 | Explicit mapping | `--legacy-b3-axiom-selection` |
| verify, build, run, test | Not in PR 729 | Explicit mapping | `--legacy-b3-check-visibility` |
| verify, build, run, test | Not in PR 729 | Explicit mapping | `--b3-join-threshold` |
| verify, build, run, test | Partially mapped | Explicit mapping | `--b3-solver`, `--resource-limit`, `--solver-path`, `--verification-time-limit` |
| verify, build, run, test | Silently ignored by the B3 prover | Explicit mapping | `--arithmetic-solver`, `--cores`, `--disable-nonlinear-arithmetic` |
| verify | Accepted without matching B3 behavior | Rejected with B3 | `--optimize-translation-copy`, `--performance-stats`, `--persistent-translation-audit`, `--ready-module-verification`, `--release-cache-recordings`, `--translation-cache`, `--translation-global-inputs`, `--translation-workers-stress` |
| verify | Partially enforced | Rejected with B3 | `--filter-position-batch`, `--translation-workers` |
| verify | Rejected with B3 | Rejected with B3 | `--filter-position`, `--persistent-counterexamples`, `--persistent-ide-reports`, `--persistent-translation` |
| verify, build, run, test | Accepted without matching B3 behavior | Rejected with B3 | `--bprint`, `--cache-orphan-days`, `--cache-partition`, `--cache-partition-budget`, `--cache-size-cap`, `--emit-uncompilable-code`, `--legacy-allow-unsound-bv-solver`, `--legacy-boogie-library-check`, `--no-timestamp-for-coverage-report`, `--pprint`, `--resolution-cache`, `--resolution-cache-check` |
| verify, build, run, test | Accepted without matching B3 behavior | Rejected with B3 | `--solver-log`, `--sprint`, `--verification-cache-solver-digest` |
| verify, build, run, test | Native settings bound without B3 support | Rejected with B3 | `--isolate-assertions`, `--solver-option`, `--solver-option-help`, `--solver-plugin` |
| verify, build, run, test | Partially enforced | Rejected with B3 | `--boogie`, `--error-limit` |
| verify, build, run, test | `Batch` uses native result reporting | Shared symbol progress on `verify`; `Batch`, and any progress on a compiling command, rejected with B3 | `--progress` |
| verify, build, run, test, server | Rejected with B3 | Explicit mapping on `verify`, `build`, `run` and `test`; rejected with B3 on `server`, which writes no log | `--log-format` |
| verify, build, run, test | Rejected with B3 | Rejected with B3 | `--analyze-proofs`, `--verification-cache` (alias `--cache-dir`), `--extract-counterexample`, `--suggest-proof-refactoring`, `--verification-coverage-report`, `--warn-contradictory-assumptions`, `--warn-redundant-assumptions` |
| verify | Shared behavior | Shared behavior | `--batch-gc`, `--dont-verify-dependencies`, `--filter-symbol`, `--release-verified-modules`, `--server-gc-memory`, `--verification-module-window`, `--verification-module-window-memory` |
| verify, build, run, test | Shared behavior | Shared behavior | `--additional-axioms`, `--allow-axioms`, `--allow-deprecation`, `--allow-external-contracts`, `--allow-warnings`, `--ancestor-qualified-module-ids`, `--bitvector-map-keys`, `--bootstrapping`, `--check-source-location-consistency`, `--conservative-match-inference`, `--consistent-obligation-checks`, `--contextual-lambda-domains` |
| verify, build, run, test | Shared behavior | Shared behavior | `--contextual-quantifier-domains`, `--copy-imports`, `--datatype-subset-conversions`, `--decreases-orders`, `--default-function-opacity`, `--detect-witness-matching-loops`, `--enforce-determinism`, `--extended-newtype-bases`, `--find-project`, `--function-collection-results`, `--function-extensionality-axiom`, `--function-syntax` |
| verify, build, run, test | Shared behavior | Shared behavior | `--general-newtypes`, `--general-traits`, `--heap-free-lambda-facts`, `--ignore-indentation`, `--in-place-translation`, `--inherited-trait-axioms`, `--inlined-body-call-permissions`, `--input-format`, `--integer-bitwise`, `--invariant-constructor-inference`, `--iterator-body-triggers`, `--json-diagnostics`, `--json-output` |
| verify, build, run, test | Shared behavior | Shared behavior | `--legacy-allocated-in-lambdas`, `--legacy-assumed-inhabitants`, `--legacy-auto-generated-attributes`, `--legacy-autocontracts`, `--legacy-boxed-newtype-obligations`, `--legacy-calc-wellformedness`, `--legacy-circular-inhabitants`, `--legacy-decreases-order`, `--legacy-default-values`, `--legacy-definite-assignment-after-new`, `--legacy-dropped-inherited-statements`, `--legacy-early-yield-parameter-check`, `--legacy-elided-override-checks`, `--legacy-finished-iterator-validity`, `--legacy-first-phase-const-reads`, `--legacy-forall-call-conclusions`, `--legacy-function-store-locations`, `--legacy-generic-function-stores`, `--legacy-ghost-refined-constant`, `--legacy-inferred-newtype-base-conversions`, `--legacy-inherited-constructor-fields`, `--legacy-inherited-name-capture` |
| verify, build, run, test | Shared behavior | Shared behavior | `--legacy-inherited-termination-checks`, `--legacy-iterator-body-checks`, `--legacy-iterator-ensures-state`, `--legacy-iterator-new-set`, `--legacy-label-scope`, `--legacy-label-state`, `--legacy-lambda-reads-substitution`, `--legacy-lost-refined-labels`, `--legacy-member-invariant-dependence`, `--legacy-method-reads-checks`, `--legacy-newtype-override-checks`, `--legacy-newtype-trait-boxes`, `--legacy-no-modular-termination`, `--legacy-no-unchecked-termination-warning`, `--legacy-noncanonical-map-payloads`, `--legacy-object-subset-types`, `--legacy-old-in-new-heap`, `--legacy-old-state-domains`, `--legacy-opaque-block-assignment`, `--legacy-opaque-block-frames`, `--legacy-opaque-decreases-to`, `--legacy-postcondition-self-calls`, `--legacy-reading-functions-in-datatypes`, `--legacy-recursive-module-invariants`, `--legacy-refined-assign-or-return`, `--legacy-refined-local-types`, `--legacy-refined-variable-assignment`, `--legacy-refinement-state`, `--legacy-replacement-cycles`, `--legacy-resolver-checks`, `--legacy-rewritten-quantifier-can-calls`, `--legacy-skeleton-modifying-calls`, `--legacy-statement-substitution`, `--legacy-stored-function-callbacks`, `--legacy-such-that-allocation`, `--legacy-total-function-values`, `--legacy-type-argument-checks`, `--legacy-type-argument-dependencies`, `--legacy-unchecked-const-proofs`, `--legacy-unchecked-declared-witnesses`, `--legacy-unchecked-duplicate-lhs`, `--legacy-unchecked-function-stores`, `--legacy-unchecked-ghost-targets`, `--legacy-unchecked-import-binding`, `--legacy-unchecked-iterator-postconditions`, `--legacy-unchecked-member-invariant-proofs`, `--legacy-yield-frames` |
| verify, build, run, test | Shared behavior | Shared behavior | `--legacy-unchecked-multiset-index`, `--legacy-unchecked-newtype-multiplicity`, `--legacy-unchecked-newtype-results`, `--legacy-unchecked-refined-auto-req`, `--legacy-unchecked-replacement-contracts`, `--legacy-unchecked-type-arguments`, `--legacy-unchecked-type-variance`, `--legacy-unguarded-char`, `--legacy-unguarded-nullary-can-call`, `--legacy-unverified-refining-iterators`, `--legacy-wildcard-reads`, `--lemma-bindings`, `--library`, `--log-level`, `--log-location`, `--manual-lemma-induction`, `--manual-triggers`, `--map-comprehension-domain-triggers`, `--member-invariants`, `--modular-termination-runtime-trust`, `--modular-termination` |
| verify, build, run, test | Shared behavior | Shared behavior | `--modular-termination-trust`, `--pipeline-profile`, `--pipeline-profile-gc-events`, `--pipeline-profile-heap`, `--pipeline-profile-hold`, `--plugin`, `--prelude`, `--print`, `--print-mode`, `--print-ranges`, `--prune-unreachable-declarations` |
| verify, build, run, test | Shared behavior | Shared behavior | `--opaque-block-contracts`, `--quantified-check-call-facts`, `--quantifier-syntax`, `--raw-pointers`, `--reads-clauses-on-methods`, `--recursive-modules`, `--referrers`, `--refinement-extends`, `--refinement-renaming`, `--reject-hide-reveal-arguments`, `--relax-definite-assignment`, `--resolution-threads`, `--rprint`, `--set-comprehension-emptiness` |
| verify, build, run, test | Shared behavior | Shared behavior | `--show-hints`, `--show-proof-obligation-expressions`, `--show-snippets`, `--standard-libraries`, `--statement-expression-conclusions`, `--stdin`, `--synonym-refines-abstract-type`, `--track-print-effects`, `--trait-rank-decreases`, `--type-inference-trace`, `--type-system-debug`, `--type-system-refresh` |
| verify, build, run, test | Shared behavior | Shared behavior | `--unchecked-invariant-extension`, `--unicode-char`, `--use-basename-for-filename`, `--user-defined-operators`, `--verbose`, `--verify-included-files`, `--wait-for-debugger`, `--warn-as-errors`, `--warn-missing-constructor-parentheses`, `--warn-shadowing`, `--warn-unchecked-termination` |
| build, run, test | Boogie fallback through a project | Shared behavior after B3 verification | `--compile-suffix`, `--coverage-report`, `--cs-replacement-types`, `--go-module-name`, `--hidden-no-verify`, `--include-runtime`, `--legacy-cs-datatype-equality`, `--legacy-module-names`, `--no-verify`, `--optimize-erasable-datatype-wrapper`, `--project-output`, `--python-reorder-replacements` |
| build, run, test | Boogie fallback through a project | Shared behavior after B3 verification | `--spill-translation`, `--system-module`, `--test-assumptions`, `--translate-standard-library`, `--translation-record` |
| build, run, test | Boogie fallback through a project | Shared behavior after B3 verification | `--output` (alias `-o`), `--target` (alias `-t`) |
| run | Boogie fallback through a project | Shared behavior after B3 verification | `--build` (alias `-b`), `--input`, `--main-method` |
| test | Boogie fallback through a project | Shared behavior after B3 verification | `--methods-to-test` |
| translate (every target) | Boogie fallback through a project | Shared behavior after B3 verification | `--include-test-runner`, `--outer-module`, `--translation-record-output` |
| translate java | Boogie fallback through a project | Shared behavior after B3 verification | `--legacy-data-constructors` |
| translate py | Boogie fallback through a project | Shared behavior after B3 verification | `--python-module-name` |
| translate rs | Boogie fallback through a project | Shared behavior after B3 verification | `--rust-module-name`, `--rust-sync` |
| server | No B3 selection | Rejected with B3 | `--cache-verification` |
| server | No B3 selection | Disabled for a B3 project, with a warning on its project file | `--notify-line-verification-status` |
| server | No B3 selection | Shared behavior | `--javadoclike-docstring-plugin`, `--migrate-signature-and-completion-table`, `--notify-ghostness`, `--project-file-cache-expiry`, `--update-throttling`, `--use-caching`, `--verify-on` |

## Raw overrides

Every raw argument has the same disposition under B3, including raw Dafny
spellings and arbitrary values to `/proverOpt`. A nonempty `--boogie` list
from the CLI or project is rejected before binding. The public legacy help and
the [pinned option parser](https://github.com/erniecohen/boogie/blob/9687b10068385531bd84c50c224de963ddb66dc7/Source/ExecutionEngine/CommandLineOptions.cs)
supply the Boogie inventory.

- `/alwaysAssumeFreeLoopInvariants`, `/boolControlVC`, `/break`, `/cacheBackground`, `/cacheUsedTypes`, `/checkInfer`, `/civlDesugaredFile`, `/coalesceBlocks`, `/concurrentHoudini`, `/contractInfer`, `/crossDependencies`, `/dbgRefuted`
- `/debugConcurrentHoudini`, `/debugStagedHoudini`, `/deterministicExtractLoops`, `/deterministicLiteralHashes`, `/emitDebugInformation`, `/enableUnSatCoreExtraction`, `/enhancedErrorMessages`, `/env`, `/errorLimit`, `/errorTrace`, `/explainHoudini`, `/extractLoops`
- `/forceBplErrors`, `/freeVarLambdaLifting`, `/infer`, `/inferModifies`, `/inline`, `/inlineDepth`, `/instrumentInfer`, `/keepQuantifier`, `/kInductionDepth`, `/launch`, `/legacyNoncanonicalMapPayloads`, `/legacySolverIdleTimeout`
- `/lib`, `/liveVariableAnalysis`, `/lockFreeExpansion`, `/logPrefix`, `/loopUnroll`, `/modifyTopologicalSorting`, `/monomorphicSharedLiterals`, `/mv`, `/noProc`, `/noPruneInfeasibleEdges`, `/noResolve`, `/normalizeDeclarationOrder`
- `/normalizeNames`, `/noTypecheck`, `/noVerify`, `/overlookTypeErrors`, `/p`, `/pretty`, `/print`, `/printAssignment`, `/printCFG`, `/printDefinitionAxiomsInPlace`, `/printDesugared`, `/printInlined`
- `/printInstrumented`, `/printLambdaLifting`, `/printLean`, `/printModel`, `/printModelToFile`, `/printPassive`, `/printPruned`, `/printSplit`, `/printSplitDeclarations`, `/printUnstructured`, `/printVerifiedProceduresCount`, `/printWithUniqueIds`
- `/proc`, `/processTimeLimit`, `/proverDll`, `/proverHelp`, `/proverLog`, `/proverLogAppend`, `/proverOpt`, `/proverPreamble`, `/proverWarnings`, `/prune`, `/quiet`, `/randomizeVcIterations`
- `/randomSeed`, `/randomSeedIterations`, `/recursionBound`, `/reflectAdd`, `/relaxFocus`, `/removeEmptyBlocks`, `/restartProver`, `/reverseHoudiniWorklist`, `/rlimit`, `/runDiagnosticsOnTimeout`, `/scheduleByImplementation`, `/silent`
- `/smoke`, `/smokeTimeout`, `/solverIdleTimeout`, `/soundLoopUnrolling`, `/stagedHoudini`, `/stagedHoudiniMergeIgnoredAnnotations`, `/stagedHoudiniReachabilityAnalysis`, `/stagedHoudiniThreads`, `/structuralLiterals`, `/subsumption`, `/timeLimit`, `/timeLimitPerAssertionInPercent`
- `/trace`, `/traceCaching`, `/traceDiagnosticsOnTimeout`, `/tracePOs`, `/traceTimes`, `/traceverify`, `/trackVerificationCoverage`, `/trustLayersDownto`, `/trustLayersUpto`, `/trustMoverTypes`, `/trustNoninterference`, `/trustRefinement`
- `/trustSequentialization`, `/typeEncoding`, `/useArrayAxioms`, `/useBaseNameForFileName`, `/useProverEvaluate`, `/useUnsatCoreForContractInfer`, `/variableDependenceIgnore`, `/vcBrackets`, `/vcsAssumeMult`, `/vcsCores`, `/vcsDumpSplits`, `/vcsFinalAssertTimeout`
- `/vcsKeepGoingTimeout`, `/vcsLoad`, `/vcsMaxCost`, `/vcsMaxKeepGoingSplits`, `/vcsMaxSplits`, `/vcsPathCostMult`, `/vcsPathJoinMult`, `/vcsPathSplitMult`, `/vcsSplitOnEveryAssert`, `/verifyAsTasks`, `/verifySeparately`, `/verifySnapshots`
- `/wait`, `/warnNotEliminatedVars`, `/warnVacuousProofs`, `/xml`

The raw Dafny-specific spellings use the same rejection.

- `/Main`, `/arith`, `/autoReqPrint`, `/autoTriggers`, `/check`, `/compile`, `/compileVerbose`, `/coverage`, `/dafnyVerify`, `/definiteAssignment`, `/deprecation`, `/diagnosticsFormat`
- `/disableScopes`, `/emitUncompilableCode`, `/extractCounterexample`, `/funcCallGraph`, `/functionSyntax`, `/induction`, `/inductionHeuristic`, `/main`, `/noAutoReq`, `/noCheating`, `/noExterns`, `/noIncludes`
- `/noNLarith`, `/optimize`, `/optimizeResolution`, `/printIncludes`, `/printTooltips`, `/quantifierSyntax`, `/rewriteFocalPredicates`, `/separateModuleOutput`, `/showProofObligationExpressions`, `/spillTargetCode`, `/stats`, `/stdin`
- `/testContracts`, `/trackPrintEffects`, `/useRuntimeLib`, `/verifyAllModules`, `/view`, `/warnMissingConstructorParentheses`, `/warnShadowing`, `/warningsAsErrors`

Registered legacy aliases follow the same rule, including options registered
by plugins. The modern `--solver-option` escape hatch is also rejected in full.
