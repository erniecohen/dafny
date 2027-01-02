using System;
using System.Collections.Generic;
using System.CommandLine;
using System.IO;
using System.Linq;
using DafnyCore;
using DafnyCore.Options;
using Serilog.Events;
using Microsoft.Dafny.Compilers;

namespace Microsoft.Dafny;

public class CommonOptionBag {

  public static void EnsureStaticConstructorHasRun() { }

  public static readonly Option<bool> CheckSourceLocationConsistency =
    new("--check-source-location-consistency", "Check that parent nodes contain their children") {
      IsHidden = true
    };

  public enum ProgressLevel { None, Symbol, Batch }
  public static readonly Option<ProgressLevel> ProgressOption =
    new("--progress", $"While verifying, output information that helps track progress. " +
                      $"Use '{ProgressLevel.Symbol}' to show progress across symbols such as methods and functions. " +
                      $"Verification of a symbol may be split across several assertion batches. " +
                      $"Use {ProgressLevel.Batch} to additionally show progress across batches.");

  public static readonly Option<bool> IgnoreIndentation =
    new("--ignore-indentation", "Do not report warnings for suspicious indentation") {
      IsHidden = true
    };

  public static readonly Option<bool> WaitForDebugger =
    new("--wait-for-debugger", "Lets the C# compiler block until a .NET debugger is attached") {
      IsHidden = true
    };

  public static readonly Option<bool> PrintDiagnosticsRanges =
    new("--print-ranges", "Prints not just the center, but also the start and end of diagnostics") {
      IsHidden = true
    };

  public static readonly Option<string> VerificationCache = new("--verification-cache",
    "Use the cache store in DIR (also --cache-dir; or DAFNY_CACHE_DIR): reuse per-module resolution results, complete verification-task solver exchanges and, with --persistent-translation, module translations and results. " +
    "Requires --type-system-refresh. Opt-in; uses a fresh solver history and stable numeric declaration order for each task. " +
    "Replayed timing fields are identified in verification logs. Unsupported modules and tasks run normally.") { ArgumentHelpName = "DIR" };
  public static readonly Option<bool> ReleaseCacheRecordings = new("--release-cache-recordings",
    "With --verification-cache, release completed task recording buffers after publication and report extraction. " +
    "Changes neither cache keys nor stored solver exchanges. Defaults to false.") { IsHidden = true };
  public static readonly Option<IList<string>> VerificationCacheSolverDigest = new("--verification-cache-solver-digest",
    () => new List<string>(),
    "With --verification-cache, also accept a solver binary whose SHA-256 digest is SHA256 (64 hexadecimal digits), in addition to " +
    "the built-in list of audited Z3 5.1.0 release binaries. Repeatable; also verification-cache-solver-digest in dfyconfig.toml. " +
    "Declare only a build you have audited, such as a reproducible source build of the same Z3 release. The binary's digest is still " +
    "computed on every run and is part of every cache key: a binary whose digest is neither built-in nor declared is not cached, " +
    "with a warning, and results from different binaries never mix.") {
    ArgumentHelpName = "SHA256"
  };
  public static readonly Option<string> CachePartition = new("--cache-partition",
    "The partition of the cache store whose budget this run's large cache entries (resolution snapshots, Boogie text) count against. " +
    "Defaults to DAFNY_CACHE_PARTITION, or else a name derived from the project's directory. It never changes what is reused.") {
    ArgumentHelpName = "NAME"
  };
  public static readonly Option<int> CachePartitionBudget = new("--cache-partition-budget",
    () => (int)Caching.ArtifactLimits.DefaultPartitionBudgetMegabytes,
    "The size in megabytes of the large cache entries one partition may hold; its least recently used entries are dropped beyond it.") {
    ArgumentHelpName = "MB"
  };
  public static readonly Option<int> CacheSizeCap = new("--cache-size-cap", () => (int)Caching.ArtifactLimits.DefaultStoreCapMegabytes,
    "The size in megabytes of all large cache entries in the store; beyond it the least recently used entries are deleted, untagged ones first.") {
    ArgumentHelpName = "MB"
  };
  public static readonly Option<int> CacheOrphanDays = new("--cache-orphan-days", () => Caching.ArtifactLimits.DefaultOrphanDays,
    "Drop the large cache entries of a partition that has not been used for this many days.") {
    ArgumentHelpName = "DAYS"
  };
  public static readonly Option<bool> ResolutionCache = new("--resolution-cache", () => true,
    "With a cache store (--cache-dir), reuse per-module resolution results from it. Set to false to leave resolution out. Requires --type-system-refresh.") {
    IsHidden = true
  };
  public static readonly Option<bool> ResolutionCacheCheck = new("--resolution-cache-check",
    "With --resolution-cache, also resolve each module whose result is reused, and report an error if the two results differ. For testing the cache.") {
    IsHidden = true
  };
  public static readonly Option<bool> TranslationCache = new("--translation-cache",
    "Reuse module translations in this process using semantic resolution keys. " +
    "Requires --type-system-refresh. Uses the default module-scoped translator. Stores no files or verification results.");
  public static readonly Option<bool> TranslationGlobalInputs = new("--translation-global-inputs",
    "Freeze current modular-termination classifications into module translation identities, allowing eligible " +
    "--translation-cache and --persistent-translation hits when modular termination is active. Requires --type-system-refresh. " +
    "Unsupported global reads run normally without publishing a translation snapshot.");
  public static readonly Option<bool> OptimizeTranslationCopy = new("--optimize-translation-copy",
    "Use generated field-copy routines when materializing Boogie module graphs, reducing front-end reflection work. " +
    "Preserves graph aliases, generated names, solver input and resource counts. Defaults to false; " +
    "uses reflection on runtimes without dynamic code support.");
  public static readonly Option<bool> InPlaceTranslation = new("--in-place-translation",
    "Give each module's Boogie program the state of a copy in place, instead of copying it, when the module is " +
    "translated without a translation cache, so that the program and its copy are never in memory together. " +
    "Preserves the copy's traversal, fresh node identities, expression hashes and collections, so Boogie text, " +
    "solver input and resource counts are unchanged. Defaults to false.");
  public static readonly Option<bool> PruneUnreachableDeclarations = new("--prune-unreachable-declarations",
    "Translate, from the modules a module imports, only the declarations that the module's own declarations can reach " +
    "through their references, and the overrides of reached members, instead of every declaration in scope. " +
    "Dropping declarations only drops assumptions, so a proof can be lost but no false claim can verify. " +
    "Boogie text, solver input and resource counts change. Does not apply when modular termination or member " +
    "invariants are checked. Defaults to false.");
  public static readonly Option<bool> PersistentTranslation = new("--persistent-translation",
    "Also keep module translations and whole-module results in the --verification-cache directory, across processes. " +
    "Requires --verification-cache and --type-system-refresh. A module whose translation key is unchanged is not translated again, " +
    "and a module whose regenerated Boogie program is unchanged is not prepared or solved again, when every one of its tasks " +
    "had a valid or resource-bounded resource-exhausted result through the result cache. CSV, TRX and ordinary JSON/text logs support replay and mark replayed timing. JSON/text retain current assertion and dependency locations and descriptions. Verification coverage and contradictory/redundant-assumption warnings support replay; proof-refactoring analysis and unsupported reporting options run normally. The language server retains current native tasks by default; --persistent-ide-reports also allows complete whole-module IDE reports.");
  public static readonly Option<bool> PersistentIdeReports = new("--persistent-ide-reports",
    "With --persistent-translation, store complete IDE assertion reports and replay eligible whole modules in the language server. " +
    "Requires --type-system-refresh. With --persistent-counterexamples, complete resource-bounded failed reports include models, diagnostics and code actions. Incomplete reports and explicitly reseeded requests retain native preparation.");
  public static readonly Option<bool> PersistentCounterexamples = new("--persistent-counterexamples",
    "With --persistent-translation, also reuse resource-bounded failed module results with complete current-source diagnostics. " +
    "Requires no time limit. Model extraction also supports complete native model payloads with current-source state descriptions; unsupported model shapes use the native task path.");
  public static readonly Option<bool> PersistentTranslationAudit = new("--persistent-translation-audit",
    "With --persistent-translation, translate, prepare and verify every module as if nothing were stored, and report an error " +
    "when a stored translation or module result differs from the fresh one.") { IsHidden = true };

  public static readonly Option<int> ResolutionThreads = new("--resolution-threads", () => 0,
    "Resolve independent modules with N workers. Requires --type-system-refresh. Scheduling is opt-in; generated names are module-scoped in every mode.") {
    ArgumentHelpName = "N"
  };

  public static readonly Option<int> TranslationWorkers = new("--translation-workers", () => 1,
    "Translate to Boogie, and prepare for verification, up to N modules at once. Requires --type-system-refresh, " +
    "and has an effect only with --verification-module-window greater than 1, which admits the modules. " +
    "Generated names, Boogie text, diagnostics, logs and resource counts are the same as with 1, the default. " +
    "A translation starts only while the managed heap, plus the mean allocation of a translation for each one " +
    "in progress, is below --verification-module-window-memory. Falls back to 1 with a plugin, a verbose log " +
    "level, or a Boogie print, trace, debug-information, snapshot or non-default type-encoding option.") {
    ArgumentHelpName = "N"
  };

  public static readonly Option<int> TranslationWorkersStress = new("--translation-workers-stress", () => 0,
    "(testing) With --translation-workers, delay each translation's start: a positive seed draws a delay of up to " +
    "40 ms per module, -1 delays the k-th module by 100·(3 - k mod 4) ms, so that translations finish in reverse order.") {
    IsHidden = true
  };

  public static readonly Option<bool> ReadyModuleVerification = new("--ready-module-verification",
    "Prepare each translated module and submit its verification tasks without waiting for earlier modules. " +
    "Requires --translation-workers and --verification-module-window greater than 1, and --boogie /restartProver. " +
    "Results and diagnostics are still reported in module order; --cores still bounds solver concurrency.") {
    IsHidden = true
  };

  public static readonly Option<string> PipelineProfile =
    new("--pipeline-profile", @"
(experimental) Write timing events of the verification pipeline to the given file, one JSON object per line: parsing, resolution, translation to Boogie, Boogie's preparation of each module, and each verification task's queue wait and solver time, with process-wide allocation, garbage-collection and CPU deltas; and front-end events with the running thread's CPU time and allocation: each file parsed or .doo file read, the module dependency graph, each module's resolution and its phases, each global resolution pass, and each module's translation. Also accepted by resolve. Only the file is added; Dafny's other output and its solver input are unchanged.".TrimStart()) {
      ArgumentHelpName = "file"
    };

  public static readonly Option<bool> PipelineProfileHeap =
    new("--pipeline-profile-heap", @"
(experimental) With --pipeline-profile, force a full compacting garbage collection after parsing, after resolution and when each module's results are reported, and record the live heap after it. This changes timing, so it is for retention measurements only.".TrimStart()) {
      IsHidden = true
    };

  public static readonly Option<bool> PipelineProfileGcEvents =
    new("--pipeline-profile-gc-events", @"
(experimental) With --pipeline-profile, record each garbage collection and each pause from the runtime's GC events.".TrimStart()) {
      IsHidden = true
    };

  public static readonly Option<string> PipelineProfileHold =
    new("--pipeline-profile-hold", @"
(experimental) With --pipeline-profile, at each heap point write <directory>/<n>.ready and wait for <directory>/<n>.go, so that a driver can take a heap dump there.".TrimStart()) {
      IsHidden = true,
      ArgumentHelpName = "directory"
    };

  public static readonly Option<string> LogLocation =
    new("--log-location", "Sets the directory where to store log files") {
      IsHidden = true
    };

  public static readonly Option<LogEventLevel> LogLevelOption =
    new("--log-level", () => LogEventLevel.Error, "Sets the level at which events are logged") {
      IsHidden = true
    };

  public static readonly Option<bool> ManualTriggerOption =
    new("--manual-triggers", "Do not generate {:trigger} annotations for user-level quantifiers") {
      IsHidden = true
    };

  public static readonly Option<bool> ShowHints =
    new("--show-hints", () => false, "Show hints that might help you better understand your code, such as what triggers Dafny generators for quantifiers") {
      IsHidden = true
    };

  public enum AssertionShowMode { None, Implicit, All }
  public static readonly Option<AssertionShowMode> ShowAssertions = new("--show-assertions", () => AssertionShowMode.None,
    "Show hints on locations where implicit assertions occur");

  public static readonly Option<bool> AddCompileSuffix =
    new("--compile-suffix", "Add the suffix _Compile to module names without :extern") {
      IsHidden = true
    };

  public static readonly Option<bool> MapComprehensionDomainTriggers = new("--map-comprehension-domain-triggers",
    "Use explicit and inferred triggers when proving membership in map and imap comprehensions with general key expressions. Defaults to false.");
  public static readonly Option<bool> ConsistentObligationChecks = new("--consistent-obligation-checks", () => false,
    "Prepare and check matching implicit obligations once using the existing local assertion machinery and fuel rules.");

  public static readonly Option<bool> ManualLemmaInduction =
    new("--manual-lemma-induction", "Turn off automatic induction for lemmas.");

  public static readonly Option<bool> StdIn = new("--stdin", () => false,
    @"Read standard input and treat it as an input .dfy file.");

  public static readonly Option<bool> OptimizeErasableDatatypeWrapper = new("--optimize-erasable-datatype-wrapper", () => true, @"
false - Include all non-ghost datatype constructors in the compiled code
true - In the compiled target code, transform any non-extern
    datatype with a single non-ghost constructor that has a single
    non-ghost parameter into just that parameter. For example, the type
        datatype Record = Record(x: int)
    is transformed into just 'int' in the target code.".TrimStart());

  public static readonly Option<bool> CsReplacementTypes = new("--cs-replacement-types",
    "Has no effect. The C# compiler always uses the types of a replacement module for the abstract types of the module it replaces.");

  public static readonly Option<bool> LegacyCsDatatypeEquality = new("--legacy-cs-datatype-equality", () => false,
    "Compile == on C# datatype values with the legacy, unsound test that also compares the type arguments the values were built with, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> PythonReorderReplacements = new("--python-reorder-replacements",
    "Order Python modules by their compilation dependencies after substituting replacement modules. Defaults to false.");

  public static readonly Option<bool> Verbose = new("--verbose",
      "Print additional information such as which files are emitted where.");

  public static readonly Option<bool> AllowDeprecation = new("--allow-deprecation",
    "Do not warn about the use of deprecated features.") {
  };

  public static readonly Option<bool> DisableNonLinearArithmetic = new("--disable-nonlinear-arithmetic",
    @"
(experimental, will be replaced in the future)
Reduce Dafny's knowledge of non-linear arithmetic (*,/,%).
  
Results in more manual work, but also produces more predictable behavior.".TrimStart());

  public static readonly Option<bool> EnforceDeterminism = new("--enforce-determinism",
    "Check that only deterministic statements are used, so that values seen during execution will be the same in every run of the program.") {
  };

  public static readonly Option<bool> RelaxDefiniteAssignment = new("--relax-definite-assignment",
    "Allow variables to be read before they are assigned, but only if they have an auto-initializable type or if they are ghost and have a nonempty type.") {
  };

  public static readonly Option<IList<string>> VerificationLogFormat = new("--log-format", $@"
Logs verification results in `trx`, `csv`, `json`, or `text` format. Use --log-format ""trx;LogFileName=<...>"" to name a log file.

The `trx` and `csv` formats choose an output file name by default and print it to the console. The `text` and `json` formats print to the console by default and accept the `LogFileName` option.

With Boogie, `text` includes an assertion-batch breakdown. Combine it with --{BoogieOptionBag.IsolateAssertions.Name} to see approximate time and resource costs for individual assertions. A B3 invocation reports each implementation and its backend, including implementations verified while building project dependencies. B3 log files must be new files.".TrimStart()) {
    ArgumentHelpName = "configuration"
  };

  public static readonly Option<bool> JsonDiagnostics = new("--json-diagnostics", @"Deprecated. Return diagnostics in a JSON format.") {
    IsHidden = true
  };
  public static readonly Option<bool> JsonOutput = new("--json-output", @"Return output in a JSON format.");

  public static readonly Option<IList<FileInfo>> Libraries = new("--library", () => new List<FileInfo>(),
    @"
The contents of this file and any files it includes can be referenced from other files as if they were included. 
However, these contents are skipped during code generation and verification.
This option is useful in a diamond dependency situation, 
to prevent code from the bottom dependency from being generated more than once.
The value may be a comma-separated list of files and folders.".TrimStart());

  public static IEnumerable<string> SplitOptionValueIntoFiles(IEnumerable<string> inputs) {
    var result = new HashSet<string>();
    foreach (var input in inputs) {
      var values = input.Split(',');
      foreach (var slice in values) {
        var name = slice.Trim();
        if (Directory.Exists(name)) {
          var files = Directory.GetFiles(name, "*.dfy", SearchOption.AllDirectories);
          foreach (var file in files) { result.Add(file); }
        } else {
          result.Add(name);
        }
      }
    }
    return result;
  }

  public static readonly Option<FileInfo> BuildFile = new(["--build", "-b"],
    "Specify the filepath that determines where to place and how to name build files.") {
    ArgumentHelpName = "file",
    IsHidden = true
  };

  public static readonly Option<bool> ProjectOutput = new("--project-output",
    "Use the project's output filename when running, and require a nonempty filename stem for compiler output. Defaults to false.");

  public static readonly Option<FileInfo> Output = new(["--output", "-o"],
    "Specify the filename and location for the generated target language files.") {
    ArgumentHelpName = "file",
  };

  public static readonly Option<IList<string>> PluginOption = new(["--plugin"],
    @"
(experimental) One path to an assembly that contains at least one
instantiatable class extending Microsoft.Dafny.Plugin.Rewriter. It
can also extend Microsoft.Dafny.Plugins.PluginConfiguration to
receive arguments. More information about what plugins do and how
to define them:

https://github.com/dafny-lang/dafny/blob/master/Source/DafnyLanguageServer/README.md#about-plugins") {
    ArgumentHelpName = "path-to-one-assembly[,argument]*",
    IsHidden = true
  };

  public static readonly Option<FileInfo> Prelude = new("--prelude", "Choose the Dafny prelude file.") {
    ArgumentHelpName = "file",
  };

  public static readonly Option<QuantifierSyntaxOptions> QuantifierSyntax = new("--quantifier-syntax",
    result => {
      if (result.Tokens.Any()) {
        var value = result.Tokens[0].Value;
        switch (value) {
          case "3": return QuantifierSyntaxOptions.Version3;
          case "4": return QuantifierSyntaxOptions.Version4;
          default:
            result.ErrorMessage = $"{value} is not a valid argument to {QuantifierSyntax.Name}";
            return default;
        }
      }

      return QuantifierSyntaxOptions.Version4;
    }, true, @"
The syntax for quantification domains is changing from Dafny version 3 to version 4, more specifically where quantifier ranges (|
<Range>) are allowed. This switch gives early access to the new syntax.

3 - Ranges are only allowed after all quantified variables are declared. 
    (e.g. set x, y | 0 <= x < |s| && y in s[x] && 0 <= y :: y)
4 - Ranges are allowed after each quantified variable declaration.
    (e.g. set x | 0 <= x < |s|, y <- s[x] | 0 <= y :: y)

Note that quantifier variable domains (<- <Domain>) are available in both syntax versions.".TrimStart()) {
    ArgumentHelpName = "version",
  };

  public static readonly Option<string> Target = new(["--target", "-t"], () => "cs", @"
cs - Compile to .NET via C#.
go - Compile to Go.
js - Compile to JavaScript.
java - Compile to Java.
py - Compile to Python.
cpp - (experimental) Compile to C++.

Note that the C++ backend has various limitations (see Docs/Compilation/Cpp.md). This includes lack of support for BigIntegers (aka int), most higher order functions, and advanced features like traits or co-inductive types.".TrimStart()
  ) {
    ArgumentHelpName = "language",
  };

  public static readonly Option<bool> UnicodeCharacters = new("--unicode-char", () => true,
    @"
false - The char type represents any UTF-16 code unit.
true - The char type represents any Unicode scalar value.".TrimStart()) {
    IsHidden = true
  };

  public static readonly Option<bool> RawPointers = new("--raw-pointers", () => false,
    @"(backend-specific: Rust)
false - All class instances are reference-counted or garbage collected
true - All class instances are raw pointers and need to be manually deallocated") {
    IsHidden = true
  };

  public static readonly Option<bool> UserDefinedOperators = new("--user-defined-operators", () => false,
    "Enable fallback arithmetic and comparison function operators on concrete classes and inductive datatypes. " +
    "Requires --type-system-refresh. Equality and module-attribute operators remain intrinsic. " +
    "Datatype < and > retain intrinsic rank comparison; call annotated predicates by name. " +
    "Override mode, compounds, trait operators and library/precompiled input reuse are not yet supported. Disabled by default.") {
    // Automatic usage on old CLI errors must retain its literal disabled output.
    IsHidden = true
  };

  public static readonly Option<bool> IntegerBitwise = new("--integer-bitwise", () => false,
    "Enable bitwise operators on unsigned integer newtypes with an explicit {:bitWidth N}, compiler-owned integer references, and explicit one-step unfolding lemmas. Boolean and shift operators, RotateLeft/RotateRight members, bit(i) queries and PopCount() compile to C#, Go, Java, JavaScript, Python and Rust; C++ supports native words with widths 1 through 64, native or constant counts, and native population-count storage. Rust requires --enforce-determinism and uses arbitrary-precision intermediates.");

  public static readonly Option<bool> AdditionalAxioms = new("--additional-axioms", () => false,
    "Enable additional verifier axioms, including function extensionality as provided by --function-extensionality-axiom. May change verification performance and proof stability. Disabled by default.");

  public static readonly Option<bool> FunctionExtensionalityAxiom = new("--function-extensionality-axiom", () => false,
    "Give function values domain tags, as --additional-axioms does, and make two heap-independent functions of the same arity and exact domain equal when their preconditions and defined results agree on it, at each equality between them. May change verification performance. Disabled by default.");

  public static readonly Option<bool> SetComprehensionEmptiness = new("--set-comprehension-emptiness", () => false,
    "With --additional-axioms, translate equality of a set comprehension and the empty set as absence of a range witness, preserving its source checks. May change verification performance. Disabled by default.") { IsHidden = true };

  public static readonly Option<bool> FunctionCollectionResults = new("--function-collection-results", () => false,
    "With --additional-axioms, expose existing collection equality rules when comparing boxed results in explicit total, heap-independent partial or heap-reading function agreement. May change verification performance. Disabled by default.") { IsHidden = true };

  public static readonly Option<bool> HeapFreeLambdaFacts = new("--heap-free-lambda-facts", () => false,
    "Check a lambda without a reads clause, whose body and precondition observe neither the heap nor allocation, in every heap and without assuming its parameters allocated, and let the calls in its body unfold wherever it is applied. Quantifiers and set/map comprehensions over types that cannot contain references are supported. With --additional-axioms, also check supported scalar-field-reading lambdas, including checked exact lets, ordinary inductive datatype construction and projections, immutable sequence/map/multiset updates, map/imap Keys, Values and Items projections, built-in array lengths, allocation-independent quantifiers and set/map comprehensions and sequence and multiset reads frames, in arbitrary heaps for all-heaps extensionality. May change verification performance. Disabled by default.");

  public static readonly Option<bool> DetectWitnessMatchingLoops = new("--detect-witness-matching-loops", () => false,
    "In the matching-loop detection of automatically selected triggers, treat a variable bound by a nested existential, whose witness is a new term at each instance of the enclosing quantifier, as a new term, so that 'forall q | q in s :: exists p :: p in s && q < p' is reported as a matching loop, and another trigger is preferred where one exists. May change the selected triggers. Disabled by default.");

  public static readonly Option<bool> InlinedBodyCallPermissions = new("--inlined-body-call-permissions", () => false,
    "When a call to a function with a body is checked by inlining the body conjunct by conjunct, give each conjunct the call permissions of the body at its own fuel layer, an instance of the function's definition axiom. May change verification performance. Disabled by default.");

  public static readonly Option<bool> IteratorBodyTriggers = new("--iterator-body-triggers", () => false,
    "Prepare the quantifiers and forall statements in the body of an iterator for the verifier like those in the body of a method: split quantifiers, select triggers for them, and describe the effect of an aggregate assignment by the location that is assigned.");

  public static readonly Option<bool> StatementExpressionConclusions = new("--statement-expression-conclusions", () => false,
    "In the condition of an assert statement, use the conclusion of a statement expression (S; E), such as an assert or assume statement, as a fact for E also under quantifiers and logical connectives, and not only at the top. Not inside old, unchanged, fresh, lambdas, or set and map comprehensions. May change verification performance. Disabled by default.");

  public static readonly Option<bool> QuantifiedCheckCallFacts = new("--quantified-check-call-facts", () => false,
    "When a postcondition or an assert statement is checked, give the body of each universal quantifier in it the call facts of the functions it calls, so that a function's definition is available even where the solver simplifies the body until no trigger term remains, as in 'forall i | 0 <= i < |s| :: f(s[i] - s[i]) <= d'. May change verification performance. Disabled by default.");

  public static readonly Option<bool> TraitRankDecreases = new("--trait-rank-decreases", () => false,
    "In decreases clauses, order values of traits that are not reference types by structural rank, together with inductive datatypes and sequences, so that 'decreases this' in a datatype that extends such a trait is comparable with 'decreases this' in the trait. With --additional-axioms, a trait-typed field of an inductive datatype value is below that value. No effect with --legacy-decreases-order. Disabled by default.");

  public static readonly Option<bool> AllowAxioms = new("--allow-axioms", () => false,
    "Prevents a warning from being generated for axioms, such as assume statements and functions or methods without a body, that don't have an {:axiom} attribute.") {
  };

  public static readonly Option<bool> WarnUncheckedTermination = new("--warn-unchecked-termination", () => true,
    "Warn about each trait with {:termination false} and each class or trait with @AssumeCrossModuleTermination: calls dispatched through such a trait are not checked for termination. Like an assume statement, the declaration is not reported if it has an {:axiom} attribute or if --allow-axioms is set. Only declarations that the run verifies are reported, not those of libraries or included files. Enabled by default.");

  public static readonly Option<bool> LegacyNoUncheckedTerminationWarning = new("--legacy-no-unchecked-termination-warning", () => false,
    "Do not warn about {:termination false} and @AssumeCrossModuleTermination, as before the warning was on by default; for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> BitvectorMapKeys = new("--bitvector-map-keys", () => false,
    "Preserve bitvector key types in map and imap lookups, and bitvector element types in multiset multiplicity lookups, during verification. Disabled by default.");

  public static readonly Option<bool> DatatypeSubsetConversions = new("--datatype-subset-conversions", () => false,
    "With the legacy type system, allow explicit conversions to subsets of inductive datatypes using assignment compatibility and checked destination constraints. Disabled by default.");

  public static readonly Option<bool> ContextualLambdaDomains = new("--contextual-lambda-domains", () => false,
    "With the refreshed type system, infer omitted parameters of function-result lambdas from the declared arrow domain. Disabled by default.");

  public static readonly Option<bool> ContextualQuantifierDomains = new("--contextual-quantifier-domains", () => false,
    "With the refreshed type system, infer an omitted bound variable type of a forall or exists expression from the declared type of the function parameters it is passed to, when every use of the variable is such an argument and all those parameters have the same type. Disabled by default.");

  public static readonly Option<bool> ConservativeMatchInference = new("--conservative-match-inference", () => true,
    "With the refreshed type system, infer the type of a match source, and decide whether a pattern identifier is a constructor or a bound variable, by propagation before making default type decisions, so that an earlier literal can still take its type from the enclosing context. Enabled by default; '--conservative-match-inference:false' restores the earlier inference. No effect on the legacy resolver.");

  public static readonly Option<bool> AncestorQualifiedModuleIds = new("--ancestor-qualified-module-ids", () => false,
    "Let a refines clause or import whose qualified module name starts with modules that enclose it, as in 'module A.C refines A.B', depend on the module it names instead of on the enclosing module, which is otherwise reported as a cycle. Disabled by default.");

  public static readonly Option<bool> RefinementExtends = new("--refinement-extends", () => false,
    "Let a class or trait declaration in a refining module add parent traits to the declaration it refines, as in 'trait T ... extends S { }'. The parents of the refined declaration are kept, and the added ones follow them. Every check an added parent calls for (members to implement, override checks, fields to assign, termination) is made in the refining module. A refinement cannot make a trait a reference type by giving it 'object' as an ancestor. Disabled by default.");

  public static readonly Option<bool> InheritedTraitAxioms = new("--inherited-trait-axioms", () => false,
    "Let a class, datatype or newtype inherit a bodiless ghost trait member that is marked {:axiom} (a lemma, two-state lemma, ghost method, ghost function or predicate, or two-state function or predicate that is not extreme) without implementing it: the member's specification is a declared axiom of the trait. An override is still checked. 'dafny audit' lists the axiom and each type that inherits it. Under this option, {:axiom} on a bodiless compiled or extreme trait member is an error. Disabled by default.");

  public static readonly Option<bool> SynonymRefinesAbstractType = new("--synonym-refines-abstract-type", () => false,
    "In a refining module, let a type synonym 'type O<Xs> = T<Xs>' refine an abstract type O that has members, where T is a class, trait, datatype, newtype or abstract type declared in the refining module: the members of O are merged into T, as they would be into a declaration of O itself. Disabled by default.");

  public static readonly Option<bool> RefinementRenaming = new("--refinement-renaming", () => false,
    "In a refining module, let the redeclaration of a function, method, lemma or constructor rename its type parameters, its out-parameters, its result and the local names of its in-parameters, and let the redeclaration of a class, trait, datatype or newtype rename its type parameters. A named argument still uses the name the parameter was first declared with. Inherited specifications and bodies are renamed with the declaration; a renaming that changes what a name in inherited code refers to is an error. The type of a parameter or result may be written differently from the refined declaration if it is the same type, with type synonyms expanded. Disabled by default.");

  public static readonly Option<bool> CopyImports = new("--copy-imports", () => false,
    "Allow the copying import 'import X := Q' (optionally 'opened', optionally with an export set of Q): it declares in the importing module a module X that refines Q and adds nothing. The types of X are new types, different from those of Q and of every other copy of Q; X keeps the export sets of Q, with Q's default export as its own. A module that refines the importing module gets its own copy, and may rebind it with another copying import whose target is the previous target or a refinement of it. Rebinding retains opened status and every named export set. Disabled by default.");

  public static readonly Option<bool> DecreasesOrders = new("--decreases-orders", () => false,
    "Allow a decreases-clause component 'e by O', where O is a closed ghost expression of the trait type Std.Termination.Orders.Wfo<T> from the standard library and e has type T; a call or loop iteration must make O.gt(old e, e) true or leave e unchanged. Requires --type-system-refresh and --general-traits=datatype or full. With --modular-termination, such components are also allowed in {:global} and {:callback} bounds, and the orders library is verified with the program. Disabled by default.");

  public static readonly Option<bool> LemmaBindings = new("--lemma-bindings", () => false,
    "Allow an expression 'var y1, ..., yk := L(args); e', where L is a lemma with k out-parameters: the call is checked as a lemma call statement is, and in e the variables denote results that satisfy L's postcondition. The results are a fixed function of the lemma, its arguments and, if L's postcondition reads the heap, the heap, so two bindings of the same lemma at equal arguments in the same heap are equal. A function that binds the results must be allowed to read what the postcondition reads. The bound variables are ghost. The lemma must not be a twostate, least, greatest or prefix lemma, its out-parameter types must not contain references, and its postcondition must be an expression that a function could contain. Requires --type-system-refresh. Disabled by default.");

  public static readonly Option<bool> LegacyDecreasesOrder = new("--legacy-decreases-order", () => false,
    "Use the legacy, unsound decreases-tuple comparison for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyReadingFunctionsInDatatypes = new("--legacy-reading-functions-in-datatypes", () => false,
    "Use the legacy, unsound rule that, when a value is stored in a field or an array element, looks for a function that reads the heap only in the type of the value and its type arguments, not inside the declarations of datatypes, newtypes and subset types, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyNoncanonicalMapPayloads = new("--legacy-noncanonical-map-payloads", () => false,
    "Use the legacy, inconsistent native-result map rows for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyAutoGeneratedAttributes = new("--legacy-auto-generated-attributes", () => false,
    "Use the legacy, unsound reading of user-written {:auto_generated} and {:opaque_reveal} attributes as marks of declarations Dafny generated, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyFirstPhaseConstReads = new("--legacy-first-phase-const-reads", () => false,
    "Use the legacy, unsound rule that lets the first division of a constructor body (before 'new;') read a constant whose initializer depends on 'this', for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyInferredNewtypeBaseConversions = new("--legacy-inferred-newtype-base-conversions", () => false,
    "Use the legacy, unsound check of a conversion to a newtype whose base type is inferred, which skips the constraints of that base type, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyBoxedNewtypeObligations = new("--legacy-boxed-newtype-obligations", () => false,
    "Use the legacy type obligation lowering that omits boxed base membership and does not unbox trait receivers in constraints or member invariants, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyNewtypeTraitBoxes = new("--legacy-newtype-trait-boxes", () => false,
    "Use the legacy, unsound representation of a newtype value as a trait value under --general-traits=full, which forgets the newtype, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacySkeletonModifyingCalls = new("--legacy-skeleton-modifying-calls", () => false,
    "Use the legacy, unsound rule that lets a statement a refinement skeleton adds call a method with a nonempty modifies clause, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyEarlyYieldParameterCheck = new("--legacy-early-yield-parameter-check", () => false,
    "Use the legacy, unsound check of the types of iterator yield parameters, made before the resolver knows how each datatype is constructed, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyMemberInvariantDependence = new("--legacy-member-invariant-dependence", () => false,
    "Use the legacy, unsound cache of provisional negative type-dependence results in the member-invariant extension condition, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUncheckedMemberInvariantProofs = new("--legacy-unchecked-member-invariant-proofs", () => false,
    "Use the legacy, unsound member-invariant extension condition that does not check the proofs in an invariant's cone (proof hints, and the bodies of bound lemmas), for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyLambdaReadsSubstitution = new("--legacy-lambda-reads-substitution", () => false,
    "Use the legacy, unsound substitution that leaves a lambda unchanged if the variables to replace occur only in its 'reads' clause, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyUncheckedMultisetIndex = new("--legacy-unchecked-multiset-index", () => false,
    "Use the legacy, unsound rule that does not check that the index of a multiset selection is well-formed, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyUncheckedNewtypeMultiplicity = new("--legacy-unchecked-newtype-multiplicity", () => false,
    "Use the legacy, unsound type of a multiplicity 'm[x]' where the type of 'm' is a newtype, which takes the type that the context expects without checking its constraint, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyUncheckedTypeVariance = new("--legacy-unchecked-type-variance", () => false,
    "Use the legacy, unsound rule that ignores subset-type and newtype constraints when checking declared variance, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUncheckedImportBinding = new("--legacy-unchecked-import-binding", () => false,
    "Use the legacy, unsound rule that lets a refining module bind an inherited abstract import to a module that does not refine the import's target, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUncheckedReplacementContracts = new("--legacy-unchecked-replacement-contracts", () => false,
    "Use the legacy, unsound rule that lets a module that replaces another strengthen the contract of a trait that a client of the replaced module extends, or the precondition of a function, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUncheckedRefinedAutoReq = new("--legacy-unchecked-refined-auto-req", () => false,
    "Use the legacy, unsound rule that lets {:autoReq} add preconditions to a function of a refined module in the module that refines it, although the inherited code that calls the function is not checked against them, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUncheckedIteratorPostconditions = new("--legacy-unchecked-iterator-postconditions", () => false,
    "Use the legacy, unsound rule that does not check the postconditions of an iterator whose body has no other proof obligation, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyAllocatedInLambdas = new("--legacy-allocated-in-lambdas", () => false,
    "Use the legacy, unsound rule that lets a lambda expression depend on the set of allocated references through 'allocated', for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyForallCallConclusions = new("--legacy-forall-call-conclusions", () => false,
    "Use the legacy, unsound translation of what a forall statement that calls a lemma, or automatic induction on a lemma, concludes: 'old' always denotes the state before the statement, and the bound variables need not be allocated, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyObjectSubsetTypes = new("--legacy-object-subset-types", () => false,
    "Use the legacy, unsound rule that every non-null reference is a value of every subset type of 'object', whatever its constraint, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyOldStateDomains = new("--legacy-old-state-domains", () => false,
    "Use the legacy, unsound rule that inside 'old', the bound variables of a comprehension or quantifier with bounds, and the witness of a let-such-that expression, need not be allocated in the old state, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyInheritedNameCapture = new("--legacy-inherited-name-capture", () => false,
    "Use the legacy, unsound rule that lets a refining module change what a name in inherited code refers to, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyDroppedInheritedStatements = new("--legacy-dropped-inherited-statements", () => false,
    "Use the legacy, unsound rule that drops an inherited statement when a statement skeleton adds a loop, an alternative statement or a label in its place, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyLostRefinedLabels = new("--legacy-lost-refined-labels", () => false,
    "Use the legacy, unsound rule that drops the label of an inherited statement that a statement skeleton refines, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyLabelScope = new("--legacy-label-scope", () => false,
    "Use the legacy, unsound rule that lets a label be used where its statement need not have been reached, such as after the body of a forall statement or a by block, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyLabelState = new("--legacy-label-state", () => false,
    "Use the legacy, unsound rule that when 'reveal' names an assertion, an out-parameter in the assertion denotes its current value, and 'old' the state of the assertion, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyStatementSubstitution = new("--legacy-statement-substitution", () => false,
    "Use the legacy, unsound substitution in the statements of an expression that drops 'for' loops, the variables changed by loops without bodies, and the 'ensures' and 'modifies' clauses of 'opaque' blocks, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyIteratorEnsuresState = new("--legacy-iterator-ensures-state", () => false,
    "Use the legacy, unsound rule that checks the 'ensures' clauses of an iterator with 'old' denoting the state at the start of the iterator, though a caller of MoveNext takes it to be the state before that call, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyFinishedIteratorValidity = new("--legacy-finished-iterator-validity", () => false,
    "Use the legacy, unsound rule that lets the 'ensures' clauses of an iterator say that the iterator is still valid when it has finished, so that MoveNext can be called again, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyRefinementState = new("--legacy-refinement-state", () => false,
    "Use the legacy, unsound rule that assumes the assertions inherited from a refined module also in a body to which the refining module adds a statement that may change what these assertions depend on (the heap, the allocated objects, or, for a loop without a body, a variable), for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyIteratorNewSet = new("--legacy-iterator-new-set", () => false,
    "Use the legacy, unsound rule that lets the body of an iterator update every object allocated since the iterator was created, even one that is no longer in '_new' and that the modifies clause of MoveNext therefore leaves out, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyOpaqueDecreasesTo = new("--legacy-opaque-decreases-to", () => false,
    "Use the legacy, unsound rule that a 'decreases to' or 'nonincreases to' expression over a type parameter, an abstract type or an opaquely exported type compares its values only by equality, though the actual type can order them, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyTotalFunctionValues = new("--legacy-total-function-values", () => false,
    "Use the legacy, unsound rule that gives the value of a function a total arrow type if the function has no 'requires' or 'reads' clause, even if it is a two-state function whose parameters must be allocated in the previous state, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUncheckedDuplicateLhs = new("--legacy-unchecked-duplicate-lhs", () => false,
    "Use the legacy rule that does not check everywhere that a ':-' statement assigns to its first left-hand side only once, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUncheckedTypeArguments = new("--legacy-unchecked-type-arguments", () => false,
    "Use the legacy, unsound rule that compiles a type test, or a bound variable whose values come from a collection or an equality, although the values need not have the type arguments of the tested type, which cannot be checked at run time, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyResolverChecks = new("--legacy-resolver-checks", () => false,
    "Use the legacy, unsound rules of the resolver for calc statements, statement expressions, type characteristics, prefix predicates and lemmas, the types of default arguments, abstract imports, co-recursive calls, assumption variables, and bounds given by 'allocated', for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyAutocontracts = new("--legacy-autocontracts", () => false,
    "Use the legacy, unsound rule that {:autocontracts} gives a body to a predicate 'Valid' without one in a trait, accepts a field 'Repr' that is not ghost or does not have the type that the added assignments need, and does not verify what it adds to a generated or inherited 'Valid', for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyOldInNewHeap = new("--legacy-old-in-new-heap", () => false,
    "Use the legacy, unsound rule that in the check of a lambda expression, in the update of a forall statement and in the modifies clause of an opaque block, 'old' denotes the current state, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyRefinedLocalTypes = new("--legacy-refined-local-types", () => false,
    "Use the legacy, unsound rule that lets a refining method change the type of an inherited local variable, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyRefinedAssignOrReturn = new("--legacy-refined-assign-or-return", () => false,
    "Use the legacy, unsound rule that does not check the inherited postconditions where a ':-' statement that a refining module adds returns a failure, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyRefinedVariableAssignment = new("--legacy-refined-variable-assignment", () => false,
    "Use the legacy, unsound rule that lets a refining module assign to an inherited local variable or field that it declares again, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUnverifiedRefiningIterators = new("--legacy-unverified-refining-iterators", () => false,
    "Use the legacy, unsound rule that does not verify an iterator that refines an inherited one, or does not check it against the inherited postconditions, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyCalcWellformedness = new("--legacy-calc-wellformedness", () => false,
    "Use the legacy, unsound rule that does not check that every line of a calc statement that concludes with '<==' is well-formed, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyDefiniteAssignmentAfterNew = new("--legacy-definite-assignment-after-new", () => false,
    "Use the legacy, unsound rule that lets a constructor read a local variable declared before 'new;' after it without assigning the variable, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyPostconditionSelfCalls = new("--legacy-postcondition-self-calls", () => false,
    "Use the legacy, unsound rule that lets a function's postconditions assume that calls to the function with its own arguments are defined, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyUncheckedNewtypeResults = new("--legacy-unchecked-newtype-results", () => false,
    "Use the legacy, unsound rule that does not check the constraint of a newtype for the results of 'seq(n, f)', collection updates, 'decreases to' and 'unchanged', for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyMethodReadsChecks = new("--legacy-method-reads-checks", () => false,
    "Use the legacy, unsound rule that does not check the reads of for-loop bounds, nor, with --reads-clauses-on-methods, those of array allocations and the frames of modify statements, loops and opaque blocks, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyOpaqueBlockAssignment = new("--legacy-opaque-block-assignment", () => false,
    "Use the legacy, unsound rule that an opaque block does not change which variables are assigned, although its postcondition may say that it assigns one, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyOpaqueBlockFrames = new("--legacy-opaque-block-frames", () => false,
    "Use the legacy, unsound rules that check an opaque block's modifies clause only in the state after the block and not for well-formedness, and that ignore the block's assignments to fields before a constructor's 'new;', for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> OpaqueBlockContracts = new("--opaque-block-contracts", () => false,
    "After an opaque block in compiled code, use only its modifies and ensures clauses, even if its statements are all ghost or it has none. Without this option, such a block keeps the non-ghost fields of the objects in its modifies clause, because it cannot change them. Disabled by default.");

  public static readonly Option<bool> RejectHideRevealArguments = new("--reject-hide-reveal-arguments", () => false,
    "Report an error for arguments or type arguments in a hide or reveal statement, such as 'reveal F(5)', which are otherwise ignored: the statement applies to F at all arguments. Disabled by default.");

  public static readonly Option<bool> LegacyYieldFrames = new("--legacy-yield-frames", () => false,
    "Use the legacy, unsound rule that assumes, after a loop or an opaque block in an iterator, that what is outside its modifies clause is unchanged, even if the caller may have changed it at a yield or the iterator has itself updated its _new or yield-history fields, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyIteratorBodyChecks = new("--legacy-iterator-body-checks", () => false,
    "Use the legacy, unsound rules that compile a loop or forall statement without a body in an iterator, that ignore --test-assumptions for the calls in an iterator's body, and that do not recheck the uses of bounded callables in the body of an inherited iterator, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyUncheckedConstProofs = new("--legacy-unchecked-const-proofs", () => false,
    "Use the legacy, unsound rule that does not check that the proofs in the value of a constant contain only ghost statements and no heap updates, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyGhostRefinedConstant = new("--legacy-ghost-refined-constant", () => false,
    "Use the legacy, unsound rule that keeps the names in the value of a constant resolved in the refined module when a refining module makes the constant ghost, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyTypeArgumentChecks = new("--legacy-type-argument-checks", () => false,
    "Use the legacy, unsound rule that does not check the constraints of the type arguments of a conversion's or witness's type, and ignores the argument types of function types when comparing type arguments, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyDefaultValues = new("--legacy-default-values", () => false,
    "Use the legacy, unsound rule that gives a subset type or newtype without a witness clause its base type's witness as its default value in compiled code, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyUnguardedChar = new("--legacy-unguarded-char", () => false,
    "Use the legacy, inconsistent unguarded character axioms for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyElidedOverrideChecks = new("--legacy-elided-override-checks", () => false,
    "Use the legacy, unsound rule that skips the override check of a member a refining module inherits unchanged, even when the module changes the member it overrides or adds the parent that declares it, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyNewtypeOverrideChecks = new("--legacy-newtype-override-checks", () => false,
    "Use the legacy, unsound rule that does not check a trait's contract for a member a newtype inherits from its base type, and that evaluates a type test of 'this' in the body or the contract of a trait's member, where it is used for a value of a newtype, as if 'this' were a value of the base type, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyInheritedConstructorFields = new("--legacy-inherited-constructor-fields", () => false,
    "Use the legacy, unsound rule that does not verify a constructor a refining module inherits unchanged, even when the module adds a field the constructor must assign, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyReplacementCycles = new("--legacy-replacement-cycles", () => false,
    "Use the legacy, unsound rule that lets a module that replaces a replaceable module depend on a module that uses the replaced module, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyGenericFunctionStores = new("--legacy-generic-function-stores", () => false,
    "Use the legacy, unsound rule that lets a type parameter whose values may be stored in memory be instantiated with a type that contains a function with read effects, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyFunctionStoreLocations = new("--legacy-function-store-locations", () => false,
    "Use the legacy, unsound rule that lets a function with read effects be stored in a multi-dimensional array element, or in a field or an array element as the result of a method call, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyInheritedTerminationChecks = new("--legacy-inherited-termination-checks", () => false,
    "Use the legacy, unsound rule that assumes the termination check of every recursive call a refining module inherits, even when the module closes a new cycle through it, for example by giving a body to a member without one, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyStoredFunctionCallbacks = new("--legacy-stored-function-callbacks", () => false,
    "Use the legacy, unsound rule that, when a constructor stores a function in a field, looks for the type of the object only in the type of the function and its type arguments, not inside the declarations of datatypes, classes, newtypes and subset types, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUncheckedFunctionStores = new("--legacy-unchecked-function-stores", () => false,
    "Use the legacy, unsound rule that, when a value is stored in memory, does not look for functions in it that an export set hides, that a trait type or a replaced type may stand for, that a type parameter of a constant field stands for, or that an iterator or the initializer of an array stores, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUncheckedGhostTargets = new("--legacy-unchecked-ghost-targets", () => false,
    "Use the legacy, unsound rule that lets a call of a lemma or ghost method in a ghost context assign to compiled state, lets ':|' in a ghost method do so, and lets both update the heap in a proof, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyAssumedInhabitants = new("--legacy-assumed-inhabitants", () => false,
    "Use the legacy, unsound rule that assumes that a variable whose type may have no values has one, where a 'forall' expression, a pattern declaration, a default value, a binding guard or the specification of a method with such an out-parameter is checked, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyCircularInhabitants = new("--legacy-circular-inhabitants", () => false,
    "Use the legacy, unsound rule that takes a datatype to have a value because of a constructor parameter whose type has a value only if the datatype has one, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacySuchThatAllocation = new("--legacy-such-that-allocation", () => false,
    "Use the legacy rule for ':|' with several variables, whose check that suitable values exist may not require that they are allocated, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyWildcardReads = new("--legacy-wildcard-reads", () => false,
    "Use the legacy, unsound rules for 'reads *': a function's value is preserved between two states even when an argument is allocated only in the later one, and the reads set of a function value consists of all allocated objects, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUnguardedNullaryCanCall = new("--legacy-unguarded-nullary-can-call", () => false,
    "Use the legacy, unsound rule that a function without parameters may be used wherever its precondition holds, also in the checks of that function, for migration and comparison only.") { IsHidden = true };
  public static readonly Option<bool> LegacyUncheckedDeclaredWitnesses = new("--legacy-unchecked-declared-witnesses", () => false,
    "Use the legacy, unsound rule that a subset type may be declared to be auto-initializable, (0), or nonempty, (00), whatever its witness clause says, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyRewrittenQuantifierCanCalls = new("--legacy-rewritten-quantifier-can-calls", () => false,
    "Use the legacy, unsound rule that the calls in a quantifier are allowed according to the form that trigger selection gives it, where the guards of a call may be missing, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyTypeArgumentDependencies = new("--legacy-type-argument-dependencies", () => false,
    "Use the legacy, unsound rule that the constraint and the witness of a subset type or newtype may depend on the type itself where they mention it only as a type argument, for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> LegacyNoModularTermination = new("--legacy-no-modular-termination", () => false,
    "Use the legacy, unsound-by-premise rules of termination across modules: a type may extend a trait of another module only if the trait has {:termination false} or the type @AssumeCrossModuleTermination, 'decreases {:global} E' and 'decreases {:callback f} E' are ordinary decreases clauses, and none of the checks of global bounds, leaves and {:termination_closed} promises runs; for migration and comparison only.") { IsHidden = true };

  public static readonly Option<bool> ModularTermination = new("--modular-termination", () => false,
    "Migration aid: run the modular termination checks as if unchecked legacy termination markers were absent. " +
    "The checked design, bounded callables and certificate admission are available by use without this option. " +
    "Experimental; the design has not been declared sound. See the Reference Manual.") { IsHidden = true };

  public static readonly Option<string> ModularTerminationTrust = new("--modular-termination-trust", () => "none",
    @"
Experimental, with --modular-termination; it has no effect without it. Which trust list of named premises a library may contain and a client may admit (https://github.com/erniecohen/dafny/issues/211).
none (default) - A library is recorded and admitted only when its program has no unchecked premise.
standard-library - Also record and admit the bodyless {:axiom} ghost lemmas and functions of the standard library that Dafny's built-in list names, when their statement and context match the list. Results then hold only if those premises are true; the verifier's summary and 'dafny audit' report them.".TrimStart()) {
    IsHidden = true
  };

  public static readonly Option<string> ModularTerminationRuntimeTrust = new("--modular-termination-runtime-trust", () => "none",
    "Which separately reviewed runtime contracts a modular certificate may assume: none (default), or standard-library. " +
    "The latter assumes every listed runtime contract, including termination, and reports each by name. " +
    "It does not select the ghost-premise trust list. See the Reference Manual.") { IsHidden = true };

  public static readonly Option<bool> InvariantConstructorInference = new("--invariant-constructor-inference", () => false,
    "With the refreshed type system, let a datatype constructor argument whose formal type uses a type parameter in a non-variant position, such as the tail of a list, fix that type argument, instead of widening it to the type of another argument. Every argument is still checked against the chosen type. Disabled by default.");

  public static readonly Option<bool> TypeSystemRefresh = new("--type-system-refresh", () => false,
    @"
false - The type-inference engine and supported types are those of Dafny 4.0.
true - Use an updated type-inference engine.".TrimStart()) {
    IsHidden = true
  };

  public enum GeneralTraitsOptions {
    Legacy,
    Datatype,
    Full
  }

  public static readonly Option<GeneralTraitsOptions> GeneralTraits = new("--general-traits", () => GeneralTraitsOptions.Legacy,
    @"
legacy (default) - Every trait implicitly extends 'object', and thus is a reference type. Only traits and reference types can extend traits.
datatype - A trait is a reference type only if it or one of its ancestor traits is 'object'. Any non-'newtype' type with members can extend traits.
full - (don't use; not yet completely supported) A trait is a reference type only if it or one of its ancestor traits is 'object'. Any type with members can extend traits.
Value implementations must retain their type parameters in compatible parent positions and satisfy cardinality admissibility.".TrimStart()) {
    IsHidden = true
  };

  public static readonly Option<bool> MemberInvariants = new("--member-invariants", () => false,
    "(experimental, incomplete) Allow 'invariant' and 'witness' members in types, and the raw type 'raw T' (issue 105). Requires --type-system-refresh. A program that declares a member invariant may not declare a codatatype.") {
    IsHidden = true
  };

  public static readonly Option<bool> RecursiveModules = new("--recursive-modules", () => false,
    "(experimental, incomplete) Allow modules to import each other. The modules of an import cycle form a recursive module group, which means what one module with all their declarations would mean. Only imports may form a cycle. Requires --member-invariants. A program that has a recursive module group may not declare a codatatype. A group is all concrete or all abstract. Refinement and abstract imports must point to strictly lower groups. A .doo library retains and records complete groups; its client needs the same option. Executable compilation supports the C#, Java, Go, JavaScript, Python and Rust targets; JavaScript and Rust groups support extern linkage, with target-specific restrictions described in the reference manual. JavaScript extern modules may be preloaded objects or CommonJS libraries loaded with require. Python group members containing extern or omitted declarations require complete foreign Python modules; a Python package group must retain a compiled member. Rust group programs require explicit array initialization and the Rust backend's existing --enforce-determinism restriction. Replacement in a group is not yet supported.") {
    IsHidden = true
  };

  public static readonly Option<bool> LegacyRecursiveModuleInvariants = new("--legacy-recursive-module-invariants", () => false,
    "Use the legacy, unsound per-module extension-analysis scope for invariants in recursive module groups, for migration and comparison only. The general member-invariant dependence analysis is unchanged.") {
    IsHidden = true
  };

  public static readonly Option<bool> UncheckedInvariantExtension = new("--unchecked-invariant-extension", () => false,
    "Do not check the extension condition of member invariants (issue 105). The axioms of a type whose invariant refers to its own set of values may then be inconsistent. For the vacuity controls of the test suite only.") {
    IsHidden = true
  };

  public static readonly Option<bool> GeneralNewtypes = new("--general-newtypes", () => false,
    @"
false - A newtype can only be based on numeric types or another newtype.
true - (requires --type-system-refresh) A newtype can use non-reference, non-trait value bases other than ORDINAL, arrows, and datatypes (including tuples and codatatypes), unless --extended-newtype-bases is enabled.".TrimStart()) {
    IsHidden = true
  };

  public static readonly Option<bool> ExtendedNewtypeBases = new("--extended-newtype-bases", () => false,
    "Permit ORDINAL, datatype (including tuple and codatatype), and ~>, -->, -> newtype bases. Disabled by default. " +
    "Requires --general-newtypes=true and --type-system-refresh=true.");

  public static readonly Option<bool> TypeInferenceDebug = new("--type-inference-trace", () => false,
    @"
false - Don't print type-inference debug information.
true - Print type-inference debug information.".TrimStart()) {
    IsHidden = true
  };

  public static readonly Option<bool> NewTypeInferenceDebug = new("--type-system-debug", () => false,
    @"
false - Don't print debug information for the new type system.
true - Print debug information for the new type system.".TrimStart()) {
    IsHidden = true
  };

  public static readonly Option<bool> VerifyIncludedFiles = new("--verify-included-files",
    "Verify code in included files.");
  public static readonly Option<bool> UseBaseFileName = new("--use-basename-for-filename",
    "When parsing use basename of file for tokens instead of the path supplied on the command line") {
  };
  public static readonly Option<bool> EmitUncompilableCode = new("--emit-uncompilable-code",
    "Rather than throwing an exception, allow compilers to emit uncompilable information including what is " +
    "not compilable instead of regular code. Useful when developing compilers or to document for each test what " +
    "compiler feature is missing") {
  };
  public static readonly Option<bool> Referrers = new("--referrers", () => false,
    "Enables the modeling of backreferences in Dafny, so that one can reason about memory locations at " +
    "which objects are being stored.") {
    IsHidden = true
  };
  public static readonly Option<bool> SpillTranslation = new("--spill-translation",
    @"In case the Dafny source code is translated to another language, emit that translation.") {
  };

  public static readonly Option<bool> WarnAsErrors = new("--warn-as-errors", () => true, "(Deprecated). Please use --allow-warnings instead") {
    IsHidden = true
  };

  public enum InputTypeEnum {
    Source,
    Binary
  }

  public static readonly Option<InputTypeEnum> InputType = new("--input-format", () => InputTypeEnum.Source) {
    IsHidden = true
  };

  public static readonly Option<bool> AllowWarnings = new("--allow-warnings",
    "Allow compilation to continue and succeed when warnings occur. Errors will still halt and fail compilation.");

  public static readonly Option<bool> WarnMissingConstructorParenthesis = new("--warn-missing-constructor-parentheses",
    "Emits a warning when a constructor name in a case pattern is not followed by parentheses.");
  public static readonly Option<bool> WarnShadowing = new("--warn-shadowing",
    "Emits a warning if the name of a declared variable caused another variable to be shadowed.");
  public static readonly Option<bool> WarnContradictoryAssumptions = new("--warn-contradictory-assumptions", @"
(experimental) Emits a warning if any assertions are proved based on contradictory assumptions (vacuously).
May slow down verification slightly, or make it more brittle.
May produce spurious warnings.
Use the `{:contradiction}` attribute to mark any `assert` statement intended to be part of a proof by contradiction.") {
    IsHidden = true
  };
  public static readonly Option<bool> WarnRedundantAssumptions = new("--warn-redundant-assumptions", @"
(experimental) Emits a warning if any `requires` clause or `assume` statement was not needed to complete verification.
May slow down verification slightly, or make it more brittle.
May produce spurious warnings.") {
    IsHidden = true
  };
  public static readonly Option<bool> SuggestProofRefactoring = new("--suggest-proof-refactoring", @"
(experimental) Emits suggestions for moving assertions into by-proofs and hiding unused function definitions.
May produce spurious suggestions. Use with --show-hints on the CLI.") {
    IsHidden = true
  };
  public static readonly Option<bool> AnalyzeProofs = new("--analyze-proofs", @"
Uses data from the verifier to suggest ways to refine the proof:
Warning if any assertions are proved based on contradictory assumptions (vacuously).
Warning if any `requires` clause or `assume` statement was not needed to complete verification.
Suggestions for moving assertions into by-proofs and hiding unused function definitions.
May slow down verification slightly, or make it more brittle.
May produce spurious warnings.
Use the `{:contradiction}` attribute to mark any `assert` statement intended to be part of a proof by contradiction.
");
  public static readonly Option<string> VerificationCoverageReport = new("--verification-coverage-report",
    "Emit verification coverage report to a given directory, in the same format as a test coverage report.") {
    ArgumentHelpName = "directory"
  };
  public static readonly Option<bool> NoTimeStampForCoverageReport = new("--no-timestamp-for-coverage-report",
    "Write coverage report directly to the specified folder instead of creating a timestamped subdirectory.") {
    IsHidden = true
  };
  public static readonly Option<string> ExecutionCoverageReport = new("--coverage-report",
    "Emit execution coverage report to a given directory.") {
    ArgumentHelpName = "directory"
  };

  public static readonly Option<bool> IncludeRuntimeOption = new("--include-runtime",
    "Include the Dafny runtime as source in the target language.");

  /// <summary>
  /// Copy of --include-runtime for execution commands like `dafny run`,
  /// just so it can be internal only in that context:
  /// it shouldn't matter to end users but is useful for testing.
  /// </summary>
  public static readonly Option<bool> InternalIncludeRuntimeOptionForExecution = new("--include-runtime", () => true,
    "Include the Dafny runtime as source in the target language.") {
    IsHidden = true
  };

  public enum SystemModuleMode {
    Include,
    Omit,
    // Used to pre-compile the System module into the runtimes
    OmitAllOtherModules
  }

  public static readonly Option<SystemModuleMode> SystemModule = new("--system-module", () => SystemModuleMode.Omit,
    "How to handle the built-in _System module.") {
    IsHidden = true
  };

  public enum TestAssumptionsMode {
    None,
    Externs
  }

  public static readonly Option<TestAssumptionsMode> TestAssumptions = new("--test-assumptions", () => TestAssumptionsMode.None, @"
(experimental) When turned on, inserts runtime tests at locations where (implicit) assumptions occur, such as when calling or being called by external code and when using assume statements.

Functionality is still being expanded. Currently only checks contracts on every call to a function or method marked with the {:extern} attribute.".TrimStart());

  public enum DefaultFunctionOpacityOptions {
    Transparent,
    AutoRevealDependencies,
    Opaque
  }

  public static readonly Option<DefaultFunctionOpacityOptions> DefaultFunctionOpacity = new("--default-function-opacity", () => DefaultFunctionOpacityOptions.Transparent,
    @"
Change the default opacity of functions. 
`transparent` (default) means functions are transparent, can be manually made opaque and then revealed. 
`autoRevealDependencies` makes all functions not explicitly labelled as opaque to be opaque but reveals them automatically in scopes which do not have `{:autoRevealDependencies false}`. 
`opaque` means functions are always opaque so the opaque keyword is not needed, and functions must be revealed everywhere needed for a proof.".TrimStart()) {
  };

  public static readonly Option<bool> TranslateStandardLibrary = new("--translate-standard-library", () => true,
    @"When translating Dafny code to another language, Dafny will, for now, include the standard library as if these were source files. This causes conflicts when multiple such translated projects are combined. When combining such projects, please ensure that only one of them has --translate-standard-library set to true.
");

  public static readonly Option<bool> UseStandardLibraries = new("--standard-libraries", () => false,
    @"
Allow Dafny code to depend on the standard libraries included with the Dafny distribution.
See https://github.com/dafny-lang/dafny/blob/master/Source/DafnyStandardLibraries/README.md for more information.
Not compatible with the --unicode-char:false option.
");

  public static readonly Option<bool> ExtractCounterexample = new("--extract-counterexample", () => false,
    @"
If verification fails, report a detailed counterexample for the first failing assertion (experimental).".TrimStart()) {
  };

  public static readonly Option<bool> ShowProofObligationExpressions = new("--show-proof-obligation-expressions", () => false,
    @"
(Experimental) Show Dafny expressions corresponding to unverified proof obligations.".TrimStart()) {
    IsHidden = true
  };

  static CommonOptionBag() {
    DafnyOptions.RegisterLegacyBinding(WarnAsErrors, (options, value) => {
      if (!options.Get(AllowWarnings) && !options.Get(WarnAsErrors)) {
        // If allow warnings is at the default value, and warn-as-errors is not, use the warn-as-errors value
        options.Set(AllowWarnings, true);
        options.FailOnWarnings = false;
      }
    });

    DafnyOptions.RegisterLegacyUi(AdditionalAxioms, DafnyOptions.ParseBoolean, "Verification options", legacyName: "additionalAxioms");
    DafnyOptions.RegisterLegacyUi(IntegerBitwise, DafnyOptions.ParseBoolean, "Language feature selection", legacyName: "integerBitwise");
    DafnyOptions.RegisterLegacyUi(AllowAxioms, DafnyOptions.ParseBoolean, "Verification options", legacyName: "allowAxioms", defaultValue: true);
    DafnyOptions.RegisterLegacyUi(LegacyNoModularTermination, DafnyOptions.ParseBoolean, "Verification options", legacyName: "legacyNoModularTermination");
    DafnyOptions.RegisterLegacyBinding(ShowHints, (options, value) => {
      options.PrintTooltips = value;
    });

    DafnyOptions.RegisterLegacyBinding(ManualTriggerOption, (options, value) => {
      options.AutoTriggers = !value;
    });

    DafnyOptions.RegisterLegacyUi(Target, DafnyOptions.ParseString, "Compilation options", "compileTarget", @"
cs (default) - Compile to .NET via C#.
go - Compile to Go.
js - Compile to JavaScript.
java - Compile to Java.
py - Compile to Python.
cpp - Compile to C++.
dfy - Compile to Dafny.

Note that the C++ backend has various limitations (see
Docs/Compilation/Cpp.md). This includes lack of support for
BigIntegers (aka int), most higher order functions, and advanced
features like traits or co-inductive types.".TrimStart(), "cs");

    DafnyOptions.RegisterLegacyUi(OptimizeErasableDatatypeWrapper, DafnyOptions.ParseBoolean, "Compilation options", "optimizeErasableDatatypeWrapper", @"
0 - Include all non-ghost datatype constructors in the compiled code
1 (default) - In the compiled target code, transform any non-extern
    datatype with a single non-ghost constructor that has a single
    non-ghost parameter into just that parameter. For example, the type
        datatype Record = Record(x: int)
    is transformed into just 'int' in the target code.".TrimStart(), defaultValue: true);

    DafnyOptions.RegisterLegacyUi(VerificationLogFormat, DafnyOptions.ParseStringElement, "Verification options", "verificationLogger");
    DafnyOptions.RegisterLegacyUi(Output, DafnyOptions.ParseFileInfo, "Compilation options", "out");
    DafnyOptions.RegisterLegacyUi(UnicodeCharacters, DafnyOptions.ParseBoolean, "Language feature selection", "unicodeChar", @"
0 - The char type represents any UTF-16 code unit.
1 (default) - The char type represents any Unicode scalar value.".TrimStart(), defaultValue: true);
    DafnyOptions.RegisterLegacyUi(TypeSystemRefresh, DafnyOptions.ParseBoolean, "Language feature selection", "typeSystemRefresh", @"
0 (default) - The type-inference engine and supported types are those of Dafny 4.0.
1 - Use an updated type-inference engine.".TrimStart(), defaultValue: false);
    DafnyOptions.RegisterLegacyUi(GeneralTraits, DafnyOptions.ParseGeneralTraitsOption, "Language feature selection", "generalTraits", @"
legacy (default) - Every trait implicitly extends 'object', and thus is a reference type. Only traits and reference types can extend traits.
datatype - A trait is a reference type only if it or one of its ancestor traits is 'object'. Any non-'newtype' type with members can extend traits.
full - (don't use; not yet completely supported) A trait is a reference type only if it or one of its ancestor traits is 'object'. Any type with members can extend traits.
Value implementations must retain their type parameters in compatible parent positions and satisfy cardinality admissibility.".TrimStart(),
      defaultValue: GeneralTraitsOptions.Legacy);
    DafnyOptions.RegisterLegacyUi(GeneralNewtypes, DafnyOptions.ParseBoolean, "Language feature selection", "generalNewtypes", @"
0 (default) - A newtype can only be based on numeric types or another newtype.
1 - (requires /typeSystemRefresh:1) A newtype can use non-reference, non-trait value bases other than ORDINAL, arrows, and datatypes (including tuples and codatatypes), unless /extendedNewtypeBases:1 is enabled.".TrimStart(), false);
    DafnyOptions.RegisterLegacyUi(ExtendedNewtypeBases, DafnyOptions.ParseBoolean, "Language feature selection", "extendedNewtypeBases",
      "0 (default) - Retain existing general-newtype base restrictions.\n1 - Permit ORDINAL, datatype (including tuple and codatatype), and arrow newtype bases; requires /generalNewtypes:1 and /typeSystemRefresh:1.", false);
    DafnyOptions.RegisterLegacyUi(TypeInferenceDebug, DafnyOptions.ParseBoolean, "Language feature selection", "titrace", @"
0 (default) - Don't print type-inference debug information.
1 - Print type-inference debug information.".TrimStart(), defaultValue: false);
    DafnyOptions.RegisterLegacyUi(NewTypeInferenceDebug, DafnyOptions.ParseBoolean, "Language feature selection", "ntitrace", @"
0 (default) - Don't print debug information for the new type system.
1 - Print debug information for the new type system.".TrimStart(), defaultValue: false);
    DafnyOptions.RegisterLegacyUi(UseStandardLibraries, DafnyOptions.ParseBoolean, "Language feature selection", "standardLibraries", @"
0 (default) - Do not allow Dafny code to depend on the standard libraries included with the Dafny distribution.
1 - Allow Dafny code to depend on the standard libraries included with the Dafny distribution.
See https://github.com/dafny-lang/dafny/blob/master/Source/DafnyStandardLibraries/README.md for more information.
Not compatible with the /unicodeChar:0 option.".TrimStart(), defaultValue: false);
    DafnyOptions.RegisterLegacyUi(PluginOption, DafnyOptions.ParseStringElement, "Plugins", defaultValue: new List<string>());
    DafnyOptions.RegisterLegacyUi(Prelude, DafnyOptions.ParseFileInfo, "Input configuration", "dprelude");

    DafnyOptions.RegisterLegacyUi(Libraries, DafnyOptions.ParseFileInfoElement, "Compilation options", defaultValue: new List<FileInfo>());
    DafnyOptions.RegisterLegacyUi(DeveloperOptionBag.ResolvedPrint, DafnyOptions.ParseString, "Overall reporting and printing", "rprint");
    DafnyOptions.RegisterLegacyUi(DeveloperOptionBag.PrintOption, DafnyOptions.ParseString, "Overall reporting and printing", "dprint");

    DafnyOptions.RegisterLegacyUi(Snippets.ShowSnippets, DafnyOptions.ParseBoolean, "Overall reporting and printing", "showSnippets", @"
0 (default) - Don't show source code snippets for Dafny messages.
1 - Show a source code snippet for each Dafny message.".TrimStart());

    DafnyOptions.RegisterLegacyUi(Printer.PrintMode, ParsePrintMode, "Overall reporting and printing", "printMode", legacyDescription: @"
Everything (default) - Print everything listed below.
DllEmbed - print the source that will be included in a compiled dll.
NoIncludes - disable printing of {:verify false} methods
    incorporated via the include mechanism, as well as datatypes and
    fields included from other files.
NoGhost - disable printing of functions, ghost methods, and proof
    statements in implementation methods. It also disables anything
    NoIncludes disables.".TrimStart(),
      argumentName: "Everything|DllEmbed|NoIncludes|NoGhost",
      defaultValue: PrintModes.Everything);

    DafnyOptions.RegisterLegacyUi(DefaultFunctionOpacity, DafnyOptions.ParseDefaultFunctionOpacity, "Language feature selection", "defaultFunctionOpacity", null);

    DafnyOptions.RegisterLegacyUi(WarnContradictoryAssumptions, DafnyOptions.ParseImplicitEnable, "Verification options", "warnContradictoryAssumptions");
    DafnyOptions.RegisterLegacyUi(WarnRedundantAssumptions, DafnyOptions.ParseImplicitEnable, "Verification options", "warnRedundantAssumptions");
    DafnyOptions.RegisterLegacyUi(SuggestProofRefactoring, DafnyOptions.ParseImplicitEnable, "Verification options", "suggestProofRefactoring");

    void ParsePrintMode(Option<PrintModes> option, Boogie.CommandLineParseState ps, DafnyOptions options) {
      if (ps.ConfirmArgumentCount(1)) {
        if (ps.args[ps.i].Equals("Everything")) {
          options.Set(option, PrintModes.Everything);
        } else if (ps.args[ps.i].Equals("NoIncludes")) {
          options.Set(option, PrintModes.NoIncludes);
        } else if (ps.args[ps.i].Equals("NoGhost")) {
          options.Set(option, PrintModes.NoGhostOrIncludes);
        } else if (ps.args[ps.i].Equals("DllEmbed")) {
          // This is called DllEmbed because it was previously only used inside Dafny-compiled .dll files for C#,
          // but it is now used by the LibraryBackend when building .doo files as well. 
          options.Set(option, PrintModes.Serialization);
        } else {
          DafnyOptions.InvalidArgumentError(option.Name, ps);
        }
      }
    }

    DafnyOptions.RegisterLegacyUi(ConsistentObligationChecks, DafnyOptions.ParseBoolean,
      "Verification options", "consistentObligationChecks");
    DafnyOptions.RegisterLegacyUi(AddCompileSuffix, DafnyOptions.ParseBoolean, "Compilation options", "compileSuffix");

    QuantifierSyntax = QuantifierSyntax.FromAmong("3", "4");
    ModularTerminationTrust = ModularTerminationTrust.FromAmong("none", "standard-library");
    ModularTerminationRuntimeTrust = ModularTerminationRuntimeTrust.FromAmong("none", "standard-library");
    DafnyOptions.RegisterLegacyBinding(JsonDiagnostics, (options, value) => {
      if (value) {
        options.Printer = new DafnyJsonConsolePrinter(options);
        options.DiagnosticsFormat = DafnyOptions.DiagnosticsFormats.JSON;
      }
    });

    DafnyOptions.RegisterLegacyBinding(TestAssumptions, (options, value) => {
      options.TestContracts = value == TestAssumptionsMode.Externs ? DafnyOptions.ContractTestingMode.Externs : DafnyOptions.ContractTestingMode.None;
    });
    DafnyOptions.RegisterLegacyBinding(ManualLemmaInduction, (options, value) => {
      if (value) {
        options.Induction = 1;
      }
    });
    DafnyOptions.RegisterLegacyBinding(IncludeRuntimeOption, (options, value) => { options.IncludeRuntime = value; });
    DafnyOptions.RegisterLegacyBinding(InternalIncludeRuntimeOptionForExecution, (options, value) => { options.IncludeRuntime = value; });
    DafnyOptions.RegisterLegacyBinding(SystemModule, (options, value) => { options.SystemModuleTranslationMode = value; });
    DafnyOptions.RegisterLegacyBinding(UseBaseFileName, (o, f) => o.UseBaseNameForFileName = f);
    DafnyOptions.RegisterLegacyBinding(WarnShadowing, (options, value) => { options.WarnShadowing = value; });
    DafnyOptions.RegisterLegacyBinding(WarnMissingConstructorParenthesis,
      (options, value) => { options.DisallowConstructorCaseWithoutParentheses = value; });
    DafnyOptions.RegisterLegacyBinding(AllowWarnings, (options, value) => { options.FailOnWarnings = !value; });
    DafnyOptions.RegisterLegacyBinding(VerifyIncludedFiles,
      (options, value) => { options.VerifyAllModules = value; });
    DafnyOptions.RegisterLegacyBinding(WarnContradictoryAssumptions, (options, value) => {
      if (value) { options.TrackVerificationCoverage = true; }
    });
    DafnyOptions.RegisterLegacyBinding(WarnRedundantAssumptions, (options, value) => {
      if (value) { options.TrackVerificationCoverage = true; }
    });
    DafnyOptions.RegisterLegacyBinding(SuggestProofRefactoring, (options, value) => {
      if (value) { options.TrackVerificationCoverage = true; }
    });
    DafnyOptions.RegisterLegacyBinding(AnalyzeProofs, (options, value) => {
      if (value) { options.TrackVerificationCoverage = true; }
    });

    DafnyOptions.RegisterLegacyBinding(Target, (options, value) => { options.CompilerName = value; });

    DafnyOptions.RegisterLegacyBinding(QuantifierSyntax, (options, value) => { options.QuantifierSyntax = value; });

    DafnyOptions.RegisterLegacyBinding(PluginOption, (options, value) => { options.AdditionalPluginArguments = value; });

    DafnyOptions.RegisterLegacyBinding(StdIn, (options, value) => {
      options.UseStdin = value;
    });

    DafnyOptions.RegisterLegacyBinding(Prelude, (options, value) => {
      options.DafnyPrelude = value?.FullName;
      options.ExpandFilename(options.DafnyPrelude, x => options.DafnyPrelude = x, options.LogPrefix,
        options.FileTimestamp);
    });

    DafnyOptions.RegisterLegacyBinding(BuildFile, (options, value) => { options.DafnyPrintCompiledFile = value?.FullName; });

    DafnyOptions.RegisterLegacyBinding(Libraries,
      (options, value) => { options.LibraryFiles = SplitOptionValueIntoFiles(value.Select(fi => fi.FullName)).ToHashSet(); });
    DafnyOptions.RegisterLegacyBinding(Output, (options, value) => { options.DafnyPrintCompiledFile = value?.FullName; });

    DafnyOptions.RegisterLegacyBinding(Verbose, (o, v) => o.Verbose = v);
    DafnyOptions.RegisterLegacyBinding(DisableNonLinearArithmetic, (o, v) => o.DisableNLarith = v);
    DafnyOptions.RegisterLegacyBinding(AllowDeprecation, (o, v) => o.DeprecationNoise = v ? 0 : 1);

    DafnyOptions.RegisterLegacyBinding(SpillTranslation, (o, f) => o.SpillTargetCode = f ? 1U : 0U);

    DafnyOptions.RegisterLegacyBinding(EnforceDeterminism, (options, value) => {
      options.ForbidNondeterminism = value;
      if (!options.Get(RelaxDefiniteAssignment)) {
        options.DefiniteAssignmentLevel = 4;
      }
    });
    RelaxDefiniteAssignment.AddValidator(optionResult => {
      var enforceDeterminismResult = optionResult.FindResultFor(EnforceDeterminism);
      if (enforceDeterminismResult is not null && enforceDeterminismResult.GetValueOrDefault<bool>()) {
        optionResult.ErrorMessage =
          $"The option {RelaxDefiniteAssignment.Name} can not be used in conjunction with {EnforceDeterminism.Name}.";
      }
    });
    DafnyOptions.RegisterLegacyBinding(RelaxDefiniteAssignment,
      (options, value) => {
        if (!options.Get(EnforceDeterminism)) {
          options.DefiniteAssignmentLevel = value ? 1 : 4;
        }
      });

    DafnyOptions.RegisterLegacyBinding(ExtractCounterexample, (options, value) => {
      options.ExtractCounterexample = value;
      options.EnhancedErrorMessages = 1;
    });

    DafnyOptions.RegisterLegacyBinding(ShowProofObligationExpressions, (options, value) => {
      options.ShowProofObligationExpressions = value;
    });

    DafnyOptions.RegisterLegacyBinding(RawPointers, (options, value) => {
      if (value && options.Get(CommonOptionBag.Target) != "rs") {
        Console.Error.WriteLine("Error:  --raw-pointers can only be used with --target:rs or -t:rs");
        System.Environment.Exit(1);
      }
    });

    OptionRegistry.RegisterGlobalOption(UnicodeCharacters, OptionCompatibility.CheckOptionMatches);
    OptionRegistry.RegisterGlobalOption(EnforceDeterminism, OptionCompatibility.CheckOptionLocalImpliesLibrary);
    OptionRegistry.RegisterGlobalOption(RelaxDefiniteAssignment, OptionCompatibility.OptionLibraryImpliesLocalError);
    OptionRegistry.RegisterGlobalOption(AllowAxioms, OptionCompatibility.OptionLibraryImpliesLocalError);
    OptionRegistry.RegisterGlobalOption(InheritedTraitAxioms, OptionCompatibility.OptionLibraryImpliesLocalError);
    OptionRegistry.RegisterGlobalOption(RefinementExtends, OptionCompatibility.OptionLibraryImpliesLocalError);
    OptionRegistry.RegisterGlobalOption(AllowWarnings, OptionCompatibility.OptionLibraryImpliesLocalWarning);
    OptionRegistry.RegisterGlobalOption(AllowDeprecation, OptionCompatibility.OptionLibraryImpliesLocalWarning);
    OptionRegistry.RegisterGlobalOption(WarnShadowing, OptionCompatibility.OptionLibraryImpliesLocalWarning);
    OptionRegistry.RegisterGlobalOption(UseStandardLibraries, OptionCompatibility.OptionLibraryImpliesLocalError);
    OptionRegistry.RegisterGlobalOption(Referrers, OptionCompatibility.CheckOptionMatches);
    // The opt-out weakens the local checks. A legacy consumer may use an ordinary library
    // from an older/default build; complete certificates are separately refused under the opt-out.
    // The checked consumer still refuses a library explicitly built under the legacy opt-out.
    OptionRegistry.RegisterGlobalOption(LegacyNoModularTermination, OptionCompatibility.OptionLibraryImpliesLocalError);
    OptionRegistry.RegisterOption(TranslateStandardLibrary, OptionScope.Cli);
    OptionRegistry.RegisterOption(WarnAsErrors, OptionScope.Cli);
    OptionRegistry.RegisterOption(ProgressOption, OptionScope.Cli);
    OptionRegistry.RegisterOption(LogLocation, OptionScope.Cli);
    VerificationCache.AddAlias("--cache-dir");
    OptionRegistry.RegisterOption(VerificationCache, OptionScope.Cli);
    OptionRegistry.RegisterOption(ReleaseCacheRecordings, OptionScope.Cli);
    VerificationCacheSolverDigest.AddValidator(result => {
      if (result.GetValueOrDefault<IList<string>>()?.FirstOrDefault(digest => !Caching.CacheDigest.IsSolverDigest(digest)) is { } bad) {
        result.ErrorMessage = $"--verification-cache-solver-digest must be a SHA-256 digest of 64 hexadecimal digits, not '{bad}'.";
      }
    });
    OptionRegistry.RegisterOption(VerificationCacheSolverDigest, OptionScope.Cli);
    CachePartition.AddValidator(result => {
      if (result.Tokens.Count != 0 && !Caching.ArtifactStore.IsValidName(result.GetValueOrDefault<string>())) {
        result.ErrorMessage = "--cache-partition must be 1 to 100 letters, digits, '-', '_' or '.', not starting with '.'.";
      }
    });
    foreach (var limit in new[] { CachePartitionBudget, CacheSizeCap, CacheOrphanDays }) {
      limit.AddValidator(result => {
        if (result.Tokens.Count != 0 && result.GetValueOrDefault<int>() < 1) { result.ErrorMessage = limit.Name + " must be a positive integer."; }
      });
    }
    OptionRegistry.RegisterOption(CachePartition, OptionScope.Cli);
    OptionRegistry.RegisterOption(CachePartitionBudget, OptionScope.Cli);
    OptionRegistry.RegisterOption(CacheSizeCap, OptionScope.Cli);
    OptionRegistry.RegisterOption(CacheOrphanDays, OptionScope.Cli);
    OptionRegistry.RegisterOption(ResolutionCache, OptionScope.Cli);
    OptionRegistry.RegisterOption(ResolutionCacheCheck, OptionScope.Cli);
    ResolutionThreads.AddValidator(result => {
      if (result.Tokens.Count != 0 && result.GetValueOrDefault<int>() < 1) {
        result.ErrorMessage = "--resolution-threads must be a positive integer.";
      }
    });
    OptionRegistry.RegisterOption(ResolutionThreads, OptionScope.Cli);
    OptionRegistry.RegisterOption(TranslationCache, OptionScope.Cli);
    OptionRegistry.RegisterOption(TranslationGlobalInputs, OptionScope.Cli);
    OptionRegistry.RegisterOption(OptimizeTranslationCopy, OptionScope.Cli);
    OptionRegistry.RegisterOption(InPlaceTranslation, OptionScope.Cli);
    OptionRegistry.RegisterOption(PruneUnreachableDeclarations, OptionScope.Cli);
    OptionRegistry.RegisterOption(PersistentTranslation, OptionScope.Cli);
    OptionRegistry.RegisterOption(PersistentTranslationAudit, OptionScope.Cli);
    OptionRegistry.RegisterOption(PersistentIdeReports, OptionScope.Cli);
    OptionRegistry.RegisterOption(PersistentCounterexamples, OptionScope.Cli);
    TranslationWorkers.AddValidator(result => {
      if (result.Tokens.Count != 0 && result.GetValueOrDefault<int>() < 1) {
        result.ErrorMessage = "--translation-workers must be a positive integer.";
      }
    });
    OptionRegistry.RegisterOption(TranslationWorkers, OptionScope.Cli);
    OptionRegistry.RegisterOption(TranslationWorkersStress, OptionScope.Cli);
    OptionRegistry.RegisterOption(ReadyModuleVerification, OptionScope.Cli);
    OptionRegistry.RegisterOption(PipelineProfile, OptionScope.Cli);
    OptionRegistry.RegisterOption(PipelineProfileHeap, OptionScope.Cli);
    OptionRegistry.RegisterOption(PipelineProfileGcEvents, OptionScope.Cli);
    OptionRegistry.RegisterOption(PipelineProfileHold, OptionScope.Cli);
    OptionRegistry.RegisterOption(LogLevelOption, OptionScope.Cli);
    OptionRegistry.RegisterOption(ManualTriggerOption, OptionScope.Module);
    OptionRegistry.RegisterOption(UserDefinedOperators, OptionScope.Cli);
    OptionRegistry.RegisterOption(AdditionalAxioms, OptionScope.Cli);
    OptionRegistry.RegisterGlobalOption(IntegerBitwise,
      (reporter, origin, prefix, option, localValue, libraryValue) =>
        OptionCompatibility.OptionLibraryImpliesLocalError(reporter, origin, prefix, option, localValue, libraryValue ?? false));
    OptionRegistry.RegisterOption(MapComprehensionDomainTriggers, OptionScope.Cli);
    OptionRegistry.RegisterOption(SetComprehensionEmptiness, OptionScope.Cli);
    OptionRegistry.RegisterOption(FunctionCollectionResults, OptionScope.Cli);
    OptionRegistry.RegisterOption(HeapFreeLambdaFacts, OptionScope.Cli);
    OptionRegistry.RegisterOption(FunctionExtensionalityAxiom, OptionScope.Cli);
    OptionRegistry.RegisterOption(InlinedBodyCallPermissions, OptionScope.Cli);
    OptionRegistry.RegisterOption(DetectWitnessMatchingLoops, OptionScope.Cli);
    OptionRegistry.RegisterOption(IteratorBodyTriggers, OptionScope.Cli);
    OptionRegistry.RegisterOption(StatementExpressionConclusions, OptionScope.Cli);
    OptionRegistry.RegisterOption(QuantifiedCheckCallFacts, OptionScope.Cli);
    OptionRegistry.RegisterOption(TraitRankDecreases, OptionScope.Cli);
    OptionRegistry.RegisterOption(ShowHints, OptionScope.Cli);
    OptionRegistry.RegisterOption(Libraries, OptionScope.Module);
    OptionRegistry.RegisterOption(Output, OptionScope.Cli);
    OptionRegistry.RegisterOption(ProjectOutput, OptionScope.Cli);
    OptionRegistry.RegisterOption(PluginOption, OptionScope.Cli);
    OptionRegistry.RegisterOption(Prelude, OptionScope.Cli);
    OptionRegistry.RegisterOption(Target, OptionScope.Cli);
    OptionRegistry.RegisterOption(Verbose, OptionScope.Cli);
    OptionRegistry.RegisterOption(JsonOutput, OptionScope.Cli);
    OptionRegistry.RegisterOption(JsonDiagnostics, OptionScope.Cli);
    OptionRegistry.RegisterOption(QuantifierSyntax, OptionScope.Module);
    OptionRegistry.RegisterOption(CsReplacementTypes, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyCsDatatypeEquality, OptionScope.Cli);
    OptionRegistry.RegisterOption(PythonReorderReplacements, OptionScope.Cli);
    OptionRegistry.RegisterOption(SpillTranslation, OptionScope.Cli);
    OptionRegistry.RegisterOption(StdIn, OptionScope.Cli);
    OptionRegistry.RegisterOption(TestAssumptions, OptionScope.Cli);
    OptionRegistry.RegisterOption(ManualLemmaInduction, OptionScope.Module);
    OptionRegistry.RegisterOption(TypeInferenceDebug, OptionScope.Cli);
    OptionRegistry.RegisterOption(GeneralTraits, OptionScope.Cli);
    OptionRegistry.RegisterOption(GeneralNewtypes, OptionScope.Cli);
    // A library built with --member-invariants may declare invariants, so a program that uses it needs the
    // option too.  The manifest records the option only when it is on (see DooFile.ManifestData), so a
    // library built without it is unchanged and may be used either way.
    OptionRegistry.RegisterGlobalOption(MemberInvariants,
      (reporter, origin, prefix, option, localValue, libraryValue) =>
        OptionCompatibility.OptionLibraryImpliesLocalError(reporter, origin, prefix, option, localValue, libraryValue ?? false));
    // A library built with --recursive-modules may contain a recursive module group, so a program that uses
    // it needs the option too.  Like --member-invariants, the manifest records it only when it is on.
    OptionRegistry.RegisterGlobalOption(RecursiveModules,
      (reporter, origin, prefix, option, localValue, libraryValue) =>
        OptionCompatibility.OptionLibraryImpliesLocalError(reporter, origin, prefix, option, localValue, libraryValue ?? false));
    OptionRegistry.RegisterGlobalOption(ExtendedNewtypeBases,
      (reporter, origin, prefix, option, localValue, libraryValue) =>
        OptionCompatibility.OptionLibraryImpliesLocalError(reporter, origin, prefix, option, localValue, libraryValue ?? false));
    OptionRegistry.RegisterOption(TypeSystemRefresh, OptionScope.Cli);
    OptionRegistry.RegisterOption(BitvectorMapKeys, OptionScope.Cli);
    OptionRegistry.RegisterOption(ContextualLambdaDomains, OptionScope.Cli);
    OptionRegistry.RegisterOption(ContextualQuantifierDomains, OptionScope.Cli);
    OptionRegistry.RegisterOption(ConservativeMatchInference, OptionScope.Cli);
    OptionRegistry.RegisterOption(DatatypeSubsetConversions, OptionScope.Cli);
    OptionRegistry.RegisterOption(AncestorQualifiedModuleIds, OptionScope.Cli);
    OptionRegistry.RegisterOption(SynonymRefinesAbstractType, OptionScope.Cli);
    OptionRegistry.RegisterOption(RefinementRenaming, OptionScope.Cli);
    // A library that uses copying imports is parsed with the option on, and its user must opt in as well.
    OptionRegistry.RegisterGlobalOption(CopyImports,
      (reporter, origin, prefix, option, localValue, libraryValue) =>
        OptionCompatibility.OptionLibraryImpliesLocalError(reporter, origin, prefix, option, localValue, libraryValue ?? false));
    OptionRegistry.RegisterOption(DecreasesOrders, OptionScope.Cli);
    // A library is resolved again by its client, with the client's value of the option. So a client of a library
    // that binds the results of a lemma needs the option as well, and without it gets the library's bindings rejected.
    OptionRegistry.RegisterOption(LemmaBindings, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyDecreasesOrder, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyReadingFunctionsInDatatypes, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyNoncanonicalMapPayloads, OptionScope.Cli);
    DafnyOptions.RegisterLegacyBinding(LegacyNoncanonicalMapPayloads,
      (options, value) => options.LegacyNoncanonicalMapPayloads = value);

    OptionRegistry.RegisterOption(LegacyUnguardedChar, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyAutoGeneratedAttributes, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyFirstPhaseConstReads, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyAllocatedInLambdas, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyForallCallConclusions, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyObjectSubsetTypes, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyOldStateDomains, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyElidedOverrideChecks, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyNewtypeOverrideChecks, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyInferredNewtypeBaseConversions, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyBoxedNewtypeObligations, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyNewtypeTraitBoxes, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacySkeletonModifyingCalls, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyInheritedConstructorFields, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyCalcWellformedness, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyDefiniteAssignmentAfterNew, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyPostconditionSelfCalls, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyMethodReadsChecks, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyOpaqueBlockFrames, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyOpaqueBlockAssignment, OptionScope.Cli);
    OptionRegistry.RegisterOption(OpaqueBlockContracts, OptionScope.Cli);
    OptionRegistry.RegisterOption(RejectHideRevealArguments, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyYieldFrames, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyIteratorBodyChecks, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedConstProofs, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyGhostRefinedConstant, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyTypeArgumentChecks, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedNewtypeResults, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyDefaultValues, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyFunctionStoreLocations, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyEarlyYieldParameterCheck, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyReplacementCycles, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyGenericFunctionStores, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyInheritedTerminationChecks, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyMemberInvariantDependence, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedMemberInvariantProofs, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyLambdaReadsSubstitution, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedMultisetIndex, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedNewtypeMultiplicity, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedTypeVariance, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedImportBinding, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedReplacementContracts, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedRefinedAutoReq, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedIteratorPostconditions, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyStoredFunctionCallbacks, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedFunctionStores, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedGhostTargets, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyAssumedInhabitants, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyCircularInhabitants, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUnguardedNullaryCanCall, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacySuchThatAllocation, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyWildcardReads, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyRewrittenQuantifierCanCalls, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyTypeArgumentDependencies, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedDeclaredWitnesses, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyInheritedNameCapture, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyDroppedInheritedStatements, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyLostRefinedLabels, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyLabelScope, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyLabelState, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyOldInNewHeap, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyIteratorEnsuresState, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyFinishedIteratorValidity, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyIteratorNewSet, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyTotalFunctionValues, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyOpaqueDecreasesTo, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyRefinementState, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedTypeArguments, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyResolverChecks, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyAutocontracts, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUncheckedDuplicateLhs, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyStatementSubstitution, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyRefinedLocalTypes, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyRefinedAssignOrReturn, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyRefinedVariableAssignment, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyUnverifiedRefiningIterators, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyRecursiveModuleInvariants, OptionScope.Cli);
    OptionRegistry.RegisterOption(UncheckedInvariantExtension, OptionScope.Cli);
    OptionRegistry.RegisterOption(ModularTermination, OptionScope.Cli);
    OptionRegistry.RegisterOption(ModularTerminationTrust, OptionScope.Cli);
    OptionRegistry.RegisterOption(ModularTerminationRuntimeTrust, OptionScope.Cli);
    OptionRegistry.RegisterOption(WarnUncheckedTermination, OptionScope.Cli);
    OptionRegistry.RegisterOption(LegacyNoUncheckedTerminationWarning, OptionScope.Cli);
    OptionRegistry.RegisterOption(InvariantConstructorInference, OptionScope.Cli);
    OptionRegistry.RegisterOption(VerificationLogFormat, OptionScope.Cli);
    OptionRegistry.RegisterOption(VerifyIncludedFiles, OptionScope.Cli);
    OptionRegistry.RegisterOption(DisableNonLinearArithmetic, OptionScope.Module);
    OptionRegistry.RegisterOption(NewTypeInferenceDebug, OptionScope.Cli);
    OptionRegistry.RegisterOption(UseBaseFileName, OptionScope.Cli);
    OptionRegistry.RegisterOption(EmitUncompilableCode, OptionScope.Cli);
    OptionRegistry.RegisterOption(RawPointers, OptionScope.Cli);
    OptionRegistry.RegisterOption(WarnMissingConstructorParenthesis, OptionScope.Module);
    OptionRegistry.RegisterOption(IncludeRuntimeOption, OptionScope.Cli);
    OptionRegistry.RegisterOption(InternalIncludeRuntimeOptionForExecution, OptionScope.Cli);
    OptionRegistry.RegisterOption(WarnContradictoryAssumptions, OptionScope.Module);
    OptionRegistry.RegisterOption(WarnRedundantAssumptions, OptionScope.Module);
    OptionRegistry.RegisterOption(SuggestProofRefactoring, OptionScope.Module);
    OptionRegistry.RegisterOption(AnalyzeProofs, OptionScope.Module);
    OptionRegistry.RegisterOption(VerificationCoverageReport, OptionScope.Cli);
    OptionRegistry.RegisterOption(NoTimeStampForCoverageReport, OptionScope.Cli);
    OptionRegistry.RegisterOption(DefaultFunctionOpacity, OptionScope.Module);
    OptionRegistry.RegisterOption(ConsistentObligationChecks, OptionScope.Cli);
    OptionRegistry.RegisterOption(OptimizeErasableDatatypeWrapper, OptionScope.Cli); // TODO needs translation record registration
    OptionRegistry.RegisterOption(AddCompileSuffix, OptionScope.Cli);  // TODO needs translation record registration
    OptionRegistry.RegisterOption(SystemModule, OptionScope.Cli);
    OptionRegistry.RegisterOption(ExecutionCoverageReport, OptionScope.Cli);
    OptionRegistry.RegisterOption(ExtractCounterexample, OptionScope.Cli);
    OptionRegistry.RegisterOption(ShowProofObligationExpressions, OptionScope.Cli);
    OptionRegistry.RegisterOption(InputType, OptionScope.Cli);
    OptionRegistry.RegisterOption(PrintDiagnosticsRanges, OptionScope.Cli);
    OptionRegistry.RegisterOption(WaitForDebugger, OptionScope.Cli);
    OptionRegistry.RegisterOption(IgnoreIndentation, OptionScope.Cli);
    OptionRegistry.RegisterOption(CheckSourceLocationConsistency, OptionScope.Cli);
  }
}

