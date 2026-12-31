using System.CommandLine;
using DafnyCore;
using Microsoft.Dafny;

namespace DafnyDriver.Test;

/// <summary>
/// The record of a library built under --modular-termination lists the options that can change what its
/// verification proved, and a client must use the same values
/// (https://github.com/erniecohen/dafny/issues/956). Every option is either in
/// ModularTerminationRecords.SemanticOptionList, or in the table below under the reason why it isn't. A new
/// option needs that decision: if its value can turn an obligation that fails into one that passes, or can
/// change which axioms are used, add it to SemanticOptionList.
/// </summary>
public class ModularTerminationOptionDecisionTest {
  private static readonly (string Reason, string Options)[] NotRecorded = [
    ("a build with it, or a client, is refused by ModularTerminationRecords.UnsupportedConfiguration",
      "plugin prelude solver-plugin"),
    ("the record identifies the solver by the hash of its binary",
      "solver-path"),
    ("the record has a field of its own for it, or the option is what asks for the record",
      "modular-termination modular-termination-runtime-trust modular-termination-trust"),
    ("a library built with it is refused by the ordinary check of the options in its manifest, unless the client has it too",
      "extended-newtype-bases integer-bitwise legacy-no-modular-termination standard-libraries"),
    ("no record is written if something wasn't verified, whatever the reason",
      "dont-verify-dependencies filter-position filter-position-batch filter-symbol hidden-no-verify no-verify verify-included-files"),
    ("no record is written with the B3 backend, and it accepts none",
      "b3-join-threshold b3-solver b3-worker legacy-b3-axiom-selection legacy-b3-check-visibility verification-backend"),
    ("it bounds, splits or orders the search for a proof, and a proof found with one value is one with every value",
      "arithmetic-solver cores error-limit isolate-assertions resource-limit verification-time-limit"),
    ("it only selects how the --boogie arguments of a library are compared, and a record allows none",
      "legacy-boogie-library-check"),
    ("it only reports, or turns a warning on or off; the assumptions of a library are read from its program",
      "allow-deprecation analyze-proofs bprint check-source-location-consistency compare-report extract-counterexample " +
      "json-diagnostics json-output legacy-no-unchecked-termination-warning log-format log-level log-location " +
      "no-timestamp-for-coverage-report notify-ghostness notify-line-verification-status performance-stats " +
      "pipeline-profile pipeline-profile-gc-events pipeline-profile-heap pipeline-profile-hold pprint print print-bpl " +
      "print-mode print-ranges progress report-file report-format rprint show-hints show-proof-obligation-expressions " +
      "show-snippets solver-log solver-option-help sprint suggest-proof-refactoring type-inference-trace " +
      "type-system-debug use-basename-for-filename verbose verification-coverage-report wait-for-debugger warn-as-errors " +
      "warn-contradictory-assumptions warn-missing-constructor-parentheses warn-redundant-assumptions warn-shadowing " +
      "warn-unchecked-termination"),
    ("it changes how results are computed, scheduled or reused, and must not change them",
      "batch-gc cache-orphan-days cache-partition cache-partition-budget cache-size-cap in-place-translation " +
      "optimize-translation-copy persistent-counterexamples persistent-ide-reports persistent-translation " +
      "persistent-translation-audit prune-unreachable-declarations ready-module-verification release-cache-recordings " +
      "release-verified-modules resolution-cache resolution-cache-check resolution-threads server-gc-memory " +
      "translation-cache translation-global-inputs translation-workers translation-workers-stress verification-cache " +
      "verification-cache-solver-digest verification-module-window verification-module-window-memory"),
    ("it only changes compiled code, which a library doesn't contain",
      "compile-suffix cs-replacement-types emit-uncompilable-code go-module-name include-runtime include-test-runner " +
      "legacy-cs-datatype-equality legacy-data-constructors legacy-module-names main-method " +
      "optimize-erasable-datatype-wrapper outer-module python-module-name python-reorder-replacements rust-module-name " +
      "rust-sync spill-translation system-module target translate-standard-library translation-record " +
      "translation-record-output"),
    ("it selects the input or the output, and the record has the hash of the program",
      "build find-project ignore-indentation input input-format javadoclike-docstring-plugin library output " +
      "project-output stdin"),
    ("it belongs to a command that builds no library and doesn't verify one's client, or to the language server",
      "cache-verification check coverage-report expected-coverage-report file-name force-prune help help-internal " +
      "ignore-warnings length-limit loop-unroll methods-to-test migrate-signature-and-completion-table modify-time " +
      "mutations only-label program-name project-file-cache-expiry random-seed tag update-throttling use-caching " +
      "verify-on version worst-amount")
  ];

  private static IEnumerable<Command> Commands(Command command) =>
    new[] { command }.Concat(command.Subcommands.SelectMany(Commands));

  private static string[] Undecided(IEnumerable<string> options) => options
    .Except(ModularTerminationRecords.SemanticOptionList.Select(o => o.Name))
    .Except(NotRecorded.SelectMany(row => row.Options.Split(' '))).ToArray();

  [Fact]
  public void EveryOptionIsRecordedOrHasAReasonNotToBe() {
    var options = Commands(DafnyNewCli.RootCommand).SelectMany(c => c.Options).Select(o => o.Name).Distinct().ToArray();
    Assert.Empty(Undecided(options));

    var recorded = ModularTerminationRecords.SemanticOptionList.Select(o => o.Name).ToArray();
    var decided = recorded.Concat(NotRecorded.SelectMany(row => row.Options.Split(' '))).ToArray();
    Assert.Equal(decided.Distinct(), decided);
    Assert.Empty(decided.Except(options));
  }

  [Fact]
  public void AnUndecidedOptionIsReported() {
    Assert.Equal(["legacy-new-rule"], Undecided(["cores", "legacy-new-rule", "legacy-default-values"]));
  }

  [Theory]
  [InlineData("legacy-boxed-newtype-obligations")]
  [InlineData("legacy-unchecked-member-invariant-proofs")]
  [InlineData("legacy-member-invariant-dependence")]
  [InlineData("legacy-recursive-module-invariants")]
  [InlineData("legacy-allow-unsound-bv-solver")]
  [InlineData("bootstrapping")]
  public void TheRecordHasTheValueOfAnOptionThatWeakensProofs(string name) {
    var option = Assert.IsType<Option<bool>>(ModularTerminationRecords.SemanticOptionList.Single(o => o.Name == name));
    var options = DafnyOptions.CreateUsingOldParser(TextWriter.Null);
    var original = ModularTerminationRecords.SemanticOptions(options);
    Assert.Equal("false", original[name]);
    options.Set(option, true);
    var changed = ModularTerminationRecords.SemanticOptions(options);
    Assert.Equal("true", changed[name]);
    Assert.NotEqual(ModularTerminationRecords.SemanticOptionsSha256(original),
      ModularTerminationRecords.SemanticOptionsSha256(changed));
  }

  [Fact]
  public void SolverOptionsAreRecordedAndSolverPluginsRefused() {
    var options = DafnyOptions.CreateUsingOldParser(TextWriter.Null);
    Assert.Null(ModularTerminationRecords.UnsupportedConfiguration(options));
    options.Set(BoogieOptionBag.SolverOption, ["O:smt.case_split=1"]);
    Assert.Equal("O:smt.case_split=1", ModularTerminationRecords.SemanticOptions(options)["solver-option"]);
    Assert.Null(ModularTerminationRecords.UnsupportedConfiguration(options));
    options.Options.OptionArguments[BoogieOptionBag.SolverPlugin] = "plugin.dll";
    Assert.Contains("--solver-plugin", ModularTerminationRecords.UnsupportedConfiguration(options));
  }
}
