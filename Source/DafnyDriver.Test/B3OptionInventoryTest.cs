using System.CommandLine;
using System.Text.RegularExpressions;
using DafnyB3.Backend;
using Microsoft.Dafny;
using Microsoft.Dafny.LanguageServer;
using Microsoft.Dafny.LanguageServer.Workspace;
using Xunit;

namespace DafnyDriver.Test;

/// <summary>
/// The inventory of docs/dev/b3/options.md is complete and matches the gate (issue 126). Every option of every command
/// that selects a verification backend has exactly one disposition under B3, so an option added later cannot be
/// accepted and ignored with B3 unnoticed. The options the inventory rejects outright are the ones the gate rejects.
/// </summary>
public class B3OptionInventoryTest {
  private sealed record Row(string Current, IReadOnlyList<string> Options);

  private static IReadOnlyList<Row> Inventory() {
    var root = new DirectoryInfo(AppContext.BaseDirectory);
    const string relativePath = "docs/dev/b3/options.md";
    while (root != null && !File.Exists(Path.Combine(root.FullName, relativePath))) { root = root.Parent; }
    Assert.NotNull(root);
    var rows = new List<Row>();
    foreach (var line in File.ReadAllLines(Path.Combine(root!.FullName, relativePath))) {
      // A row: | commands | PR 729 | current | options |. The header and the separator name no option.
      var cells = line.Split(" | ");
      if (!line.StartsWith("| ") || cells.Length != 4 || !cells[3].Contains("`--")) {
        continue;
      }
      // An alias is given in parentheses after its option's name.
      var options = Regex.Matches(Regex.Replace(cells[3], @"\([^)]*\)", ""), "`([^`]*)`").SelectMany(span => span.Groups[1].Value.Split(", "))
        .Where(name => name.StartsWith("--")).ToList();
      rows.Add(new Row(cells[2], options));
    }
    Assert.NotEmpty(rows);
    return rows;
  }

  private static IEnumerable<Command> Commands(Command command) =>
    new[] { command }.Concat(command.Subcommands.SelectMany(Commands));

  private static IEnumerable<Command> SelectingCommands() =>
    Commands(DafnyNewCli.RootCommand).Where(command => command.Options.Contains(B3Options.VerificationBackend) &&
                                                       command.Name is not ("measure-complexity" or "generate-tests" or "find-dead-code"));

  [Fact]
  public void EveryOptionOfACommandThatSelectsABackendHasOneDisposition() {
    var commands = SelectingCommands().Select(command => command.Name).ToHashSet();
    // Vacuity: the commands that verify with the selected backend are found, translate's targets among them.
    Assert.Superset(new HashSet<string> { "verify", "build", "run", "test", "server", "cs", "java", "py", "rs" }, commands);

    var listed = Inventory().SelectMany(row => row.Options).ToList();
    var duplicates = listed.GroupBy(name => name).Where(group => group.Count() > 1).Select(group => group.Key);
    Assert.Empty(duplicates);
    var exposed = SelectingCommands().SelectMany(command => command.Options).Select(option => $"--{option.Name}")
      .ToHashSet();
    Assert.Equal("", string.Join(" ", exposed.Except(listed).Order()));
    // The help options are the parser's own, not options of a command.
    var parserOptions = Inventory().Where(row => row.Current == "CLI information").SelectMany(row => row.Options);
    Assert.Equal("", string.Join(" ", listed.Except(exposed).Except(parserOptions).Order()));
  }

  [Fact]
  public void TheOptionsRejectedOutrightAreTheGatesNativeOnlyOptions() {
    var rejected = Inventory().Where(row => row.Current == "Rejected with B3").SelectMany(row => row.Options)
      .Order().ToList();
    var server = SelectingCommands().Single(command => command.Name == "server");
    Assert.Contains(LanguageServer.VerifySnapshots, server.Options);
    var gate = B3Options.NativeOnly.Append(LanguageServer.VerifySnapshots)
      .Select(option => $"--{option.Name}").Order().ToList();
    Assert.Equal(string.Join(" ", gate), string.Join(" ", rejected));
  }

  /// <summary>
  /// Every command that takes a project has a backend option or is known never to verify, so that a command added later
  /// has to be classified. Until then, it refuses a project that selects B3.
  /// </summary>
  [Fact]
  public async Task EveryCommandWithoutABackendOptionNeverVerifies() {
    // The documentation command reads a template, and takes no Dafny file, project or option.
    var commands = Commands(DafnyNewCli.RootCommand).Where(command => command.Subcommands.Count == 0 && command.Name != "documentation")
      .ToList();
    var without = commands.Where(command => !command.Options.Contains(B3Options.VerificationBackend)).ToList();
    Assert.Equal("audit doc extract format gc keep merge-coverage-reports release resolve status",
      string.Join(" ", without.Select(command => command.Name).Order(StringComparer.Ordinal)));
    Assert.All(without, command => Assert.Null(B3Options.ProjectSelectionConflict(command)));
    Assert.All(commands.Except(without), command => Assert.False(B3Options.NeverVerifies(command), command.Name));

    var directory = Directory.CreateTempSubdirectory("b3-command-");
    try {
      var project = Path.Combine(directory.FullName, "dfyconfig.toml");
      foreach (var backend in new[] { "b3", "boogie" }) {
        File.WriteAllText(project, $"[options]\nverification-backend = \"{backend}\"\n");
        var added = new Command("added-later");
        added.AddArgument(DafnyCommands.FilesArgument);
        var ran = false;
        DafnyNewCli.SetHandlerUsingDafnyOptionsContinuation(added, (_, _) => {
          ran = true;
          return Task.FromResult(0);
        });
        var output = new StringWriter();
        var exitCode = await added.InvokeAsync([project], new WritersConsole(TextReader.Null, output, output));
        Assert.Equal(backend == "boogie", ran);
        Assert.Equal(backend == "boogie" ? 0 : 1, exitCode);
        Assert.Equal(backend == "b3", output.ToString().Contains("dafny added-later does not support --verification-backend b3"));
      }
    } finally {
      directory.Delete(true);
    }
  }

  [Fact]
  public void SolverReuseIsInternalToTheLanguageServer() {
    // Reusing Boogie's engine across document versions is an internal experiment. The IDE gate
    // still rejects it if enabled programmatically, but neither the CLI nor project files expose it.
    var server = SelectingCommands().Single(command => command.Name == "server");
    var reuseSolvers = ProjectManager.ReuseSolvers;
    Assert.DoesNotContain(server.Options, option => option.Name == reuseSolvers.Name);
    Assert.DoesNotContain(LanguageServer.Options, option => option.Name == reuseSolvers.Name);

    var options = new DafnyOptions(TextReader.Null, TextWriter.Null, TextWriter.Null);
    options.Set(reuseSolvers, true);
    Assert.Contains($"--{reuseSolvers.Name}", IdeVerificationBackend.NativeOnlyServerOptions(options));
  }
}
