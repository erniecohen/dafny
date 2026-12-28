using Microsoft.Dafny;

namespace DafnyCore.Test;

public class Z3ExecutablePathTest {

  /// <summary>
  /// Commands such as build and run have no project unless one is given or found.
  /// </summary>
  [Fact]
  public void AMissingZ3IsReportedWhenThereIsNoProject() {
    var options = DafnyOptions.Default;
    Assert.Null(options.DafnyProject);
    var reporter = new BatchErrorReporter(options);
    var noDirectory = Path.Combine(Path.GetTempPath(), Path.GetRandomFileName());

    Assert.Null(options.SetZ3ExecutablePath(reporter, Token.Cli, noDirectory, noDirectory));

    var error = Assert.Single(reporter.AllMessages);
    Assert.Equal(ErrorLevel.Error, error.Level);
    Assert.StartsWith("Z3 is not found.", error.Message);
    Assert.Same(Token.Cli, error.Range.StartToken);
  }
}
