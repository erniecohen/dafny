using Xunit;

namespace Microsoft.Dafny.Test;

/// <summary>
/// Reading the current directory can fail with "Interrupted system call" when a signal arrives. That read is repeated.
/// </summary>
public class InterruptedReadTests {
  private static IOException Interrupted() => new("Interrupted system call", 4);

  [Fact]
  public void AnInterruptedReadIsRepeated() {
    var reads = 0;
    var result = TokenExtensions.RetryWhenInterrupted(() => ++reads < 3 ? throw Interrupted() : "directory");
    Assert.Equal("directory", result);
    Assert.Equal(3, reads);
  }

  [Fact]
  public void AReadThatIsAlwaysInterruptedFails() {
    var reads = 0;
    var exception = Assert.Throws<IOException>(() => TokenExtensions.RetryWhenInterrupted<string>(() => {
      reads++;
      throw Interrupted();
    }));
    Assert.Equal("Interrupted system call", exception.Message);
    Assert.Equal(10, reads);
  }

  [Fact]
  public void AnyOtherFailureIsNotRepeated() {
    var reads = 0;
    Assert.Throws<DirectoryNotFoundException>(() => TokenExtensions.RetryWhenInterrupted<string>(() => {
      reads++;
      throw new DirectoryNotFoundException();
    }));
    Assert.Throws<IOException>(() => TokenExtensions.RetryWhenInterrupted<string>(() => {
      reads++;
      throw new IOException("Input/output error", 5);
    }));
    Assert.Equal(2, reads);
  }
}
