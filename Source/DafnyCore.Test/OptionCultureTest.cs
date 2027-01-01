using System.CommandLine;
using System.Globalization;
using Microsoft.Dafny;

namespace DafnyCore.Test;

// Numbers in options and attributes mean the same in every locale.
public class OptionCultureTest {
  private static T Under<T>(Action<NumberFormatInfo> change, Func<T> action) {
    var saved = CultureInfo.CurrentCulture;
    // A changed copy of the invariant culture does not depend on the locale data of the machine.
    var culture = (CultureInfo)CultureInfo.InvariantCulture.Clone();
    change(culture.NumberFormat);
    CultureInfo.CurrentCulture = culture;
    try {
      return action();
    } finally {
      CultureInfo.CurrentCulture = saved;
    }
  }

  // As in Arabic, Hebrew and Persian locales, whose plus sign carries a directional mark.
  private static void MarkedPlus(NumberFormatInfo format) => format.PositiveSign = "\u061C+";

  // As in German locales.
  private static void DecimalComma(NumberFormatInfo format) {
    format.NumberDecimalSeparator = ",";
    format.NumberGroupSeparator = ".";
  }

  [Theory]
  [InlineData("1e+6", true, 1000000U)]
  [InlineData("1e6", true, 1000000U)]
  [InlineData("250", true, 250U)]
  [InlineData("many", false, 0U)]
  public void ResourceCount(string text, bool valid, uint expected) {
    var (parsed, count) = Under(MarkedPlus, () => (DafnyOptions.TryParseResourceCount(text, out var result), result));
    Assert.Equal(valid, parsed);
    Assert.Equal(expected, count);
  }

  [Theory]
  [InlineData("50.0%")]
  [InlineData("50%")]
  public void PercentageOfCores(string text) {
    var command = new Command("test") { BoogieOptionBag.Cores };
    var cores = Under(DecimalComma, () => command.Parse("--cores", text).GetValueForOption(BoogieOptionBag.Cores));
    Assert.Equal(Math.Max(1U, (uint)(0.5 * Environment.ProcessorCount)), cores);
  }
}
