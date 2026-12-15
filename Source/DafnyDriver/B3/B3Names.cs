#nullable enable
using System.Text;

namespace DafnyB3.Backend;

/// <summary>
/// The canonical B3 names of the lowering: a deterministic, injective map from Boogie symbols to B3
/// identifiers, and a reserved family for the names the lowering generates.
///
/// A B3 identifier starts with a letter or <c>%</c>, and continues with letters, digits and <c>_$.</c>
/// (and <c>%</c>). B3 itself derives names from the ones it is given: <c>f..p</c> and <c>f..tag</c>
/// for a function's inverses and tag, and <c>x%n</c> and <c>x%old</c> for incarnations. Every name made
/// here is <c>K.e</c>: a one-letter kind <c>K</c>, a dot, and <c>e</c>, which contains neither a dot
/// nor <c>%</c>. So no two kinds share a name, no name made here is a B3 keyword or an SMT reserved
/// word (none of those contains a dot), and none is a name B3 derives (those contain <c>..</c> or
/// <c>%</c>).
///
/// <c>e</c> is the Boogie name with every character other than an ASCII letter, digit or underscore
/// written as <c>$</c> and four hexadecimal digits of its UTF-16 code unit; <c>$</c> itself is
/// written <c>$0024</c>. Each escape has a fixed width and starts with the only character that is
/// never kept, so the encoding is injective, and so is the whole map within a kind. Boogie names are
/// unique within their kind (types, global symbols, the variables of one implementation), so distinct
/// symbols get distinct names.
/// </summary>
public static class B3Names {
  /// <summary>A Boogie type constructor of arity zero.</summary>
  public static string Type(string name) => "T." + Encode(name);

  /// <summary>A Boogie function.</summary>
  public static string Function(string name) => "F." + Encode(name);

  /// <summary>A Boogie constant, lowered as a function without arguments.</summary>
  public static string Constant(string name) => "C." + Encode(name);

  /// <summary>A variable of the implementation: an in-parameter, an out-parameter or a local.</summary>
  public static string Variable(string name) => "V." + Encode(name);

  /// <summary>
  /// A name the lowering generates, not taken from the Boogie program: a bound variable, a temporary,
  /// a formal of a lowered function, and the like. <paramref name="kind"/> is a short lower-case word.
  /// </summary>
  public static string Generated(string kind, int index) => $"G.{kind}{index}";

  public static string Encode(string name) {
    var result = new StringBuilder(name.Length);
    foreach (var c in name) {
      if (char.IsAsciiLetterOrDigit(c) || c == '_') {
        result.Append(c);
      } else {
        result.Append('$').Append(((int)c).ToString("x4"));
      }
    }
    return result.ToString();
  }
}
