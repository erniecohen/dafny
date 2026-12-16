#nullable enable
using System.Collections.Generic;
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
/// escaped: the punctuation Boogie identifiers use (and the <c>&lt;,&gt;</c> of instance names) as
/// <c>$</c> and one letter from <c>g</c> to <c>z</c> (<c>.</c> is <c>$p</c>, <c>#</c> is <c>$h</c>,
/// <c>$</c> itself is <c>$s</c>), and any other character as <c>$</c> and four hexadecimal digits of its
/// UTF-16 code unit. An escape starts with the only character that is never kept, and its next character
/// says its width (a letter past <c>f</c>: one; a hexadecimal digit: four), so the encoding is injective,
/// and so is the whole map within a kind. Boogie names are
/// unique within their kind (types, global symbols, global variables, the variables of one implementation), so distinct
/// symbols get distinct names.
/// </summary>
public static class B3Names {
  /// <summary>A Boogie type constructor of arity zero.</summary>
  public static string Type(string name) => "T." + Encode(name);

  /// <summary>A Boogie function.</summary>
  public static string Function(string name) => "F." + Encode(name);

  /// <summary>
  /// An instance of a polymorphic Boogie function at the B3 sorts of its type arguments, in order. A Boogie
  /// name contains none of <c>&lt;,&gt;</c>, and a B3 sort name contains none of them either, so
  /// <c>f&lt;s1,...,sn&gt;</c> determines the function and the sorts, and the name is injective.
  /// </summary>
  public static string Instance(string name, IEnumerable<string> sorts) =>
    "I." + Encode($"{name}<{string.Join(",", sorts)}>");

  /// <summary>A Boogie constant, lowered as a function without arguments.</summary>
  public static string Constant(string name) => "C." + Encode(name);

  /// <summary>A variable of the implementation: an in-parameter, an out-parameter or a local.</summary>
  public static string Variable(string name) => "V." + Encode(name);

  /// <summary>A Boogie global variable, in its current state (P5).</summary>
  public static string Global(string name) => "S." + Encode(name);

  /// <summary>
  /// The value a Boogie global variable had on entry to the implementation, which <c>old</c> reads in the
  /// implementation's body and its postconditions (P5).
  /// </summary>
  public static string EntryOld(string name) => "O." + Encode(name);

  /// <summary>
  /// A name the lowering generates, not taken from the Boogie program: a bound variable, a temporary,
  /// a formal of a lowered function, and the like. <paramref name="kind"/> is a short lower-case word.
  /// </summary>
  public static string Generated(string kind, int index) => $"G.{kind}{index}";

  /// <summary>
  /// The one-letter escapes, for the punctuation of Boogie identifiers and of instance names. Every letter is
  /// past <c>f</c>, so it is never the first of four hexadecimal digits.
  /// </summary>
  private static readonly IReadOnlyDictionary<char, char> Short = new Dictionary<char, char> {
    ['.'] = 'p', ['#'] = 'h', ['$'] = 's', ['?'] = 'q', ['\''] = 'r', ['^'] = 'u', ['~'] = 'w', ['`'] = 'v',
    ['\\'] = 'k', ['<'] = 'l', ['>'] = 'g', [','] = 'm'
  };

  public static string Encode(string name) {
    var result = new StringBuilder(name.Length);
    foreach (var c in name) {
      if (char.IsAsciiLetterOrDigit(c) || c == '_') {
        result.Append(c);
      } else if (Short.TryGetValue(c, out var code)) {
        result.Append('$').Append(code);
      } else {
        result.Append('$').Append(((int)c).ToString("x4"));
      }
    }
    return result.ToString();
  }
}
