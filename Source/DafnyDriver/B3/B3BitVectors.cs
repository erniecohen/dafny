#nullable enable
using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Text.RegularExpressions;
using Microsoft.Boogie;
using Type = Microsoft.Boogie.Type;

namespace DafnyB3.Backend;

/// <summary>Typed interpretations of the bitvector expressions emitted by Dafny's Boogie translation.</summary>
internal static class B3BitVectors {
  public static string Sort(int width) => FormattableString.Invariant($"@bv{width}");

  /// <summary>Whether a B3 sort is a positive-width bitvector sort, as <see cref="Sort"/> spells it.</summary>
  public static bool IsSort(string sort) =>
    sort.StartsWith("@bv", StringComparison.Ordinal) && int.TryParse(sort.AsSpan(3), NumberStyles.None,
      CultureInfo.InvariantCulture, out var width) && width > 0 && Sort(width) == sort;

  public static int Width(Type? type) =>
    type != null && B3Lowering.Symbols.Expand(type) is { IsBv: true } bv ? bv.BvBits : 0;

  public static string? Literal(BvConst literal, Type? type) {
    var value = literal.Value.ToBigInteger;
    return literal.Bits > 0 && literal.Bits == Width(type) && value.Sign >= 0 && value.GetBitLength() <= literal.Bits
      ? FormattableString.Invariant($"@bv_literal[{literal.Bits}, {value}]()")
      : null;
  }

  public static string? Extract(int high, int low, int operandWidth, int resultWidth, string operand) =>
    0 <= low && low <= high && high < operandWidth && resultWidth == high - low + 1
      ? FormattableString.Invariant($"@extract[{high}, {low}]({operand})")
      : null;

  public static string? Concat(int highWidth, int lowWidth, int resultWidth, string high, string low) =>
    highWidth > 0 && lowWidth > 0 && (long)highWidth + lowWidth == resultWidth
      ? $"@concat({high}, {low})" : null;

  private static readonly Regex Indexed = new(
    @"\A\(_ (int2bv|extract) (0|[1-9][0-9]*)(?: (0|[1-9][0-9]*))?\)\z",
    RegexOptions.CultureInvariant);

  public static string? LowerBuiltin(Function function, QKeyValue attribute, NAryExpr application,
    IReadOnlyList<string?> arguments, Func<Type?, string?> actualSort, Func<string, string, string> bind, out string reason) {
    reason = $"the function {function.Name} has a malformed or unsupported bitvector builtin";
    if (function.TypeParameters.Count != 0 || function.Body != null ||
        attribute.Params is not [string builtin] || B3Attributes.Rejection(function.Attributes, attribute) != null ||
        function.InParams.Count != arguments.Count ||
        !function.InParams.Select(p => ConcreteSort(p.TypedIdent.Type)).SequenceEqual(application.Args.Select(a => actualSort(a.Type)))) {
      return null;
    }
    var result = function.OutParams[0].TypedIdent.Type;
    if (ConcreteSort(result) is not { } sort || sort != actualSort(application.Type)) {
      return null;
    }

    reason = $"the function {function.Name} has an unsupported signature for bitvector builtin {builtin}";
    var widths = function.InParams.Select(p => Width(p.TypedIdent.Type)).ToArray();
    var resultWidth = Width(result);
    var call = $"@{builtin}({string.Join(", ", arguments)})";
    switch (builtin) {
      case "bvnot":
        return widths is [> 0] && resultWidth == widths[0] ? call : null;
      case "bvand" or "bvor" or "bvxor" or "bvadd" or "bvsub" or "bvmul" or "bvudiv" or "bvurem" or "bvshl" or "bvlshr":
        return EqualWidths(widths) && resultWidth == widths[0] ? call : null;
      case "bvult" or "bvule" or "bvugt" or "bvuge":
        return EqualWidths(widths) && sort == "bool" ? call : null;
      case "concat":
        return widths.Length == 2 ? Concat(widths[0], widths[1], resultWidth, arguments[0]!, arguments[1]!) : null;
      case "bv2int":
        return widths is [> 0] && sort == "int" ? call : null;
      case "ext_rotate_left" or "ext_rotate_right":
        if (!EqualWidths(widths) || resultWidth != widths[0]) {
          return null;
        }
        if ((resultWidth & (resultWidth - 1)) != 0) {
          reason = $"the solver-specific builtin {builtin} is unsupported at non-power-of-two width {resultWidth}";
          return null;
        }
        return Rotate(builtin == "ext_rotate_left", resultWidth, arguments[0]!, arguments[1]!, bind);
    }

    var indexed = Indexed.Match(builtin);
    if (widths.Length != 1 || !indexed.Success ||
        !int.TryParse(indexed.Groups[2].Value, NumberStyles.None, CultureInfo.InvariantCulture, out var index)) {
      return null;
    }
    var low = indexed.Groups[3];
    if (indexed.Groups[1].Value == "int2bv") {
      return !low.Success && index > 0 && index == resultWidth && ConcreteSort(function.InParams[0].TypedIdent.Type) == "int"
        ? FormattableString.Invariant($"@int2bv[{index}]({arguments[0]})") : null;
    }
    return int.TryParse(low.Value, NumberStyles.None, CultureInfo.InvariantCulture, out var lowIndex)
      ? Extract(index, lowIndex, widths[0], resultWidth, arguments[0]!) : null;
  }

  private static string? ConcreteSort(Type type) => Width(type) is > 0 and var width ? Sort(width)
    : B3Lowering.Symbols.Expand(type).IsInt ? "int"
    : B3Lowering.Symbols.Expand(type).IsBool ? "bool" : null;

  private static bool EqualWidths(int[] widths) => widths is [> 0, _] && widths[0] == widths[1];

  /// <summary><paramref name="bind"/> names a value of a sort, so that each operand occurs once in the lowered term.</summary>
  private static string Rotate(bool left, int width, string value, string count, Func<string, string, string> bind) {
    var bits = FormattableString.Invariant($"@bv_literal[{width}, {width}]()");
    var first = left ? "bvshl" : "bvlshr";
    var second = left ? "bvlshr" : "bvshl";
    var word = bind(Sort(width), value);
    // The reduced count and its complement are representable at every positive width.
    var reduced = bind(Sort(width), $"@bvurem({count}, {bits})");
    return $"@bvor(@{first}({word}, {reduced}), @{second}({word}, @bvsub({bits}, {reduced})))";
  }
}
