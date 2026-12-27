using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Text.RegularExpressions;

#nullable enable
namespace Microsoft.Dafny;

/// <summary>
/// Solver options that make the solver unsound, so that Dafny could verify a false assertion.
/// Z3's int-blasting bit-vector solver, selected with smt.bv.solver=2, reports unsat for satisfiable
/// queries of the shape Dafny emits for bit-vector subtraction
/// (https://github.com/erniecohen/dafny/issues/618). Every way a solver option reaches Z3
/// (--solver-option, --boogie /proverOpt:, the legacy /proverOpt:, and either of the first two in a
/// project file) ends in DafnyOptions.ProverOptions, so the check runs there, once, before the solver
/// is set up. The one other way is Boogie's /proverPreamble, a file of solver commands. An option whose
/// effect the check cannot read is rejected too (https://github.com/erniecohen/dafny/issues/970). The
/// solver itself (PROVER_PATH) is not checked. The check is on by default; the hidden --legacy-allow-unsound-bv-solver turns the error into a
/// warning that the results are untrusted.
/// </summary>
public static class UnsoundSolverOptions {
  public const string IssueUrl = "https://github.com/erniecohen/dafny/issues/618";
  private const string BvSolverParameter = "smt.bv.solver";

  /// <summary>
  /// Whether a prover option sets Z3's smt.bv.solver to 2, in any spelling that Z3 accepts: as an SMT
  /// option, with or without Boogie's "O:" prefix, or as one of the command-line arguments after "C:";
  /// any letter case in the name; and a value Z3 reads as 2 (2, 02, "2", 2.0, #x2, #b10, 2^32 + 2). A
  /// value that cannot be read as a number is treated as unsafe, so the check fails closed.
  /// </summary>
  public static bool SelectsIntBlastingBvSolver(string proverOption) {
    var option = AsBoogieReadsIt(proverOption);
    return IsArguments(option, out var arguments)
      ? arguments.Any(SetsIntBlastingBvSolver)
      : SetsIntBlastingBvSolver(WithoutSmtOptionPrefix(option));
  }

  /// <summary>
  /// Whether a prover option can give Z3 parameters that this check cannot read. Boogie writes the text
  /// after "O:" and "LOGIC=" into an SMT-LIB command without checking it, so parentheses and white space
  /// there can start another command, and the text after "C:" on Z3's command line, where it can name a
  /// file of commands.
  /// </summary>
  public static bool HasUnreadableForm(string proverOption) {
    var option = AsBoogieReadsIt(proverOption);
    if (IsArguments(option, out var arguments)) {
      return !arguments.All(IsReadableArgument);
    }
    if (option.StartsWith(LogicPrefix, StringComparison.Ordinal) && option.Length > LogicPrefix.Length &&
        option[LogicPrefix.Length] is '=' or ':') {
      return !ReadableName.IsMatch(option[(LogicPrefix.Length + 1)..]);
    }
    if (!option.StartsWith("O:", StringComparison.OrdinalIgnoreCase)) {
      return false; // Not passed to Z3
    }
    var (name, value) = SplitAssignment(WithoutSmtOptionPrefix(option));
    return value != null && !(ReadableName.IsMatch(name) && ReadableSmtValue.IsMatch(value));
  }

  private const string LogicPrefix = "LOGIC";

  private static readonly Regex ReadableName = new(@"^[\w.\-]*\z", RegexOptions.CultureInvariant);

  /// <summary>One SMT-LIB atom: a string without parentheses, or anything without a delimiter.</summary>
  private static readonly Regex ReadableSmtValue = new(@"^(""[^""()]*""|[^\s()""|;]*)\z", RegexOptions.CultureInvariant);

  private static readonly Regex ReadableArgumentValue = new(@"^([\w+\-]*|\d+\.\d+)\z", RegexOptions.CultureInvariant);

  /// <summary>
  /// Boogie looks for a prefix like "C:" with a comparison that ignores format characters, such as a
  /// zero-width joiner, and the null character. So they are removed before this check looks for it.
  /// </summary>
  private static string AsBoogieReadsIt(string proverOption) =>
    string.Concat(proverOption.Where(c => c != '\0' && char.GetUnicodeCategory(c) != UnicodeCategory.Format)).Trim();

  private static string WithoutSmtOptionPrefix(string option) =>
    option.StartsWith("O:", StringComparison.OrdinalIgnoreCase) ? option[2..] : option;

  /// <summary>
  /// The command-line arguments in a "C:" option. Boogie joins the texts of all these options with
  /// spaces, and .NET splits the result at white space that is not quoted. Quotes and backslashes are not
  /// interpreted here: an argument that has one is not readable.
  /// </summary>
  private static bool IsArguments(string option, out string[] arguments) {
    var result = option.StartsWith("C:", StringComparison.OrdinalIgnoreCase);
    arguments = result ? option[2..].Split((char[]?)null, StringSplitOptions.RemoveEmptyEntries) : [];
    return result;
  }

  /// <summary>
  /// Whether an argument is a flag of Z3, or a parameter with a plain value. Z3 takes everything else, also
  /// an assignment with a path separator or a file extension in it, for the name of an input file. After
  /// "--" it takes the rest of the command line, with Boogie's own "-in", for one.
  /// </summary>
  private static bool IsReadableArgument(string argument) {
    if (argument.IndexOfAny(['"', '\\']) >= 0) {
      return false;
    }
    if (argument.StartsWith('-')) {
      var flag = argument.TrimStart('-');
      return flag.Length > 0 && !flag.StartsWith("file", StringComparison.OrdinalIgnoreCase);
    }
    var (name, value) = SplitAssignment(argument);
    return value != null && ReadableName.IsMatch(name) && ReadableArgumentValue.IsMatch(value);
  }

  /// <summary>
  /// The name, without the colon that Z3 allows in front of it, and the value, or null if there is no "=".
  /// </summary>
  private static (string Name, string? Value) SplitAssignment(string assignment) {
    var equals = assignment.IndexOf('=');
    return equals < 0
      ? (assignment, null)
      : (assignment[..equals].Trim().TrimStart(':'), assignment[(equals + 1)..].Trim());
  }

  private static bool SetsIntBlastingBvSolver(string assignment) {
    // .NET removes the quotes from a command-line argument
    var (name, value) = SplitAssignment(assignment.Replace("\"", ""));
    if (value == null || !string.Equals(name, BvSolverParameter, StringComparison.OrdinalIgnoreCase)) {
      return false;
    }
    // Z3 keeps the low 32 bits
    return !TryParseUnsigned(value.Trim(), out var number) || (number & uint.MaxValue) == 2;
  }

  private static bool TryParseUnsigned(string value, out BigInteger number) {
    number = BigInteger.Zero;
    if (value.StartsWith("#x", StringComparison.OrdinalIgnoreCase)) {
      return value.Length > 2 && value[2..].All(Uri.IsHexDigit) &&
             BigInteger.TryParse("0" + value[2..], NumberStyles.AllowHexSpecifier, CultureInfo.InvariantCulture, out number);
    }
    if (value.StartsWith("#b", StringComparison.OrdinalIgnoreCase)) {
      if (value.Length == 2 || !value[2..].All(c => c is '0' or '1')) {
        return false;
      }
      foreach (var digit in value[2..]) {
        number = number * 2 + (digit - '0');
      }
      return true;
    }
    var point = value.IndexOf('.');
    var whole = point < 0 ? value : value[..point];
    if (point >= 0 && !value[(point + 1)..].All(c => c == '0')) {
      return false;
    }
    return whole.Length > 0 && whole.All(char.IsAsciiDigit) &&
           BigInteger.TryParse(whole, NumberStyles.None, CultureInfo.InvariantCulture, out number);
  }

  public static IReadOnlyList<string> Find(IEnumerable<string> proverOptions) =>
    proverOptions.Where(option => SelectsIntBlastingBvSolver(option) || HasUnreadableForm(option)).Distinct().ToList();

  /// <summary>
  /// Reports each prover option that selects the int-blasting bit-vector solver, or that has a form in
  /// which it could, and a file of solver commands: as an error, or with
  /// --legacy-allow-unsound-bv-solver as a warning. Returns false when it reported an error.
  /// </summary>
  public static bool Check(DafnyOptions options, ErrorReporter reporter, IOrigin origin) {
    const string consequence = $"which can report unsatisfiable for satisfiable queries, so Dafny could verify a false assertion ({IssueUrl}).";
    const string solver = $"Z3's int-blasting bit-vector solver ({BvSolverParameter}=2)";
    var problems = Find(options.ProverOptions).Select(option => SelectsIntBlastingBvSolver(option)
      ? $"The solver option '{option}' selects {solver}, {consequence}"
      : $"The solver option '{option}' has a form that Dafny does not read, so it could select {solver}, {consequence}").ToList();
    if (options.ProverPreamble != null) {
      problems.Add($"The Boogie option '/proverPreamble:{options.ProverPreamble}' gives the solver a file of commands that Dafny does not read, " +
                   $"so it could select {solver}, {consequence}");
    }
    if (problems.Count == 0) {
      return true;
    }
    var allow = options.Get(BoogieOptionBag.LegacyAllowUnsoundBvSolver);
    foreach (var problem in problems) {
      if (allow) {
        reporter.Warning(MessageSource.Verifier, ResolutionErrors.ErrorId.none, origin,
          problem + $" --{BoogieOptionBag.LegacyAllowUnsoundBvSolver.Name} allows it: verification results are untrusted.");
      } else {
        reporter.Error(MessageSource.Verifier, origin,
          problem + $" Remove the option. The hidden --{BoogieOptionBag.LegacyAllowUnsoundBvSolver.Name} allows it, for comparison only.");
      }
    }
    return allow;
  }
}
