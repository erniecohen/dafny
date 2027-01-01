#nullable enable
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// The B3 backend checks each assertion separately, so an attribute that splits or selects native Boogie's checks does
/// not change which checks run. With --verification-backend b3 this warns once for each declaration that has such an
/// attribute, on itself or in its specification or body, if the declaration is to be verified here.
/// </summary>
public class B3SplittingAttributeWarning(ErrorReporter reporter) : IRewriter(reporter) {
  /// <summary>
  /// The attributes that reach Boogie and only split or select its checks, with the numbers of arguments with which the
  /// translation passes them on (<see cref="BoogieGenerator.ExpressionTranslator.TrAttributes"/>). With another number,
  /// they have no effect natively either.
  /// </summary>
  public static readonly IReadOnlyDictionary<string, int[]> Names = new Dictionary<string, int[]> {
    ["focus"] = [0],
    ["isolate"] = [0, 1],
    ["isolate_assertions"] = [0],
    ["selective_checking"] = [0],
    ["split"] = [0],
    ["split_here"] = [0],
    ["start_checking_here"] = [0],
    ["vcs_max_cost"] = [1],
    ["vcs_max_keep_going_splits"] = [1],
    ["vcs_max_splits"] = [1],
    ["vcs_split_on_every_assert"] = [0],
  };

  // Once per program: a module that the language server takes from its cache does not run the module's hooks again.
  internal override void PostResolve(Program program) {
    if (!program.Options.Verify || !VerificationBackendOptions.SelectsB3(program.Options)) {
      return;
    }
    foreach (var module in program.RawModules()) {
      foreach (var declaration in module.TopLevelDecls.Where(declaration => declaration is not ModuleDecl)) {
        Check(program, module, declaration, $"{declaration.WhatKind} '{declaration.FullDafnyName}'", [declaration.Attributes]);
        if (declaration is TopLevelDeclWithMembers container) {
          // Not among them are the prefix lemma or predicate of an extreme one and the method of a function by method,
          // which repeat the attributes of the declaration they come from.
          foreach (var member in container.Members) {
            Check(program, module, member, $"{member.WhatKind} '{member.FullDafnyName}'", [member.Attributes, declaration.Attributes]);
          }
        }
      }
    }
  }

  private void Check(Program program, ModuleDefinition module, Declaration declaration, string name,
    IEnumerable<Attributes?> levels) {
    var verify = true;
    // As natively, the innermost {:verify} decides.
    _ = levels.Concat(EnclosingModules(module).Select(enclosing => enclosing.Attributes))
      .Any(attributes => Attributes.ContainsBool(attributes, "verify", ref verify));
    if (!verify || declaration.Origin.IsInherited(module) || !declaration.ShouldVerify(program.Compilation)) {
      return;
    }
    var names = new SortedSet<string>(System.StringComparer.Ordinal);
    Collect(declaration.Attributes, names);
    // The nodes as they were parsed, because the resolved ones leave out the attributes of a function's postconditions.
    var visited = new HashSet<INode>(ReferenceEqualityComparer.Instance) { declaration };
    var toVisit = new Stack<INode>(declaration.PreResolveChildren);
    while (toVisit.TryPop(out var node)) {
      if (node is MemberDecl or null || !visited.Add(node)) {
        continue;
      }
      // An attribute of a quantifier or comprehension is no attribute of a check.
      if (node is IAttributeBearingDeclaration bearer and not ComprehensionExpr) {
        Collect(bearer.Attributes, names);
      }
      foreach (var child in node.PreResolveChildren) {
        toVisit.Push(child);
      }
    }
    if (names.Count != 0) {
      Reporter.Warning(MessageSource.Rewriter, "", declaration.NavigationRange.StartToken,
        $"the B3 backend checks each assertion separately, so on {name} it does not split or select checks by " +
        string.Join(", ", names.Select(attribute => $"{{:{attribute}}}")));
    }
  }

  private static IEnumerable<ModuleDefinition> EnclosingModules(ModuleDefinition? module) {
    for (; module != null; module = module.EnclosingModule) { yield return module; }
  }

  private static void Collect(Attributes? attributes, ISet<string> names) {
    foreach (var attribute in attributes.AsEnumerable()) {
      // The parsed form of an @-attribute, which ExpandAtAttributes has translated.
      if (attribute is not UserSuppliedAtAttribute && Names.TryGetValue(attribute.Name, out var arities) &&
          arities.Contains(attribute.Args.Count)) {
        names.Add(attribute.Name);
      }
    }
  }
}
