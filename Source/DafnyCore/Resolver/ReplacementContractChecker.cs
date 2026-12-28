#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// Rejects a replacement that invalidates what the clients of the replaced module were verified against.
///
/// A client of a replaceable module F is verified against F.  In the compiled program every use of F is a use of the
/// module R that replaces it, and R is verified only as a refinement of F.  A refinement may strengthen what F
/// promises: that is safe for those who call F.  But it may also strengthen what others owe to F, and a client that
/// was verified against F has never been checked against the stronger contract
/// (https://github.com/erniecohen/dafny/issues/979).  A plain refinement has no such problem, since the clients of
/// the refined module keep that module.
///
/// The clients of F owe something
///  - to each trait T of F that a type of theirs extends, directly or not: to implement the members of T that have no
///    body, each with a contract at least as strong as that of T, and to give a value to its constants and fields.  So
///    R may not add a postcondition to a method or function that a client overrides, give a definition to a function
///    that a client overrides or a value to a constant, make an overridden "decreases *" method terminate, or add a
///    member that a client would have had to implement or initialize.  An added member that needs nothing from the
///    types that extend T is fine, unless a client has a member of the same name, which would override it;
///  - to a function of F, its precondition.  A refinement cannot add a precondition, but with
///    --legacy-unchecked-refined-auto-req, {:autoReq} infers one from the body that R gives the function;
///  - to a type of F with member invariants, that they hold.
///
/// The check is a syntactic one of the resolved program.  It does not try to prove that a client happens to satisfy
/// the stronger contract: a proof about the client in terms of R would need the declarations of R in the scope of a
/// module that does not depend on it.
/// </summary>
public class ReplacementContractChecker {
  private readonly Program program;
  private readonly ErrorReporter reporter;

  /// <summary>
  /// For each trait, the types that extend it, directly or not, in source order.
  /// </summary>
  private readonly Dictionary<TraitDecl, List<TopLevelDeclWithMembers>> extenders = new();

  private ReplacementContractChecker(Program program, ErrorReporter reporter) {
    this.program = program;
    this.reporter = reporter;
  }

  public static void Check(Program program, ErrorReporter reporter) {
    if (program.Replacements.Count != 0) {
      new ReplacementContractChecker(program, reporter).Check();
    }
  }

  private static IOrderedEnumerable<T> InSourceOrder<T>(IEnumerable<T> items, Func<T, IOrigin> origin) {
    return items.OrderBy(item => origin(item).Uri?.ToString() ?? "", StringComparer.Ordinal).ThenBy(item => origin(item).pos);
  }

  private void Check() {
    var checkContracts = !reporter.Options.Get(CommonOptionBag.LegacyUncheckedReplacementContracts);
    var types = program.RawModules().Distinct().SelectMany(module => module.TopLevelDecls.OfType<TopLevelDeclWithMembers>()).Distinct();
    foreach (var type in InSourceOrder(types, type => type.Origin)) {
      foreach (var ancestor in Ancestors(type)) {
        if (!extenders.TryGetValue(ancestor, out var list)) {
          extenders[ancestor] = list = [];
        }
        list.Add(type);
      }
    }

    var pending = new Queue<(ModuleDefinition Replaced, ModuleDefinition Replacing)>();
    foreach (var (replaced, replacing) in InSourceOrder(program.Replacements, pair => pair.Value.Origin)) {
      pending.Enqueue((replaced, replacing));
    }
    var seen = new HashSet<(ModuleDefinition, ModuleDefinition)>();
    while (pending.TryDequeue(out var pair)) {
      if (!seen.Add(pair) || pair.Replaced == pair.Replacing) {
        continue;
      }
      var replacingDecls = new Dictionary<string, TopLevelDecl>();
      foreach (var decl in pair.Replacing.TopLevelDecls) {
        replacingDecls.TryAdd(decl.Name, decl);
      }
      // A refinement keeps the names of the declarations and members it refines.
      foreach (var decl in pair.Replaced.TopLevelDecls) {
        switch (decl, replacingDecls.GetValueOrDefault(decl.Name)) {
          case (LiteralModuleDecl { CopyImport: not null } copy, LiteralModuleDecl { CopyImport: not null } otherCopy):
            // The replacement may copy a refinement of the module that the replaced module copies.
            pending.Enqueue((copy.ModuleDef, otherCopy.ModuleDef));
            break;
          case (TopLevelDeclWithMembers type, TopLevelDeclWithMembers otherType):
            if (checkContracts) {
              CheckInferredPreconditions(type, otherType, pair.Replacing);
              if (type is TraitDecl trait && otherType is TraitDecl otherTrait) {
                CheckTrait(trait, otherTrait, pair.Replacing);
              }
            }
            CheckInvariants(type, otherType, pair.Replacing);
            break;
        }
      }
    }
  }

  /// <summary>
  /// The traits that "type" extends, directly or not, without "type" itself.
  /// </summary>
  private static List<TraitDecl> Ancestors(TopLevelDeclWithMembers type) {
    var ancestors = new List<TraitDecl>();
    void AddParents(TopLevelDeclWithMembers decl) {
      foreach (var parent in decl.Traits.Select(TopLevelDeclWithMembers.ParentTraitDecl)) {
        if (!ancestors.Contains(parent)) {
          ancestors.Add(parent);
          AddParents(parent);
        }
      }
    }
    AddParents(type);
    return ancestors;
  }

  /// <summary>
  /// The traits that "replacing" extends and that correspond to none that "replaced" extends.
  /// </summary>
  private static IEnumerable<TraitDecl> AddedAncestors(TopLevelDeclWithMembers replaced, TopLevelDeclWithMembers replacing) {
    var old = Ancestors(replaced);
    return Ancestors(replacing).Where(ancestor =>
      !old.Contains(ancestor) &&
      !old.Any(other => other.Name == ancestor.Name && other.EnclosingModuleDefinition == replaced.EnclosingModuleDefinition &&
                        ancestor.EnclosingModuleDefinition == replacing.EnclosingModuleDefinition));
  }

  private void CheckTrait(TraitDecl replaced, TraitDecl replacing, ModuleDefinition module) {
    var clients = extenders.GetValueOrDefault(replaced, [])
      .Where(type => type.EnclosingModuleDefinition != replaced.EnclosingModuleDefinition).ToList();
    if (clients.Count == 0) {
      return;
    }

    foreach (var member in replacing.Members.Where(member => !member.IsStatic)) {
      var old = replaced.Members.FirstOrDefault(other => other.Name == member.Name);
      if (old == null) {
        CheckAddedMember(member, clients);
      } else if (Strengthens(old, member) is { } change) {
        // Where a client type does not implement the member itself, the type below it that does is a client, too.  A
        // constant or field is not overridden: each client type has it.
        var client = member is Field ? clients[0] : clients.FirstOrDefault(type => Declares(type, member.Name));
        if (client != null) {
          Report(member, change, client);
        }
      }
    }

    foreach (var added in AddedAncestors(replaced, replacing)) {
      foreach (var member in added.Members.Where(member => !member.IsStatic)) {
        // The type arguments of a generic parent might differ
        CheckAddedMember(member, clients.Where(type => added.TypeArgs.Count != 0 || !Ancestors(type).Contains(added)).ToList(),
          $", which '{replacing.Name}' now extends");
      }
    }

    void Report(MemberDecl member, string change, TopLevelDeclWithMembers client) {
      reporter.Error(MessageSource.Resolver, "r_replacement_strengthens_contract", new NestedOrigin(member.Origin, client.Origin, "the type that extends the trait"),
        $"module '{module.FullDafnyName}' replaces '{replaced.EnclosingModuleDefinition.FullDafnyName}' and {change}, " +
        $"but '{client.FullDafnyName}', which extends '{replaced.FullDafnyName}', was verified without that");
    }

    void CheckAddedMember(MemberDecl member, List<TopLevelDeclWithMembers> candidates, string where = "") {
      if (member is MemberInvariant or MemberWitness) {
        return; // see CheckInvariants
      }
      var owes = member switch {
        MethodOrFunction => HasNoBody(member) && !IsTraitAxiom(member),
        ConstantField constant => constant.Rhs == null && NeedsValue(constant),
        Field field => NeedsValue(field),
        _ => false
      };
      var client = owes ? candidates.FirstOrDefault() : candidates.FirstOrDefault(type => Declares(type, member.Name));
      if (client != null) {
        Report(member, $"adds the {member.WhatKind} '{member.Name}' to trait '{member.EnclosingClass.Name}'{where}", client);
      }
    }
  }

  /// <summary>
  /// A type that extends the trait of a field must have the field if it is compiled, and a constructor must give it
  /// a value unless some value of its type is as good as any.
  /// </summary>
  private static bool NeedsValue(Field field) {
    return !field.IsGhost || !field.Type.IsNonempty;
  }

  private static bool IsTraitAxiom(MemberDecl member) {
    return member.DeclaredUnderInheritedTraitAxioms && member.HasAxiomAttribute;
  }

  private static bool HasNoBody(MemberDecl member) {
    return member is Function { Body: null } or MethodOrConstructor { Body: null };
  }

  private static bool Declares(TopLevelDeclWithMembers type, string name) {
    return type.Members.Any(member => member.Name == name);
  }

  /// <summary>
  /// What the member "replacing" of a trait demands of the types that extend the trait beyond what the member
  /// "replaced" does, or null.
  /// </summary>
  private static string? Strengthens(MemberDecl replaced, MemberDecl replacing) {
    var name = $"'{replacing.Name}' of trait '{replacing.EnclosingClass.Name}'";
    switch (replaced, replacing) {
      case (MethodOrFunction old, MethodOrFunction member) when HasNoBody(old) && old.Ens.Count < member.Ens.Count:
        return $"adds a postcondition to {replacing.WhatKind} {name}";
      case (Function { Body: null }, Function { Body: not null }):
        return $"gives a body to {replacing.WhatKind} {name}";
      case (MethodOrConstructor { Body: null } old, MethodOrConstructor member)
        when old.Decreases.Expressions.Any(e => e is WildcardExpr) && !member.Decreases.Expressions.Any(e => e is WildcardExpr):
        return $"removes 'decreases *' from {replacing.WhatKind} {name}";
      case (ConstantField { Rhs: null }, ConstantField { Rhs: not null }):
        return $"gives a value to {replacing.WhatKind} {name}";
      default:
        return null;
    }
  }

  /// <summary>
  /// A function without a body has the precondition that is written.  Where a refinement gives it a body, {:autoReq}
  /// adds the preconditions of the functions that the body calls, but only with --legacy-unchecked-refined-auto-req.
  /// </summary>
  private void CheckInferredPreconditions(TopLevelDeclWithMembers replaced, TopLevelDeclWithMembers replacing, ModuleDefinition module) {
    foreach (var function in replacing.Members.OfType<Function>().Where(function => function.HasPreconditionFromBody)) {
      if (replaced.Members.FirstOrDefault(member => member.Name == function.Name) is Function { Body: null }) {
        reporter.Error(MessageSource.Resolver, "r_replacement_adds_precondition", function.Origin,
          $"module '{module.FullDafnyName}' replaces '{replaced.EnclosingModuleDefinition.FullDafnyName}', " +
          $"but {{:autoReq}} adds a precondition to {function.WhatKind} '{function.Name}', " +
          "and the modules that use the replaced module were verified without it");
      }
    }
  }

  /// <summary>
  /// The modules that use a type construct its values, and reason about the set of them, with the invariants of the
  /// replaced module (issue 105).  An abstract type without invariants is an exception: such a module knows only that
  /// it is a type.
  /// </summary>
  private void CheckInvariants(TopLevelDeclWithMembers replaced, TopLevelDeclWithMembers replacing, ModuleDefinition module) {
    if (replacing.InvariantTypeDecl == null || replaced is AbstractTypeDecl { InvariantTypeDecl: null }) {
      return;
    }
    var replacedModule = replaced.EnclosingModuleDefinition.FullDafnyName;
    // The replacing declaration has a copy of each invariant of the replaced one.
    if (replacing.Members.OfType<MemberInvariant>().Count() > replaced.Members.OfType<MemberInvariant>().Count() ||
        AddedAncestors(replaced, replacing).Any(ancestor => ancestor.Members.OfType<MemberInvariant>().Any())) {
      reporter.Error(MessageSource.Resolver, "r_replacement_adds_invariant", replacing.Origin,
        $"module '{module.FullDafnyName}' replaces '{replacedModule}' and adds an invariant to {replacing.WhatKind} '{replacing.Name}', " +
        "but the modules that use the replaced module were verified without it");
    } else if (replaced.InvariantTypeDecl != null &&
               Strength(replacing.InvariantTypeDecl) < Strength(replaced.InvariantTypeDecl)) {
      reporter.Error(MessageSource.Resolver, "r_replacement_weakens_witness", replacing.Origin,
        $"module '{module.FullDafnyName}' replaces '{replacedModule}' and gives {replacing.WhatKind} '{replacing.Name}' a weaker witness, " +
        "but the modules that use the replaced module were verified with the original one");
    }

    static int Strength(InvariantTypeDecl decl) => decl.WitnessKind switch {
      SubsetTypeDecl.WKind.OptOut => 0,
      SubsetTypeDecl.WKind.Ghost => 1,
      _ => 2
    };
  }
}
