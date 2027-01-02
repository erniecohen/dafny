using System.Collections.Generic;

namespace Microsoft.Dafny;

class AbstractSignatureCloner : ScopeCloner {

  private readonly List<(INode Original, INode Clone)> clonedNames = [];
  private readonly Dictionary<ModuleDefinition, ModuleDefinition> clonedModules = [];

  public AbstractSignatureCloner(VisibilityScope scope, ModuleDefinition systemModule = null,
    IReadOnlySet<TopLevelDecl> systemTypes = null)
    : base(scope, systemModule, systemTypes) {
  }

  public override ModuleDefinition CloneModuleDefinition(ModuleDefinition m, ModuleDefinition newParent, Name name) {
    var basem = base.CloneModuleDefinition(m, newParent, name);
    basem.SourceDecls.RemoveAll(t => t is ModuleExportDecl);
    basem.ResolvedPrefixNamedModules.RemoveAll(t => t is ModuleExportDecl);
    return basem;
  }

  public override BlockStmt CloneMethodBody(MethodOrConstructor m) {
    return null;
  }

  public override Expression CloneExpr(Expression expr) {
    var clone = base.CloneExpr(expr);
    if (expr is NameSegment or ExprDotName) {
      clonedNames.Add((expr, clone));
    }
    return clone;
  }

  public override ExtendedPattern CloneExtendedPattern(ExtendedPattern pat) {
    var clone = base.CloneExtendedPattern(pat);
    if (pat is IdPattern) {
      clonedNames.Add((pat, clone));
    }
    return clone;
  }

  /// <summary>
  /// The clones are resolved anew, without the declarations that are not exported. Report an error for each name that
  /// thereby refers to a different declaration, since the abstract import could promise something the module doesn't.
  /// </summary>
  public void ReportReboundNames(ModuleSignature original, ModuleSignature clone, ErrorReporter reporter) {
    AddClonedModules(original, clone);
    foreach (var (name, clonedName) in clonedNames) {
      var (referent, module) = GetReferent(name);
      var (clonedReferent, clonedModule) = GetReferent(clonedName);
      if (referent == null || clonedReferent == null) {
        continue; // for example, a name in a function body that is not exported
      }
      // Different abstract imports of the same module have the same origins, so compare the modules as well.
      if (!referent.Equals(clonedReferent) || !IsSameModule(module, clonedModule)) {
        var text = name is IdPattern pattern ? pattern.Id : Printer.ExprToString(reporter.Options, (Expression)name);
        reporter.Error(MessageSource.Resolver, name.Origin,
          "module '{0}' cannot be imported abstractly, because '{1}' refers to a declaration that the import doesn't see by that name, " +
          "and would there refer to a different declaration", original.ModuleDef.Name, text);
      }
    }
  }

  private bool IsSameModule(ModuleDefinition module, ModuleDefinition clonedModule) {
    return module == clonedModule || (module != null && clonedModules.GetValueOrDefault(module) == clonedModule);
  }

  private void AddClonedModules(ModuleSignature original, ModuleSignature clone) {
    clonedModules[original.ModuleDef] = clone.ModuleDef;
    foreach (var (name, decl) in original.TopLevels) {
      if (clone.TopLevels.GetValueOrDefault(name) is not AbstractModuleDecl clonedImport) {
        continue;
      }
      if (decl is AbstractModuleDecl import) {
        AddClonedModules(import.Signature, clonedImport.Signature);
      } else if (decl is LiteralModuleDecl { CopyImport: not null } copy) {
        AddClonedModules(copy.AccessibleSignature(), clonedImport.Signature);
      }
    }
  }

  /// <summary>
  /// Returns the source range of the declaration (or the literal) that "name" refers to, and the declaration's module.
  /// </summary>
  private static (object, ModuleDefinition) GetReferent(INode name) {
    return name switch {
      IdPattern { ResolvedLit: { } literal } => (literal.ToString(), null),
      IdPattern { Ctor: { } ctor } => GetReferent(ctor),
      IdPattern pattern => (pattern.BoundVar?.Origin.ReportingRange, null),
      _ => ((Expression)name).Resolved switch {
        IdentifierExpr e => (e.Var.Origin.ReportingRange, null),
        MemberSelectExpr e => (e.Member.Origin.ReportingRange, e.Member.EnclosingClass.EnclosingModuleDefinition),
        DatatypeValue e => GetReferent(e.Ctor),
        // A module can have several names; what matters is what the names qualified by it refer to
        ResolverIdentifierExpr { Decl: not ModuleDecl } e => (e.Decl.Origin.ReportingRange, e.Decl.EnclosingModuleDefinition),
        _ => (null, null)
      }
    };
  }

  private static (object, ModuleDefinition) GetReferent(DatatypeCtor ctor) {
    return (ctor.Origin.ReportingRange, ctor.EnclosingDatatype.EnclosingModuleDefinition);
  }
}
