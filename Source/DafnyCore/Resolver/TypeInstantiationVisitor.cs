//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// Visits every place where a type parameter is instantiated: in the types of expressions, variables
/// and allocations, in the types a declaration mentions, and in the type arguments of a call.
/// </summary>
abstract class TypeInstantiationVisitor : ASTVisitor<IASTVisitorContext> {
  protected abstract void Instantiate(TypeParameter formal, Type actual, IOrigin origin, object context);

  public override IASTVisitorContext GetContext(IASTVisitorContext astVisitorContext, bool inFunctionPostcondition) {
    return astVisitorContext;
  }

  /// <summary>
  /// Records, for every user-defined type in "type", that its type arguments instantiate the type
  /// parameters of its declaration.  The type is not expanded: a type synonym or a subset type is an
  /// instantiation of its own type parameters, whose right-hand side is checked where it is declared.
  /// </summary>
  protected void Instantiations(Type type, IOrigin origin, object context) {
    var normalized = type?.Normalize();
    if (normalized == null) {
      return;
    }
    if (normalized is UserDefinedType { ResolvedClass: { } resolved } udt) {
      var decl = resolved is NonNullTypeDecl nonNull ? nonNull.Class : resolved;
      if (decl.TypeArgs.Count == udt.TypeArgs.Count) {
        for (var i = 0; i < udt.TypeArgs.Count; i++) {
          Instantiate(decl.TypeArgs[i], udt.TypeArgs[i], origin ?? udt.Origin, context);
        }
      }
    }
    foreach (var typeArg in normalized.TypeArgs) {
      Instantiations(typeArg, origin, context);
    }
  }

  protected void Instantiations(List<TypeParameter> formals, List<Type> actuals, IOrigin origin, object context) {
    if (formals == null || actuals == null || formals.Count != actuals.Count) {
      return;
    }
    for (var i = 0; i < formals.Count; i++) {
      Instantiate(formals[i], actuals[i], origin, context);
      Instantiations(actuals[i], origin, context);
    }
  }

  /// <summary>
  /// The parent types of a declaration and the arguments of its datatype constructors, which the AST
  /// visitor does not show.
  /// </summary>
  protected void HeaderInstantiations(TopLevelDecl decl) {
    if (decl is TopLevelDeclWithMembers withMembers) {
      foreach (var parent in withMembers.Traits ?? []) {
        Instantiations(parent, null, decl);
      }
    }
    if (decl is DatatypeDecl datatype) {
      foreach (var formal in datatype.Ctors.SelectMany(ctor => ctor.Formals)) {
        Instantiations(formal.Type, null, decl);
      }
    }
  }

  protected override void VisitUserProvidedType(Type type, IASTVisitorContext context) {
    Instantiations(type, null, context);
  }

  protected override bool VisitOneExpression(Expression expr, IASTVisitorContext context) {
    if (expr.Type != null) {
      Instantiations(expr.Type, expr.Origin, context);
    }
    switch (expr) {
      case MemberSelectExpr memberSelect:
        var memberTypeArgs = memberSelect.Member switch {
          Function function => function.TypeArgs,
          MethodOrConstructor method => method.TypeArgs,
          _ => null
        };
        Instantiations(memberTypeArgs, memberSelect.TypeApplicationJustMember, expr.Origin, context);
        break;
      case FunctionCallExpr { Function: { } function } call:
        Instantiations(function.TypeArgs, call.TypeApplication_JustFunction, expr.Origin, context);
        break;
    }
    return base.VisitOneExpression(expr, context);
  }

  protected override bool VisitOneStatement(Statement stmt, IASTVisitorContext context) {
    switch (stmt) {
      case VarDeclStmt varDecl:
        foreach (var localVariable in varDecl.Locals) {
          Instantiations(localVariable.Type, localVariable.Origin, context);
        }
        break;
      case SingleAssignStmt { Rhs: TypeRhs typeRhs }:
        Instantiations(typeRhs.Type, stmt.Origin, context);
        break;
    }
    return base.VisitOneStatement(stmt, context);
  }
}
