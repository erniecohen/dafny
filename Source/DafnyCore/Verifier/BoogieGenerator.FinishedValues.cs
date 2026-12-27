using System.Collections.Generic;
using System.Linq;
using Bpl = Microsoft.Boogie;

namespace Microsoft.Dafny;

/// <summary>
/// Issue 980 (--member-invariants): a value of a general trait "P" with invariants satisfies those of its own type.
///
/// A member of P is dynamically bound.  An override of it in a datatype "D" that extends P, unless it is a raw member,
/// was verified for a "this" that satisfies the invariants of D, and no call through P can check them.  So a "raw P" is a
/// "P" only if, besides satisfying the invariants of P, it is a value of a type that extends P and is not raw.  That
/// is what the predicate
///
///     $OfFinishedType(v: Box, P: Ty): bool
///
/// says: for some type "D(args)" that is not raw and whose parent types include P, v is a value of D(args).  It is
/// part of the definition of P (AddRedirectingTypeDeclAxioms) and is a separate obligation where a value is converted
/// to P (CheckInvariantTypeMembership).  The axioms below say what is known of it: every value of a type that
/// extends P has it, and a value of "raw D" that has it is a D, if D has no type parameters.  With type parameters,
/// the value might be a "D(args)" for other arguments than the ones at hand.  The cardinality rules exclude that, since
/// they make D pass each of its type parameters to P, but these axioms do not rely on it.
///
/// The verifier knows nothing more, so a "raw P" of which nothing is known does not convert to P, unless it is
/// known to be a P, as by "requires v is P".
///
/// A reference trait needs no such predicate: an object satisfies the invariants of its class once it is constructed,
/// and its constructor can't use it as a value before.
/// </summary>
public partial class BoogieGenerator {
  private const string OfFinishedTypeFunctionName = "$OfFinishedType";

  private Bpl.Program ofFinishedTypeDeclaredIn;

  /// <summary>
  /// Whether "declaration" is the derived declaration of a general trait, so that membership in it includes $OfFinishedType.
  /// </summary>
  private static bool RequiresFinishedValue(TopLevelDecl declaration) {
    return declaration is InvariantTypeDecl { Owner: TraitDecl } invariantTypeDecl &&
           !InvariantTypeDecl.IsReferenceType(invariantTypeDecl.Owner);
  }

  /// <summary>
  /// "$OfFinishedType(box, typeTerm)"
  /// </summary>
  private Bpl.Expr OfFinishedType(IOrigin origin, Bpl.Expr box, Bpl.Expr typeTerm) {
    if (!ReferenceEquals(ofFinishedTypeDeclaredIn, sink)) {
      ofFinishedTypeDeclaredIn = sink;
      sink.AddTopLevelDeclaration(new Bpl.Function(Bpl.Token.NoToken, OfFinishedTypeFunctionName,
        [BplFormalVar(null, Predef.BoxType, true), BplFormalVar(null, Predef.Ty, true)],
        BplFormalVar(null, Bpl.Type.Bool, false)));
    }
    return FunctionCall(origin, OfFinishedTypeFunctionName, Bpl.Type.Bool, box, typeTerm);
  }

  /// <summary>
  /// The types of the general traits with invariants that "declaration", instantiated with "typeArgs", extends, directly or not.
  /// </summary>
  private static List<UserDefinedType> GeneralTraitsWithInvariants(TopLevelDeclWithMembers declaration, List<Type> typeArgs) {
    var result = new List<UserDefinedType>();
    void AddParents(TopLevelDeclWithMembers child, List<Type> arguments) {
      foreach (var rawParent in child.RawParentTypesWithInvariants(arguments).Select(type => type.NormalizeExpand()).Cast<UserDefinedType>()) {
        var trait = (TraitDecl)TopLevelDeclWithMembers.ParentTraitDecl(rawParent);
        var parent = trait.InvariantTypeDecl.FinishedType(rawParent.Origin, rawParent.TypeArgs);
        if (!InvariantTypeDecl.IsReferenceType(trait)) {
          if (result.Any(other => other.Equals(parent, true))) {
            continue;
          }
          result.Add(parent);
        }
        AddParents(trait, rawParent.TypeArgs);
      }
    }
    AddParents(declaration, typeArgs);
    return result;
  }

  /// <summary>
  /// Add, for each general trait "P(args')" with invariants that "declaration", the derived declaration of "D", extends,
  ///
  ///     axiom (forall args, o :: { $Is(o, D(args)) }
  ///       $Is(o, D(args)) ==> $OfFinishedType($Box(o), P(args')));
  ///
  /// and if D is a datatype
  ///
  ///     axiom (forall args, o :: { $OfFinishedType($Box(o), P(args')) }
  ///       $Is(o, raw D(args)) && $Is(o, D(args)) ==> $OfFinishedType($Box(o), P(args')));
  ///
  /// with an equivalence in place of the second implication if D has no type parameters. The trigger of the second
  /// axiom, to which $Is(o, raw D(args)) is added if P(args') does not mention all of D's type parameters, lets the
  /// verifier look at the invariants of D, although the program does not mention D itself.
  ///
  /// "vars" binds the type parameters and "o", whose box is "box".
  /// </summary>
  private void AddFinishedValueAxioms(InvariantTypeDecl declaration, List<Bpl.Variable> vars, Bpl.Expr o, Bpl.Expr box, Bpl.Expr isPredicate) {
    var origin = declaration.Origin;
    var typeArguments = declaration.TypeArgs.ConvertAll(tp => (Type)new UserDefinedType(tp));
    Bpl.Expr notNull = InvariantTypeDecl.IsReferenceType(declaration.Owner) ? Bpl.Expr.Neq(o, Predef.Null) : Bpl.Expr.True;
    foreach (var parent in GeneralTraitsWithInvariants(declaration.Owner, typeArguments)) {
      var finished = OfFinishedType(origin, box, TypeToTy(parent));
      AddOtherDefinition(GetOrCreateTypeConstructor(declaration), new Bpl.Axiom(origin,
        BplForall(vars, BplTrigger(isPredicate), BplImp(BplAnd(isPredicate, notNull), finished)),
        $"values of {declaration.WhatKind} {declaration.FullName} are finished values of {parent}"));
      if (declaration.Owner is DatatypeDecl) {
        var isRaw = MkIs(o, declaration.RawType(origin, typeArguments));
        var body = typeArguments.Count == 0 ? BplIff(finished, isPredicate) : BplImp(isPredicate, finished);
        var mentioned = new HashSet<TypeParameter>();
        parent.AddFreeTypeParameters(mentioned);
        List<Bpl.Expr> trigger = mentioned.IsSupersetOf(declaration.TypeArgs) ? [finished] : [isRaw, finished];
        AddOtherDefinition(GetOrCreateTypeConstructor(declaration.Owner), new Bpl.Axiom(origin,
          BplForall(vars, new Bpl.Trigger(origin, true, trigger), BplImp(isRaw, body)),
          $"finished values of {parent} in {declaration.WhatKind} {declaration.FullName}"));
      }
    }
  }
}
