#nullable enable
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// Issue 105 (--member-invariants): the extension condition of section 3.3 of
/// docs/dev/issue105-member-invariants-plan.md, in its conservative first form.  The meaning of a type T with
/// invariants is that its values are the raw values that satisfy them.  If the invariants refer to the set of values
/// of T, that sentence is a recursive definition that may have no solution, and then the axioms of T are
/// inconsistent.  The condition keeps every such reference out of the cone of T's invariants.
///
/// The cone is the invariants of T, the types of the components of raw T, and everything they reach: the
/// specifications and bodies of the functions they call or mention, the initializers of the constants they read,
/// and the constraints of the subset types, newtypes and types with invariants whose values they range over, test,
/// convert to or take as arguments.  A type is T-dependent if its set of values is defined with T's: T, raw T, the
/// traits T extends and the types that extend T, 'object' if T is a reference type, and every type built from one
/// of these (as a component of a datatype, a type argument, the base of a subset type or newtype, or a parameter or
/// result of an arrow).  Within the cone:
///  1. a bound variable of a T-dependent type must range over the elements of a collection (or be equal to a given
///     value), rather than over the set of values of its type;
///  2. a generic function or constant given a T-dependent type argument is analysed with that type parameter
///     T-dependent, so the other clauses hold in it as instantiated (the exact form of the rule that such an argument
///     may only go to a type parameter the callee does not quantify over without a bound);
///  3. no function value is applied other than a lambda expression or a named function, applied on the spot;
///  4. no dynamically bound function is called or mentioned, since its overrides are not all known;
///  5. no raw value is tested against, or converted to, a T-dependent type, explicitly or implicitly.  A value of a
///     type that is not T-dependent, such as a literal or a value of the base type of a newtype, counts as raw here.
/// In the same way, the constraint of a generic type in the cone (a subset type, a newtype, or a type with invariants,
/// whose constraint is its invariants) is analysed with each type parameter T-dependent where its type argument is.
/// The cone also contains the proofs that justify its axioms (issues 199 and 549).  A statement inside an expression
/// (a proof hint) does not change the expression's value, but the well-formedness proof of a function in the cone,
/// hints included, is what justifies the function's postcondition, its termination and the preconditions of its calls,
/// all of which the axioms assume.  Any proof that learns that a value has type T learns T's invariants, and so those
/// axioms; if a hint could do that, it could assume what it is meant to justify.  With --lemma-bindings, the function
/// that stands for the results of a binding of a lemma L at arguments G is axiomatized by L's postcondition, which is
/// justified by the body of L and by the well-formedness proof of the function that makes the binding.  So the cone
/// contains the statements inside its expressions, the bodies of the bound lemmas, and the specifications and bodies
/// of the lemmas those proofs call.  In them, besides the clauses above,
///  6. a local variable of a T-dependent type has an initial value, a ":|" statement does not choose a value of a
///     T-dependent type, and an out-parameter of a lemma does not have a T-dependent type, since any of these chooses
///     from the set of values of the type, as an unbounded bound variable would (clause 1);
///  7. no field or array element of a T-dependent type is read from the heap, since the heap says that it has its type
///     (this clause applies to the expressions of the cone too: a function there that reads such a value may pass it to
///     one whose well-formedness proof learns T's invariants from its parameter's type);
///  8. no dynamically bound lemma is called, since the bodies of its overrides are not all known (as clause 4).
/// Clause 6 for out-parameters also applies to the bound lemmas themselves: a result of a T-dependent type is chosen
/// from the set of values of its type (section 6.3 of docs/dev/issue199-lemma-results-plan.md).
///
/// A proof is wherever the verifier checks something whose result the axioms or the other proofs of the cone assume,
/// and a value of a type is wherever the verifier takes one without being given it (issues 976 and 977).  So the cone
/// also contains
///  - every clause that is checked with the body of a function or lemma in the cone: its reads, modifies and decreases
///    clauses and the default values of its parameters, besides its requires and ensures clauses;
///  - the witness clause of a subset type or newtype in the cone, and the witness member of a type with invariants there,
///    since a proof in the cone may choose a value of the type.  A T-dependent type is left out: nothing in the cone
///    chooses a value of one;
///  - the types given as type arguments, since the callee may choose a value of its type parameter;
///  - the constraint in the header of a newtype with invariants, which is one of its conjuncts.
/// And, as a variable without a value (clause 6),
///  9. no constant of a T-dependent type is read that has no initializer and that no constructor assigns, such as a
///     static one, and no local variable of a T-dependent type is assigned "*".
/// The by-method body of a function is not in the cone: it is checked on its own, and no axiom assumes what it proves.
/// Neither is the default value of a datatype constructor's parameter, which is analysed where a constructor
/// application uses it.
///
/// The witness of T itself is a second cone, analysed on its own.  It shows that T has a value, so its proof may rely
/// on the invariants of T, but not on T having a value.  Such a proof may therefore apply function values and convert raw
/// values to T (clauses 3, 5 and 7 do not apply), and the other clauses keep it from choosing a value of T.  Clause 1 is
/// one of them, since the verifier assumes that the body of a quantifier over a nonempty type is well formed for some
/// value.
///
/// The plan notes that, where T may involve references, the existing restriction on function bodies discharges
/// clauses 1 to 4 and accepts dynamically bound calls.  Clause 5 is not discharged that way: an override, or a
/// stored function value, may test a constructor application, which is raw, against T.  So this first form applies
/// all five clauses to every type with invariants.
/// </summary>
public class InvariantExtensionCondition {
  private readonly TopLevelDeclWithMembers owner;
  private readonly ErrorReporter reporter;
  private readonly Dictionary<TopLevelDecl, bool> declDependence = new();
  private readonly HashSet<string> visitedTypeNodes = [];
  private readonly HashSet<(MemberDecl, string)> visitedMembers = [];
  private readonly Queue<Node> worklist = new();

  /// <summary>
  /// A part of the cone: a member (an invariant, a function, a bound lemma or a constant), or a type declaration, instantiated with
  /// type arguments of which those at "DependentParameters" are T-dependent.  The parameters of a member are those of
  /// its enclosing declaration and, for a function or lemma, its own.
  /// </summary>
  private record Node(MemberDecl? Member, TopLevelDecl? Type, ISet<TypeParameter> DependentParameters);

  private Node current = new(null, null, new HashSet<TypeParameter>());

  /// <summary>
  /// The places reported so far: an expression in the cones of two types is reported once.
  /// </summary>
  private readonly HashSet<(string?, int)> reported;

  /// <summary>
  /// Whether the proofs that justify the cone's axioms are in the cone (issues 199 and 549).  The hidden
  /// --legacy-unchecked-member-invariant-proofs restores the former, unsound condition, for migration and comparison
  /// only: it follows only the specifications of bound lemmas, and applies none of clauses 6 to 8.
  /// </summary>
  private readonly bool checkProofs;

  /// <summary>
  /// Whether the cone is that of the witness of T, rather than that of its invariants.
  /// </summary>
  private readonly bool ofWitness;

  private InvariantExtensionCondition(TopLevelDeclWithMembers owner, ErrorReporter reporter, HashSet<(string?, int)> reported,
    bool ofWitness = false) {
    this.owner = owner;
    this.reporter = reporter;
    this.reported = reported;
    this.ofWitness = ofWitness;
    checkProofs = !reporter.Options.Get(CommonOptionBag.LegacyUncheckedMemberInvariantProofs);
  }

  /// <summary>
  /// Check the extension condition for each declaration in "declarations" that has invariants, declared or inherited
  /// from the traits it extends.
  /// </summary>
  public static void Check(IEnumerable<TopLevelDecl> declarations, ErrorReporter reporter) {
    var reported = new HashSet<(string?, int)>();
    foreach (var decl in declarations.OfType<TopLevelDeclWithMembers>()) {
      if (decl.Members.OfType<MemberInvariant>().Any() || decl.InvariantTypeDecl != null) {
        new InvariantExtensionCondition(decl, reporter, reported).Run();
        if (decl.InvariantTypeDecl?.Witness != null) {
          var witnessCondition = new InvariantExtensionCondition(decl, reporter, reported, true);
          if (witnessCondition.checkProofs) {
            witnessCondition.Run();
          }
        }
      }
    }
  }

  /// <summary>
  /// The extension condition restricts the declarations of a group, independently of its export views.
  /// A provided type must not hide a dependency from this analysis. These scopes are used only here;
  /// resolution and verification still use each importing module's view.
  /// </summary>
  public static void CheckGroup(RecursiveModuleGroup group, ErrorReporter reporter) {
    var scope = new VisibilityScope();
    scope.Augment(Type.GetScope());
    foreach (var member in group.Members) {
      scope.Augment(member.ModuleDef.VisibilityScope);
    }
    Type.PushScope(scope);
    try {
      Check(group.AllDeclarations(), reporter);
    } finally {
      Type.PopScope(scope);
    }
  }

  private void Run() {
    var none = new HashSet<TypeParameter>();
    if (ofWitness) {
      current = new Node(null, owner.InvariantTypeDecl, none);
      Visit(owner.InvariantTypeDecl!.Witness);
    } else {
      foreach (var invariant in decl.Members.OfType<MemberInvariant>()) {
        Enqueue(invariant);
      }
      EnqueueInheritedInvariants(decl, none);
      if (owner is DatatypeDecl datatype) {
        // The values of raw T are built from values of the types of its components.
        EnqueueType(datatype, datatype.TypeArgs.ConvertAll(tp => (Type)new UserDefinedType(tp)), none);
      }
      if (checkProofs && owner.InvariantTypeDecl?.HeaderConjunct is { } headerConjunct) {
        current = new Node(null, owner.InvariantTypeDecl, none);
        Visit(headerConjunct);
      }
    }
    while (worklist.Count != 0) {
      current = worklist.Dequeue();
      if (current.Member is Function function) {
        foreach (var formal in function.Ins) {
          ReachType(formal.Type, formal.Origin);
        }
        ReachType(function.ResultType, function.Result?.Origin ?? function.NameNode.Origin);
        VisitDefaultValues(function.Ins);
        function.Req.ForEach(req => Visit(req.E));
        VisitFrame(function.Reads);
        VisitDecreases(function.Decreases);
        function.Ens.ForEach(ens => Visit(ens.E));
        if (function.Body != null) {
          CheckSlot(function.Body, function.ResultType);
          Visit(function.Body);
        }
      } else if (current.Member is Method legacyLemma && !checkProofs) {
        // A bound lemma, of which the legacy condition follows only the specification.
        legacyLemma.Req.ForEach(req => Visit(req.E));
        legacyLemma.Ens.ForEach(ens => Visit(ens.E));
      } else if (current.Member is Method method) {
        // A bound lemma, or a lemma called by a proof in the cone.
        foreach (var formal in method.Ins) {
          ReachType(formal.Type, formal.Origin);
        }
        foreach (var formal in method.Outs) {
          ReachType(formal.Type, formal.Origin);
          if (DependsOnOwner(formal.Type)) {
            // clause 6
            Error(formal.Origin, $"has an out-parameter of type '{formal.Type}'{DependsOnOwnerNote(formal.Type)}, " +
                                 $"whose value is chosen from the set of values of '{formal.Type}'");
          }
        }
        VisitDefaultValues(method.Ins);
        method.Req.ForEach(req => Visit(req.E));
        VisitFrame(method.Reads);
        VisitFrame(method.Mod);
        VisitDecreases(method.Decreases);
        method.Ens.ForEach(ens => Visit(ens.E));
        if (method.Body != null) {
          VisitStatement(method.Body);
        }
      } else if (current.Member is ConstantField { Rhs: { } rhs } constant) {
        ReachType(constant.Type, constant.NameNode.Origin);
        CheckSlot(rhs, constant.Type);
        Visit(rhs);
      } else {
        switch (current.Type) {
          case InvariantTypeDecl invariantTypeDecl:
            // The constraint of the type is the conjunction of the invariants of its owner, which are analysed as the
            // constraint of a generic subset type is, with the dependence of each type parameter, rather than as
            // calls of generic functions (clause 2).
            ReachType(invariantTypeDecl.Var.Type, invariantTypeDecl.Var.Origin);
            var dependentOwnerParameters = invariantTypeDecl.TypeArgs.Zip(invariantTypeDecl.Owner.TypeArgs)
              .Where(pair => current.DependentParameters.Contains(pair.First)).Select(pair => pair.Second).ToHashSet();
            foreach (var invariant in InvariantTypeDecl.Invariants(invariantTypeDecl.Owner)) {
              Enqueue(invariant, dependentOwnerParameters);
            }
            EnqueueInheritedInvariants(invariantTypeDecl.Owner, dependentOwnerParameters);
            if (checkProofs && invariantTypeDecl.HeaderConjunct != null) {
              Visit(invariantTypeDecl.HeaderConjunct);
            }
            VisitWitness(invariantTypeDecl, invariantTypeDecl.Witness);
            break;
          case SubsetTypeDecl subsetTypeDecl: // including NonNullTypeDecl
            if (IsConstrainedArrowTypeDecl(subsetTypeDecl)) {
              // A built-in arrow type, with its base types, is checked where the program reaches it (see ReachType),
              // since its declaration has no place in the program to report.
              break;
            }
            ReachType(subsetTypeDecl.Var.Type, subsetTypeDecl.Var.Origin);
            Visit(subsetTypeDecl.Constraint);
            VisitWitness(subsetTypeDecl, subsetTypeDecl.Witness);
            break;
          case NewtypeDecl newtypeDecl:
            ReachType(newtypeDecl.BaseType, newtypeDecl.NameNode.Origin);
            if (newtypeDecl.Constraint != null) {
              Visit(newtypeDecl.Constraint);
            }
            VisitWitness(newtypeDecl, newtypeDecl.Witness);
            break;
          case DatatypeDecl datatypeDecl:
            foreach (var formal in datatypeDecl.Ctors.SelectMany(ctor => ctor.Formals)) {
              ReachType(formal.Type, formal.Origin);
            }
            break;
        }
      }
    }
  }

  private TopLevelDeclWithMembers decl => owner;

  /// <summary>
  /// The default values of parameters are checked with the specification that declares them, which assumes afterwards
  /// what the checks prove.
  /// </summary>
  private void VisitDefaultValues(List<Formal> formals) {
    if (!checkProofs) {
      return;
    }
    foreach (var formal in formals) {
      if (formal.DefaultValue != null) {
        CheckSlot(formal.DefaultValue, formal.Type);
        Visit(formal.DefaultValue);
      }
    }
  }

  private void VisitFrame(Specification<FrameExpression> frame) {
    if (checkProofs) {
      frame.Expressions?.ForEach(frameExpression => Visit(frameExpression.E));
    }
  }

  private void VisitDecreases(Specification<Expression> decreases) {
    if (checkProofs) {
      decreases.Expressions?.ForEach(Visit);
    }
  }

  /// <summary>
  /// The witness of "typeDecl" shows that the type has a value, which the proofs of the cone may rely on, unless the
  /// type, as instantiated, is T-dependent: the cone chooses no value of such a type.
  /// </summary>
  private void VisitWitness(TopLevelDecl typeDecl, Expression? witness) {
    if (checkProofs && witness != null && current.DependentParameters.Count == 0 && !DeclDependsOnOwner(typeDecl)) {
      Visit(witness);
    }
  }

  /// <summary>
  /// Put into the cone the invariants that "withInvariants" inherits from the traits it extends, where the type
  /// parameters "dependentParameters" of "withInvariants" are T-dependent. A type parameter of the trait that declares
  /// an inherited invariant is T-dependent where its type argument in the extends clauses is.
  /// </summary>
  private void EnqueueInheritedInvariants(TopLevelDeclWithMembers withInvariants, ISet<TypeParameter> dependentParameters) {
    foreach (var (invariant, receiver) in withInvariants.InvariantTypeDecl?.InheritedInvariants ?? []) {
      var trait = invariant.EnclosingClass;
      var dependent = trait.TypeArgs
        .Where((_, i) => i < receiver.TypeArgs.Count && DependsOnOwner(receiver.TypeArgs[i], dependentParameters))
        .ToHashSet();
      Enqueue(invariant, dependent);
    }
  }

  private void Enqueue(MemberDecl member) => Enqueue(member, new HashSet<TypeParameter>());

  private void Enqueue(MemberDecl member, ISet<TypeParameter> dependentParameters) {
    var typeParameters = member is MethodOrFunction callable ? member.EnclosingClass.TypeArgs.Concat(callable.TypeArgs) : member.EnclosingClass.TypeArgs;
    var key = string.Join(",", typeParameters.Select(dependentParameters.Contains));
    if (visitedMembers.Add((member, key))) {
      worklist.Enqueue(new Node(member, null, dependentParameters));
    }
  }

  private void EnqueueType(TopLevelDecl typeDecl, List<Type> typeArgs, ISet<TypeParameter> dependentParameters) {
    var dependent = new HashSet<TypeParameter>();
    for (var i = 0; i < typeDecl.TypeArgs.Count && i < typeArgs.Count; i++) {
      if (DependsOnOwner(typeArgs[i], dependentParameters)) {
        dependent.Add(typeDecl.TypeArgs[i]);
      }
    }
    var key = typeDecl.FullName + "<" + string.Join(",", typeDecl.TypeArgs.Select(dependent.Contains)) + ">" +
              typeDecl.GetHashCode();
    if (visitedTypeNodes.Add(key)) {
      worklist.Enqueue(new Node(null, typeDecl, dependent));
    }
  }

  /// <summary>
  /// Put into the cone the declarations whose constraints decide which values "type" has.  "origin" is where the
  /// cone reaches the type.
  ///
  /// The total (->) and partial (-->) arrow types are subset types of the arrow type (~>), with a constraint that
  /// quantifies over their parameter types: a function value's precondition holds, or its reads clause is empty, at
  /// every value of them.  So an arrow type with a T-dependent parameter type refers to the set of values of that
  /// type, as a bound variable of it would (clause 1).  This is reported at "origin".
  /// </summary>
  private void ReachType(Type type, IOrigin origin) {
    type = type.NormalizeExpandKeepConstraints();
    if (!ofWitness && type is UserDefinedType { ResolvedClass: SubsetTypeDecl arrowTypeDecl } && IsConstrainedArrowTypeDecl(arrowTypeDecl) &&
        type.TypeArgs.SkipLast(1).FirstOrDefault(DependsOnOwner) is { } parameterType) {
      Error(origin, $"refers to the set of values of '{parameterType}'{DependsOnOwnerNote(parameterType)}, " +
                    $"in the constraint of the arrow type '{type}'");
    }
    foreach (var typeArg in type.TypeArgs) {
      ReachType(typeArg, origin);
    }
    if (type is UserDefinedType { ResolvedClass: SubsetTypeDecl or NewtypeDecl or DatatypeDecl } udt) {
      EnqueueType(udt.ResolvedClass, udt.TypeArgs, current.DependentParameters);
    }
  }

  /// <summary>
  /// Put into the cone the types given as type arguments: the declaration they instantiate may choose a value of one.
  /// </summary>
  private void ReachTypeArguments(IEnumerable<Type>? typeArguments, IOrigin origin) {
    if (checkProofs) {
      foreach (var typeArgument in typeArguments ?? []) {
        ReachType(typeArgument, origin);
      }
    }
  }

  private static bool IsConstrainedArrowTypeDecl(SubsetTypeDecl decl) {
    return ArrowType.IsPartialArrowTypeName(decl.Name) || ArrowType.IsTotalArrowTypeName(decl.Name);
  }

  // ----- T-dependent types ------------------------------------------------------------------------------------

  private bool DependsOnOwner(Type type) => DependsOnOwner(type, current.DependentParameters);

  private bool DependsOnOwner(Type type, ISet<TypeParameter> dependentParameters) {
    type = type.NormalizeExpandKeepConstraints();
    if (type is UserDefinedType { ResolvedClass: TypeParameter typeParameter }) {
      return dependentParameters.Contains(typeParameter);
    }
    if (type.TypeArgs.Any(typeArg => DependsOnOwner(typeArg, dependentParameters))) {
      return true;
    }
    return type is UserDefinedType { ResolvedClass: { } typeDecl } && DeclDependsOnOwner(typeDecl);
  }

  /// <summary>
  /// Whether the values of "typeDecl", instantiated with type arguments that are not T-dependent, are defined with
  /// the values of T. An active recursive visit counts as independent to break cycles. Only positive
  /// answers are retained afterwards: a negative reached on the stack may precede a path to T.
  /// </summary>
  private bool DeclDependsOnOwner(TopLevelDecl typeDecl) {
    if (declDependence.TryGetValue(typeDecl, out var result)) {
      return result;
    }
    declDependence[typeDecl] = false;
    var none = new HashSet<TypeParameter>();
    result = typeDecl switch {
      InvariantTypeDecl invariantTypeDecl => invariantTypeDecl.Owner == owner || DeclDependsOnOwner(invariantTypeDecl.Owner),
      _ when typeDecl == owner => true,
      NonNullTypeDecl nonNullTypeDecl => DeclDependsOnOwner(nonNullTypeDecl.Class),
      ClassLikeDecl { IsObjectTrait: true } => owner is ClassLikeDecl { IsReferenceTypeDecl: true },
      TopLevelDeclWithMembers withMembers when owner.HeadDerivesFrom(withMembers) || withMembers.HeadDerivesFrom(owner) => true,
      SubsetTypeDecl subsetTypeDecl => DependsOnOwner(subsetTypeDecl.Var.Type, none),
      TypeSynonymDecl synonym => DependsOnOwner(synonym.Rhs, none),
      NewtypeDecl newtypeDecl => DependsOnOwner(newtypeDecl.BaseType, none),
      DatatypeDecl datatypeDecl => datatypeDecl.Ctors.Any(ctor => ctor.Formals.Any(formal => DependsOnOwner(formal.Type, none))),
      _ => false
    };
    declDependence[typeDecl] = result;
    if (!result && !reporter.Options.Get(CommonOptionBag.LegacyMemberInvariantDependence)) {
      // A sibling branch may reach the owner after this visit has returned false through an active
      // ancestor. Such a negative is provisional; a later query must search this declaration again.
      declDependence.Remove(typeDecl);
    }
    return result;
  }

  // ----- raw values ---------------------------------------------------------------------------------------------

  /// <summary>
  /// If "type" is a raw type, that is, a type with invariants or a subset type of it that does not say the
  /// invariants hold, return the declaration of that type.
  /// </summary>
  private static TopLevelDeclWithMembers? RawOwner(Type type) {
    return type.NormalizeExpand() is UserDefinedType { ResolvedClass: TopLevelDeclWithMembers { InvariantTypeDecl: not null } cl } &&
           RawMemberInference.IsRaw(type, cl)
      ? cl
      : null;
  }

  /// <summary>
  /// Whether converting a value of type "source" to "target" tests a raw value against a T-dependent type: either
  /// "source" is raw and "target" is a T-dependent type that is not one of its supertypes, or the two are
  /// collections, arrows or instances of one generic type whose arguments are so converted.
  /// </summary>
  private bool ConvertsRawValue(Type source, Type target) {
    if (ofWitness || source.Equals(target, true)) {
      return false;
    }
    if (RawOwner(source) != null) {
      return !Type.GetTowerOfSubsetTypes(source).Exists(supertype => supertype.Equals(target, true)) && DependsOnOwner(target);
    }
    if (DependsOnOwner(target) && !DependsOnOwner(source)) {
      // A value of a type that does not depend on T, such as the base type of a newtype with invariants, converted to
      // one that does: the conversion tests the value against the invariants, as a conversion of a raw value does.
      return true;
    }
    var s = source.NormalizeExpand();
    var t = target.NormalizeExpand();
    return s.TypeArgs.Count != 0 && s.TypeArgs.Count == t.TypeArgs.Count && Type.SameHead(s, t) &&
           s.TypeArgs.Zip(t.TypeArgs).Any(pair => ConvertsRawValue(pair.First, pair.Second));
  }

  // ----- the clauses --------------------------------------------------------------------------------------------

  private string Subject {
    get {
      if ((current.Member is MemberInvariant or MemberWitness && current.Member.EnclosingClass == owner) ||
          (current.Type is InvariantTypeDecl ownType && ownType.Owner == owner)) {
        return ofWitness ? $"the witness of '{owner.Name}'" : $"the invariant of '{owner.Name}'";
      }
      var what = current.Member switch {
        MemberWitness witness => $"the witness of '{witness.EnclosingClass.Name}'",
        MemberInvariant invariant => $"the invariant of '{invariant.EnclosingClass.Name}'",
        { } member => $"'{member.Name}'",
        _ => current.Type is InvariantTypeDecl invariantTypeDecl ? $"the invariant of '{invariantTypeDecl.Owner.Name}'" : $"'{current.Type!.Name}'"
      };
      return $"{what} is used by the {(ofWitness ? "witness" : "invariant")} of '{owner.Name}' and";
    }
  }

  private void Error(IOrigin origin, string message) {
    if (!reported.Add((origin.Uri?.ToString(), origin.Center.pos))) {
      return;
    }
    reporter.Error(MessageSource.Resolver, origin, $"{Subject} {message}");
  }

  private string DependsOnOwnerNote(Type type) {
    var name = type.ToString();
    return name == owner.Name ? "" : $", which depends on '{owner.Name}'";
  }

  /// <summary>
  /// Clauses 1 and 5 for a bound variable of a quantifier, a comprehension or a let-such-that expression.
  /// </summary>
  private void CheckBoundVariable(BoundVar boundVar, BoundedPool? bound) {
    CheckChosenValue(boundVar.Type, boundVar.Origin, bound);
  }

  /// <summary>
  /// Clauses 1 and 5 for a value of type "type" that ranges over "bound", if any: a bound variable, or (clause 6)
  /// the left-hand side of a ":|" statement in a proof.
  /// </summary>
  private void CheckChosenValue(Type type, IOrigin origin, BoundedPool? bound) {
    if (!DependsOnOwner(type)) {
      ReachType(type, origin);
      return;
    }
    // In the cone of T's witness, too, a value that is chosen from a collection or equal to a given one is not
    // chosen from the set of values of T.
    var elementType = bound switch {
      CollectionBoundedPool collection => collection.CollectionElementType,
      ExactBoundedPool exact => exact.E.Type,
      SubSetBoundedPool subset => subset.UpperBound.Type,
      _ => null
    };
    if (elementType == null) {
      Error(origin, $"refers to the set of values of '{type}'{DependsOnOwnerNote(type)}");
    } else if (ConvertsRawValue(elementType, type)) {
      Error(origin, $"tests a raw value against '{type}'");
    }
    ReachType(type, origin);
  }

  /// <summary>
  /// Clause 5 for an implicit conversion of "expr" to "target": an argument, a component, an element, a bound
  /// value or a result.
  /// </summary>
  private void CheckSlot(Expression expr, Type target) {
    ReachType(target, expr.Origin);
    foreach (var terminal in expr.TerminalExpressions) {
      if (terminal.Type != null && ConvertsRawValue(terminal.Type, target)) {
        Error(terminal.Origin, $"converts a raw value to '{target}'");
      }
    }
  }

  /// <summary>
  /// Clause 5 for a receiver: a member that is not a raw member of a type with invariants (a member of the receiver's
  /// type or of a trait it extends, that is not raw, or a member of a trait without invariants) is applied to a value
  /// of the receiver's type, so a raw receiver is converted to it. A field whose value is stored needs no conversion.
  /// </summary>
  private void CheckReceiver(Expression? receiver, MemberDecl member) {
    if (receiver?.Type == null || member is { IsStatic: true } or SpecialField || RawMemberInference.IsStoredField(member) ||
        (RawMemberInference.HasRawCounterpart(member) && RawMemberInference.IsRawMember(member)) ||
        ofWitness || RawOwner(receiver.Type) is not { InvariantTypeDecl: { } invariantTypeDecl }) {
      return;
    }
    var target = new UserDefinedType(receiver.Origin, invariantTypeDecl.Name, invariantTypeDecl, receiver.Type.NormalizeExpand().TypeArgs);
    ReachType(target, receiver.Origin);
    if (DependsOnOwner(target)) {
      Error(receiver.Origin, $"converts a raw value to '{target}', by applying '{member.Name}', which is not a raw member, to it");
    }
  }

  /// <summary>
  /// The type parameters among "formals" whose type arguments, "actuals", are T-dependent.
  /// </summary>
  private ISet<TypeParameter> DependentFormals(IEnumerable<TypeParameter> formals, IEnumerable<Type>? actuals) {
    return formals.Zip(actuals ?? []).Where(pair => DependsOnOwner(pair.Second)).Select(pair => pair.First).ToHashSet();
  }

  /// <summary>
  /// Clauses 2 and 4 for a use of "function", called or as a value, with the type arguments "classTypeArgs" of its
  /// enclosing declaration and "functionTypeArgs" of its own, and the function's place in the cone (clause 2).
  /// </summary>
  private void CheckFunctionUse(Function function, IEnumerable<Type>? classTypeArgs, IEnumerable<Type>? functionTypeArgs, IOrigin origin) {
    if (function is { IsStatic: false, Body: null, EnclosingClass: TraitDecl }) {
      Error(origin, $"uses '{function.Name}', which is dynamically bound, so the bodies it stands for are not all known");
    }
    var dependent = DependentFormals(function.EnclosingClass.TypeArgs, classTypeArgs);
    dependent.UnionWith(DependentFormals(function.TypeArgs, functionTypeArgs));
    Enqueue(function, dependent);
  }

  /// <summary>
  /// Clause 3 for "fn", which is applied: only a lambda expression or a named function, applied on the spot, has a
  /// body that the cone can see.
  /// </summary>
  private void CheckApplied(Expression fn) {
    if (ofWitness) {
      return;
    }
    switch (fn.Resolved) {
      case LambdaExpr:
      case MemberSelectExpr { Member: Function { EnclosingClass: not ArrowTypeDecl } }:
        return;
      default:
        Error(fn.Origin, "applies a function value that is not a lambda expression or a named function, so the body it applies is not known");
        return;
    }
  }

  /// <summary>
  /// A call of a lemma, by a binding or by a statement of a proof in the cone.  Use the worklist so that calls and
  /// bindings in the lemma's specification and body are followed transitively, with the
  /// dependence of the actual type arguments, and recursive lemmas are visited only once.  The arguments are converted
  /// to the types of the lemma's parameters (clause 5).  The receiver is checked where the call's member selection is
  /// visited.
  /// </summary>
  private void CheckCall(CallStmt call) {
    var method = call.Method;
    if (method is { IsStatic: false, Body: null, EnclosingClass: TraitDecl }) {
      // clause 8
      Error(call.Origin, $"calls '{method.Name}', which is dynamically bound, so the proofs it stands for are not all known");
    }
    var dependent = DependentFormals(method.EnclosingClass.TypeArgs, call.MethodSelect.TypeApplicationAtEnclosingClass);
    dependent.UnionWith(DependentFormals(method.TypeArgs, call.MethodSelect.TypeApplicationJustMember));
    Enqueue(method, dependent);
    ReachTypeArguments(call.MethodSelect.TypeApplicationAtEnclosingClass, call.Origin);
    ReachTypeArguments(call.MethodSelect.TypeApplicationJustMember, call.Origin);
    var typeMap = call.MethodSelect.TypeArgumentSubstitutionsWithParents();
    for (var i = 0; i < call.Args.Count && i < method.Ins.Count; i++) {
      CheckSlot(call.Args[i], method.Ins[i].Type.Subst(typeMap));
    }
  }

  /// <summary>
  /// A statement of a proof in the cone: its expressions are in the cone, and so are the lemmas it
  /// calls.
  /// </summary>
  private void VisitStatement(Statement stmt) {
    switch (stmt) {
      case CallStmt call:
        CheckCall(call);
        break;
      case SingleAssignStmt { Rhs: ExprRhs rhs } assign when assign.Lhs.Type != null:
        CheckSlot(rhs.Expr, assign.Lhs.Type);
        break;
      case SingleAssignStmt { Rhs: HavocRhs } havoc when havoc.Lhs.Type != null && DependsOnOwner(havoc.Lhs.Type):
        // clause 9
        Error(havoc.Origin, $"assigns '*' to a variable of type '{havoc.Lhs.Type}'{DependsOnOwnerNote(havoc.Lhs.Type)}, " +
                            $"so its value is chosen from the set of values of '{havoc.Lhs.Type}'");
        break;
      case VarDeclStmt varDecl:
        foreach (var local in varDecl.Locals) {
          ReachType(local.Type, local.Origin);
          if (varDecl.Assign == null && DependsOnOwner(local.Type)) {
            // clause 6
            Error(local.Origin, $"declares a variable of type '{local.Type}'{DependsOnOwnerNote(local.Type)} without a value, " +
                                $"so its value is chosen from the set of values of '{local.Type}'");
          }
        }
        break;
      case AssignSuchThatStmt suchThat:
        for (var i = 0; i < suchThat.Lhss.Count; i++) {
          if (suchThat.Lhss[i].Type is { } lhsType) {
            CheckChosenValue(lhsType, suchThat.Lhss[i].Origin, suchThat.Bounds?.ElementAtOrDefault(i));
          }
        }
        break;
      case ForallStmt forall:
        for (var i = 0; i < forall.BoundVars.Count; i++) {
          CheckBoundVariable(forall.BoundVars[i], forall.Bounds?.ElementAtOrDefault(i));
        }
        break;
    }
    foreach (var subExpression in stmt.SubExpressions) {
      Visit(subExpression);
    }
    foreach (var subStatement in stmt.SubStatements) {
      VisitStatement(subStatement);
    }
  }

  /// <summary>
  /// Clause 7: a read of a field or an array element of a T-dependent type.
  /// </summary>
  private void CheckHeapRead(Expression read) {
    if (checkProofs && !ofWitness && read.Type != null && DependsOnOwner(read.Type)) {
      Error(read.Origin, $"reads a location of type '{read.Type}'{DependsOnOwnerNote(read.Type)} from the heap");
    }
  }

  /// <summary>
  /// Clause 9: a constant that has no initializer and that no constructor assigns, because it is static or belongs to a
  /// type that is not a reference type, has some value of its type.  Where the type is not T-dependent, its witness is
  /// what shows that there is one.
  /// </summary>
  private void CheckConstantWithoutInitializer(MemberSelectExpr select) {
    if (!checkProofs || select.Type == null) {
      return;
    }
    if (DependsOnOwner(select.Type)) {
      Error(select.Origin, $"uses the constant '{select.Member.Name}', which has no initializer, " +
                           $"so its value is chosen from the set of values of '{select.Type}'{DependsOnOwnerNote(select.Type)}");
    }
  }

  private void Visit(Expression expr) {
    switch (expr) {
      case StmtExpr stmtExpr when !checkProofs:
        if (stmtExpr.LemmaBindingCall is { Method: Lemma legacyBound } legacyCall) {
          // The legacy condition: the binding contributes the lemma's specification, and the proof hints are skipped.
          var legacyDependent = DependentFormals(legacyBound.EnclosingClass.TypeArgs, legacyCall.MethodSelect.TypeApplicationAtEnclosingClass);
          legacyDependent.UnionWith(DependentFormals(legacyBound.TypeArgs, legacyCall.MethodSelect.TypeApplicationJustMember));
          Enqueue(legacyBound, legacyDependent);
        }
        break;
      case StmtExpr stmtExpr:
        if (stmtExpr.LemmaBindingCall is { Method: Lemma } bindingCall) {
          // Unlike a proof hint, a binding contributes the lemma's specification to the expression's meaning.
          CheckCall(bindingCall);
        }
        VisitStatement(stmtExpr.S);
        break;
      case LambdaExpr lambda:
        foreach (var boundVar in lambda.BoundVars) {
          ReachType(boundVar.Type, boundVar.Origin);
        }
        if (lambda.Type.AsArrowType is { } lambdaType) {
          CheckSlot(lambda.Body, lambdaType.Result);
        }
        break;
      case ComprehensionExpr comprehension:
        for (var i = 0; i < comprehension.BoundVars.Count; i++) {
          CheckBoundVariable(comprehension.BoundVars[i], comprehension.Bounds?.ElementAtOrDefault(i));
        }
        if (comprehension is SetComprehension setComprehension && setComprehension.Type.AsSetType is { } setType) {
          CheckSlot(setComprehension.Term, setType.Arg);
        } else if (comprehension is MapComprehension mapComprehension && mapComprehension.Type.AsMapType is { } mapType) {
          if (mapComprehension.TermLeft != null) {
            CheckSlot(mapComprehension.TermLeft, mapType.Domain);
          }
          CheckSlot(mapComprehension.Term, mapType.Range);
        }
        break;
      case LetExpr { Exact: false } letSuchThat:
        var boundVars = letSuchThat.BoundVars.ToList();
        for (var i = 0; i < boundVars.Count; i++) {
          CheckBoundVariable(boundVars[i], letSuchThat.Constraint_Bounds?.ElementAtOrDefault(i));
        }
        break;
      case LetExpr let:
        for (var i = 0; i < let.LHSs.Count && i < let.RHSs.Count; i++) {
          if ((let.LHSs[i].Var?.Type ?? let.LHSs[i].Expr?.Type) is { } lhsType) {
            CheckSlot(let.RHSs[i], lhsType);
          }
        }
        break;
      case FunctionCallExpr call when call.Function != null:
        if (call.Function.EnclosingClass is ArrowTypeDecl) {
          // f.requires(x) or f.reads(x): the specification of a function value
          CheckApplied(call.Receiver);
        } else {
          CheckFunctionUse(call.Function, call.TypeApplication_AtEnclosingClass, call.TypeApplication_JustFunction, call.Origin);
          CheckReceiver(call.Receiver, call.Function);
          ReachTypeArguments(call.TypeApplication_AtEnclosingClass, call.Origin);
          ReachTypeArguments(call.TypeApplication_JustFunction, call.Origin);
        }
        var typeMap = call.GetTypeArgumentSubstitutions();
        for (var i = 0; i < call.Args.Count && i < call.Function.Ins.Count; i++) {
          CheckSlot(call.Args[i], call.Function.Ins[i].Type.Subst(typeMap));
        }
        break;
      case MemberSelectExpr select:
        if (select.Member is Field { IsStatic: false } and not ConstantField { Rhs: not null } && select.Obj?.Type != null &&
            select.Obj.Type.IsRefType) {
          CheckHeapRead(select);
        } else if (select.Member is ConstantField { Rhs: null }) {
          CheckConstantWithoutInitializer(select);
        }
        ReachTypeArguments(select.TypeApplicationAtEnclosingClass, select.Origin);
        ReachTypeArguments(select.TypeApplicationJustMember, select.Origin);
        if (checkProofs && select is { Type: not null, Member: Field and not SpecialField }) {
          ReachType(select.Type, select.Origin);
        }
        if (select.Member is Function function) {
          CheckFunctionUse(function, select.TypeApplicationAtEnclosingClass, select.TypeApplicationJustMember, select.Origin);
        } else if (select.Member is ConstantField { Rhs: not null } constant) {
          // clause 2 for a constant of a generic declaration: its initializer is analysed as instantiated
          Enqueue(constant, DependentFormals(constant.EnclosingClass.TypeArgs, select.TypeApplicationAtEnclosingClass));
        }
        CheckReceiver(select.Obj, select.Member);
        break;
      case SeqSelectExpr arraySelect when arraySelect.Seq.Type?.IsArrayType == true:
        CheckHeapRead(arraySelect);
        break;
      case MultiSelectExpr multiSelect:
        CheckHeapRead(multiSelect);
        break;
      case ApplyExpr apply:
        CheckApplied(apply.Function);
        if (apply.Function.Type.AsArrowType is { } arrowType) {
          for (var i = 0; i < apply.Args.Count && i < arrowType.Args.Count; i++) {
            CheckSlot(apply.Args[i], arrowType.Args[i]);
          }
        }
        break;
      case SeqConstructionExpr construction:
        CheckApplied(construction.Initializer);
        break;
      case DatatypeValue datatypeValue when datatypeValue.Ctor != null:
        var datatypeMap = TypeParameter.SubstitutionMap(datatypeValue.Ctor.EnclosingDatatype.TypeArgs, datatypeValue.InferredTypeArgs);
        for (var i = 0; i < datatypeValue.Arguments.Count && i < datatypeValue.Ctor.Formals.Count; i++) {
          CheckSlot(datatypeValue.Arguments[i], datatypeValue.Ctor.Formals[i].Type.Subst(datatypeMap));
        }
        break;
      case DisplayExpression display when display.Type.NormalizeExpand() is CollectionType collectionType:
        display.Elements.ForEach(element => CheckSlot(element, collectionType.Arg));
        break;
      case MapDisplayExpr mapDisplay when mapDisplay.Type.AsMapType is { } displayMapType:
        foreach (var entry in mapDisplay.Elements) {
          CheckSlot(entry.A, displayMapType.Domain);
          CheckSlot(entry.B, displayMapType.Range);
        }
        break;
      case SeqUpdateExpr update:
        switch (update.Seq.Type.NormalizeExpand()) {
          case SeqType seqType:
            CheckSlot(update.Value, seqType.Arg);
            break;
          case MapType updatedMapType:
            CheckSlot(update.Index, updatedMapType.Domain);
            CheckSlot(update.Value, updatedMapType.Range);
            break;
          case MultiSetType multiSetType:
            CheckSlot(update.Index, multiSetType.Arg);
            break;
        }
        break;
      case LiteralExpr { Value: not null } literal when !ofWitness && literal.Type != null && RawOwner(literal.Type) == null &&
                                                         DependsOnOwner(literal.Type):
        // A literal of a newtype with invariants (or of a type built from one, such as a string of a newtype of
        // characters) is a value of the base type, checked against the invariants: a conversion of a raw value.
        Error(literal.Origin, $"converts a raw value to '{literal.Type}'");
        break;
      case TypeTestExpr test:
        ReachType(test.ToType, test.Origin);
        if (ConvertsRawValue(test.E.Type, test.ToType)) {
          Error(test.Origin, $"tests a raw value against '{test.ToType}'");
        }
        break;
      case ConversionExpr conversion:
        ReachType(conversion.ToType, conversion.Origin);
        if (ConvertsRawValue(conversion.E.Type, conversion.ToType)) {
          Error(conversion.Origin, $"converts a raw value to '{conversion.ToType}'");
        }
        break;
    }
    foreach (var subExpression in expr.SubExpressions) {
      Visit(subExpression);
    }
  }
}
