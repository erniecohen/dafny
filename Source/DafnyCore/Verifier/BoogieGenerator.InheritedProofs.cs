using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;

namespace Microsoft.Dafny {
  public partial class BoogieGenerator {
    private static readonly ConditionalWeakTable<ModuleDefinition, InheritedProofDependence> InheritedProofDependences = new();

    /// <summary>
    /// Whether the refinement base's proof of "context" may not hold in the module of "context", because the module adds
    /// invariants to a type, so that the type has fewer values, and the proof may depend on which values it has
    /// (InheritedProofDependence).  The assertions that "context" inherits are then checked again.
    /// </summary>
    public static bool ProofDependsOnAddedInvariants(ICallable context, DafnyOptions options) {
      if (context is not { EnclosingModule: { Implements: not null } module } ||
          !options.Get(CommonOptionBag.MemberInvariants) || !AddsInvariantConjuncts(module, options)) {
        return false;
      }
      return InheritedProofDependences.GetValue(module, m => new InheritedProofDependence(m, options)).OfProof(context);
    }

    /// <summary>
    /// Whether the values of "type" are, or are built from, values of a type to which "module" adds an invariant.
    /// </summary>
    private static bool DependsOnAddedInvariants(Type type, ModuleDefinition module, DafnyOptions options) {
      return module is { Implements: not null } && options.Get(CommonOptionBag.MemberInvariants) &&
             AddsInvariantConjuncts(module, options) &&
             InheritedProofDependences.GetValue(module, m => new InheritedProofDependence(m, options)).HasAddedInvariant(type);
    }

    /// <summary>
    /// Issue 978 (--member-invariants): looks for what may make a proof depend on the set of values of a type to which
    /// a refining module adds an invariant.
    ///
    /// The refinement base proved its assertions for all the values that the type had there.  The refining module checks
    /// the added invariant wherever inherited code converts a value to the type (InheritedConjunctOrigin), so the
    /// variables of inherited code stand for some of the values that the proof was for, and the proof holds for them.
    /// But it does not say anything about what the inherited code states of the set of all values of the type, or
    /// takes from that set, which is now smaller.  The code does so where
    ///  - a variable is bound, by a quantifier, a comprehension, a "forall" statement or ":|", and has a type that
    ///    depends on the set;
    ///  - a value is tested against such a type;
    ///  - such a type instantiates a function, constant, method or lemma, which may do any of these with its type
    ///    parameter;
    ///  - a subset type or newtype has a constraint, or a type has an invariant, that does so.  It is then a different
    ///    type in the refining module, although no invariant was added to it.
    ///
    /// A variable, field or array that the program gives no value has some value of its type, and the proof was for any.
    /// Whether there is one, where the refining module made the type possibly empty, is checked again by itself
    /// (InheritedInhabitanceOrigin).
    ///
    /// The code includes the functions and constants it uses, with their bodies, whose definitions the refining module
    /// uses in place of those the proof was for, and the specifications of the methods and lemmas it calls.  A lemma
    /// whose own specification depends on the set is verified again itself.
    /// </summary>
    private class InheritedProofDependence(ModuleDefinition module, DafnyOptions options) {
      private readonly Dictionary<ICallable, bool> proofs = new();
      private readonly Dictionary<TopLevelDecl, bool> types = new();
      private readonly HashSet<Declaration> independent = [];

      public bool OfProof(ICallable context) {
        if (context is CallableWrapper wrapper) {
          context = wrapper.CwInner;
        }
        if (!proofs.TryGetValue(context, out var result)) {
          var code = new Code(this);
          code.AddProof(context);
          result = code.Run();
          proofs.Add(context, result);
        }
        return result;
      }

      /// <summary>
      /// Whether the values of "type" are, or are built from, values of a type with an added invariant.
      /// </summary>
      public bool HasAddedInvariant(Type type) {
        type = type?.NormalizeExpandKeepConstraints();
        return type != null && (type.TypeArgs.Any(HasAddedInvariant) ||
                                type is UserDefinedType { ResolvedClass: { } decl and not TypeParameter } && ReachesAddedInvariant(decl));
      }

      private bool ReachesAddedInvariant(TopLevelDecl root) {
        if (!types.TryGetValue(root, out var result)) {
          var visited = new HashSet<TopLevelDecl> { root };
          var worklist = new Queue<TopLevelDecl>(visited);
          while (!result && worklist.Count != 0) {
            var decl = worklist.Dequeue();
            result = HasAddedInvariant(decl);
            foreach (var component in Components(decl).SelectMany(Declarations).Where(visited.Add)) {
              worklist.Enqueue(component);
            }
          }
          types.Add(root, result);
        }
        return result;
      }

      /// <summary>
      /// The declarations that "type" names.
      /// </summary>
      private static IEnumerable<TopLevelDecl> Declarations(Type type) {
        type = type?.NormalizeExpandKeepConstraints();
        if (type == null) {
          return [];
        }
        var arguments = type.TypeArgs.SelectMany(Declarations);
        return type is UserDefinedType { ResolvedClass: { } decl and not TypeParameter } ? arguments.Prepend(decl) : arguments;
      }

      /// <summary>
      /// Whether "decl" has an invariant that the refinement base did not check, or is a trait that such a type extends.
      /// </summary>
      private bool HasAddedInvariant(TopLevelDecl decl) {
        if (decl is NonNullTypeDecl nonNull) {
          decl = nonNull.Class;
        } else if (decl is InvariantTypeDecl invariantType) {
          decl = invariantType.Owner;
        }
        return decl is TopLevelDeclWithMembers withMembers &&
               (Added(withMembers) ||
                decl is TraitDecl trait && module.TopLevelDecls.OfType<TopLevelDeclWithMembers>().Any(extending =>
                  extending.HeadDerivesFrom(trait) && Added(extending)));

        bool Added(TopLevelDeclWithMembers owner) {
          return ConstraintInvariants(owner).Any(invariant => !CheckedByRefinementBase(owner, invariant, module, options));
        }
      }

      private static IEnumerable<Type> Components(TopLevelDecl decl) {
        return decl switch {
          NonNullTypeDecl nonNull => [UserDefinedType.FromTopLevelDecl(nonNull.Origin, nonNull.Class)],
          SubsetTypeDecl subsetType => [subsetType.Var.Type],
          NewtypeDecl newtype => [newtype.BaseType],
          TypeSynonymDecl synonym => [synonym.Rhs],
          DatatypeDecl datatype => datatype.Ctors.SelectMany(ctor => ctor.Formals).Select(formal => formal.Type),
          _ => []
        };
      }

      /// <summary>
      /// The code that a proof is about: the state of the visitor is not used.
      /// </summary>
      private class Code(InheritedProofDependence dependence) : TopDownVisitor<bool> {
        private bool found;
        private readonly HashSet<Declaration> visited = [];
        private readonly Queue<Declaration> worklist = new();

        public bool Run() {
          while (!found && worklist.Count != 0) {
            switch (worklist.Dequeue()) {
              case Function function:
                AddSpecification(function);
                Add(function.Body);
                break;
              case ConstantField constant:
                AddType(constant.Type);
                Add(constant.Rhs);
                break;
              case MethodOrConstructor method:
                AddSpecification(method);
                break;
              case TopLevelDecl typeDecl:
                AddConstraint(typeDecl);
                break;
            }
          }
          if (!found) {
            // Everything that the visited declarations lead to was visited, too.
            dependence.independent.UnionWith(visited);
          }
          return found;
        }

        public void Add(Expression expr) {
          if (expr != null && !found) {
            Visit(expr, false);
          }
        }

        private void Add(Declaration declaration) {
          if (!dependence.independent.Contains(declaration) && visited.Add(declaration)) {
            worklist.Enqueue(declaration);
          }
        }

        private void AddConstraint(TopLevelDecl decl) {
          Components(decl).ToList().ForEach(AddType);
          switch (decl) {
            case InvariantTypeDecl invariantType:
              ConstraintInvariants(invariantType.Owner).ToList().ForEach(Add);
              Add(invariantType.HeaderConjunct);
              break;
            case NonNullTypeDecl { Class: TopLevelDeclWithMembers cl }:
              ConstraintInvariants(cl).ToList().ForEach(Add);
              break;
            case SubsetTypeDecl subsetType:
              Add(subsetType.Constraint);
              break;
            case NewtypeDecl newtype:
              Add(newtype.Constraint);
              break;
          }
        }

        /// <summary>
        /// Add what the checks of "context" are about: those of its specification, its body, and its override of a
        /// member of a trait.
        /// </summary>
        public void AddProof(ICallable context) {
          switch (context) {
            case Function function:
              Add(function);
              AddProof(function.ByMethodDecl);
              for (var overridden = function.OverriddenFunction; overridden != null; overridden = overridden.OverriddenFunction) {
                Add(overridden);
              }
              break;
            case MethodOrConstructor method:
              AddSpecification(method);
              if (method.Body != null) {
                Visit(method.Body, false);
              }
              for (var overridden = method.OverriddenMethod; overridden != null; overridden = overridden.OverriddenMethod) {
                Add(overridden);
              }
              break;
            case ConstantField constant:
              Add(constant);
              break;
            case IteratorDecl iterator:
              iterator.Ins.Concat(iterator.Outs).ToList().ForEach(formal => AddType(formal.Type));
              Visit(iterator.Requires.Concat(iterator.Ensures).Concat(iterator.YieldRequires).Concat(iterator.YieldEnsures), false);
              Visit(iterator.Reads.Expressions, false);
              Visit(iterator.Modifies.Expressions, false);
              Visit(iterator.Decreases.Expressions, false);
              if (iterator.Body != null) {
                Visit(iterator.Body, false);
              }
              break;
            case SubsetTypeDecl subsetType:
              AddConstraint(subsetType);
              Add(subsetType.Witness);
              break;
            case NewtypeDecl newtype:
              AddConstraint(newtype);
              Add(newtype.Witness);
              break;
            case DatatypeDecl datatype:
              foreach (var formal in datatype.Ctors.SelectMany(ctor => ctor.Formals)) {
                AddType(formal.Type);
                Add(formal.DefaultValue);
              }
              break;
          }
        }

        private void AddSpecification(MethodOrFunction callable) {
          callable.Ins.ForEach(formal => {
            AddType(formal.Type);
            Add(formal.DefaultValue);
          });
          if (callable is Function function) {
            AddType(function.ResultType);
          } else {
            ((MethodOrConstructor)callable).Outs.ForEach(formal => AddType(formal.Type));
          }
          Visit(callable.Req, false);
          Visit(callable.Ens, false);
          Visit(callable.Reads.Expressions, false);
          Visit(callable.Decreases.Expressions, false);
          if (callable is MethodOrConstructor method) {
            Visit(method.Mod.Expressions, false);
          }
        }

        /// <summary>
        /// The code takes a value from the set of values of "type", or states something of that set.
        /// </summary>
        private void AddChoice(Type type) {
          AddType(type);
          found = found || dependence.HasAddedInvariant(type);
        }

        /// <summary>
        /// The code has values of "type".  The added invariants are checked where it converts a value to one, but the
        /// other constraints of the type are in the code: they may depend on an added invariant.
        /// </summary>
        private void AddType(Type type) {
          Declarations(type).ToList().ForEach(Add);
        }

        protected override bool VisitOneExpr(Expression expr, ref bool st) {
          AddType(expr.Type);
          switch (expr) {
            case ComprehensionExpr comprehension:
              comprehension.BoundVars.ForEach(boundVar => AddChoice(boundVar.Type));
              break;
            case LetExpr { Exact: false } let:
              let.BoundVars.ToList().ForEach(boundVar => AddChoice(boundVar.Type));
              break;
            case LetExpr let:
              let.BoundVars.ToList().ForEach(boundVar => AddType(boundVar.Type));
              break;
            case TypeTestExpr test:
              AddChoice(test.ToType);
              break;
            case FunctionCallExpr call:
              call.TypeApplication_AtEnclosingClass?.ForEach(AddChoice);
              call.TypeApplication_JustFunction?.ForEach(AddChoice);
              Add(call.Function);
              break;
            case MemberSelectExpr select:
              select.TypeApplicationAtEnclosingClass?.ForEach(AddChoice);
              select.TypeApplicationJustMember?.ForEach(AddChoice);
              if (select.Member is Function or ConstantField { Rhs: not null }) {
                Add(select.Member);
              }
              break;
          }
          return !found;
        }

        protected override bool VisitOneStmt(Statement stmt, ref bool st) {
          switch (stmt) {
            case VarDeclStmt varDecl:
              varDecl.Locals.ForEach(local => AddType(local.Type));
              break;
            case AssignSuchThatStmt suchThat:
              suchThat.Lhss.ForEach(lhs => AddChoice(lhs.Type));
              break;
            case ForallStmt forall:
              forall.BoundVars.ForEach(boundVar => AddChoice(boundVar.Type));
              break;
            case CallStmt call:
              call.MethodSelect.TypeApplicationAtEnclosingClass?.ForEach(AddChoice);
              call.MethodSelect.TypeApplicationJustMember?.ForEach(AddChoice);
              Add(call.Method);
              break;
          }
          return !found;
        }
      }
    }
  }
}
