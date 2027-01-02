using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;

namespace Microsoft.Dafny {
  public partial class BoogieGenerator {
    private static readonly ConditionalWeakTable<ModuleDefinition, InheritedProofDependence> InheritedProofDependences = new();

    /// <summary>
    /// Whether the refinement base's proof of "context" may not hold in the module of "context", because the module adds
    /// invariants to a type, so that the type has fewer values, and the proof may depend on which values it has
    /// (InheritedProofDependence).  The assertions that "context" inherits are then checked again.  So they are if the
    /// proof may depend on the body of a Valid() to which {:autocontracts} adds conjuncts in the module.
    /// </summary>
    public static bool ProofDependsOnAddedInvariants(ICallable context, DafnyOptions options) {
      if (context is not { EnclosingModule: { Implements: not null } module } ||
          !(options.Get(CommonOptionBag.MemberInvariants) && AddsInvariantConjuncts(module, options)) &&
          !ExtendsInheritedPredicate(module)) {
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

    private static readonly ConditionalWeakTable<ModuleDefinition, StrongBox<bool>> ExtendsInheritedPredicateCache = new();

    /// <summary>
    /// Whether {:autocontracts} adds something in "module" to a member that "module" inherits, because "module" adds
    /// fields to the class, or may have done so in the module to which "module" binds an import of its refinement base.
    /// The only other change that a refinement makes to an inherited definition is to give it a body.
    /// </summary>
    private static bool ExtendsInheritedPredicate(ModuleDefinition module) {
      return ExtendsInheritedPredicateCache.GetValue(module, _ => new StrongBox<bool>(
        module.Implements != null &&
        (BindsAbstractImport(module) ? InheritedProofDependence.VisibleModules(module) : [module])
        .SelectMany(visible => visible.TopLevelDecls).OfType<TopLevelDeclWithMembers>()
        .SelectMany(type => type.Members).Any(IsExtendedCopy))).Value;
    }

    /// <summary>
    /// Whether {:autocontracts} added something to "member", which a refining module inherits, in that module.
    /// </summary>
    private static bool IsExtendedCopy(MemberDecl member) {
      return member is Function { MustReverify: true } or MethodOrConstructor { MustReverify: true } &&
             RefinementBaseCounterpart(member) != null;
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
    ///
    /// A definition may also reach the proof through an axiom, without being named in the code.  A function of a trait
    /// is equal to its overrides, for the values of the types that declare them, so it brings all the overrides in the
    /// module and the modules it imports, and an override brings the function it overrides.  In the same way, a trait
    /// brings the types that extend it, and a prefix predicate the least or greatest predicate it is made from.
    ///
    /// {:autocontracts} adds conjuncts to the body of an inherited Valid() for the fields that the refining module adds
    /// to the class.  A proof depends on them if the code, as above, includes that Valid().
    /// </summary>
    private class InheritedProofDependence(ModuleDefinition module, DafnyOptions options) {
      private readonly Dictionary<ICallable, bool> proofs = new();
      private readonly Dictionary<TopLevelDecl, bool> types = new();
      private readonly HashSet<Declaration> independent = [];
      private readonly List<TopLevelDeclWithMembers> visibleTypes = VisibleModules(module)
        .SelectMany(visible => visible.TopLevelDecls).OfType<TopLevelDeclWithMembers>().Distinct().ToList();
      private readonly bool addsInvariants = options.Get(CommonOptionBag.MemberInvariants) && AddsInvariantConjuncts(module, options);
      private readonly bool bindsAbstractImport = BindsAbstractImport(module);
      private ILookup<Function, Function> overrides;

      /// <summary>
      /// The functions that directly override "function", in the module and the modules it imports.
      /// </summary>
      private IEnumerable<Function> Overrides(Function function) {
        overrides ??= visibleTypes.SelectMany(type => type.Members).OfType<Function>()
          .Where(member => member.OverriddenFunction != null).ToLookup(member => member.OverriddenFunction);
        return overrides[function];
      }

      /// <summary>
      /// The types that extend "decl", if it is a trait, in the module and the modules it imports.
      /// </summary>
      private IEnumerable<TopLevelDeclWithMembers> ExtendingTypes(TopLevelDecl decl) {
        return Owner(decl) is TraitDecl trait
          ? visibleTypes.Where(type => type != trait && type.HeadDerivesFrom(trait))
          : [];
      }

      /// <summary>
      /// "module", its submodules, the modules it imports, and so on.  Some of their declarations may not be visible in
      /// "module", which only makes the answer more conservative.
      /// </summary>
      public static HashSet<ModuleDefinition> VisibleModules(ModuleDefinition module) {
        var modules = new HashSet<ModuleDefinition> { module };
        var worklist = new Queue<ModuleDefinition>(modules);
        while (worklist.Count != 0) {
          foreach (var decl in worklist.Dequeue().TopLevelDecls.OfType<ModuleDecl>()) {
            ModuleDefinition[] named = [
              decl.Signature?.ModuleDef, (decl as LiteralModuleDecl)?.ModuleDef,
              (decl as AbstractModuleDecl)?.OriginalSignature?.ModuleDef
            ];
            foreach (var definition in named.Where(definition => definition != null && modules.Add(definition))) {
              worklist.Enqueue(definition);
            }
          }
        }
        return modules;
      }

      /// <summary>
      /// The declaration whose values, or some of them, are those of "decl".
      /// </summary>
      private static TopLevelDecl Owner(TopLevelDecl decl) {
        return decl switch {
          NonNullTypeDecl nonNull => nonNull.Class,
          InvariantTypeDecl invariantType => invariantType.Owner,
          _ => decl
        };
      }

      /// <summary>
      /// Whether the body of "function" has conjuncts that the body known to the refinement base did not have.  In a
      /// module to which "module" binds an import, they may come from any refinement that leads to that module.
      /// </summary>
      private bool IsExtended(Function function) {
        if (function.EnclosingClass.EnclosingModuleDefinition == module) {
          return IsExtendedCopy(function);
        }
        for (MemberDecl member = function; bindsAbstractImport && member != null; member = RefinementBaseCounterpart(member)) {
          if (IsExtendedCopy(member)) {
            return true;
          }
        }
        return false;
      }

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
            foreach (var component in Components(decl).SelectMany(Declarations).Concat(ExtendingTypes(decl)).Where(visited.Add)) {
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
      /// Whether "decl" has an invariant that the refinement base did not check.
      /// </summary>
      private bool HasAddedInvariant(TopLevelDecl decl) {
        return Owner(decl) is TopLevelDeclWithMembers owner &&
               ConstraintInvariants(owner).Any(invariant => !CheckedByRefinementBase(owner, invariant, module, options));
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
                found = found || dependence.IsExtended(function);
                AddSpecification(function);
                Add(function.Body);
                AddOverridden(function, function.OverriddenFunction);
                dependence.Overrides(function).ToList().ForEach(AddOverride);
                if (function is PrefixPredicate prefixPredicate) {
                  Add(prefixPredicate.ExtremePred);
                }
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

        /// <summary>
        /// Add "overridden", which "member" overrides, or null if there is none, for the type that declares "member".
        /// </summary>
        private void AddOverridden(MemberDecl member, MemberDecl overridden) {
          if (overridden != null) {
            var actuals = ((TopLevelDeclWithMembers)member.EnclosingClass).ParentFormalTypeParametersToActuals;
            overridden.EnclosingClass.TypeArgs.ForEach(formal => AddChoice(actuals[formal]));
            Add(overridden);
          }
        }

        /// <summary>
        /// Add "function", which overrides a function that the code uses.  The code does not say with which type
        /// arguments: those that are not arguments of the trait, too, may depend on an added invariant.
        /// </summary>
        private void AddOverride(Function function) {
          var type = (TopLevelDeclWithMembers)function.EnclosingClass;
          var retained = function.OverriddenFunction.EnclosingClass.TypeArgs
            .Select(formal => type.ParentFormalTypeParametersToActuals[formal].AsTypeParameter).ToList();
          found = found || dependence.addsInvariants && type.TypeArgs.Any(parameter => !retained.Contains(parameter));
          Add(function);
        }

        private void AddConstraint(TopLevelDecl decl) {
          foreach (var type in dependence.ExtendingTypes(decl)) {
            Add(type);
            if (type.InvariantTypeDecl != null) {
              Add(type.InvariantTypeDecl);
            }
            if (type is ClassLikeDecl { NonNullTypeDecl: { } nonNull }) {
              Add(nonNull);
            }
          }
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
              break;
            case MethodOrConstructor method:
              AddSpecification(method);
              if (method.Body != null) {
                Visit(method.Body, false);
              }
              AddOverridden(method, method.OverriddenMethod);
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
