//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

#nullable enable
using System.Collections.Generic;
using System.Linq;
using System.Threading;

namespace Microsoft.Dafny;

/// <summary>
/// The last check against Landin's knots: a function value stored in the heap that applies itself.
/// Applying a function value gets no termination check, so a value must not be stored where it can
/// reach itself.  There are two ways to do that:
///   * a function that reads the heap ( ~> ) can reach any memory;
///   * any function can reach, without reading the heap, what its arguments and their constants
///     hold.  So a function in a constant of an object must not take an argument from which it can
///     reach an object of that class.
/// The three HigherOrderHeapAllocationChecker classes run on each module, and see what the module sees.
/// This checker runs once on the whole program, after all modules are resolved and with the visibility
/// scopes off, so one search decides for every store what the stored value may hold:
///   * a type that an export set hides is searched as its definition
///     (https://github.com/erniecohen/dafny/issues/1000), and an abstract type of a replaceable module
///     as what replaces it;
///   * a value of a trait type may be a value of any datatype or newtype that extends the trait
///     (https://github.com/erniecohen/dafny/issues/1001);
///   * a type parameter is searched wherever it is instantiated, also if its values are stored only in
///     constants (https://github.com/erniecohen/dafny/issues/1002).
/// The stores (see VisitOneStatement and CollectFields) are the assignments, the results of calls, the
/// initializers of arrays (https://github.com/erniecohen/dafny/issues/1004), and the fields of an
/// iterator, which its constructor sets without an assignment (https://github.com/erniecohen/dafny/issues/1003).
/// The hidden --legacy-unchecked-function-stores turns the checker off.
/// </summary>
class StoredFunctionChecker : TypeInstantiationVisitor {
  private const string Prefix = "To prevent the creation of non-terminating functions, ";

  /// <summary>
  /// Where a value is held: in a constant of an object of type "Host", or, if "Host" is null, in memory
  /// that only a function that reads the heap can get at.  "Left" says that it is not the value itself
  /// that is held, but a function that takes the value as an argument.
  /// </summary>
  private readonly record struct Place(UserDefinedType? Host, bool Left);

  /// <summary>
  /// A function that reads the heap, or, if "Reaches" is not null, one that reaches an object of that class.
  /// "Implementer" is the declaration through which a trait type leads to it, or null.
  /// </summary>
  private sealed record Violation(TopLevelDecl? Reaches, TopLevelDecl? Implementer = null, TraitDecl? Trait = null);

  private readonly record struct Store(UserDefinedType? Host, Type Type, IOrigin Origin);

  private readonly record struct Instantiation(Type Actual, IOrigin Origin);

  private readonly ErrorReporter reporter;
  private readonly CancellationToken cancellationToken;
  private readonly CardinalityCanonicalizer canonicalizer;
  private readonly List<TopLevelDecl> declarations;
  private readonly Dictionary<MemberDecl, MemberDecl> replacementOf = new();
  private readonly Dictionary<TraitDecl, List<TopLevelDeclWithMembers>> implementers = new();

  private readonly List<Store> stores = [];
  private readonly Dictionary<TypeParameter, List<Instantiation>> instantiations = new();
  private readonly HashSet<(TypeParameter, string)> seenInstantiations = [];
  // Where the values of a type parameter may be held, each with the reason
  private readonly HashSet<(TypeParameter, string)> places = [];
  private readonly Queue<(TypeParameter Formal, Place Place, string Reason)> pending = new();
  private readonly HashSet<(object, IOrigin)> reported = [];
  private readonly Dictionary<TopLevelDecl, int> numbers = new();

  /// <summary>
  /// Stands for any type, in the type arguments of a host.  A bound on the size of a host ends the
  /// propagation through a method that calls itself with larger and larger type arguments.
  /// </summary>
  private static readonly Type AnyType = new UserDefinedType(new TypeParameter(SourceOrigin.NoToken, new Name("_"), TPVarianceSyntax.NonVariant_Strict));
  private const int MaxHostSize = 20;

  private StoredFunctionChecker(Program program, CancellationToken cancellationToken) {
    reporter = program.Reporter;
    this.cancellationToken = cancellationToken;
    canonicalizer = new CardinalityCanonicalizer(cancellationToken, program.Replacements);
    declarations = program.RawModules().Append(program.SystemModuleManager.SystemModule).Distinct()
      .SelectMany(module => module.TopLevelDecls).ToList();
  }

  /// <summary>
  /// Requires a program without errors that CardinalityValidator has accepted, and disabled scopes.
  /// </summary>
  public static void Check(Program program, CancellationToken cancellationToken) {
    // Each older option restores the unsound behavior of its own time, before this check
    if (program.Options.Get(CommonOptionBag.LegacyUncheckedFunctionStores) ||
        program.Options.Get(CommonOptionBag.LegacyReadingFunctionsInDatatypes) ||
        program.Options.Get(CommonOptionBag.LegacyFunctionStoreLocations) ||
        program.Options.Get(CommonOptionBag.LegacyGenericFunctionStores) ||
        program.Options.Get(CommonOptionBag.LegacyStoredFunctionCallbacks)) {
      return;
    }
    new StoredFunctionChecker(program, cancellationToken).Check();
  }

  private void Check() {
    foreach (var decl in declarations) {
      cancellationToken.ThrowIfCancellationRequested();
      CollectImplementer(decl);
      CollectReplacedMembers(decl);
    }
    foreach (var decl in declarations) {
      cancellationToken.ThrowIfCancellationRequested();
      HeaderInstantiations(decl);
      CollectOverrides(decl);
      VisitOneDeclaration(decl);
    }
    foreach (var decl in declarations.OfType<ClassDecl>()) {
      CollectFields(decl);
    }
    foreach (var store in stores) {
      if (Search(new Place(store.Host, false), store.Type, "a value whose type mentions it is stored") is { } violation) {
        Report("store", store.Origin, "this store is disallowed: " + Explain(store.Type, false, violation));
      }
    }
    while (pending.TryDequeue(out var item)) {
      cancellationToken.ThrowIfCancellationRequested();
      var (formal, place, because) = item;
      foreach (var (actual, origin) in instantiations.GetValueOrDefault(formal) ?? []) {
        var reason = $"it instantiates type parameter '{formal.Name}' of '{ParentName(formal)}', whose values may be stored";
        var host = Generalize(place.Host, tp => tp == formal ? actual : AnyType);
        if (Search(new Place(host, place.Left), actual, reason) is { } violation) {
          Report(formal, origin, $"type parameter '{formal.Name}' of '{ParentName(formal)}' cannot be instantiated with '{actual}': " +
                         $"values of '{formal.Name}' may be {(place.Left ? "arguments of functions that are " : "")}stored in memory, because {because}, and {Explain(actual, place.Left, violation)}");
        }
      }
    }
  }

  /// <summary>
  /// One error is enough for each store and for each type parameter that an instantiation gives a type.
  /// </summary>
  private void Report(object subject, IOrigin origin, string message) {
    if (reported.Add((subject, origin))) {
      reporter.Error(MessageSource.Resolver, origin, Prefix + message);
    }
  }

  /// <summary>
  /// Says what is wrong with "type", but not where in it, because an export set may hide that.
  /// </summary>
  private static string Explain(Type type, bool left, Violation violation) {
    var implementer = violation.Implementer == null ? "" : $" ('{violation.Implementer.Name}' extends trait '{violation.Trait!.Name}')";
    if (violation.Reaches == null) {
      return $"type '{type}' may contain functions that read the heap{implementer}";
    }
    var reached = $"a '{violation.Reaches.Name}' object, which may be the one that holds the function, without reading the heap{implementer}";
    return left
      ? $"a function may reach, from a value of type '{type}', {reached}"
      : $"type '{type}' may contain a function that takes an argument from which it can reach {reached}";
  }

  private static string ParentName(TypeParameter tp) {
    return tp.Parent switch {
      MemberDecl { EnclosingClass: DefaultClassDecl } member => member.Name,
      MemberDecl member => $"{member.EnclosingClass.Name}.{member.Name}",
      TopLevelDecl decl => decl.Name,
      _ => tp.Parent?.FullName ?? "?"
    };
  }

  // ---------- What the program declares ----------

  /// <summary>
  /// The declaration itself, not a view of it that hides its definition, or a declaration that a replaceable
  /// module leaves to its replacement.
  /// </summary>
  private TopLevelDecl Canonical(TopLevelDecl decl) {
    return decl is TypeParameter ? decl : canonicalizer.Declaration(decl);
  }

  private TypeParameter Canonical(TypeParameter tp) {
    switch (tp.Parent) {
      case TopLevelDecl decl: {
          var index = decl.TypeArgs.IndexOf(tp);
          return index < 0 ? tp : Canonical(decl).TypeArgs[index];
        }
      case MemberDecl member: {
          var index = TypeArgsOf(member).IndexOf(tp);
          while (index >= 0 && replacementOf.TryGetValue(member, out var replacement)) {
            member = replacement;
          }
          return index < 0 || index >= TypeArgsOf(member).Count ? tp : TypeArgsOf(member)[index];
        }
      default:
        return tp;
    }
  }

  private static List<TypeParameter> TypeArgsOf(MemberDecl member) {
    return member switch {
      Function function => function.TypeArgs,
      MethodOrConstructor method => method.TypeArgs,
      _ => []
    };
  }

  private void CollectImplementer(TopLevelDecl decl) {
    if (decl is TopLevelDeclWithMembers withMembers and not DefaultClassDecl && ReferenceEquals(Canonical(decl), decl)) {
      foreach (var trait in withMembers.TraitAncestors().Select(Canonical).OfType<TraitDecl>().Distinct()) {
        if (!implementers.TryGetValue(trait, out var list)) {
          implementers[trait] = list = [];
        }
        list.Add(withMembers);
      }
    }
  }

  private void CollectReplacedMembers(TopLevelDecl decl) {
    if (decl is TopLevelDeclWithMembers withMembers &&
        decl.EnclosingModuleDefinition is { Implements.Kind: ImplementationKind.Replacement }) {
      foreach (var member in withMembers.Members) {
        if (member.RefinementBase is { } replaced && replaced != member) {
          replacementOf[replaced] = member;
        }
      }
    }
  }

  /// <summary>
  /// A call of a trait member may run an overriding member, so where an overriding member stores the values
  /// of its type parameter, the member it overrides does too.  A function-by-method has two sets of
  /// type parameters for the same reason.
  /// </summary>
  private void CollectOverrides(TopLevelDecl decl) {
    foreach (var member in (decl as TopLevelDeclWithMembers)?.Members ?? []) {
      switch (member) {
        case Function function:
          Dispatch(function.TypeArgs, function.OverriddenFunction?.TypeArgs, member);
          Dispatch(function.ByMethodDecl?.TypeArgs, function.TypeArgs, member);
          break;
        case MethodOrConstructor method:
          Dispatch(method.TypeArgs, method.OverriddenMethod?.TypeArgs, member);
          break;
      }
    }

    void Dispatch(List<TypeParameter>? to, List<TypeParameter>? from, MemberDecl member) {
      if (to != null && from != null && to.Count == from.Count) {
        for (var i = 0; i < to.Count; i++) {
          if (to[i] != from[i]) {
            Instantiate(to[i], new UserDefinedType(from[i]), member.Origin, member);
          }
        }
      }
    }
  }

  // ---------- The stores ----------

  /// <summary>
  /// The values that the objects of a class hold in their fields.  The assignments to the fields are
  /// checked as stores, except that an iterator has none for its parameters.  But where the type of a field
  /// mentions a type parameter, the values it holds depend on how the class is instantiated.  A constant
  /// with an initializer has the same value in every object, and it cannot be a function that a client chose.
  /// The history fields of an iterator hold what its yield-parameters held, and no program can name
  /// the fields for its decreases clause.
  /// </summary>
  private void CollectFields(ClassDecl decl) {
    if (decl is ArrayClassDecl || !ReferenceEquals(Canonical(decl), decl)) {
      return;
    }
    foreach (var (field, type) in InstanceFields(decl, null)) {
      if (field is ConstantField { Rhs: not null } || (decl is IteratorDecl iterator &&
            (iterator.OutsHistoryFields.Contains(field) || iterator.DecreasesFields.Contains(field)))) {
        continue;
      }
      var place = new Place(field.IsMutable ? null : UserDefinedType.FromTopLevelDecl(decl.Origin, decl), false);
      var reason = $"{(field.IsMutable ? "the field" : "the constant field")} '{field.Name}' of '{decl.Name}' has a type that mentions it";
      if (Search(place, type, reason) is { } violation && decl is IteratorDecl) {
        Report(field, field.Origin, $"iterator '{decl.Name}' cannot store '{field.Name}' in a field: " + Explain(type, false, violation));
      }
    }
  }

  /// <summary>
  /// The fields of an instance of "decl", also the inherited ones, with their types under "subst".
  /// </summary>
  private static IEnumerable<(Field Field, Type Type)> InstanceFields(TopLevelDeclWithMembers decl, Dictionary<TypeParameter, Type>? subst) {
    foreach (var field in decl.Members.Concat(decl.InheritedMembers).OfType<Field>().Where(field => !field.IsStatic)) {
      var type = field.Type.Subst(decl.ParentFormalTypeParametersToActuals);
      yield return (field, subst == null ? type : type.Subst(subst));
    }
  }

  protected override bool VisitOneStatement(Statement stmt, IASTVisitorContext context) {
    switch (stmt) {
      case SingleAssignStmt { Rhs: ExprRhs { Expr: { Type: { } type } value } } assign:
        if (StoreHost(assign.Lhs, out var host)) {
          stores.Add(new Store(host, type, value.Origin));
        }
        break;
      case SingleAssignStmt { Rhs: AllocateArray allocate }:
        if (allocate.ElementInit is { } init) {
          var function = init.Resolved;
          while (function is ParensExpression parens) {
            function = parens.E.Resolved;
          }
          var element = function is LambdaExpr lambda ? lambda.Body.Type : init.Type.NormalizeExpand().TypeArgs.Last();
          stores.Add(new Store(null, element, init.Origin));
        }
        foreach (var element in allocate.InitDisplay ?? []) {
          stores.Add(new Store(null, element.Type, element.Origin));
        }
        break;
      case CallStmt call:
        // The value stored has the type of the out-parameter, with the type arguments of the call
        var subst = call.MethodSelect.TypeArgumentSubstitutionsWithParents();
        for (var i = 0; i < call.Lhs.Count && i < call.Method.Outs.Count; i++) {
          if (StoreHost(call.Lhs[i], out var outHost)) {
            stores.Add(new Store(outHost, call.Method.Outs[i].Type.Subst(subst), call.Lhs[i].Origin));
          }
        }
        break;
    }
    return base.VisitOneStatement(stmt, context);
  }

  /// <summary>
  /// Whether "lhs" is a location in the heap, and the type of the object whose constant it is, if it is a constant.
  /// </summary>
  private bool StoreHost(Expression lhs, out UserDefinedType? host) {
    host = null;
    switch (lhs.Resolved) {
      case MemberSelectExpr { Member: Field field } select:
        if (!field.IsMutable) {
          host = Expand(select.Obj.Type) as UserDefinedType;
        }
        return true;
      case SeqSelectExpr or MultiSelectExpr:
        return true;
      default:
        return false;
    }
  }

  protected override void Instantiate(TypeParameter formal, Type actual, IOrigin origin, object context) {
    if (actual.Normalize() is BasicType) {
      return;
    }
    formal = Canonical(formal);
    // The first place is enough: what is wrong with one is wrong with all
    if (seenInstantiations.Add((formal, Key(actual)))) {
      if (!instantiations.TryGetValue(formal, out var list)) {
        instantiations[formal] = list = [];
      }
      list.Add(new Instantiation(actual, origin));
    }
  }

  /// <summary>
  /// A text that is the same for the same types only.
  /// </summary>
  private string Key(Type type) {
    var normalized = type.Normalize();
    var head = normalized is UserDefinedType { ResolvedClass: { } decl } ? Number(decl).ToString() : normalized is BasicType or ArtificialType ? normalized.ToString() : normalized.GetType().Name;
    return normalized.TypeArgs.Count == 0 ? head : $"{head}<{string.Join(",", normalized.TypeArgs.Select(Key))}>";
  }

  private int Number(TopLevelDecl decl) {
    if (!numbers.TryGetValue(decl, out var number)) {
      numbers[decl] = number = numbers.Count;
    }
    return number;
  }

  // ---------- The search ----------

  /// <summary>
  /// Follows type proxies, synonyms, hidden definitions and replacements, but not subset types.
  /// </summary>
  private Type Expand(Type type) {
    while (true) {
      type = type.NormalizeExpandKeepConstraints();
      if (type is not UserDefinedType { ResolvedClass: { } decl and not TypeParameter }) {
        return type;
      }
      var canonical = Canonical(decl);
      if (ReferenceEquals(canonical, decl)) {
        return type;
      }
      type = new UserDefinedType(type.Origin, canonical.Name, canonical, type.TypeArgs);
    }
  }

  private void Hold(TypeParameter tp, Place place, string reason) {
    tp = Canonical(tp);
    // The type arguments of the host are known only as far as they depend on the instantiation of "tp"
    var host = Generalize(place.Host, other => Canonical(other).Parent == tp.Parent ? null : AnyType);
    if (places.Add((tp, $"{(host == null ? "" : Key(host))} {place.Left}"))) {
      pending.Enqueue((tp, place with { Host = host }, reason));
    }
  }

  /// <summary>
  /// The host with its type parameters replaced; the replacement null keeps one.
  /// </summary>
  private UserDefinedType? Generalize(UserDefinedType? host, System.Func<TypeParameter, Type?> replacement) {
    if (host == null || host.TypeArgs.Count == 0) {
      return host;
    }
    var subst = new Dictionary<TypeParameter, Type>();
    host.TypeArgs.ForEach(Collect);
    var typeArgs = host.TypeArgs.ConvertAll(typeArg => typeArg.Subst(subst));
    return typeArgs.Sum(Size) > MaxHostSize
      ? AnyInstance(host) : new UserDefinedType(host.Origin, host.Name, host.ResolvedClass, typeArgs);

    void Collect(Type type) {
      type = type.Normalize();
      if (type is UserDefinedType { ResolvedClass: TypeParameter tp } && replacement(Canonical(tp)) is { } result) {
        subst[tp] = result;
      }
      type.TypeArgs.ForEach(Collect);
    }
  }

  private static UserDefinedType AnyInstance(UserDefinedType host) {
    return new UserDefinedType(host.Origin, host.Name, host.ResolvedClass, host.TypeArgs.ConvertAll(_ => AnyType));
  }

  private int Size(Type type) {
    return 1 + Expand(type).TypeArgs.Sum(Size);
  }

  /// <summary>
  /// Whether some object may have both types, which are not types of traits at the top.  Type parameters, abstract
  /// types and traits may stand for any type.
  /// </summary>
  private bool MayOverlap(Type a, Type b) {
    a = Base(a);
    b = Base(b);
    if (IsUnknown(a) || IsUnknown(b)) {
      return true;
    }
    return (a, b) switch {
      (UserDefinedType { ResolvedClass: { } declA }, UserDefinedType { ResolvedClass: { } declB }) => ReferenceEquals(declA, declB),
      (BasicType, BasicType) => a.Equals(b),
      _ => a.GetType() == b.GetType()
    } && a.TypeArgs.Count == b.TypeArgs.Count && a.TypeArgs.Zip(b.TypeArgs).All(pair => MayOverlap(pair.First, pair.Second));

    static bool IsUnknown(Type type) {
      return type is UserDefinedType { ResolvedClass: null or TypeParameter or AbstractTypeDecl or TraitDecl } or ArtificialType;
    }
  }

  /// <summary>
  /// Follows also the subset types, but not the newtypes, whose values are of a type of their own.
  /// </summary>
  private Type Base(Type type) {
    type = Expand(type);
    while (type is UserDefinedType { ResolvedClass: SubsetTypeDecl subset }) {
      type = Expand(subset.RhsWithArgumentIgnoringScope(type.TypeArgs));
    }
    return type;
  }

  /// <summary>
  /// Searches the values of type "type", held in "place", for functions that may reach themselves.
  /// Records where the values of the type parameters it meets are held, for the given reason, and returns the
  /// first violation, or null.
  /// </summary>
  private Violation? Search(Place place, Type type, string reason) {
    var search = new TypeSearch(this, place.Host, reason);
    search.Visit(type, place.Left);
    if (search is { Found: null, Incomplete: true }) {
      // Compare only the classes: a skipped instantiation is of a class that the search has met
      search = new TypeSearch(this, AnyInstance(place.Host!), reason);
      search.Visit(type, place.Left);
    }
    return search.Found;
  }

  private sealed class TypeSearch(StoredFunctionChecker checker, UserDefinedType? host, string reason) {
    public Violation? Found { get; private set; }
    // Whether an instantiation of a class was skipped that may be the one of the host
    public bool Incomplete { get; private set; }

    private readonly HashSet<(string, bool)> visited = [];
    // The size of the instantiation of each declaration, in each position, that is being expanded
    private readonly Dictionary<(TopLevelDecl, bool), int> expanding = new();

    /// <summary>
    /// "left" says whether a function gets the value as an argument.  Then what matters is what the function can
    /// reach from it, through constants, which only matters if the function is itself held in a constant.
    /// </summary>
    public void Visit(Type unexpanded, bool left) {
      var type = checker.Expand(unexpanded);
      if (type is not UserDefinedType { ResolvedClass: { } decl } udt) {
        type.TypeArgs.ForEach(typeArg => Visit(typeArg, left));
        return;
      }
      if (decl is TypeParameter tp) {
        checker.Hold(tp, new Place(host, left), reason);
        return;
      }
      if (!visited.Add((checker.Key(type), left))) {
        return;
      }
      if (BoundedCallables.IsBoundedDecl(decl)) {
        // The application of a bounded value (--modular-termination, https://github.com/erniecohen/dafny/issues/266)
        // has a termination check, so its top-level arrow is exempt.  See HigherOrderHeapAllocationCheckerConstructor.
        var payload = udt.TypeArgs[1].NormalizeExpand();
        Visit(BoundedCallables.ArgumentOrderResult(udt.TypeArgs[0]) ?? udt.TypeArgs[0], left);
        (payload.IsArrowType ? payload.TypeArgs : [payload]).ForEach(component => Visit(component, left));
        return;
      }
      var total = ArrowType.IsPartialArrowTypeName(decl.Name) || ArrowType.IsTotalArrowTypeName(decl.Name);
      if (decl is ArrowTypeDecl || total) {
        if (!total) {
          Found ??= new Violation(null);
        }
        for (var i = 0; i < udt.TypeArgs.Count; i++) {
          Visit(udt.TypeArgs[i], left || (host != null && i < udt.TypeArgs.Count - 1));
        }
        return;
      }

      // The declarations of the values, with the type arguments of each
      foreach (var (value, typeArgs) in Values(decl, udt.TypeArgs)) {
        if (value is ClassDecl) {
          // The values in the fields of an object are held by that object, so they are not looked at here,
          // unless a function gets the object as an argument.
          if (!left || host == null) {
            continue;
          }
          if (ReferenceEquals(value, host.ResolvedClass) &&
              host.TypeArgs.Zip(typeArgs).All(pair => checker.MayOverlap(pair.First, pair.Second))) {
            Found ??= new Violation(value);
            continue;
          }
        }
        var found = Found;
        Expand(value, typeArgs, left);
        if (found == null && Found is { Implementer: null } && decl is TraitDecl trait) {
          Found = Found with { Implementer = value, Trait = trait };
        }
      }
    }

    /// <summary>
    /// The declarations of the values of a type: itself, or for a trait those that extend it.  The type arguments
    /// of a declaration that the trait type does not determine are its own type parameters, so that all its
    /// instantiations are searched.
    /// </summary>
    private IEnumerable<(TopLevelDecl, List<Type>)> Values(TopLevelDecl decl, List<Type> typeArgs) {
      if (decl is not TraitDecl trait) {
        return [(decl, typeArgs)];
      }
      if (trait.IsObjectTrait) {
        // Every object
        return host == null ? [] : [(host.ResolvedClass, host.TypeArgs)];
      }
      return (checker.implementers.GetValueOrDefault(trait) ?? []).Where(value => value is not TraitDecl).Select(value => {
        var actuals = value.TypeArgs.ConvertAll(tp => (Type)new UserDefinedType(tp));
        for (var i = 0; i < trait.TypeArgs.Count; i++) {
          if (value.ParentFormalTypeParametersToActuals.GetValueOrDefault(trait.TypeArgs[i])?.Normalize() is
                UserDefinedType { ResolvedClass: TypeParameter tp } && value.TypeArgs.IndexOf(tp) is >= 0 and var index) {
            actuals[index] = typeArgs[i];
          }
        }
        return ((TopLevelDecl)value, actuals);
      });
    }

    private void Expand(TopLevelDecl decl, List<Type> typeArgs, bool left) {
      if (decl is SubsetTypeDecl subset) {
        Visit(subset.RhsWithArgumentIgnoringScope(typeArgs), left);
        return;
      }
      if (decl is not TopLevelDeclWithMembers withMembers) {
        return;
      }
      // As in HigherOrderHeapAllocationCheckerConstructor, a declaration that is being expanded is not expanded
      // again at a larger instantiation, so that the search of a nested datatype ends.
      var key = (decl, left);
      var size = 1 + typeArgs.Sum(checker.Size);
      var nested = expanding.TryGetValue(key, out var outer);
      if (nested && size > outer) {
        Incomplete |= host != null;
        typeArgs.ForEach(typeArg => Visit(typeArg, left || host != null));
        return;
      }
      expanding[key] = size;
      var subst = TypeParameter.SubstitutionMap(decl.TypeArgs, typeArgs);
      if (decl is DatatypeDecl datatype) {
        foreach (var formal in datatype.Ctors.SelectMany(ctor => ctor.Formals)) {
          Visit(formal.Type.Subst(subst), left);
        }
      }
      if (decl is NewtypeDecl { BaseType: { } baseType }) {
        Visit(baseType.Subst(subst), left);
      }
      foreach (var (field, fieldType) in InstanceFields(withMembers, subst)) {
        if (!field.IsMutable && field is not DatatypeDestructor and not DatatypeDiscriminator) {
          Visit(fieldType, left);
        }
      }
      if (nested) {
        expanding[key] = outer;
      } else {
        expanding.Remove(key);
      }
    }
  }
}
