#nullable enable
using System.Collections;
using System.Collections.Concurrent;
using System.Collections.Generic;
using System.Linq;
using System.Reflection;

namespace Microsoft.Dafny;

/// <summary>
/// The declarations outside a module that its translation can need, for --prune-unreachable-declarations
/// (https://github.com/erniecohen/dafny/issues/709).  Without the option, a module's Boogie program declares every
/// declaration of every module in scope, and Boogie's pruning drops what the obligations cannot reach only once the
/// whole program is built.  With it, the translation emits only the declarations this class reaches.
///
/// Reaching starts from every declaration of the target module and follows every resolved reference in a reached
/// declaration: its signature, specification, body, attributes, types, parents and constructors.  That covers the
/// edges Boogie's pruning follows from a function or constant to its definition axioms, which Dafny emits with the
/// function or constant itself.  Boogie also keeps an axiom whose trigger mentions a reached symbol.  The one Dafny
/// declaration whose axioms are triggered on another declaration's symbol is an override: its axiom is triggered on
/// the overridden member, so an override is reached with the member it overrides.  Dafny emits no
/// <c>{:include_dep}</c> attribute.
///
/// A declaration's members other than functions, methods and constants (fields, destructors and discriminators) are
/// reached with the declaration; functions, methods and constants are reached only through a reference.
/// </summary>
internal sealed class ReachableDeclarations {
  // Reflection metadata only.
  private static readonly ConcurrentDictionary<System.Type, FieldInfo[]> NodeFields = new();

  private readonly ModuleDefinition target;
  private readonly ModuleDefinition systemModule;
  private readonly HashSet<object> reached = new(ReferenceEqualityComparer.Instance);
  private readonly HashSet<object> visited = new(ReferenceEqualityComparer.Instance);
  private readonly Queue<object> work = new();
  private readonly Dictionary<MemberDecl, List<MemberDecl>> overrides = new(ReferenceEqualityComparer.Instance);
  private object? expanding;

  public ReachableDeclarations(ModuleDefinition target, ModuleDefinition systemModule, IEnumerable<ModuleDefinition> modules) {
    this.target = target;
    this.systemModule = systemModule;
    foreach (var module in modules) {
      foreach (var member in module.TopLevelDecls.OfType<TopLevelDeclWithMembers>().SelectMany(d => d.Members)) {
        if (member.OverriddenMember is { } overridden) {
          if (!overrides.TryGetValue(overridden, out var list)) {
            overrides[overridden] = list = [];
          }
          list.Add(member);
        }
      }
    }
    foreach (var declaration in target.TopLevelDecls) {
      if (declaration is ModuleDecl) { continue; }
      Reach(declaration);
      if (declaration is TopLevelDeclWithMembers withMembers) {
        withMembers.Members.ForEach(Reach);
      }
    }
    while (work.Count != 0) {
      Expand(work.Dequeue());
    }
  }

  /// <summary>
  /// Whether the translation keeps a declaration: one of the target or _System, a member that is reached with its
  /// declaration, or a reached declaration.
  /// </summary>
  public bool Keeps(Declaration declaration) {
    var module = ModuleOf(declaration);
    if (module == null || ReferenceEquals(module, target) || ReferenceEquals(module, systemModule)) { return true; }
    if (declaration is MemberDecl member && !Prunable(member)) { return true; }
    return reached.Contains(declaration);
  }

  // An iterator's translation uses its members directly, so they are reached with it.
  private static bool Prunable(MemberDecl member) =>
    member.EnclosingClass is not IteratorDecl &&
    (member is Function or MethodOrConstructor || member.GetType() == typeof(ConstantField));

  private static ModuleDefinition? ModuleOf(object declaration) => declaration switch {
    TopLevelDecl top => top.EnclosingModuleDefinition,
    MemberDecl member => member.EnclosingClass?.EnclosingModuleDefinition,
    DatatypeCtor ctor => ctor.EnclosingDatatype?.EnclosingModuleDefinition,
    _ => null
  };

  private static bool IsDeclaration(object node) =>
    node is TopLevelDecl and not ModuleDecl || node is MemberDecl || node is DatatypeCtor;

  private void Reach(object declaration) {
    if (ReferenceEquals(ModuleOf(declaration), systemModule)) { return; }
    if (reached.Add(declaration)) {
      work.Enqueue(declaration);
    }
  }

  private void Expand(object declaration) {
    expanding = declaration;
    Visit((INode)declaration);
    expanding = null;
    if (declaration is TopLevelDeclWithMembers withMembers) {
      foreach (var member in withMembers.Members) {
        if (!Prunable(member)) { Reach(member); }
      }
    }
    if (declaration is NewtypeDecl newtype) {
      // The override checks of the members that the newtype inherits use both members.
      foreach (var inherited in newtype.InheritedOverrides) {
        Reach(inherited.Overriding);
        Reach(inherited.Overridden);
      }
    }
    if (declaration is MemberDecl overridden && overrides.TryGetValue(overridden, out var overriding)) {
      overriding.ForEach(Reach);
    }
  }

  private void Visit(INode? node) {
    if (node == null) { return; }
    if (IsDeclaration(node) && !ReferenceEquals(node, expanding)) {
      // A declaration lists its members among its children; a member is reached through a reference.
      if (node is MemberDecl member && ReferenceEquals(member.EnclosingClass, expanding) && Prunable(member)) { return; }
      Reach(node);
      return;
    }
    if (node is ModuleDefinition or ModuleDecl || !visited.Add(node)) { return; }
    if (node is Expression { UnnormalizedType: { } type }) { Visit(type); }
    if (node is IVariable variable) { Visit(variable.UnnormalizedType); }
    if (node is TypeProxy { T: { } proxied }) { Visit(proxied); }
    foreach (var child in node.Children ?? []) { Visit(child); }
    // Children omits some resolved structures that the translation reads (resolved expressions, the declaration
    // a type names, lowered forms); follow every node-valued field as well.
    foreach (var field in NodeFields.GetOrAdd(node.GetType(), CollectFields)) {
      switch (field.GetValue(node)) {
        case INode child: Visit(child); break;
        case IEnumerable sequence:
          foreach (var item in sequence) {
            if (item is INode element) { Visit(element); }
          }
          break;
      }
    }
  }

  private static FieldInfo[] CollectFields(System.Type type) {
    var fields = new List<FieldInfo>();
    for (var current = type; current != null; current = current.BaseType) {
      fields.AddRange(current.GetFields(BindingFlags.Instance | BindingFlags.Public | BindingFlags.NonPublic | BindingFlags.DeclaredOnly)
        // A declaration's members are reached one by one, not with the declaration.
        .Where(f => f.Name is not (nameof(TopLevelDeclWithMembers.Members) or nameof(TopLevelDeclWithMembers.MembersBeforeResolution)
          or nameof(TopLevelDeclWithMembers.InheritedMembers)))
        .Where(f => typeof(INode).IsAssignableFrom(f.FieldType) ||
          (f.FieldType != typeof(string) && typeof(IEnumerable).IsAssignableFrom(f.FieldType))));
    }
    return fields.ToArray();
  }
}
