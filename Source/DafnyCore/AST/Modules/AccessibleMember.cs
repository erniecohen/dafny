#nullable enable
using System.Collections.Generic;

namespace Microsoft.Dafny;

/// <summary>
/// The relative name by which a module can refer to a declaration that it reaches, along with a flag for whether
/// the declaration is revealed or merely provided.  For example, if "A" is a module, a function "A.f()" is stored in
/// the AccessibleMembers dictionary as the declaration "f" pointing to an AccessibleMember whose AccessPath
/// consists of the NameSegments "A" and "_default".
///
/// A path through an import is one step followed by the path in the imported module, which it shares.  Everything
/// here is immutable, so a path that was chosen does not change when an entry of the imported module is replaced.
/// There is no shared instance for the empty path: the persistent resolution cache assigns each object of a module's
/// graph to one module.
/// </summary>
public class AccessibleMember {
  /// <summary>
  /// The name of an import, a nested module or a type, as it was when the path was chosen.  All the entries
  /// that one declaration contributes share its step.
  /// </summary>
  public sealed class Step {
    private readonly IOrigin origin;
    private readonly string name;
    private readonly int typeParameterCount;

    public Step(TopLevelDecl declaration) {
      origin = declaration.Origin;
      name = declaration.Name;
      typeParameterCount = declaration.TypeArgs.Count;
    }

    internal NameSegment ToNameSegment() {
      var typeArguments = new List<Type>(typeParameterCount);
      for (var i = 0; i < typeParameterCount; i++) {
        typeArguments.Add(new IntType());
      }
      return new NameSegment(origin, name, typeArguments);
    }
  }

  /// <summary>Null for a declaration of the module itself, whose path is empty.</summary>
  public readonly Step? First;
  public readonly AccessibleMember? Rest;
  public readonly bool IsRevealed;

  public AccessibleMember(Step? first, AccessibleMember? rest, bool isRevealed) {
    First = first;
    Rest = rest;
    IsRevealed = isRevealed;
  }

  /// <summary>
  /// Makes new name expressions at each enumeration, because resolution changes the expressions they become part of.
  /// </summary>
  public IEnumerable<NameSegment> AccessPath {
    get {
      for (var path = this; path?.First != null; path = path.Rest) {
        yield return path.First.ToNameSegment();
      }
    }
  }
}
