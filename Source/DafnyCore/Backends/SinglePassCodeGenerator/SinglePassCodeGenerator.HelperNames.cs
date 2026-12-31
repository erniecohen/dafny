// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
#nullable enable
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny.Compilers;

/// <summary>
/// The names of members that the target class of a datatype or newtype has in addition to the members in the program, like "create",
/// "is_Cons" and "Default". A member in the program can have the same name. It keeps that name, and the generated member gets another
/// one (https://github.com/erniecohen/dafny/issues/1145).
/// </summary>
partial class SinglePassCodeGenerator {
  /// <summary>
  /// Is added to the name of a generated member that clashes. An underscore in a Dafny name is doubled, so no member in the program
  /// has the new name.
  /// </summary>
  private const string HelperNameSuffix = "_0";

  private readonly Dictionary<(TopLevelDecl, string), string> helperNames = [];

  /// <summary>
  /// Whether a static member of a target class clashes with an instance member of the same name
  /// </summary>
  protected virtual bool StaticAndInstanceMembersShareNames => true;

  /// <summary>
  /// Whether a target class can have several methods with the same name
  /// </summary>
  protected virtual bool MethodsCanBeOverloaded => false;

  /// <summary>
  /// Whether methods clash if their parameter types differ only in the type arguments
  /// </summary>
  protected virtual bool TypeArgumentsAreErased => false;

  /// <summary>
  /// Whether a constant without parameters is a method of the target class
  /// </summary>
  protected virtual bool ConstantsAreMethods => false;

  /// <summary>
  /// Whether a datatype value has fields with the names of the destructors
  /// </summary>
  protected virtual bool DestructorsAreFields => false;

  /// <summary>
  /// The parameters of the generated members that test for a constructor, get a destructor or enumerate all values
  /// </summary>
  private List<Type?>[] QuerySignatures => ConstantsAreMethods ? [[]] : [];

  protected string ConstructorCheckName(DatatypeCtor ctor) =>
    HelperName(ctor.EnclosingDatatype, IdProtect("is_" + ctor.GetCompileName(Options)), false, QuerySignatures);

  protected string DestructorName(TopLevelDecl datatype, string name) => HelperName(datatype, IdProtect(name), false, QuerySignatures);

  protected string AllSingletonConstructorsName(TopLevelDecl datatype) =>
    HelperName(datatype, "AllSingletonConstructors", true, QuerySignatures);

  /// <summary>
  /// The parameter for GetSpecialFieldInfo. For a discriminator or destructor, it is the name of the generated member.
  /// </summary>
  protected object? IdParamInTarget(SpecialField field) =>
    field is { SpecialId: SpecialField.ID.UseIdParam, IdParam: string name, EnclosingClass: DatatypeDecl datatype }
      ? DestructorName(datatype, name) : field.IdParam;

  /// <summary>
  /// The name of the method that creates a value with "ctor", which is "name" unless that clashes
  /// </summary>
  protected string CreateMethodName(DatatypeCtor ctor, string name, bool alsoWithoutDescriptors = false) {
    var formals = ctor.Formals.Where(formal => !formal.IsGhost).Select(formal => (Type?)formal.Type).ToList();
    return HelperName(ctor.EnclosingDatatype, name, true, WithDescriptors(ctor.EnclosingDatatype, formals, alsoWithoutDescriptors));
  }

  /// <summary>
  /// The name of the method that returns the default value of a datatype, given those of its type parameters
  /// </summary>
  protected string DefaultMethodName(DatatypeDecl datatype, bool alsoWithoutDescriptors = false) {
    var defaults = UsedTypeParameters(datatype).Select(tp => (Type?)new UserDefinedType(tp)).ToList();
    return HelperName(datatype, "Default", true, WithDescriptors(datatype, defaults, alsoWithoutDescriptors));
  }

  protected string WitnessName(NewtypeDecl newtype) =>
    newtype.TypeArgs.Count != 0 && Options.Get(CommonOptionBag.ExtendedNewtypeBases)
      ? HelperName(newtype, "Witness", true, WithDescriptors(newtype, [], false))
      : ConstantsAreMethods ? "Witness" // This is a field, and fields do not clash with methods
      : HelperName(newtype, "Witness", true);

  protected string IntegerRangeName(TopLevelDecl newtype) =>
    HelperName(newtype, "IntegerRange", true, [[Type.Int, Type.Int]]);

  private List<Type?>[] WithDescriptors(TopLevelDecl type, List<Type?> parameters, bool alsoWithout) {
    var all = type.TypeArgs.Where(NeedsTypeDescriptor).Select(_ => (Type?)null).Concat(parameters).ToList();
    return alsoWithout ? [all, parameters] : [all];
  }

  /// <summary>
  /// The name in the target of a generated member of the class for "type". It is "name" unless a member in the program clashes. That
  /// depends only on the declaration of the type, so code that is translated separately agrees. If the generated member is a method
  /// that can be overloaded, then "signatures" has the types of its parameters, where "null" stands for a type descriptor.
  /// "typeArguments" is the number of type arguments with which the method is always called, if any.
  /// </summary>
  protected string HelperName(TopLevelDecl type, string name, bool isStatic, List<Type?>[]? signatures = null, int typeArguments = 0) {
    if (!helperNames.TryGetValue((type, name), out var result)) {
      result = replacedTypes.GetValueOrDefault(type, type as TopLevelDeclWithMembers) is { } emitted &&
               ClashesWithMember(emitted, name, isStatic, signatures ?? [], typeArguments) ? name + HelperNameSuffix : name;
      helperNames[(type, name)] = result;
    }
    return result;
  }

  private bool ClashesWithMember(TopLevelDeclWithMembers type, string name, bool isStatic, List<Type?>[] signatures, int typeArguments) {
    if (DestructorsAreFields && (!isStatic || StaticAndInstanceMembersShareNames) && type is DatatypeDecl datatype &&
        datatype.Ctors.SelectMany(ctor => ctor.Formals).Any(formal => !formal.IsGhost && formal.HasName && IdProtect(formal.CompileName) == name)) {
      return true;
    }
    return EmittedMembers(type).Any(emitted => {
      if (emitted.Name.TrimStart('@') != name || (emitted.IsStatic != isStatic && !StaticAndInstanceMembersShareNames)) {
        return false;
      }
      if (emitted.Parameters == null || signatures.Length == 0 || !MethodsCanBeOverloaded) {
        return true;
      }
      if (typeArguments != 0 && typeArguments != emitted.TypeParameters) {
        return false;
      }
      return signatures.Any(signature => signature.Count == emitted.Parameters.Count &&
        // A method without type parameters is preferred if the types of the arguments are the same
        !(emitted.TypeParameters != 0 && !TypeArgumentsAreErased && signature.All(HasOnlyExactArguments)) &&
        signature.Zip(emitted.Parameters).All(pair => CanTakeSameArgument(pair.First, pair.Second)));
    });
  }

  /// <summary>
  /// A member of a target class that is generated for a member in the program. "Parameters" is "null" if it is not a method. A type
  /// "null" stands for a type descriptor.
  /// </summary>
  private record EmittedMember(string Name, bool IsStatic, List<Type?>? Parameters, int TypeParameters);

  private IEnumerable<EmittedMember> EmittedMembers(TopLevelDeclWithMembers type) {
    bool IsEmitted(MemberDecl member) =>
      !member.IsGhost && member is not (DatatypeDiscriminator or DatatypeDestructor or Constructor) &&
      !(member.IsExtern(Options) && member is Function { Body: null } or MethodOrConstructor { Body: null } or Field);

    foreach (var member in type.Members.Where(IsEmitted)) {
      var hasCustomReceiver = !member.IsStatic && NeedsCustomReceiver(member);
      yield return Emitted(member, hasCustomReceiver ? CompanionMemberIdName(member) : IdName(member),
        member.IsStatic || hasCustomReceiver, hasCustomReceiver);
      if (hasCustomReceiver && (NeedsInstanceForwarder(member) || type is NewtypeDecl && member.OverriddenMember != null)) {
        yield return Emitted(member, IdName(member), false, false);
      }
    }
    foreach (var member in type.InheritedMembers.Where(IsEmitted)) {
      yield return Emitted(member, IdName(member), false, false);
    }
    // A newtype also has the overrides of trait members in its base types
    for (var newtype = (type as NewtypeDecl)?.BaseType.AsNewtype; newtype != null; newtype = newtype.BaseType.AsNewtype) {
      foreach (var member in newtype.Members.Where(member => member.OverriddenMember != null && IsEmitted(member))) {
        yield return Emitted(member, IdName(member), false, false);
      }
    }
  }

  private EmittedMember Emitted(MemberDecl member, string name, bool isStatic, bool hasCustomReceiver) {
    var isForwarder = !isStatic && NeedsCustomReceiverNotTrait(member);
    List<TypeArgumentInstantiation> descriptors;
    var wasCompilingInstanceForwarder = compilingInstanceForwarder;
    compilingInstanceForwarder = isForwarder;
    try {
      descriptors = ForTypeDescriptors(CombineAllTypeArguments(member), member.EnclosingClass, member, false);
    } finally {
      compilingInstanceForwarder = wasCompilingInstanceForwarder;
    }

    var parameters = descriptors.Where(ta => NeedsTypeDescriptor(ta.Formal)).Select(_ => (Type?)null).ToList();
    if (member is Field && !hasCustomReceiver && parameters.Count == 0 && !ConstantsAreMethods) {
      return new EmittedMember(name, isStatic, null, 0);
    }
    if (hasCustomReceiver) {
      parameters.Add(UserDefinedType.FromTopLevelDecl(member.Origin, member.EnclosingClass));
    }
    var ins = member switch {
      Function function => function.Ins,
      MethodOrConstructor method => method.Ins,
      _ => []
    };
    parameters.AddRange(ins.Where(formal => !formal.IsGhost).Select(formal =>
      // An override can have the types of the overridden member
      isStatic || member.OverriddenMember == null ? formal.Type : OriginalInType(member, ins.IndexOf(formal))));
    var typeParameters = member switch {
      Function function => function.TypeArgs.Count,
      MethodOrConstructor method => method.TypeArgs.Count,
      _ => 0
    };
    return new EmittedMember(name, isStatic, parameters, typeParameters);
  }

  /// <summary>
  /// Whether every argument for a parameter of this type has exactly this type in the target
  /// </summary>
  private bool HasOnlyExactArguments(Type? type) =>
    type != null && !type.IsTypeParameter && AsNativeType(type) == null &&
    type.NormalizeToAncestorType() is BoolType or CharType or IntType or RealType;

  /// <summary>
  /// Whether there can be an argument for which the target language would accept parameters of both types. If there is, then
  /// overloaded methods clash or a call can mean the wrong one.
  /// </summary>
  private bool CanTakeSameArgument(Type? a, Type? b) {
    if (a == null && b == null) {
      return true;
    }
    if (a == null || b == null) {
      return (a ?? b)!.IsTypeParameter;
    }
    a = DatatypeWrapperEraser.SimplifyTypeAndTrimSubsetTypes(Options, a);
    b = DatatypeWrapperEraser.SimplifyTypeAndTrimSubsetTypes(Options, b);
    if (a.IsTypeParameter || b.IsTypeParameter || a.IsAbstractType || b.IsAbstractType || a.IsObjectQ || b.IsObjectQ) {
      return true;
    }
    if (AsNativeType(a) != null && AsNativeType(b) != null) {
      return true; // A literal can have several of these types
    }
    var wr = new ConcreteSyntaxTree();
    if (TypeName(a, wr, Token.NoToken) == TypeName(b, wr, Token.NoToken)) {
      return true;
    }
    if (a is UserDefinedType { ResolvedClass: TopLevelDeclWithMembers classA } &&
        b is UserDefinedType { ResolvedClass: TopLevelDeclWithMembers classB } && classA != classB) {
      return classA.HeadDerivesFrom(classB) || classB.HeadDerivesFrom(classA);
    }
    var sameHead = a is UserDefinedType udtA && b is UserDefinedType udtB ? udtA.ResolvedClass == udtB.ResolvedClass
      : a.GetType() == b.GetType();
    return sameHead && a.TypeArgs.Count != 0 && a.TypeArgs.Count == b.TypeArgs.Count &&
      ((TypeArgumentsAreErased && !a.IsArrayType) || a.TypeArgs.Zip(b.TypeArgs).All(pair => CanTakeSameArgument(pair.First, pair.Second)));
  }
}
