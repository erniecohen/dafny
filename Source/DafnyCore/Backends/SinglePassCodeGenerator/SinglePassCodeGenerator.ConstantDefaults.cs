//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny.Compilers {
  /// <summary>
  /// The value of a constant without an initializer is the default of its type. Such a constant is compiled into a getter or a
  /// function. If the default contains an object that did not exist before (an empty array), then each evaluation gives a
  /// different one, but a constant has one value. So, the target code computes the default at the first use and keeps it in a
  /// table of the runtime.
  ///
  /// A constant in a generic type has one value for each instantiation of that type. The key in the table then contains the names
  /// of the type arguments, and these come from the type descriptors. Only a program that declares such a constant
  /// ("typeDescriptorsHaveKeys") has names in its type descriptors.
  /// </summary>
  public abstract partial class SinglePassCodeGenerator {
    /// <summary>
    /// The name of a type parameter that has no type descriptor.
    /// </summary>
    private const string UnknownTypeKey = "?";

    private bool typeDescriptorsHaveKeys;

    /// <summary>
    /// The replaceable modules, each with the module that replaces it. Both name the same types.
    /// </summary>
    private Dictionary<ModuleDefinition, ModuleDefinition> moduleReplacements;

    /// <summary>
    /// Says whether the backend implements "ConstantDefaultOnce", "WithTypeKey" and "TypeKeyOfDescriptor".
    /// </summary>
    protected virtual bool KeepsConstantDefaults => false;

    /// <summary>
    /// Returns an expression that evaluates "value" the first time, and gives the same result from then on. "key" is an expression
    /// for the string that identifies the constant.
    /// </summary>
    protected virtual string ConstantDefaultOnce(TopLevelDeclWithMembers enclosingType, Type type, string key, string value, ConcreteSyntaxTree wr, IOrigin tok) {
      throw new Cce.UnreachableException();
    }

    /// <summary>
    /// Returns an expression for "descriptor", which can be a "MissingTypeDescriptor", with the string given by the expression "key"
    /// as the name of its type.
    /// </summary>
    protected virtual string WithTypeKey(string descriptor, string key) {
      throw new Cce.UnreachableException();
    }

    protected virtual string TypeKeyOfDescriptor(string descriptor) {
      throw new Cce.UnreachableException();
    }

    /// <summary>
    /// Returns an expression for a string that is the same whenever "typeParameter", which has no type descriptor, stands for the
    /// same type.
    /// </summary>
    protected virtual string TypeKeyWithoutDescriptor(TypeParameter typeParameter) {
      return $"\"{UnknownTypeKey}\"";
    }

    protected string TypeDescriptor(Type type, ConcreteSyntaxTree wr, IOrigin tok) {
      var descriptor = TypeDescriptorWithoutKey(type, wr, tok);
      return type.NormalizeExpandKeepConstraints().IsTypeParameter ? descriptor : WithTypeKeyIfNeeded(descriptor, type, wr, tok);
    }

    private string WithTypeKeyIfNeeded(string descriptor, Type type, ConcreteSyntaxTree wr, IOrigin tok) {
      return typeDescriptorsHaveKeys ? WithTypeKey(descriptor, TypeKey("", type, wr, tok)) : descriptor;
    }

    private void DetermineTypeDescriptorKeys(Program program) {
      moduleReplacements = program.Replacements;
      typeDescriptorsHaveKeys = KeepsConstantDefaults && program.Modules()
        .SelectMany(module => module.TopLevelDecls.OfType<TopLevelDeclWithMembers>())
        .SelectMany(declaration => declaration.Members.OfType<ConstantField>())
        .Any(field => field is { IsGhost: false, Rhs: null } && (field.IsStatic || field.EnclosingClass is not ClassDecl) &&
                      field.EnclosingClass.TypeArgs.Count != 0 && MentionsTypeParameter(field.Type) && DefaultMayAllocate(field.Type));

      bool MentionsTypeParameter(Type type) {
        type = type.NormalizeExpandKeepConstraints();
        return type.IsTypeParameter || type.TypeArgs.Any(MentionsTypeParameter);
      }
    }

    /// <summary>
    /// Returns the value for a constant without an initializer. "enclosingType" is the type whose declaration is being compiled,
    /// which is not the type that declares "field" if "field" is inherited.
    /// </summary>
    private string ConstantDefaultValue(ConstantField field, TopLevelDeclWithMembers enclosingType, Type type, ConcreteSyntaxTree wr) {
      var value = PlaceboValue(type, wr, field.Origin, true);
      if (!KeepsConstantDefaults || !DefaultMayAllocate(type)) {
        return value;
      }

      // The value depends only on the type parameters that the type of the constant mentions. The others are left out. In
      // particular, a datatype value can be converted between instantiations of a covariant type parameter.
      var typeParameters = new List<TypeParameter>();
      CollectTypeParameters(type);
      var name = $"{enclosingType.FullDafnyName}.{field.Name}";
      var key = TypeKeyOfInstance(name, typeParameters.ConvertAll(tp => (Type)new UserDefinedType(tp)), wr, field.Origin);
      return ConstantDefaultOnce(enclosingType, type, key, value, wr, field.Origin);

      void CollectTypeParameters(Type part) {
        part = part.NormalizeExpandKeepConstraints();
        if (part.IsTypeParameter && !typeParameters.Contains(part.AsTypeParameter)) {
          typeParameters.Add(part.AsTypeParameter);
        }
        part.TypeArgs.ForEach(CollectTypeParameters);
      }
    }

    private string TypeKeyOfInstance(string name, List<Type> typeArguments, ConcreteSyntaxTree wr, IOrigin tok) {
      if (typeArguments.Count == 0) {
        return $"\"{name}\"";
      }
      var key = $"\"{name}<\"";
      var separator = "";
      foreach (var typeArgument in typeArguments) {
        key = $"{key} + {TypeKey(separator, typeArgument, wr, tok)}";
        separator = ",";
      }
      // join the literals of adjacent parts
      return $"{key} + \">\"".Replace("\" + \"", "");
    }

    /// <summary>
    /// Returns an expression for "prefix" followed by the name of "type". Two types have the same name exactly if they are the
    /// same type in Dafny, except for type parameters without a type descriptor. In particular, a datatype that is erased in the
    /// target program differs from the type that it wraps, and the ghost components of a tuple type count.
    /// </summary>
    private string TypeKey(string prefix, Type type, ConcreteSyntaxTree wr, IOrigin tok) {
      type = NormalizeForKey(type);
      string key;
      if (type.AsTypeParameter is { } typeParameter && type.IsTypeParameter) {
        if (thisContext != null && thisContext.ParentFormalTypeParametersToActuals.TryGetValue(typeParameter, out var actual)) {
          return TypeKey(prefix, actual, wr, tok);
        }
        key = NeedsTypeDescriptor(typeParameter)
          ? TypeKeyOfDescriptor(TypeDescriptor(type, wr, tok))
          : TypeKeyWithoutDescriptor(typeParameter);
      } else {
        var name = type switch {
          // a class "C" and its non-null type have the same name
          UserDefinedType { ResolvedClass: ClassLikeDecl classLike } => FullNameForKey(classLike) + "?",
          UserDefinedType udt => FullNameForKey(udt.ResolvedClass),
          SetType { Finite: false } => "iset",
          SetType => "set",
          MultiSetType => "multiset",
          SeqType => "seq",
          MapType { Finite: false } => "imap",
          MapType => "map",
          _ => type.ToString()
        };
        key = TypeKeyOfInstance(name, type.TypeArgs, wr, tok);
      }
      return prefix == "" ? key : $"\"{prefix}\" + {key}".Replace("\" + \"", "");
    }

    /// <summary>
    /// Expands type synonyms, also when an abstract type of a replaceable module is a synonym in the module that replaces it.
    /// </summary>
    private Type NormalizeForKey(Type type) {
      type = type.NormalizeExpandKeepConstraints();
      if (type is UserDefinedType { ResolvedClass: AbstractTypeDecl abstractType } udt) {
        var replacement = Replacement(abstractType.EnclosingModuleDefinition).TopLevelDecls
          .FirstOrDefault(declaration => declaration.Name == abstractType.Name);
        if (replacement is TypeSynonymDecl and not SubsetTypeDecl) {
          return NormalizeForKey(new UserDefinedType(udt.Origin, udt.Name, replacement, udt.TypeArgs));
        }
      }
      return type;
    }

    private string FullNameForKey(TopLevelDecl declaration) {
      var module = declaration.EnclosingModuleDefinition;
      var replacement = Replacement(module);
      return replacement == module ? declaration.FullDafnyName : $"{replacement.FullDafnyName}.{declaration.Name}";
    }

    /// <summary>
    /// Returns the module that replaces "module", which can also be nested in a replaceable module, or "module" if there is none.
    /// </summary>
    private ModuleDefinition Replacement(ModuleDefinition module) {
      if (moduleReplacements.GetValueOrDefault(module) is { } replacement) {
        return replacement;
      }
      if (module.EnclosingModule is not { } enclosing || Replacement(enclosing) is var outer && outer == enclosing) {
        return module;
      }
      return outer.TopLevelDecls.OfType<LiteralModuleDecl>().FirstOrDefault(nested => nested.Name == module.Name)?.ModuleDef ?? module;
    }

    /// <summary>
    /// Says whether two evaluations of the default (or placebo) of "type" can give different values. The default of a type is
    /// made of the defaults of other types, and the only one that allocates is that of a non-null array type.
    /// </summary>
    private bool DefaultMayAllocate(Type type) {
      var visited = new List<Type>();
      return MayAllocate(type);

      bool MayAllocate(Type part) {
        if (part.NormalizeExpandKeepConstraints() is not UserDefinedType udt || visited.Any(other => other.Equals(udt, true))) {
          return false;
        }
        if (visited.Count == 100) {
          // Type arguments can grow without end in a recursive type. We don't know.
          return true;
        }
        visited.Add(udt);
        switch (udt.ResolvedClass) {
          case TypeParameter:
            return true;
          case NonNullTypeDecl nonNullType:
            return nonNullType.Class is ArrayClassDecl;
          case SubsetTypeDecl when ArrowType.IsTotalArrowTypeName(udt.Name):
            // a function that returns the default of the result type
            return MayAllocate(udt.TypeArgs.Last());
          case SubsetTypeDecl { WitnessKind: SubsetTypeDecl.WKind.Compiled }:
          case NewtypeDecl { WitnessKind: SubsetTypeDecl.WKind.Compiled }:
            // the witness is an expression, which does not allocate
            return false;
          case SubsetTypeDecl subsetType:
            return MayAllocate(subsetType.RhsWithArgument(udt.TypeArgs));
          case NewtypeDecl newtype:
            return MayAllocate(newtype.RhsWithArgument(udt.TypeArgs));
          case DatatypeDecl datatype:
            var typeMap = Microsoft.Dafny.TypeParameter.SubstitutionMap(datatype.TypeArgs, udt.TypeArgs);
            var groundingCtor = datatype.GetGroundingCtor();
            // If the grounding constructor is ghost, then the compiled value is a placebo, which can come from the other constructors
            var ctors = groundingCtor.IsGhost ? datatype.Ctors.Where(ctor => !ctor.IsGhost) : [groundingCtor];
            return ctors.SelectMany(ctor => ctor.Formals).Any(formal => !formal.IsGhost && MayAllocate(formal.Type.Subst(typeMap)));
          default:
            return false;
        }
      }
    }
  }
}
