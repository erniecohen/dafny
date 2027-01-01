// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
#nullable enable
using System;
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny.Compilers;

/// <summary>
/// A public class of Java has a file with its name, and many file systems ignore the case of names. So classes whose names differ only
/// in case get different names, on every file system, so that the output does not depend on the machine
/// (https://github.com/erniecohen/dafny/issues/1038).
/// </summary>
public partial class JavaCodeGenerator {
  private readonly Dictionary<DatatypeCtor, string> constructorSuffixes = [];

  protected override void ChooseTypeNames(Program program) {
    foreach (var module in program.CompileModules) {
      // The default module is in the same package as the class of the predefined type "nat"
      RenameTypes(module, type => FileName(type).ToLowerInvariant(), module.IsDefaultModule ? ["nat"] : []);
      foreach (var type in module.TopLevelDecls.Where(type => type is not NonNullTypeDecl and not InvariantTypeDecl && !type.IsExtern(Options))) {
        if (IsRestrictedTypeName(type.GetCompileName(Options))) {
          type.TargetNameSuffix = "_";
        }
      }

      foreach (var datatype in module.TopLevelDecls.OfType<DatatypeDecl>()) {
        foreach (var clash in datatype.Ctors.Where(ctor => !ctor.IsGhost).GroupBy(ctor => ctor.GetCompileName(Options).ToLowerInvariant())) {
          foreach (var (ctor, index) in clash.OrderBy(ctor => ctor.Name, StringComparer.Ordinal).Select((ctor, index) => (ctor, index)).Skip(1)) {
            constructorSuffixes[ctor] = $"_{index}";
          }
        }
      }
    }
  }

  /// <summary>
  /// Whether Java does not allow a type with this name, although other declarations can have it. The generated code refers to classes
  /// by names like "dafny.TypeDescriptor", which a type named "dafny" would hide.
  /// </summary>
  private static bool IsRestrictedTypeName(string name) => name is "record" or "sealed" or "permits" or "dafny";

  protected override string IdName(TypeParameter tp) {
    var name = tp.GetCompileName(Options);
    return IsRestrictedTypeName(name) ? name + "_" : base.IdName(tp);
  }

  protected override void ChooseModuleNames(Program program) {
    RenameModules(program, program.CompileModules, module => module.IsDefaultModule ? ["_System"] : PackageNameParts(module), "dafny");
  }

  /// <summary>
  /// The types of the package java.lang. Such a simple name means the type, even where there is a package with that name.
  /// </summary>
  private static readonly HashSet<string> JavaLangTypes = [
    "AbstractMethodError", "Appendable", "ArithmeticException", "ArrayIndexOutOfBoundsException", "ArrayStoreException",
    "AssertionError", "AutoCloseable", "Boolean", "BootstrapMethodError", "Byte", "CharSequence", "Character", "Class",
    "ClassCastException", "ClassCircularityError", "ClassFormatError", "ClassLoader", "ClassNotFoundException", "ClassValue",
    "CloneNotSupportedException", "Cloneable", "Comparable", "Compiler", "Deprecated", "Double", "Enum",
    "EnumConstantNotPresentException", "Error", "Exception", "ExceptionInInitializerError", "Float", "FunctionalInterface",
    "IllegalAccessError", "IllegalAccessException", "IllegalArgumentException", "IllegalCallerException",
    "IllegalMonitorStateException", "IllegalStateException", "IllegalThreadStateException", "IncompatibleClassChangeError",
    "IndexOutOfBoundsException", "InheritableThreadLocal", "InstantiationError", "InstantiationException", "Integer",
    "InternalError", "InterruptedException", "Iterable", "LayerInstantiationException", "LinkageError", "Long", "Math", "Module",
    "ModuleLayer", "NegativeArraySizeException", "NoClassDefFoundError", "NoSuchFieldError", "NoSuchFieldException",
    "NoSuchMethodError", "NoSuchMethodException", "NullPointerException", "Number", "NumberFormatException", "Object",
    "OutOfMemoryError", "Override", "Package", "Process", "ProcessBuilder", "ProcessHandle", "Readable", "Record",
    "ReflectiveOperationException", "Runnable", "Runtime", "RuntimeException", "RuntimePermission", "SafeVarargs",
    "SecurityException", "SecurityManager", "Short", "StackOverflowError", "StackTraceElement", "StackWalker", "StrictMath",
    "String", "StringBuffer", "StringBuilder", "StringIndexOutOfBoundsException", "SuppressWarnings", "System", "Thread",
    "ThreadDeath", "ThreadGroup", "ThreadLocal", "Throwable", "TypeNotPresentException", "UnknownError", "UnsatisfiedLinkError",
    "UnsupportedClassVersionError", "UnsupportedOperationException", "VerifyError", "VirtualMachineError", "Void"
  ];

  protected override bool MethodsCanBeOverloaded => true;
  protected override bool TypeArgumentsAreErased => true;
  protected override bool ConstantsAreMethods => true;

  protected override string IdName(MemberDecl member) {
    var name = member.GetCompileName(Options);
    if (member.IsExtern(Options)) {
      return base.IdName(member);
    }
    if (name == "dafny" && member is not Field or ConstantField) {
      // The name of a method hides nothing
      return name;
    }
    return ClashesWithMethodOfObject(member, name) ? name + "_" : base.IdName(member);
  }

  /// <summary>
  /// Whether the generated method would have the parameters of a method of java.lang.Object that it cannot override. A method
  /// "finalize" would also be called by the garbage collector. The methods "equals", "hashCode" and "toString" always get another
  /// name.
  /// </summary>
  private bool ClashesWithMethodOfObject(MemberDecl member, string name) {
    if (name is not ("clone" or "finalize" or "getClass" or "notify" or "notifyAll" or "wait")) {
      return false;
    }
    // Members that override each other have the same name
    while (member.OverriddenMember is { } overridden) {
      member = overridden;
    }

    List<Type> parameters = [];
    List<Type> results;
    if (member is Function function) {
      parameters = function.Ins.Where(formal => !formal.IsGhost).Select(formal => formal.Type).ToList();
      results = [function.ResultType];
    } else if (member is MethodOrConstructor method) {
      parameters = method.Ins.Where(formal => !formal.IsGhost).Select(formal => formal.Type).ToList();
      results = method.Outs.Where(formal => !formal.IsGhost).Select(formal => formal.Type).ToList();
    } else if (member is ConstantField || member.EnclosingClass is TraitDecl) {
      results = [((Field)member).Type];
    } else {
      return false; // A field is not a method
    }
    if (NeedsCustomReceiverNotTrait(member)) {
      parameters.Insert(0, UserDefinedType.FromTopLevelDecl(member.Origin, member.EnclosingClass));
    }
    List<TypeParameter> typeParameters = member switch {
      Function f => f.TypeArgs,
      MethodOrConstructor m => m.TypeArgs,
      _ => []
    };
    if (typeParameters.Any(NeedsTypeDescriptor) ||
        ((member.IsStatic || NeedsCustomReceiverNotTrait(member)) && member.EnclosingClass.TypeArgs.Any(NeedsTypeDescriptor))) {
      return false; // Type descriptors are parameters of the generated method
    }

    bool IsNative(Type type, JavaNativeType native) => !type.IsTypeParameter && AsJavaNativeType(type) == native;
    return name switch {
      "clone" => parameters.Count == 0 && (member.IsStatic || NeedsCustomReceiverNotTrait(member) ||
        results.Count == 0 || (results.Count == 1 && IsPrimitive(results[0]))),
      "wait" => parameters.Count == 0 || (IsNative(parameters[0], JavaNativeType.Long) &&
        (parameters.Count == 1 || (parameters.Count == 2 && IsNative(parameters[1], JavaNativeType.Int)))),
      _ => parameters.Count == 0
    };
  }

  private bool IsPrimitive(Type type) =>
    type.IsBoolType || type.IsCharType || AsNativeType(type) != null ||
    (type.AsNewtype != null && type.NormalizeToAncestorType() is BoolType or CharType);

  private string FileName(TopLevelDecl type) =>
    type is ClassLikeDecl and not TraitDecl && type.IsExtern(Options) ? FormatExternBaseClassName(IdName(type)) : IdName(type);

  /// <summary>
  /// Is added to the name of the class of a constructor if another constructor of the datatype has the same name except for the case
  /// </summary>
  private string ConstructorSuffix(DatatypeCtor ctor) => constructorSuffixes.GetValueOrDefault(ctor, "");
}
