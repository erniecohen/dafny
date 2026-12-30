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

  private string FileName(TopLevelDecl type) =>
    type is ClassLikeDecl and not TraitDecl && type.IsExtern(Options) ? FormatExternBaseClassName(IdName(type)) : IdName(type);

  /// <summary>
  /// Is added to the name of the class of a constructor if another constructor of the datatype has the same name except for the case
  /// </summary>
  private string ConstructorSuffix(DatatypeCtor ctor) => constructorSuffixes.GetValueOrDefault(ctor, "");
}
