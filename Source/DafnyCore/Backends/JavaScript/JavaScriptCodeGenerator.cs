//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------

using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using System.IO;
using System.Diagnostics.Contracts;
using System.Collections.ObjectModel;
using System.Diagnostics;
using System.Text;
using System.Threading.Tasks;
using JetBrains.Annotations;

namespace Microsoft.Dafny.Compilers {
  partial class JavaScriptCodeGenerator : SinglePassCodeGenerator {
    protected override void EmitIntegerBitwise(ConversionExpr expression, bool inLetExprBody,
      ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var width = expression.IntegerBitwiseWidth.Value;
      var name = ((FunctionCallExpr)expression.E.Resolved).Function.Name;
      var operands = expression.IntegerBitwiseOperands.ToList();
      var variables = operands.Select(_ => ProtectedFreshId("_integerBitwise")).ToList();
      // JavaScript evaluates the arguments once, left to right, before the body.
      var body = EmitBetaRedex(variables, operands, operands.Select(e => e.Type).ToList(),
        expression.Type, expression.Origin, inLetExprBody, wr, ref wStmts);
      string Integer(int i) => AsNativeType(operands[i].Type) == null
        ? $"BigInt({variables[i]}.toFixed())" : $"BigInt({variables[i]})";
      var x = Integer(0);
      var y = operands.Count < 2 ? "" : Integer(1);
      if (name == "popNat") {
        var bits = ProtectedFreshId("_bits");
        var count = ProtectedFreshId("_count");
        body.Write($"{{ let {count} = 0n; for (let {bits} = {x}; {bits} !== 0n; {bits} &= {bits} - 1n) {{ ++{count}; }} return new BigNumber({count}.toString()); }}");
        return;
      }
      var mask = $"((1n << BigInt({width})) - 1n)";
      var otherCount = $"(BigInt({width}) - {y})";
      var operation = name switch {
        "andNat" => $"{x} & {y}",
        "orNat" => $"{x} | {y}",
        "xorNat" => $"{x} ^ {y}",
        "notNat" => $"(~{x}) & {mask}",
        "shlNat" => $"({x} << {y}) & {mask}",
        "shrNat" => $"{x} >> {y}",
        "rolNat" => $"(({x} << {y}) & {mask}) | ({x} >> {otherCount})",
        "rorNat" => $"({x} >> {y}) | (({x} << {otherCount}) & {mask})",
        _ => throw new InvalidOperationException("unexpected integer bitwise reference")
      };
      // BigNumber's decimal spelling is exact. Only a proven native result is
      // converted to Number, whose selected carrier is a safe-integer range.
      body.Write(AsNativeType(expression.Type) == null
        ? $"new BigNumber(({operation}).toString())" : $"Number({operation})");
    }

    private readonly Dictionary<RecursiveModuleGroup, ConcreteSyntaxTree> groupWriters = new();
    private readonly Dictionary<RecursiveModuleGroup, ConcreteSyntaxTree> foreignGroupWriters = new();
    internal readonly HashSet<TraitDecl> ImportedTraitAncestors = new();
    private readonly List<(string Owner, string Name, string Value, bool PerReceiver)> prototypeDefaults = new();

    internal bool UsesPrototypeDefaults(TopLevelDecl type) =>
      Options.Get(CommonOptionBag.RecursiveModules) && type is ClassDecl cls &&
      IsRecursiveGroupContext(cls.EnclosingModuleDefinition) && cls.IsExtern(Options, out _, out _) &&
      cls.Members.OfType<Constructor>().Any(constructor => !constructor.IsGhost &&
        constructor.Body == null && IsExternallyImported(constructor));

    // A direct non-null array has a descriptor-free, fresh runtime default.
    // Preserve subset/witness and datatype boundaries here: their defaults need
    // not be fresh arrays, even when their representation erases to an array.
    // A total-arrow default constructs its result once, so it needs its own
    // storage too when that result can contain an array.
    internal bool UsesPerReceiverPrototypeDefault(Type type) =>
      type.NormalizeExpandKeepConstraints() switch {
        UserDefinedType { ResolvedClass: NonNullTypeDecl { Class: ArrayClassDecl } } => true,
        UserDefinedType { ResolvedClass: SubsetTypeDecl arrow } udt when ArrowType.IsTotalArrowTypeName(arrow.Name) =>
          PrototypeDefaultProblem(udt.TypeArgs.Last(), false, new HashSet<DatatypeDecl>()) != null,
        _ => false
      };

    // Follow the value actually constructed by DefaultValue. Empty collections and
    // null references are immutable defaults; direct arrays use receiver-local storage.
    // A compiled witness may choose any value of its representation, rather than
    // just that representation's default, so inspect its contents as well.
    internal string PrototypeDefaultProblem(Type type) =>
      type.NormalizeExpandKeepConstraints() is UserDefinedType {
        ResolvedClass: NonNullTypeDecl { Class: ArrayClassDecl }
      } ? null : PrototypeDefaultProblem(type, false, new HashSet<DatatypeDecl>());

    private string PrototypeDefaultProblem(Type type, bool arbitraryValue, HashSet<DatatypeDecl> visiting, bool deferred = false) {
      type = DatatypeWrapperEraser.SimplifyTypeAndTrimSubsetTypes(Options, type);
      if (type is UserDefinedType { ResolvedClass: CoDatatypeDecl }) {
        return "codatatype defaults are not supported";
      }
      if (type is UserDefinedType { ResolvedClass: TypeParameter or AbstractTypeDecl }) {
        return "the default requires a per-instance type descriptor";
      }
      if (!arbitraryValue && !type.HasCompilableValue) {
        return "the field type has no compilable default";
      }
      if (type is BoolType or CharType or IntType or BigOrdinalType or RealType or BitvectorType) {
        return null;
      }
      if (type is CollectionType) {
        return arbitraryValue ? type.TypeArgs.Select(argument =>
          PrototypeDefaultProblem(argument, true, visiting, deferred)).FirstOrDefault(problem => problem != null) : null;
      }
      if (type is not UserDefinedType udt) {
        return "the default representation is not supported on a prototype";
      }
      if (udt.ResolvedClass is NewtypeDecl newtype) {
        if (newtype.Witness != null && Options.Get(CommonOptionBag.ExtendedNewtypeBases) &&
            TypeArgumentInstantiation.ListFromClass(newtype, udt.TypeArgs)
              .Any(argument => NeedsTypeDescriptor(argument.Formal) && NeedsInstanceTypeDescriptor(argument.Actual))) {
          return "the default requires a per-instance type descriptor";
        }
        return PrototypeDefaultProblem(newtype.ConcreteBaseType(udt.TypeArgs),
          arbitraryValue || newtype.Witness != null, visiting, deferred);
      }
      if (udt.ResolvedClass is NonNullTypeDecl nonNull) {
        return !deferred && (nonNull.Class is ArrayClassDecl || arbitraryValue) ? "the default may contain mutable reference storage" : null;
      }
      if (udt.ResolvedClass is SubsetTypeDecl subset) {
        if (subset.WitnessKind == SubsetTypeDecl.WKind.Special) {
          if (arbitraryValue && !deferred) {
            return "the witness may capture mutable reference storage";
          }
          // A total-arrow default is an immutable closure. Its result may
          // contain an array: see UsesPerReceiverPrototypeDefault.
          return ArrowType.IsTotalArrowTypeName(subset.Name)
            ? PrototypeDefaultProblem(udt.TypeArgs.Last(), false, visiting, true) : null;
        }
        return PrototypeDefaultProblem(subset.RhsWithArgument(udt.TypeArgs),
          arbitraryValue || subset.WitnessKind == SubsetTypeDecl.WKind.Compiled, visiting, deferred);
      }
      if (udt.ResolvedClass is ClassLikeDecl or ArrowTypeDecl) {
        return arbitraryValue && !deferred ? "the witness may return mutable reference storage" : null;
      }
      if (udt.ResolvedClass is DatatypeDecl datatype) {
        if (TypeArgumentInstantiation.ListFromClass(datatype, udt.TypeArgs)
            .Any(argument => NeedsTypeDescriptor(argument.Formal) && NeedsInstanceTypeDescriptor(argument.Actual))) {
          return "the default requires a per-instance type descriptor";
        }
        if (!visiting.Add(datatype)) {
          // Inspect every datatype under the cycle guard, including grounding
          // defaults. Recursive witnesses can change instantiation (for example
          // D<int> containing D<array<int>>), so check the new arguments too.
          // Ordinary defaults still use their defaults, not arbitrary payloads.
          return udt.TypeArgs.Select(argument => PrototypeDefaultProblem(argument, arbitraryValue, visiting, deferred))
            .FirstOrDefault(problem => problem != null);
        }
        var substitution = TypeParameter.SubstitutionMap(datatype.TypeArgs, udt.TypeArgs);
        var constructors = arbitraryValue ? datatype.Ctors : new List<DatatypeCtor> { datatype.GetGroundingCtor() };
        var problem = constructors.SelectMany(constructor => constructor.Formals).Where(formal => !formal.IsGhost)
          .Select(formal => PrototypeDefaultProblem(formal.Type.Subst(substitution), arbitraryValue, visiting, deferred))
          .FirstOrDefault(result => result != null);
        visiting.Remove(datatype);
        return problem;
      }
      return "the default representation is not supported on a prototype";
    }

    // Mirror TypeDescriptor's argument convention, including descriptor-only
    // parameters of a datatype whose grounding constructor has no payload.
    // Collection/reference descriptors are global even when their type mentions T.
    private bool NeedsInstanceTypeDescriptor(Type type) {
      type = DatatypeWrapperEraser.SimplifyTypeAndTrimSubsetTypes(Options, type);
      if (type is not UserDefinedType udt) {
        return false;
      }
      return udt.ResolvedClass switch {
        TypeParameter or AbstractTypeDecl => true,
        DatatypeDecl datatype => UsedTypeParameters(datatype, udt.TypeArgs, true)
          .Any(argument => NeedsInstanceTypeDescriptor(argument.Actual)),
        NewtypeDecl newtype when Options.Get(CommonOptionBag.ExtendedNewtypeBases) =>
          TypeArgumentInstantiation.ListFromClass(newtype, udt.TypeArgs)
            .Any(argument => NeedsTypeDescriptor(argument.Formal) && NeedsInstanceTypeDescriptor(argument.Actual)),
        _ => false
      };
    }

    // Discover ancestors before any module emits a replacement trait object.
    // Library consumers must leave preservation to the producer that owns the group.
    internal void RegisterImportedTraitAncestors(Program program) {
      ImportedTraitAncestors.Clear();
      foreach (var module in program.Modules().Where(module => module.CanCompile() &&
                 module.ShouldCompile(program.Compilation) && IsRecursiveGroupContext(module))) {
        foreach (var trait in module.TopLevelDecls.OfType<TraitDecl>().Where(trait =>
                   IsExternallyImported(trait))) {
          foreach (var parent in trait.ParentTypeInformation.UniqueParentTraits().Where(parent =>
                     !parent.IsObject && IsExternallyImported(parent.AsTraitType))) {
            ImportedTraitAncestors.Add(parent.AsTraitType);
          }
        }
      }
    }

    // Source positions and archive layout must not affect separately translated references.
    private static List<ModuleDefinition> GroupMembers(RecursiveModuleGroup group) =>
      group.Members.Select(member => member.ModuleDef).OrderBy(member => member.FullDafnyName, StringComparer.Ordinal).ToList();

    // Concrete refinements emit separately but retain the group allocation convention.
    internal static bool IsRecursiveGroupContext(ModuleDefinition module) {
      for (var current = module; current != null; current = current.Implements?.Target.Def) {
        if (current.RecursiveGroup != null) {
          return true;
        }
      }
      return false;
    }

    internal bool TryGetGroupTraitFieldOwner(MemberDecl member, out string qualifier) {
      qualifier = null;
      return member is Field { IsStatic: true, EnclosingClass: TraitDecl trait } &&
        trait.IsExtern(Options, out _, out _) &&
        IsRecursiveGroupContext(member.EnclosingClass.EnclosingModuleDefinition) &&
        member.IsExtern(Options, out qualifier, out _) && qualifier != null;
    }

    internal bool IsPreloadedGroupNamespace(ModuleDefinition module, string qualifier) {
      for (var current = module; current != null; current = current.Implements?.Target.Def) {
        if (current.RecursiveGroup is { } group) {
          return GroupMembers(group).Any(member => member.IsExtern(Options, out _, out _) &&
            qualifier.StartsWith(ModuleName(member) + ".", StringComparison.Ordinal));
        }
      }
      return false;
    }

    private static bool CanSkipImportedTraitCompanion(TraitDecl trait, SinglePassCodeGenerator generator) =>
      // Imported implementations supply the complete ancestor identity list. Every ancestor
      // must also preserve its imported identity, with no generated trait material to lose.
      trait.Traits.All(parent => parent.IsObject || parent.AsTraitType is { } ancestor &&
        generator.IsExternallyImported(ancestor) && CanSkipImportedTraitCompanion(ancestor, generator)) &&
      trait.Members.All(member => member.IsGhost || generator.IsExternallyImported(member));

    private bool UsesForeignModuleObjects(ModuleDefinition module) =>
      module.RecursiveGroup is { } group && GroupMembers(group).Any(member =>
        member.IsExtern(Options, out _, out _) || member.TopLevelDecls.Any(declaration =>
          declaration.IsExtern(Options, out _, out _) || declaration is TopLevelDeclWithMembers type &&
          type.Members.Any(m => m.IsExtern(Options, out _, out _))));

    internal string ModuleName(ModuleDefinition module) =>
      NameOfModuleObject(module.RecursiveGroup == null || UsesForeignModuleObjects(module)
        ? module : GroupMembers(module.RecursiveGroup).First());

    protected override string IdName(TopLevelDecl declaration) =>
      declaration.EnclosingModuleDefinition.RecursiveGroup is { } group && !UsesForeignModuleObjects(declaration.EnclosingModuleDefinition)
        ? $"G{GroupMembers(group).IndexOf(declaration.EnclosingModuleDefinition)}_{base.IdName(declaration)}"
        : base.IdName(declaration);

    private bool HasQualifiedForeignOwner(TopLevelDecl declaration) =>
      Options.Get(CommonOptionBag.RecursiveModules) &&
      (IsRecursiveGroupContext(declaration.EnclosingModuleDefinition) ||
       declaration is TraitDecl trait && ImportedTraitAncestors.Contains(trait)) &&
      declaration.IsExtern(Options, out var qualifier, out _) && qualifier != null;

    internal string GeneratedClassName(TopLevelDecl declaration) =>
      ModuleName(declaration.EnclosingModuleDefinition) + "." + IdName(declaration);

    internal string DeclarationWriteRoot(TopLevelDecl declaration) =>
      // Imported trait companions extend their native object, unlike the
      // module-local subclasses generated for partial classes.
      declaration is TraitDecl && HasQualifiedForeignOwner(declaration)
        ? declaration.GetFullCompileName(Options) : GeneratedClassName(declaration);

    private string FullDeclarationName(TopLevelDecl declaration) {
      if (HasQualifiedForeignOwner(declaration)) {
        // A partial class has a distinct generated subclass in each concrete
        // module, including refinements. Its qualified owner names the native
        // base, which must not be replaced by one module's generated wrapper.
        return declaration is ClassDecl cls && cls.Members.Any(member =>
          !member.IsGhost && !IsExternallyImported(member))
          ? GeneratedClassName(declaration)
          : declaration.GetFullCompileName(Options);
      }
      return declaration.EnclosingModuleDefinition.RecursiveGroup == null &&
          declaration.IsExtern(Options, out var qualifier, out _) && qualifier != null
        ? declaration.GetFullCompileName(Options)
        : ModuleName(declaration.EnclosingModuleDefinition) + "." + IdName(declaration);
    }

    public JavaScriptCodeGenerator(DafnyOptions options, ErrorReporter reporter) : base(options, reporter) {
    }

    public override IReadOnlySet<Feature> UnsupportedFeatures => new HashSet<Feature> {
      Feature.MethodSynthesis,
      Feature.ExternalConstructors,
      Feature.SubsetTypeTests,
      Feature.SeparateCompilation,
      Feature.RuntimeCoverageReport,
      Feature.StandardLibrariesActionsExterns
    };

    public override string ModuleSeparator => "_";

    const string DafnySetClass = "_dafny.Set";
    const string DafnyMultiSetClass = "_dafny.MultiSet";
    const string DafnySeqClass = "_dafny.Seq";
    const string DafnyMapClass = "_dafny.Map";

    string FormatDefaultTypeParameterValue(TopLevelDecl tp) {
      Contract.Requires(tp is TypeParameter || tp is AbstractTypeDecl);
      return $"_default_{tp.GetCompileName(Options)}";
    }

    protected override void EmitHeader(Program program, ConcreteSyntaxTree wr) {
      wr.WriteLine("// Dafny program {0} compiled into JavaScript", program.Name);
      if (Options.IncludeRuntime) {
        EmitRuntimeSource("DafnyRuntimeJs", wr, false);
      }
      if (Options.Get(CommonOptionBag.UseStandardLibraries) && Options.Get(CommonOptionBag.TranslateStandardLibrary)) {
        EmitRuntimeSource("DafnyStandardLibraries_js", wr, false);
      }
    }

    protected override void EmitFooter(Program program, ConcreteSyntaxTree wr) {
      // A default can name a sibling datatype or witness. Install it only after
      // every module/refinement class has been defined, before any call to Main.
      foreach (var (owner, name, value, perReceiver) in prototypeDefaults) {
        if (perReceiver) {
          // Do not replace the getter on a read: the receiver could itself be a
          // prototype. A WeakMap keeps even those reads separate from instances,
          // and does not retain receivers after they become unreachable.
          var block = wr.NewBlock("((prototype) =>", $")({owner}.prototype);");
          block.WriteLine("const defaults = new WeakMap();");
          var descriptor = block.NewBlock($"Object.defineProperty(prototype, {ToStringLiteral(name)},", ");");
          var getter = descriptor.NewBlock("get()", ",");
          getter.NewBlock("if (!defaults.has(this))").WriteLine("defaults.set(this, {0});", value);
          getter.WriteLine("return defaults.get(this);");
          var setter = descriptor.NewBlock("set(value)", ",");
          // A native write before or after a read wins, just like an ordinary
          // instance field. No post-super initializer may reset this property.
          setter.WriteLine("Object.defineProperty(this, {0}, {{value, writable: true, configurable: true, enumerable: true}});",
            ToStringLiteral(name));
          setter.WriteLine("defaults.delete(this);");
          descriptor.WriteLine("configurable: true, enumerable: false");
        } else {
          wr.WriteLine("Object.defineProperty({0}.prototype, {1}, {{value: {2}, writable: true, configurable: true, enumerable: false}});",
            owner, ToStringLiteral(name), value);
        }
      }
    }

    public override void EmitCallToMain(Method mainMethod, string baseName, ConcreteSyntaxTree wr) {
      Coverage.EmitSetup(wr);
      wr.WriteLine($"_dafny.HandleHaltExceptions(() => {FullDeclarationName(mainMethod.EnclosingClass)}.{(IssueCreateStaticMain(mainMethod) ? StaticMainName : IdName(mainMethod))}(_dafny.{CharMethodQualifier}FromMainArguments(require('process').argv)));");
      Coverage.EmitTearDown(wr);
    }

    // The method that this one calls can also be static in JavaScript, so the names must differ
    private const string StaticMainName = "_StaticMain";

    protected override ConcreteSyntaxTree CreateStaticMain(IClassWriter cw, string argsParameterName) {
      var wr = (cw as JavaScriptCodeGenerator.ClassWriter).MethodWriter;
      return wr.NewBlock($"static {StaticMainName}({argsParameterName})");
    }

    protected override ConcreteSyntaxTree CreateModule(ModuleDefinition module, string moduleName, bool isDefault,
      ModuleDefinition externModule,
      string libraryName /*?*/, Attributes moduleAttributes, ConcreteSyntaxTree wr) {
      var foreignGroup = UsesForeignModuleObjects(module);
      if (foreignGroup) {
        var foreignModuleGroup = module.RecursiveGroup;
        if (!foreignGroupWriters.TryGetValue(foreignModuleGroup, out var outer)) {
          // Foreign code keeps the ordinary public module/type paths. Declare
          // generated module objects outside the shared initialization closure;
          // preloaded extern objects retain their identity and are extended there.
          foreach (var member in GroupMembers(foreignModuleGroup)) {
            if (!member.IsExtern(Options, out _, out _)) {
              wr.WriteLine("let {0};", ModuleName(member));
            } else if (Attributes.FindExpressions(member.Attributes, "extern") is { Count: 2 } arguments) {
              // Load every required object before initializing any group member,
              // just as supplied objects are preloaded. Keep the exports object:
              // foreign callbacks can retain it and observe generated declarations.
              wr.WriteLine("let {0} = require({1});", ModuleName(member),
                ToStringLiteral((string)((StringLiteralExpr)arguments[1]).Value));
            }
          }
          outer = wr.NewBlock("(function()", ")(); // end of recursive group");
          foreignGroupWriters.Add(foreignModuleGroup, outer);
        }
        wr = outer;
        // Required exports were bound outside the closure along with the other
        // public module objects. Extend that same object without loading it again.
        libraryName = null;
      } else if (module.RecursiveGroup is { } existingGroup && groupWriters.TryGetValue(existingGroup, out var groupWriter)) {
        return groupWriter;
      }
      moduleName = ModuleName(module);
      if (externModule == null || libraryName != null) {
        wr.Write("{0}{1} = ", foreignGroup ? "" : "let ", moduleName);
      }

      string footer = ")(); // end of module " + moduleName;
      var block = wr.NewBlock("(function()", footer);
      var beforeReturnBody = block.Fork(0);
      if (externModule == null) {
        // create new module here
        beforeReturnBody.WriteLine("let $module = {};");
      } else if (libraryName == null) {
        // extend a module provided in another .js file
        beforeReturnBody.WriteLine("let $module = {0};", moduleName);
      } else {
        // require a library
        beforeReturnBody.WriteLine("let $module = require(\"{0}\");", libraryName);
      }
      block.WriteLine("return $module;");
      if (!foreignGroup && module.RecursiveGroup is { } group) {
        groupWriters.Add(group, beforeReturnBody);
      }
      return beforeReturnBody;
    }

    protected override string GetHelperModuleName() => "_dafny";

    protected override IClassWriter CreateClass(string moduleName, bool isExtern, string/*?*/ fullPrintName,
      List<TypeParameter> typeParameters, TopLevelDecl cls, List<Type>/*?*/ superClasses, IOrigin tok, ConcreteSyntaxTree wr) {
      var name = IdName(cls);
      var nativeArguments = isExtern && IsRecursiveGroupContext(cls.EnclosingModuleDefinition) &&
        cls is ClassDecl nativeClass && nativeClass.Members.OfType<Constructor>().Any(constructor =>
          !constructor.IsGhost && IsExternallyImported(constructor))
        ? ProtectedFreshId("_nativeArguments") : null;
      var nativeBase = HasQualifiedForeignOwner(cls) ? cls.GetFullCompileName(Options) : "$module." + name;
      var w = wr.NewBlock($"$module.{name} = class {NameInsideClass(name)}" + (isExtern ? $" extends {nativeBase}" : ""), ";");
      w.Write("constructor (");
      var sep = "";
      if (typeParameters != null && WriteRuntimeTypeDescriptorsFormals(typeParameters, false, w) > 0) {
        sep = ", ";
      }
      if (cls is NewtypeDecl { Traits: { } parentTraits } && parentTraits.Count > 0) {
        w.Write($"{sep}value");
      }
      if (nativeArguments != null) {
        w.Write($"{sep}...{nativeArguments}");
      }
      var fieldWriter = w.NewBlock(")");
      if (isExtern) {
        fieldWriter.Write("super(");
        var nativeSeparator = "";
        if (typeParameters != null) {
          // Group refinements use the same native base class convention as their members.
          var descriptorWriter = IsRecursiveGroupContext(cls.EnclosingModuleDefinition) ? fieldWriter : w;
          if (WriteRuntimeTypeDescriptorsFormals(typeParameters, false, descriptorWriter) > 0) {
            nativeSeparator = ", ";
          }
        }
        if (nativeArguments != null) {
          // Allocation already erases ghost actuals and evaluates native arguments
          // once. Forward that suffix after the descriptors, including refinements.
          fieldWriter.Write($"{nativeSeparator}...{nativeArguments}");
        }
        fieldWriter.WriteLine(");");
      }
      if (fullPrintName != null) {
        fieldWriter.WriteLine("this._tname = \"{0}\";", fullPrintName);
      }
      if (typeParameters != null) {
        foreach (var tp in typeParameters) {
          if (NeedsTypeDescriptor(tp)) {
            fieldWriter.WriteLine("this.{0} = {0};", "rtd$_" + tp.GetCompileName(Options));
          }
        }
      }
      if (superClasses != null) {
        superClasses = superClasses.Where(trait => !trait.IsObject).ToList();
        EmitParentTraits(superClasses, tok, w);
      }
      var methodWriter = w;
      return new ClassWriter(this, methodWriter, fieldWriter, UsesPrototypeDefaults(cls) ? GeneratedClassName(cls) : null);
    }

    /// <summary>
    /// Emit the method that the runtime uses to test if a value has a given trait.
    /// </summary>
    private void EmitParentTraits(List<Type> parentTraits, IOrigin tok, ConcreteSyntaxTree wr) {
      var w = wr.NewBlock("_parentTraits()");
      w.WriteLine("return [{0}];", Util.Comma(parentTraits, parent => TypeName(parent, w, tok)));
    }

    protected override IClassWriter CreateTrait(string name, bool isExtern, List<TypeParameter> typeParameters /*?*/,
      TraitDecl trait, List<Type> superClasses /*?*/, IOrigin tok, ConcreteSyntaxTree wr) {
      if (isExtern && (IsRecursiveGroupContext(trait.EnclosingModuleDefinition) || ImportedTraitAncestors.Contains(trait))) {
        // Keep the native identity captured by foreign implementations. Generated
        // companion members extend that object without replacing its prototype.
        if (CanSkipImportedTraitCompanion(trait, this)) {
          return new NullClassWriter(this);
        }
        var nativeOwner = HasQualifiedForeignOwner(trait) ? FullDeclarationName(trait) : "$module." + IdName(trait);
        // Terminate a preceding class assignment before this expression statement.
        var extension = wr.NewBlock(";(function($trait)", $")({nativeOwner});");
        var generated = extension.NewBlock("const $generated = class", ";");
        var copy = extension.NewBlock("for (const name of Object.getOwnPropertyNames($generated))");
        copy.NewBlock("if (name !== \"name\" && name !== \"length\" && name !== \"prototype\")")
          .WriteLine("Object.defineProperty($trait, name, Object.getOwnPropertyDescriptor($generated, name));");
        return new ClassWriter(this, generated, generated);
      }
      var traitName = trait.EnclosingModuleDefinition.RecursiveGroup == null ? IdProtect(name) : IdName(trait);
      var w = wr.NewBlock($"$module.{traitName} = class {NameInsideClass(traitName)}", ";");
      var fieldWriter = w;  // not used for traits, but we need a value to give to the ClassWriter
      var methodWriter = w;
      return new ClassWriter(this, methodWriter, fieldWriter);
    }

    protected override ConcreteSyntaxTree CreateIterator(IteratorDecl iter, ConcreteSyntaxTree wr) {
      // An iterator is compiled as follows:
      //   public class MyIteratorExample
      //   {
      //     public T q;  // in-parameter
      //     public T x;  // yield-parameter
      //     public int y;  // yield-parameter
      //     IEnumerator<object> _iter;
      //
      //     public void _MyIteratorExample(T q) {
      //       this.q = q;
      //       _iter = TheIterator();
      //     }
      //
      //     public void MoveNext(out bool more) {
      //       more =_iter.MoveNext();
      //     }
      //
      //     private IEnumerator<object> TheIterator() {
      //       // the translation of the body of the iterator, with each "yield" turning into a "yield return null;"
      //       yield break;
      //     }
      //   }

      var cw = CreateClass(IdProtect(iter.EnclosingModuleDefinition.GetCompileName(Options)), iter, wr) as JavaScriptCodeGenerator.ClassWriter;
      var w = cw.MethodWriter;
      var instanceFieldsWriter = cw.FieldWriter;
      if (iter.EnclosingModuleDefinition.RecursiveGroup != null) {
        instanceFieldsWriter.WriteLine("this._tname = \"{0}\";", iter.FullName);
      }
      // here come the fields
      Constructor ct = null;
      foreach (var member in iter.Members) {
        var f = member as Field;
        if (f != null && !f.IsGhost) {
          DeclareField(IdName(f), false, false, f.Type, f.Origin, PlaceboValue(f.Type, instanceFieldsWriter, f.Origin, true), instanceFieldsWriter);
        } else if (member is Constructor) {
          Contract.Assert(ct == null);  // we're expecting just one constructor
          ct = (Constructor)member;
        }
      }
      Contract.Assert(ct != null);  // we do expect a constructor
      instanceFieldsWriter.WriteLine("this._iter = undefined;");

      // here's the initializer method
      w.Write("{0}(", IdName(ct));
      string sep = "";
      foreach (var p in ct.Ins) {
        if (!p.IsGhost) {
          w.Write("{0}{1}", sep, IdName(p));
          sep = ", ";
        }
      }
      {
        var wBody = w.NewBlock(")");
        foreach (var p in ct.Ins) {
          if (!p.IsGhost) {
            wBody.WriteLine("this.{0} = {1};", FormalName(p, 0), IdName(p));
          }
        }
        wBody.WriteLine("this.__iter = this.TheIterator();");
      }
      // here are the enumerator methods
      {
        var wBody = w.NewBlock("MoveNext()");
        wBody.WriteLine("let r = this.__iter.next();");
        wBody.WriteLine("return !r.done;");
      }
      var wIter = w.NewBlock("*TheIterator()");
      wIter.WriteLine("let _this = this;");
      return wIter;
    }

    protected override IClassWriter/*?*/ DeclareDatatype(DatatypeDecl dt, ConcreteSyntaxTree wr) {
      // ===== For inductive datatypes:
      //
      // $module.Dt = class Dt {
      //   constructor(tag) {
      //     this.$tag = tag;
      //   }
      //   static create_Ctor0(field0, field1, ...) {
      //     let $dt = new Dt(0);
      //     $dt.field0 = field0;
      //     $dt.field1 = field1;
      //     ...
      //     return $dt;
      //   }
      //   static create_Ctor1(...) {
      //     let $dt = new Dt(1);
      //     ...
      //   }
      //   ...
      //
      //   get is_Ctor0 { return this.$tag === 0; }
      //   get is_Ctor1 { return this.$tag === 1; }
      //   ...
      //
      //   static get AllSingletonConstructors() {
      //     return this.AllSingletonConstructors_();
      //   }
      //   static *AllSingletonConstructors_() {
      //     yield Berry.create_Ctor0();
      //     ...
      //   }
      //
      //   get dtor_Dtor0() { return this.Dtor0; }
      //   get dtor_Dtor1() { return this.Dtor1; }
      //   ...
      //
      //   toString() {
      //     ...
      //   }
      //   equals(other) {
      //     ...
      //   }
      //   static Rtd(rtd...) {
      //     return class {
      //       static get Default() { return Dt.create_CtorK(...); }
      //     };
      //   }
      // }
      //
      // ===== For co-inductive datatypes:
      //
      // $module.Dt = class Dt {
      //   constructor(tag) {
      //     this.$tag = tag;
      //   }
      //   _D() {
      //     if (this._d === undefined) {
      //       this._d = this._initializer(this);
      //       delete this._initializer;
      //     }
      //     return this._d;
      //   }
      //   static create_Ctor0($dt, field0, field1, ...) {
      //     if ($dt === null) {
      //       $dt = new Dt(0);
      //       $dt._d = $dt;
      //     }
      //     $dt.field0 = field0;
      //     $dt.field1 = field1;
      //     ...
      //     return $dt;
      //   }
      //   static lazy_Ctor0(initializer) {
      //     let dt = new Dt(0);
      //     dt._initializer = initializer;
      //     return dt;
      //   }
      //   static create_Ctor1(initializer) {
      //     let $dt = new Dt(1);
      //     ...
      //   }
      //   ...
      //
      //   get is_Ctor0() { return this.$tag === 0; }
      //   get is_Ctor1() { return this.$tag === 1; }
      //   ...
      //
      //   static get AllSingletonConstructors() {
      //     return this.AllSingletonConstructors_();
      //   }
      //   static *AllSingletonConstructors_() {
      //     yield Berry.create_Ctor0(null);
      //     ...
      //   }
      //
      //   get dtor_Dtor0() { return this._D().Dtor0; }
      //   get dtor_Dtor1() { return this._D().Dtor1; }
      //   ...
      //
      //   toString() {
      //     if ($tag == 0) {
      //       return "module.Dt.Ctor0";
      //     } else if ...
      //   }
      //   equals(other) {
      //     ...
      //   }
      //   static Rtd(rtd...) {
      //     return class {
      //       static get Default() { return Dt.create_CtorK(...); }
      //     };
      //   }
      // }
      if (dt is TupleTypeDecl) {
        // Tuple types are declared once and for all in DafnyRuntime.js
        return null;
      }

      string DtT = dt.GetCompileName(Options);
      string DtT_protected = IdName(dt);
      var simplifiedType = DatatypeWrapperEraser.SimplifyType(Options, UserDefinedType.FromTopLevelDecl(dt.Origin, dt));

      // from here on, write everything into the new block created here:
      var classInside = NameInsideClass(DtT_protected, dt is CoDatatypeDecl);
      var btw = wr.NewNamedBlock("$module.{0} = class {1}", DtT_protected, classInside);
      wr = btw;

      var wTypeDescriptors = new ConcreteSyntaxTree();
      var typeDescriptorComma = WriteRuntimeTypeDescriptorsFormals(dt.TypeArgs, false, wTypeDescriptors) != 0 ? ", " : "";
      var typeDescriptors = wTypeDescriptors.ToString();

      var wBody = wr.NewBlock($"constructor(tag{typeDescriptorComma}{typeDescriptors})");
      wBody.WriteLine("this.$tag = tag;");
      foreach (var tp in dt.TypeArgs.Where(NeedsTypeDescriptor)) {
        wBody.WriteLine("this.{0} = {0};", "rtd$_" + tp.GetCompileName(Options));
      }

      if (dt is CoDatatypeDecl) {
        var w0 = wr.NewBlock("_D()");
        var w1 = EmitIf("this._d === undefined", false, w0);
        w1.WriteLine("this._d = this._initializer(this);");
        w1.WriteLine("delete this._initializer;");
        w0.WriteLine("return this._d");
      }

      // create methods
      var i = 0;
      foreach (var ctor in dt.Ctors.Where(ctor => !ctor.IsGhost)) {
        // collect the names of non-ghost arguments
        var argNames = new List<string>();
        var k = 0;
        foreach (var formal in ctor.Formals) {
          if (!formal.IsGhost) {
            argNames.Add(FormalName(formal, k));
            k++;
          }
        }
        // datatype:
        //   static create_Ctor0(params) { let $dt = new Dt(tag); $dt.param0 = param0; ...; return $dt; }
        // codatatype:
        //   static create_Ctor0(params) { if ($dt === null) { $dt = new Dt(tag); $dt._d = $dt; } $dt.param0 = param0; ...; return $dt; }
        //   static lazy_Ctor0(initializer) { let dt = new Dt(tag); dt._initializer = initializer; return dt; }
        wr.Write($"static {CreateName(ctor)}(");
        wr.Write(typeDescriptors);
        var sep = typeDescriptorComma;
        if (dt is CoDatatypeDecl) {
          wr.Write($"{sep}$dt");
          sep = ", ";
        }
        if (argNames.Count != 0) {
          wr.Write(sep);
        }
        wr.Write(Util.Comma(argNames, LocalName));
        var w = wr.NewBlock(")");
        // A parameter with the name of the datatype hides the class
        var classInCreate = argNames.Select(LocalName).Contains(classInside) ? $"$module.{DtT_protected}" : classInside;
        if (dt is CoDatatypeDecl) {
          var wThen = EmitIf("$dt === null", false, w);
          wThen.WriteLine($"$dt = new {classInCreate}({i}{typeDescriptorComma}{typeDescriptors});");
          wThen.WriteLine("$dt._d = $dt;");
        } else {
          w.WriteLine($"let $dt = new {classInCreate}({i}{typeDescriptorComma}{typeDescriptors});");
        }
        foreach (var arg in argNames) {
          w.WriteLine("$dt.{0} = {1};", arg, LocalName(arg));
        }
        w.WriteLine("return $dt;");
        if (dt is CoDatatypeDecl) {
          wBody = wr.NewNamedBlock("static {0}(initializer)", LazyName(ctor));
          wBody.WriteLine("let dt = new {0}({1});", classInside, i);
          wBody.WriteLine("dt._initializer = initializer;");
          wBody.WriteLine("return dt;");
        }
        i++;
      }

      // query properties
      i = 0;
      foreach (var ctor in dt.Ctors.Where(ctor => !ctor.IsGhost)) {
        // get is_Ctor0() { return _D is Dt_Ctor0; }
        wr.WriteLine("get {0}() {{ return this.$tag === {1}; }}", ConstructorCheckName(ctor), i);
        i++;
      }

      if (dt.HasFinitePossibleValues) {
        Contract.Assert(dt.TypeArgs.Count == 0);
        {
          var w = wr.NewNamedBlock($"static get {AllSingletonConstructorsName(dt)}()");
          w.WriteLine("return this.AllSingletonConstructors_();");
        }
        {
          var w = wr.NewNamedBlock("static *AllSingletonConstructors_()");
          foreach (var ctor in dt.Ctors) {
            Contract.Assert(ctor.Formals.Count == 0);
            if (ctor.IsGhost) {
              w.WriteLine("yield {0};", ForcePlaceboValue(UserDefinedType.FromTopLevelDecl(dt.Origin, dt), w, dt.Origin));
            } else {
              w.WriteLine("yield {0}.{1}({2});", classInside, CreateName(ctor), dt is CoDatatypeDecl ? "null" : "");
            }
          }
        }
      }

      // destructors
      foreach (var ctor in dt.Ctors) {
        foreach (var dtor in ctor.Destructors.Where(dtor => dtor.EnclosingCtors[0] == ctor)) {
          var compiledConstructorCount = dtor.EnclosingCtors.Count(constructor => !constructor.IsGhost);
          if (compiledConstructorCount != 0) {
            var arg = dtor.CorrespondingFormals[0];
            if (!arg.IsGhost && arg.HasName) {
              // datatype:   get dtor_Dtor0() { return this.Dtor0; }
              // codatatype: get dtor_Dtor0() { return this._D().Dtor0; }
              wr.WriteLine("get {0}() {{ return this{2}.{1}; }}", DestructorName(dt, "dtor_" + arg.CompileName), FormalName(arg, 0), dt is CoDatatypeDecl ? "._D()" : "");
            }
          }
        }
      }

      if (dt is CoDatatypeDecl) {
        // toString method
        var w = wr.NewBlock("toString()");
        i = 0;
        foreach (var ctor in dt.Ctors) {
          var thn = EmitIf(string.Format("this.$tag === {0}", i), true, w);
          var nm = (dt.EnclosingModuleDefinition.TryToAvoidName ? "" : dt.EnclosingModuleDefinition.Name + ".") +
                   dt.Name + "." + ctor.Name;
          thn.WriteLine("return \"{0}\";", nm);
          i++;
        }
        var els = w.NewBlock("");
        els.WriteLine("return \"{0}.{1}.unexpected\";", dt.EnclosingModuleDefinition.GetCompileName(Options), DtT);

      } else if (dt is IndDatatypeDecl) {
        // toString method
        var w = wr.NewBlock("toString()");
        i = 0;
        foreach (var ctor in dt.Ctors) {
          var cw = EmitIf(string.Format("this.$tag === {0}", i), true, w);
          var nm = (dt.EnclosingModuleDefinition.TryToAvoidName ? "" : dt.EnclosingModuleDefinition.Name + ".") +
                   dt.Name + "." + ctor.Name;
          cw.Write("return \"{0}\"", nm);
          var sep = " + \"(\" + ";
          var anyFormals = false;
          var k = 0;
          foreach (var arg in ctor.Formals) {
            if (!arg.IsGhost) {
              anyFormals = true;
              if (arg.Type.IsStringType && UnicodeCharEnabled) {
                cw.Write("{0}this.{1}.toVerbatimString(true)", sep, FormalName(arg, k));
              } else {
                cw.Write("{0}_dafny.toString(this.{1})", sep, FormalName(arg, k));
              }

              sep = " + \", \" + ";
              k++;
            }
          }

          if (anyFormals) {
            cw.Write(" + \")\"");
          }

          cw.WriteLine(";");
          i++;
        }

        var wElse = w.NewBlock("");
        wElse.WriteLine("return \"<unexpected>\";");
      }

      // equals method
      {
        var w = wr.NewBlock("equals(other)");
        {
          var thn = EmitIf("this === other", true, w);
          EmitReturnExpr("true", thn);
        }
        i = 0;
        foreach (var ctor in dt.Ctors) {
          var thn = EmitIf(string.Format("this.$tag === {0}", i), true, w);
          var guard = EmitReturnExpr(thn);
          guard.Write("other.$tag === {0}", i);
          var k = 0;
          foreach (Formal arg in ctor.Formals) {
            if (!arg.IsGhost) {
              string nm = FormalName(arg, k);
              if (IsDirectlyComparable(DatatypeWrapperEraser.SimplifyType(Options, arg.Type))) {
                guard.Write(" && this.{0} === other.{0}", nm);
              } else {
                guard.Write(" && _dafny.areEqual(this.{0}, other.{0})", nm);
              }
              k++;
            }
          }
          i++;
        }
        var els = w.NewBlock("");
        els.WriteLine("return false; // unexpected");
      }

      // static Default(defaultValues...) {  // where defaultValues are the parameters to the grounding constructor
      //   return Dt.create_GroundingCtor(defaultValues...);
      // }
      wr.Write($"static {DefaultMethodName(dt)}(");
      var usedTypeParameters = UsedTypeParameters(dt);
      if (WriteRuntimeTypeDescriptorsFormals(dt.TypeArgs, false, wr) != 0 && usedTypeParameters.Count != 0) {
        wr.Write(", ");
      }
      wr.Write(usedTypeParameters.Comma(FormatDefaultTypeParameterValue));
      {
        var wDefault = wr.NewBlock(")");
        wDefault.Write("return ");
        var groundingCtor = dt.GetGroundingCtor();
        if (groundingCtor.IsGhost) {
          // If "dt" is an erased wrapper around a type parameter, then the placebo is one for that type parameter. The formals include
          // its type descriptor, but not its default, since the grounding constructor does not use it.
          wDefault.Write(ForcePlaceboValue(simplifiedType, wDefault, dt.Origin, true));
        } else if (DatatypeWrapperEraser.GetInnerTypeOfErasableDatatypeWrapper(Options, dt, out var innerType)) {
          wDefault.Write(DefaultValue(innerType, wDefault, dt.Origin));
        } else {
          var nonGhostFormals = groundingCtor.Formals.Where(f => !f.IsGhost).ToList();
          var arguments = nonGhostFormals.Comma(f => DefaultValue(f.Type, wDefault, f.Origin));
          EmitDatatypeValue(dt, groundingCtor, dt is CoDatatypeDecl, typeDescriptors, arguments, wDefault);
        }
        wDefault.WriteLine(";");
      }

      // Note: It is important that the following be a class with a static getter Default(), as opposed
      // to a simple "{ Default: ... }" object, because we need for any recursive calls in the default
      // expression to be evaluated lazily. (More precisely, not evaluated at all, but that will sort
      // itself out due to the restrictions placed by the resolver.)
      //
      // static Rtd(rtd...) {
      //   return class {
      //     static get Default() { return Dt.create_CtorK(...); }
      //   };
      // }
      wr.Write($"static {RtdName(dt)}(");
      WriteRuntimeTypeDescriptorsFormals(UsedTypeParameters(dt, true), true, wr);
      var wRtd = wr.NewBlock(")");
      var wClass = wRtd.NewBlock("return class", ";");
      {
        var wDefault = wClass.NewBlock("static get Default()");
        var sep = typeDescriptors.Length != 0 && usedTypeParameters.Count != 0 ? ", " : "";
        var arguments = usedTypeParameters.Comma(
          tp => DefaultValue(new UserDefinedType(tp), wDefault, dt.Origin, true));
        wDefault.WriteLine($"return {classInside}.{DefaultMethodName(dt)}({typeDescriptors}{typeDescriptorComma}{arguments});");
      }

      var parentTraits = dt.ParentTypeInformation.UniqueParentTraits().Where(trait => !trait.IsObject).ToList();
      if (parentTraits.Count != 0) {
        EmitParentTraits(parentTraits, dt.Origin, wr);
      }

      return new ClassWriter(this, btw, btw);
    }

    protected override IClassWriter DeclareNewtype(NewtypeDecl nt, ConcreteSyntaxTree wr) {
      var cw = (ClassWriter)CreateClass(IdProtect(nt.EnclosingModuleDefinition.GetCompileName(Options)), nt, wr);
      var w = cw.MethodWriter;
      if (nt.NativeType != null) {
        var wIntegerRangeBody = w.NewBlock($"static *{IntegerRangeName(nt)}(lo, hi)");
        var wLoopBody = wIntegerRangeBody.NewBlock("while (lo.isLessThan(hi))");
        wLoopBody.WriteLine("yield lo.toNumber();");
        EmitIncrementVar("lo", wLoopBody);
      }
      var genericNewtype = Options.Get(CommonOptionBag.ExtendedNewtypeBases) && nt.TypeArgs.Count != 0;
      var descriptorParams = nt.TypeArgs.Where(NeedsTypeDescriptor).ToList();
      var descriptorNames = descriptorParams.Comma(tp => $"rtd$_{tp.GetCompileName(Options)}");
      if (nt.WitnessKind == SubsetTypeDecl.WKind.Compiled) {
        var witnessWriter = genericNewtype ? w.NewBlock($"static {WitnessName(nt)}({descriptorNames})") : w;
        var witness = new ConcreteSyntaxTree(witnessWriter.RelativeIndentLevel);
        var wStmts = witnessWriter.Fork();
        if (nt.NativeType == null) {
          witness.Append(Expr(nt.Witness, false, wStmts));
        } else {
          TrParenExpr(nt.Witness, witness, false, wStmts);
          witness.Write(".toNumber()");
        }
        if (genericNewtype) {
          witnessWriter.WriteLine($"return {witness};");
        } else {
          DeclareField(WitnessName(nt), true, true, nt.BaseType, nt.Origin, witness.ToString(), w);
        }
      }
      // In JavaScript, the companion class of a newtype (which is what is being declared here) doubles as a
      // type descriptor for the newtype. The Default() method for that type descriptor is declared here.
      if (genericNewtype) {
        var udt = UserDefinedType.FromTopLevelDecl(nt.Origin, nt);
        var wDefault = w.NewBlock($"static {NewtypeDefaultName(nt)}({descriptorNames})");
        var d = TypeInitializationValue(udt, wDefault, nt.Origin, false, true);
        wDefault.WriteLine("return {0};", d);
        var wRtd = w.NewBlock($"static {RtdName(nt)}({descriptorNames})");
        var wClass = wRtd.NewBlock("return class", ";");
        wClass.NewBlock("static get Default()").WriteLine($"return {FullTypeName(udt)}.{NewtypeDefaultName(nt)}({descriptorNames});");
      } else {
        var wDefault = w.NewBlock($"static get {NewtypeDefaultName(nt)}()");
        var udt = new UserDefinedType(nt.Origin, nt.Name, nt, []);
        var d = TypeInitializationValue(udt, wr, nt.Origin, false, false);
        wDefault.WriteLine("return {0};", d);
      }

      GenerateIsMethod(nt, cw.MethodWriter);

      if (nt.Traits.Count != 0) {
        // in constructor:
        //   this._value = value;
        cw.FieldWriter.WriteLine("this._value = value;");

        // toString() {
        //   return _dafny.toString(this._value)
        // }
        var wBody = cw.MethodWriter.NewNamedBlock("toString()");
        wBody.WriteLine("return _dafny.toString(this._value)");
      }

      return cw;
    }

    void GenerateIsMethod(RedirectingTypeDecl declWithConstraints, ConcreteSyntaxTree wr) {
      Contract.Requires(declWithConstraints is SubsetTypeDecl or NewtypeDecl);

      if (declWithConstraints.ConstraintIsCompilable) {
        var type = UserDefinedType.FromTopLevelDecl(declWithConstraints.Tok, (TopLevelDecl)declWithConstraints);

        wr.Write($"static {IsMethodName}(");

        var count = WriteRuntimeTypeDescriptorsFormals(declWithConstraints.TypeArgs, false, wr);
        if (count != 0) {
          wr.Write(", ");
        }

        var sourceFormal = new Formal(declWithConstraints.Tok, "_source", type, true, false, null);
        var wrBody = wr.NewBlock($"{IdName(sourceFormal)})");
        GenerateIsMethodBody(declWithConstraints, sourceFormal, wrBody);
      }
    }

    protected override void DeclareSubsetType(SubsetTypeDecl sst, ConcreteSyntaxTree wr) {
      var cw = (ClassWriter)CreateClass(IdProtect(sst.EnclosingModuleDefinition.GetCompileName(Options)), sst, wr);
      var w = cw.MethodWriter;
      var udt = UserDefinedType.FromTopLevelDecl(sst.Origin, sst);
      string d;
      if (DefaultHasTypeDescriptors(sst)) {
        // The class cannot be its own type descriptor, as it is otherwise, so "Rtd" returns one for the given type arguments
        var descriptorNames = sst.TypeArgs.Where(NeedsTypeDescriptor).Comma(tp => $"rtd$_{tp.GetCompileName(Options)}");
        var wDefault = w.NewBlock($"static Default({descriptorNames})");
        if (sst.WitnessKind == SubsetTypeDecl.WKind.Compiled) {
          var wStmts = wDefault.Fork();
          wDefault.Write("return ");
          wDefault.Append(Expr(sst.Witness, false, wStmts));
          wDefault.WriteLine(";");
        } else {
          wDefault.WriteLine($"return {TypeInitializationValue(udt, wDefault, sst.Origin, false, true)};");
        }
        w.NewBlock($"static Rtd({descriptorNames})").NewBlock("return class", ";")
          .NewBlock("static get Default()").WriteLine($"return {FullTypeName(udt)}.Default({descriptorNames});");
        GenerateIsMethod(sst, w);
        return;
      }
      if (sst.WitnessKind == SubsetTypeDecl.WKind.Compiled) {
        var sw = new ConcreteSyntaxTree(w.RelativeIndentLevel);
        var wStmts = w.Fork();
        sw.Append(Expr(sst.Witness, false, wStmts));
        DeclareField("Witness", true, true, sst.Rhs, sst.Origin, sw.ToString(), w);
        d = TypeName_UDT(FullTypeName(udt), udt, wr, udt.Origin) + ".Witness";
      } else {
        d = TypeInitializationValue(udt, wr, sst.Origin, false, false);
      }
      w.NewBlock("static get Default()").WriteLine($"return {d};");

      GenerateIsMethod(sst, cw.MethodWriter);
    }

    protected override void GetNativeInfo(NativeType.Selection sel, out string name, out string literalSuffix, out bool needsCastAfterArithmetic) {
      literalSuffix = "";
      needsCastAfterArithmetic = false;
      switch (sel) {
        case NativeType.Selection.Number:
          name = "number";
          break;
        default:
          Contract.Assert(false);  // unexpected native type
          throw new Cce.UnreachableException();  // to please the compiler
      }
    }

    protected class ClassWriter : IClassWriter {
      public readonly JavaScriptCodeGenerator CodeGenerator;
      public readonly ConcreteSyntaxTree MethodWriter;
      public readonly ConcreteSyntaxTree FieldWriter;
      private readonly string prototypeOwner;

      public ClassWriter(JavaScriptCodeGenerator codeGenerator, ConcreteSyntaxTree methodWriter, ConcreteSyntaxTree fieldWriter, string prototypeOwner = null) {
        Contract.Requires(codeGenerator != null);
        Contract.Requires(methodWriter != null);
        Contract.Requires(fieldWriter != null);
        this.CodeGenerator = codeGenerator;
        this.MethodWriter = methodWriter;
        this.FieldWriter = fieldWriter;
        this.prototypeOwner = prototypeOwner;
      }

      public ConcreteSyntaxTree/*?*/ CreateMethod(MethodOrConstructor m, List<TypeArgumentInstantiation> typeArgs, bool createBody, bool forBodyInheritance, bool lookasideBody) {
        return CodeGenerator.CreateMethod(m, typeArgs, createBody, MethodWriter, forBodyInheritance, lookasideBody);
      }

      public ConcreteSyntaxTree SynthesizeMethod(Method m, List<TypeArgumentInstantiation> typeArgs, bool createBody, bool forBodyInheritance, bool lookasideBody) {
        throw new UnsupportedFeatureException(m.Origin, Feature.MethodSynthesis);
      }

      public ConcreteSyntaxTree/*?*/ CreateFunction(string name, List<TypeArgumentInstantiation> typeArgs, List<Formal> formals, Type resultType, IOrigin tok, bool isStatic, bool createBody, MemberDecl member, bool forBodyInheritance, bool lookasideBody) {
        return CodeGenerator.CreateFunction(name, typeArgs, formals, resultType, tok, isStatic, createBody, member, MethodWriter, forBodyInheritance, lookasideBody);
      }
      public ConcreteSyntaxTree/*?*/ CreateGetter(string name, TopLevelDecl enclosingDecl, Type resultType, IOrigin tok, bool isStatic, bool isConst, bool createBody, MemberDecl/*?*/ member, bool forBodyInheritance) {
        return CodeGenerator.CreateGetter(name, resultType, tok, isStatic, createBody, MethodWriter);
      }
      public ConcreteSyntaxTree/*?*/ CreateGetterSetter(string name, Type resultType, IOrigin tok, bool createBody, MemberDecl/*?*/ member, out ConcreteSyntaxTree setterWriter, bool forBodyInheritance) {
        return CodeGenerator.CreateGetterSetter(name, resultType, tok, createBody, out setterWriter, MethodWriter);
      }
      public void DeclareField(string name, TopLevelDecl enclosingDecl, bool isStatic, bool isConst, Type type, IOrigin tok, string rhs, Field field) {
        if (prototypeOwner != null && !isStatic) {
          // Native reads see either an immutable default or a receiver-local
          // fresh array during super(). Writes must survive that constructor.
          CodeGenerator.prototypeDefaults.Add((prototypeOwner, name, rhs,
            CodeGenerator.UsesPerReceiverPrototypeDefault(type)));
        } else {
          CodeGenerator.DeclareField(name, isStatic, isConst, type, tok, rhs, FieldWriter);
        }
      }
      public void InitializeField(Field field, Type instantiatedFieldType, TopLevelDeclWithMembers enclosingClass) {
        throw new Cce.UnreachableException();  // InitializeField should be called only for those compilers that set ClassesRedeclareInheritedFields to false.
      }
      public ConcreteSyntaxTree/*?*/ ErrorWriter() => MethodWriter;
      public void Finish() { }
    }

    protected override bool SupportsStaticsInGenericClasses => false;

    protected ConcreteSyntaxTree/*?*/ CreateMethod(MethodOrConstructor m, List<TypeArgumentInstantiation> typeArgs, bool createBody, ConcreteSyntaxTree wr, bool forBodyInheritance, bool lookasideBody) {
      if (!createBody) {
        return null;
      }

      var customReceiver = !forBodyInheritance && NeedsCustomReceiver(m);
      wr.Write("{0}{1}(", m.IsStatic || customReceiver ? "static " : "", customReceiver ? CompanionMemberIdName(m) : IdName(m));
      var sep = "";
      WriteRuntimeTypeDescriptorsFormals(ForTypeDescriptors(typeArgs, m.EnclosingClass, m, lookasideBody), wr, ref sep, tp => $"rtd$_{tp.GetCompileName(Options)}");
      if (customReceiver) {
        var nt = m.EnclosingClass;
        var receiverType = UserDefinedType.FromTopLevelDecl(m.Origin, nt);
        DeclareFormal(sep, "_this", receiverType, m.Origin, true, wr);
        sep = ", ";
      }
      WriteFormals(sep, m.Ins, wr);
      var w = wr.NewBlock(")");

      if (!m.IsStatic && !customReceiver) {
        w.WriteLine("let _this = this;");
      }
      return w;
    }

    protected override ConcreteSyntaxTree EmitMethodReturns(MethodOrConstructor m, ConcreteSyntaxTree wr) {
      var beforeReturnBlock = wr.Fork(0);
      EmitReturn(m.Outs, wr);
      return beforeReturnBlock;
    }

    protected ConcreteSyntaxTree/*?*/ CreateFunction(string name, List<TypeArgumentInstantiation> typeArgs, List<Formal> formals, Type resultType, IOrigin tok, bool isStatic, bool createBody, MemberDecl member, ConcreteSyntaxTree wr, bool forBodyInheritance, bool lookasideBody) {
      if (!createBody) {
        return null;
      }

      var customReceiver = !forBodyInheritance && NeedsCustomReceiver(member);
      wr.Write("{0}{1}(", isStatic || customReceiver ? "static " : "", customReceiver ? CompanionMemberIdName(member) : name);
      var sep = "";
      WriteRuntimeTypeDescriptorsFormals(ForTypeDescriptors(typeArgs, member.EnclosingClass, member, lookasideBody), wr, ref sep,
        tp => $"rtd$_{tp.GetCompileName(Options)}");
      if (customReceiver) {
        var nt = member.EnclosingClass;
        var receiverType = UserDefinedType.FromTopLevelDecl(tok, nt);
        DeclareFormal(sep, "_this", receiverType, tok, true, wr);
        sep = ", ";
      }
      WriteFormals(sep, formals, wr);
      var w = wr.NewBlock(")", ";");
      if (!isStatic && !customReceiver) {
        w.WriteLine("let _this = this;");
      }
      return w;
    }

    int WriteRuntimeTypeDescriptorsFormals(List<TypeParameter> typeParams, bool useAllTypeArgs, ConcreteSyntaxTree wr, string prefix = "") {
      Contract.Requires(typeParams != null);
      Contract.Requires(wr != null);

      int c = 0;
      foreach (var tp in typeParams) {
        if (useAllTypeArgs || NeedsTypeDescriptor(tp)) {
          wr.Write($"{prefix}rtd$_{tp.GetCompileName(Options)}");
          prefix = ", ";
          c++;
        }
      }
      return c;
    }

    protected override void TypeArgDescriptorUse(bool isStatic, bool lookasideBody, TopLevelDeclWithMembers cl, out bool needsTypeParameter, out bool needsTypeDescriptor) {
      if (cl is DatatypeDecl or NewtypeDecl) {
        needsTypeParameter = false;
        needsTypeDescriptor = true;
      } else if (cl is TraitDecl) {
        needsTypeParameter = false;
        needsTypeDescriptor = isStatic || lookasideBody;
      } else {
        Contract.Assert(cl is ClassDecl);
        needsTypeParameter = false;
        needsTypeDescriptor = isStatic;
      }
    }

    protected override bool KeepsConstantDefaults => true;

    protected override string ConstantDefaultOnce(TopLevelDeclWithMembers enclosingType, Type type, string key, string value, ConcreteSyntaxTree wr, IOrigin tok) {
      return $"_dafny.ConstantDefault({key}, () => {value})";
    }

    protected override string WithTypeKey(string descriptor, string key) => $"_dafny.WithTypeKey({descriptor}, {key})";
    protected override string TypeKeyOfDescriptor(string descriptor) => $"_dafny.TypeKey({descriptor})";

    protected override string TypeDescriptorWithoutKey(Type type, ConcreteSyntaxTree wr, IOrigin tok) {
      Contract.Requires(type != null);
      Contract.Requires(tok != null);
      Contract.Requires(wr != null);

      var xType = DatatypeWrapperEraser.SimplifyTypeAndTrimSubsetTypes(Options, type);
      if (xType is BoolType) {
        return "_dafny.Rtd_bool";
      } else if (xType is CharType) {
        return UnicodeCharEnabled ? "_dafny.Rtd_codepoint" : "_dafny.Rtd_char";
      } else if (xType is IntType) {
        return "_dafny.Rtd_int";
      } else if (xType is BigOrdinalType) {
        return "_dafny.BigOrdinal";
      } else if (xType is RealType) {
        return "_dafny.BigRational";
      } else if (xType is BitvectorType) {
        var t = (BitvectorType)xType;
        if (t.NativeType != null) {
          return "_dafny.Rtd_number";
        } else {
          return "_dafny.Rtd_int";
        }
      } else if (xType is SetType) {
        return DafnySetClass;
      } else if (xType is MultiSetType) {
        return DafnyMultiSetClass;
      } else if (xType is SeqType) {
        return DafnySeqClass;
      } else if (xType is MapType) {
        return DafnyMapClass;
      } else if (xType is UserDefinedType { ResolvedClass: SubsetTypeDecl } arrow && ArrowType.IsTotalArrowTypeName(arrow.Name)) {
        // the default is a function that returns the default of the result type
        return $"_dafny.Rtd_function({TypeDescriptor(arrow.TypeArgs.Last(), wr, tok)})";
      } else if (xType.IsBuiltinArrowType) {
        return "_dafny.Rtd_ref";  // null suffices as a default value, since the function will never be called
      } else if (xType is UserDefinedType) {
        var udt = (UserDefinedType)xType;
        if (udt.ResolvedClass is TypeParameter tp) {
          // A JavaScript function that is nested in a member has its own "this". The initial value of a field, however, is
          // computed in the constructor of the class, which does not declare "_this".
          var isInitialValue = enclosingDeclaration is Field and not ConstantField { Rhs: not null };
          var receiver = !TypeDescriptorIsInReceiver(tp) ? "" : isInitialValue ? "this." : "_this.";
          return string.Format($"{receiver}rtd$_{tp.GetCompileName(Options)}");
        }
        var cl = udt.ResolvedClass;
        Contract.Assert(cl != null);
        if (cl is ClassLikeDecl) {
          return "_dafny.Rtd_ref";
        } else if (cl is DatatypeDecl) {
          var dt = (DatatypeDecl)cl;
          var w = new ConcreteSyntaxTree();
          w.Write("{0}.{1}(", dt is TupleTypeDecl ? "_dafny.Tuple" : FullTypeName(udt), RtdName(dt));
          EmitTypeDescriptorsActuals(UsedTypeParameters(dt, udt.TypeArgs, true), udt.Origin, w, true);
          w.Write(")");
          return w.ToString();
        } else if (cl is NonNullTypeDecl { Class: ArrayClassDecl arrayClass }) {
          // the default is an empty array
          return arrayClass.Dims == 1
            ? "_dafny.Rtd_array"
            : $"(class {{ static get Default() {{ return {TypeInitializationValue(xType, wr, tok, false, true)}; }} }})";
        } else if (xType.IsNonNullRefType) {
          // what we emit here will only be used to construct a dummy value that programmer-supplied code will overwrite later
          return "_dafny.Rtd_ref/*not used*/";
        } else {
          Contract.Assert(cl is NewtypeDecl || cl is SubsetTypeDecl);
          var name = TypeName_UDT(FullTypeName(udt), udt, wr, udt.Origin);
          if (cl is SubsetTypeDecl subsetType && DefaultHasTypeDescriptors(subsetType)) {
            return $"{name}.Rtd({DefaultTypeDescriptorArguments(udt, wr, tok)})";
          }
          if (cl is NewtypeDecl && Options.Get(CommonOptionBag.ExtendedNewtypeBases) && cl.TypeArgs.Count != 0) {
            var arguments = TypeArgumentInstantiation.ListFromClass(cl, udt.TypeArgs)
              .Where(ta => NeedsTypeDescriptor(ta.Formal)).Comma(ta => TypeDescriptorForFormal(ta.Formal, ta.Actual, wr, tok));
            return $"{name}.{RtdName(cl)}({arguments})";
          }
          if (cl is NewtypeDecl newtype && NewtypeDefaultName(newtype) is var defaultName && defaultName != "Default") {
            // The class is not a type descriptor, since its member "Default" is one in the program
            return $"(class {{ static get Default() {{ return {name}.{defaultName}; }} }})";
          }
          return name;
        }
      } else {
        Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected type
      }
    }

    protected ConcreteSyntaxTree/*?*/ CreateGetter(string name, Type resultType, IOrigin tok, bool isStatic, bool createBody, ConcreteSyntaxTree wr) {
      if (createBody) {
        wr.Write("{0}get {1}()", isStatic ? "static " : "", name);
        var w = wr.NewBlock("", ";");
        if (!isStatic) {
          w.WriteLine("let _this = this;");
        }
        return w;
      } else {
        return null;
      }
    }

    protected ConcreteSyntaxTree/*?*/ CreateGetterSetter(string name, Type resultType, IOrigin tok, bool createBody, out ConcreteSyntaxTree setterWriter, ConcreteSyntaxTree wr) {
      if (createBody) {
        wr.Write($"get {name}()");
        var wGet = wr.NewBlock("", ";");
        wGet.WriteLine("let _this = this;");

        wr.Write($"set {name}(value)");
        var wSet = wr.NewBlock("", ";");
        wSet.WriteLine("let _this = this;");

        setterWriter = wSet;
        return wGet;
      } else {
        setterWriter = null;
        return null;
      }
    }

    protected override ConcreteSyntaxTree EmitTailCallStructure(MemberDecl member, ConcreteSyntaxTree wr) {
      var block = wr.NewBlock("TAIL_CALL_START: while (true)");
      if (member is Method m) {
        var beforeReturnBlock = block.Fork(0);
        EmitReturn(m.Outs, block);
        return beforeReturnBlock;
      }
      return block;
    }

    protected override void EmitJumpToTailCallStart(ConcreteSyntaxTree wr) {
      wr.WriteLine("continue TAIL_CALL_START;");
    }

    private string CharFromNumberMethodName() {
      return UnicodeCharEnabled ? "new _dafny.CodePoint" : "String.fromCharCode";
    }

    internal override string TypeName(Type type, ConcreteSyntaxTree wr, IOrigin tok, MemberDecl /*?*/ member = null) {
      Contract.Ensures(Contract.Result<string>() != null);
      Contract.Assume(type != null);  // precondition; this ought to be declared as a Requires in the superclass

      var xType = DatatypeWrapperEraser.SimplifyType(Options, type);
      if (xType is BoolType) {
        return "bool";
      } else if (xType is CharType) {
        return "char";
      } else if (xType is IntType or BigOrdinalType) {
        return "BigNumber";
      } else if (xType is RealType) {
        return "Dafny.BigRational";
      } else if (xType is BitvectorType) {
        var t = (BitvectorType)xType;
        return t.NativeType != null ? GetNativeTypeName(t.NativeType) : "BigNumber";
      } else if (xType.AsNewtype != null && member == null) {  // when member is given, use UserDefinedType case below
        var newtypeDecl = xType.AsNewtype;
        if (newtypeDecl.NativeType is { } nativeType) {
          return GetNativeTypeName(nativeType);
        }
        return TypeName(newtypeDecl.ConcreteBaseType(xType.TypeArgs), wr, tok);
      } else if (xType.IsObjectQ) {
        return "object";
      } else if (xType.IsArrayType) {
        return "Array";
      } else if (xType is UserDefinedType udt) {
        var s = FullTypeName(udt, member);
        return TypeName_UDT(s, udt, wr, udt.Origin);
      } else if (xType is SetType) {
        Type argType = ((SetType)xType).Arg;
        return DafnySetClass;
      } else if (xType is SeqType) {
        Type argType = ((SeqType)xType).Arg;
        return DafnySeqClass;
      } else if (xType is MultiSetType) {
        Type argType = ((MultiSetType)xType).Arg;
        return DafnyMultiSetClass;
      } else if (xType is MapType) {
        return DafnyMapClass;
      } else {
        Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected type
      }
    }

    protected override string TypeInitializationValue(Type type, ConcreteSyntaxTree wr, IOrigin tok, bool usePlaceboValue, bool constructTypeParameterDefaultsFromTypeDescriptors) {
      if (usePlaceboValue) {
        return "undefined";
      }

      var xType = type.NormalizeExpandKeepConstraints();

      if (xType is BoolType) {
        return "false";
      } else if (xType is CharType) {
        return $"{CharFromNumberMethodName()}({CharType.DefaultValueAsString}.codePointAt(0))";
      } else if (xType is IntType or BigOrdinalType) {
        return IntegerLiteral(0);
      } else if (xType is RealType) {
        return "_dafny.BigRational.ZERO";
      } else if (xType is BitvectorType) {
        var t = (BitvectorType)xType;
        return t.NativeType != null ? "0" : IntegerLiteral(0);
      } else if (xType is SetType) {
        return $"{DafnySetClass}.Empty";
      } else if (xType is MultiSetType) {
        return $"{DafnyMultiSetClass}.Empty";
      } else if (xType is SeqType seq) {
        if (seq.Arg.IsCharType) {
          if (UnicodeCharEnabled) {
            return "_dafny.Seq.UnicodeFromString(\"\")";
          } else {
            return "\"\"";
          }
        }
        return $"{DafnySeqClass}.of()";
      } else if (xType is MapType) {
        return $"{DafnyMapClass}.Empty";
      }

      var udt = (UserDefinedType)xType;
      var cl = udt.ResolvedClass;
      Contract.Assert(cl != null);
      if (cl is TypeParameter) {
        if (constructTypeParameterDefaultsFromTypeDescriptors) {
          return string.Format("{0}.Default", TypeDescriptor(udt, wr, udt.Origin));
        } else {
          return FormatDefaultTypeParameterValue((TypeParameter)udt.ResolvedClass);
        }
      } else if (cl is AbstractTypeDecl opaque) {
        return FormatDefaultTypeParameterValue(opaque);
      } else if (cl is NewtypeDecl) {
        var td = (NewtypeDecl)cl;
        if (td.WitnessKind == SubsetTypeDecl.WKind.Compiled) {
          var witness = TypeName_UDT(FullTypeName(udt), udt, wr, udt.Origin) + "." + WitnessName(td);
          return Options.Get(CommonOptionBag.ExtendedNewtypeBases) && td.TypeArgs.Count != 0
            ? $"{witness}({TypeArgumentInstantiation.ListFromClass(td, udt.TypeArgs).Where(ta => NeedsTypeDescriptor(ta.Formal)).Comma(ta => TypeDescriptorForFormal(ta.Formal, ta.Actual, wr, tok))})"
            : witness;
        } else {
          return WitnessLessInitializationValue(udt, wr, tok, usePlaceboValue, constructTypeParameterDefaultsFromTypeDescriptors);
        }
      } else if (cl is SubsetTypeDecl) {
        var td = (SubsetTypeDecl)cl;
        if (td.WitnessKind == SubsetTypeDecl.WKind.Compiled) {
          return TypeName_UDT(FullTypeName(udt), udt, wr, udt.Origin) + ".Default" +
                 (DefaultHasTypeDescriptors(td) ? $"({DefaultTypeDescriptorArguments(udt, wr, tok)})" : "");
        } else if (td.WitnessKind == SubsetTypeDecl.WKind.Special) {
          // WKind.Special is only used with -->, ->, and non-null types:
          Contract.Assert(ArrowType.IsPartialArrowTypeName(td.Name) || ArrowType.IsTotalArrowTypeName(td.Name) || td is NonNullTypeDecl);
          if (ArrowType.IsPartialArrowTypeName(td.Name)) {
            return "null";
          } else if (ArrowType.IsTotalArrowTypeName(td.Name)) {
            var rangeDefaultValue = TypeInitializationValue(udt.TypeArgs.Last(), wr, tok, usePlaceboValue, constructTypeParameterDefaultsFromTypeDescriptors);
            // Return a function that ignores its arguments and returns rangeDefaultValue. Evaluate that value once, outside
            // the function, because it can allocate and a function gives equal results for equal arguments. It can also
            // mention "this", which means something else inside the function.
            return $"((_result) => function () {{ return _result; }})({rangeDefaultValue})";
          } else if (((NonNullTypeDecl)td).Class is ArrayClassDecl) {
            // non-null array type; we know how to initialize them
            var arrayClass = (ArrayClassDecl)((NonNullTypeDecl)td).Class;
            if (arrayClass.Dims == 1) {
              return "[]";
            } else {
              return string.Format("_dafny.newArray(undefined, {0})", Util.Comma(arrayClass.Dims, _ => "_dafny.ZERO"));
            }
          } else {
            // non-null (non-array) type
            // even though the type doesn't necessarily have a known initializer, it could be that the the compiler needs to
            // lay down some bits to please the C#'s compiler's different definite-assignment rules.
            return "null";
          }
        } else {
          return WitnessLessInitializationValue(udt, wr, tok, usePlaceboValue, constructTypeParameterDefaultsFromTypeDescriptors);
        }
      } else if (cl is ClassLikeDecl or ArrowTypeDecl) {
        return "null";
      } else if (cl is DatatypeDecl) {
        var dt = (DatatypeDecl)cl;
        var s = dt is TupleTypeDecl ? "_dafny.Tuple" : FullTypeName(udt);
        var relevantTypeArgs = UsedTypeParameters(dt, udt.TypeArgs).ConvertAll(ta => ta.Actual);

        var wTypeDescriptors = new ConcreteSyntaxTree();
        EmitTypeDescriptorsActuals(TypeArgumentInstantiation.ListFromClass(dt, udt.TypeArgs), tok, wTypeDescriptors);
        var typeDescriptors = wTypeDescriptors.ToString();

        var sep = typeDescriptors.Length != 0 && relevantTypeArgs.Count != 0 ? ", " : "";
        var arguments = relevantTypeArgs.Comma(arg => DefaultValue(arg, wr, tok, constructTypeParameterDefaultsFromTypeDescriptors));
        return string.Format($"{s}.{DefaultMethodName(dt)}({typeDescriptors}{sep}{arguments})");
      } else {
        Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected type
      }

    }

    protected override string TypeName_UDT(string fullCompileName, List<TypeParameter.TPVariance> variance, List<Type> typeArgs,
      ConcreteSyntaxTree wr, IOrigin tok, bool omitTypeArguments) {
      Contract.Assume(fullCompileName != null);  // precondition; this ought to be declared as a Requires in the superclass
      Contract.Assume(typeArgs != null);  // precondition; this ought to be declared as a Requires in the superclass
      string s = IdProtect(fullCompileName);
      return s;
    }

    internal override string TypeName_Companion(Type type, ConcreteSyntaxTree wr, IOrigin tok, MemberDecl/*?*/ member) {
      // Trait constants can name a native owner distinct from their companion.
      // Both property reads and generic descriptor calls select it here.
      if (TryGetGroupTraitFieldOwner(member, out var traitQualifier)) {
        return traitQualifier;
      }
      if (member is Field { IsStatic: true } && IsRecursiveGroupContext(member.EnclosingClass.EnclosingModuleDefinition) &&
          member.IsExtern(Options, out var qualifier, out _) && qualifier != null) {
        // An explicit field owner is independent of the enclosing generated class,
        // including a concrete refinement's wrapper. Keep the usual member name
        // and descriptor arguments at the selection site.
        return qualifier;
      }
      // Many (that is, more so than in C# or Java) companion classes in JavaScript are just the same as the type
      type = UserDefinedType.UpcastToMemberEnclosingType(type, member);
      if (type.NormalizeExpandKeepConstraints() is UserDefinedType udt) {
        if ((udt.ResolvedClass is DatatypeDecl dt && DatatypeWrapperEraser.IsErasableDatatypeWrapper(Options, dt, out _)) ||
            udt.ResolvedClass is SubsetTypeDecl or NewtypeDecl) {
          var s = FullTypeName(udt, member);
          return TypeName_UDT(s, udt, wr, udt.Origin);
        }
      }

      return TypeName(type, wr, tok, member);
    }

    // ----- Declarations -------------------------------------------------------------

    protected void DeclareField(string name, bool isStatic, bool isConst, Type type, IOrigin tok, string rhs, ConcreteSyntaxTree wr) {
      if (isStatic) {
        var w = wr.NewNamedBlock("static get {0}()", name);
        EmitReturnExpr(rhs, w);
      } else {
        wr.WriteLine("this.{0} = {1};", name, rhs);
      }
    }

    protected override bool DeclareFormal(string prefix, string name, Type type, IOrigin tok, bool isInParam, ConcreteSyntaxTree wr) {
      name = LocalName(name);
      if (isInParam) {
        wr.Write("{0}{1}", prefix, name);
        return true;
      } else {
        return false;
      }
    }

    protected override void DeclareLocalVar(string name, Type/*?*/ type, IOrigin/*?*/ tok, bool leaveRoomForRhs, string/*?*/ rhs, ConcreteSyntaxTree wr) {
      wr.Write("let {0}", name);
      if (leaveRoomForRhs) {
        Contract.Assert(rhs == null);  // follows from precondition
      } else if (rhs != null) {
        wr.WriteLine(" = {0};", rhs);
      } else {
        wr.WriteLine(";");
      }
    }

    protected override ConcreteSyntaxTree DeclareLocalVar(string name, Type/*?*/ type, IOrigin/*?*/ tok, ConcreteSyntaxTree wr) {
      wr.Write("let {0} = ", name);
      var w = wr.Fork();
      wr.WriteLine(";");
      return w;
    }

    protected override bool UseReturnStyleOuts(MethodOrConstructor m, int nonGhostOutCount) => true;

    protected override void DeclareOutCollector(string collectorVarName, ConcreteSyntaxTree wr) {
      wr.Write("let {0} = ", collectorVarName);
    }

    protected override void DeclareLocalOutVar(string name, Type type, IOrigin tok, string rhs, bool useReturnStyleOuts, ConcreteSyntaxTree wr) {
      DeclareLocalVar(name, type, tok, false, rhs, wr);
    }

    protected override void EmitOutParameterSplits(string outCollector, List<string> actualOutParamNames, ConcreteSyntaxTree wr) {
      if (actualOutParamNames.Count == 1) {
        EmitAssignment(actualOutParamNames[0], null, outCollector, null, wr);
      } else {
        for (var i = 0; i < actualOutParamNames.Count; i++) {
          wr.WriteLine("{0} = {1}[{2}];", actualOutParamNames[i], outCollector, i);
        }
      }
    }

    protected override void EmitActualTypeArgs(List<Type> typeArgs, IOrigin tok, ConcreteSyntaxTree wr) {
      // emit nothing
    }

    // ----- Statements -------------------------------------------------------------

    protected override void EmitPrintStmt(ConcreteSyntaxTree wr, Expression arg) {
      bool isString = DatatypeWrapperEraser.SimplifyTypeAndTrimNewtypes(Options, arg.Type).IsStringType;
      bool isStringLiteral = arg is StringLiteralExpr;
      bool isGeneric = arg.Type.NormalizeToAncestorType().AsSeqType is { Arg.IsTypeParameter: true };
      var wStmts = wr.Fork();
      if (isStringLiteral && !UnicodeCharEnabled) {
        // process.stdout.write(_dafny.toString(x));
        wr.Write("process.stdout.write(_dafny.toString(");
        wr.Append(Expr(arg, false, wStmts));
        wr.WriteLine("));");
      } else if (isString) {
        if (UnicodeCharEnabled) {
          wr.Write($"process.stdout.write(");
          TrParenExpr(arg, wr, false, wStmts);
          wr.WriteLine(".toVerbatimString(false));");
        } else {
          wr.Write($"process.stdout.write(_dafny.toString({DafnySeqClass}.JoinIfPossible(");
          wr.Append(Expr(arg, false, wStmts));
          wr.WriteLine(")));");
        }
      } else if (isGeneric && !UnicodeCharEnabled) {
        // process.stdout.write(_dafny.toString(_dafny.Seq.JoinIfChars(x)));
        wr.Write($"process.stdout.write(_dafny.toString({DafnySeqClass}.JoinIfChars(");
        wr.Append(Expr(arg, false, wStmts));
        wr.WriteLine(")));");
      } else { // !isString && !isGeneric
        // process.stdout.write(_dafny.toString(x));
        wr.Write("process.stdout.write(_dafny.toString(");
        wr.Append(Expr(arg, false, wStmts));
        wr.WriteLine("));");
      }
    }

    protected override void EmitReturn(List<Formal> outParams, ConcreteSyntaxTree wr) {
      outParams = outParams.Where(f => !f.IsGhost).ToList();
      if (outParams.Count == 0) {
        wr.WriteLine("return;");
      } else if (outParams.Count == 1) {
        wr.WriteLine("return {0};", IdName(outParams[0]));
      } else {
        wr.WriteLine("return [{0}];", Util.Comma(outParams, IdName));
      }
    }

    protected override ConcreteSyntaxTree CreateLabeledCode(string label, bool createContinueLabel, ConcreteSyntaxTree wr) {
      var prefix = createContinueLabel ? "C" : "L";
      return wr.NewNamedBlock($"{prefix}{label}:");
    }

    protected override void EmitBreak(string/*?*/ label, ConcreteSyntaxTree wr) {
      if (label == null) {
        wr.WriteLine("break;");
      } else {
        wr.WriteLine("break L{0};", label);
      }
    }

    protected override void EmitContinue(string label, ConcreteSyntaxTree wr) {
      wr.WriteLine("break C{0};", label);
    }

    protected override void EmitYield(ConcreteSyntaxTree wr) {
      wr.WriteLine("yield null;");
    }

    protected override void EmitAbsurd(string/*?*/ message, ConcreteSyntaxTree wr) {
      if (message == null) {
        message = "unexpected control point";
      }
      wr.WriteLine("throw new Error(\"{0}\");", message);
    }

    protected override void EmitHalt(IOrigin tok, Expression/*?*/ messageExpr, ConcreteSyntaxTree wr) {
      var wStmts = wr.Fork();
      wr.Write("throw new _dafny.HaltException(");
      if (tok != null) {
        wr.Write("\"" + tok.OriginToString(Options) + ": \" + ");
      }

      TrParenExpr(messageExpr, wr, false, wStmts);
      if (UnicodeCharEnabled && messageExpr.Type.IsStringType) {
        wr.Write(".toVerbatimString(false)");
      }
      wr.WriteLine(");");
    }

    protected override ConcreteSyntaxTree EmitForStmt(IOrigin tok, IVariable loopIndex, bool goingUp,
      string/*?*/ endVarName,
      List<Statement> body, List<Label> labels, ConcreteSyntaxTree wr) {

      var nativeType = AsNativeType(loopIndex.Type);

      wr.Write($"for (let {loopIndex.GetOrCreateCompileName(currentIdGenerator)} = ");
      var startWr = wr.Fork();
      wr.Write($"; ");

      ConcreteSyntaxTree bodyWr;
      if (goingUp) {
        if (endVarName == null) {
          wr.Write("true");
        } else if (nativeType == null) {
          wr.Write($"{loopIndex.GetOrCreateCompileName(currentIdGenerator)}.isLessThan({endVarName})");
        } else {
          wr.Write($"{loopIndex.GetOrCreateCompileName(currentIdGenerator)} < {endVarName}");
        }
        if (nativeType == null) {
          bodyWr = wr.NewBlock($"; {loopIndex.GetOrCreateCompileName(currentIdGenerator)} = {loopIndex.GetOrCreateCompileName(currentIdGenerator)}.plus(_dafny.ONE))");
        } else {
          bodyWr = wr.NewBlock($"; {loopIndex.GetOrCreateCompileName(currentIdGenerator)}++)");
        }
      } else {
        if (endVarName == null) {
          wr.Write("true");
        } else if (nativeType == null) {
          wr.Write($"{endVarName}.isLessThan({loopIndex.GetOrCreateCompileName(currentIdGenerator)})");
        } else {
          wr.Write($"{endVarName} < {loopIndex.GetOrCreateCompileName(currentIdGenerator)}");
        }
        bodyWr = wr.NewBlock($"; )");
        if (nativeType == null) {
          bodyWr.WriteLine($"{loopIndex.GetOrCreateCompileName(currentIdGenerator)} = {loopIndex.GetOrCreateCompileName(currentIdGenerator)}.minus(_dafny.ONE);");
        } else {
          bodyWr.WriteLine($"{loopIndex.GetOrCreateCompileName(currentIdGenerator)}--;");
        }
      }
      bodyWr = EmitContinueLabel(labels, bodyWr);
      TrStmtList(body, bodyWr);

      return startWr;
    }

    protected override ConcreteSyntaxTree CreateForLoop(string indexVar, Action<ConcreteSyntaxTree> boundAction, ConcreteSyntaxTree wr, string start = null) {
      start = start ?? "0";
      var boundWriter = new ConcreteSyntaxTree();
      boundAction(boundWriter);
      var bound = boundWriter.ToString();
      return wr.NewNamedBlock("for (let {0} = {2}; {0} < {1}; {0}++)", indexVar, bound, start);
    }

    protected override ConcreteSyntaxTree CreateDoublingForLoop(string indexVar, int start, ConcreteSyntaxTree wr) {
      return wr.NewNamedBlock("for (let {0} = new BigNumber({1}); ; {0} = {0}.multipliedBy(2))", indexVar, start);
    }

    protected override void EmitIncrementVar(string varName, ConcreteSyntaxTree wr) {
      wr.WriteLine("{0} = {0}.plus(1);", varName);
    }

    protected override void EmitDecrementVar(string varName, ConcreteSyntaxTree wr) {
      wr.WriteLine("{0} = {0}.minus(1);", varName);
    }

    protected override string GetQuantifierName(string bvType) {
      return string.Format("_dafny.Quantifier");
    }

    protected override ConcreteSyntaxTree CreateForeachLoop(string tmpVarName, Type collectionElementType, IOrigin tok,
      out ConcreteSyntaxTree collectionWriter, ConcreteSyntaxTree wr) {
      wr.Write("for (const {0} of ", tmpVarName);
      collectionWriter = wr.Fork();
      var wwr = wr.NewBlock(")");
      return wwr;
    }

    protected override void EmitDowncastVariableAssignment(string boundVarName, Type boundVarType, string tmpVarName,
      Type sourceType, bool introduceBoundVar, IOrigin tok, ConcreteSyntaxTree wr) {
      wr.WriteLine("{0}{1} = {2};", introduceBoundVar ? "let " : "", boundVarName, tmpVarName);
    }

    [CanBeNull]
    protected override Action<ConcreteSyntaxTree> GetSubtypeCondition(string tmpVarName, Type boundVarType, IOrigin tok, ConcreteSyntaxTree preconditions) {
      string typeTest;
      if (boundVarType.IsRefType) {
        // The constraints of a subset type are tested separately
        boundVarType = boundVarType.AsNonNullRefType ?? boundVarType.NormalizeExpand();
        if (boundVarType.IsObject || boundVarType.IsObjectQ) {
          typeTest = "true";
        } else if (boundVarType.IsTraitType) {
          typeTest = $"_dafny.InstanceOfTrait({tmpVarName}, {TypeName(boundVarType, preconditions, tok)})";
        } else {
          typeTest = $"{tmpVarName} instanceof {TypeName(boundVarType, preconditions, tok)}";
        }

        if (boundVarType.IsNonNullRefType) {
          typeTest = $"{tmpVarName} !== null && " + typeTest;
        } else {
          typeTest = $"{tmpVarName} === null || " + typeTest;
        }
      } else {
        typeTest = "true";
      }

      typeTest = typeTest == "true" ? null : typeTest;
      return typeTest == null ? null : wr => wr.Write(typeTest);
    }

    protected override ConcreteSyntaxTree CreateForeachIngredientLoop(string boundVarName, int L, string tupleTypeArgs, out ConcreteSyntaxTree collectionWriter, ConcreteSyntaxTree wr) {
      wr.Write("for (const {0} of ", boundVarName);
      collectionWriter = wr.Fork();
      return wr.NewBlock(")");
    }

    // ----- Expressions -------------------------------------------------------------

    protected override void EmitNew(Type type, IOrigin tok, CallStmt initCall /*?*/, ConcreteSyntaxTree wr,
      ConcreteSyntaxTree wStmts) {
      var cl = ((UserDefinedType)type.NormalizeExpand()).ResolvedClass;
      if (cl.Name == "object") {
        wr.Write("_dafny.NewObject()");
      } else {
        wr.Write("new {0}(", TypeName(type, wr, tok));
        var sep = "";
        EmitTypeDescriptorsActuals(TypeArgumentInstantiation.ListFromClass(cl, type.TypeArgs), tok, wr, ref sep);
        if (IsRecursiveGroupContext(cl.EnclosingModuleDefinition) &&
            initCall?.Method is Constructor constructor && IsExternallyImported(constructor)) {
          // Fully imported classes use the native constructor. Preserve the
          // descriptor prefix, erase ghost arguments, and evaluate actuals once.
          wr.Write(ConstructorArguments(initCall, wStmts, constructor, sep));
        }
        wr.Write(")");
      }
    }

    protected override void EmitNewArray(Type elementType, IOrigin tok, List<string> dimensions,
        bool mustInitialize, [CanBeNull] string exampleElement, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var initValue = mustInitialize ? DefaultValue(elementType, wr, tok, true) : null;
      if (dimensions.Count == 1) {
        // handle the common case of 1-dimensional arrays separately
        wr.Write($"Array(({dimensions[0]}).toNumber())");
        if (initValue != null) {
          wr.Write(".fill({0})", initValue);
        }
      } else {
        // the general case
        wr.Write("_dafny.newArray({0}, {1})", initValue ?? "undefined", dimensions.Comma(s => s));
      }
    }

    protected string TranslateEscapes(string s) {
      s = Util.ReplaceNullEscapesWithCharacterEscapes(s);

      s = Util.UnicodeEscapesToLowercase(s);

      return s;
    }

    protected override void EmitLiteralExpr(ConcreteSyntaxTree wr, LiteralExpr e) {
      if (e is StaticReceiverExpr) {
        wr.Write(TypeName(e.Type, wr, e.Origin));
      } else if (e.Value == null) {
        wr.Write("null");
      } else if (e.Value is bool) {
        wr.Write((bool)e.Value ? "true" : "false");
      } else if (e is CharLiteralExpr) {
        var escaped = TranslateEscapes((string)e.Value);
        if (UnicodeCharEnabled) {
          wr.Write($"new _dafny.CodePoint('{escaped}'.codePointAt(0))");
        } else {
          wr.Write($"'{escaped}'");
        }
      } else if (e is StringLiteralExpr) {
        var str = (StringLiteralExpr)e;
        if (UnicodeCharEnabled) {
          wr.Write($"_dafny.Seq.UnicodeFromString(");
          TrStringLiteral(str, wr);
          wr.Write(")");
        } else {
          TrStringLiteral(str, wr);
        }
      } else if (AsNativeType(e.Type) != null) {
        wr.Write(e.Value.ToString());
      } else if (e.Value is BigInteger) {
        var i = (BigInteger)e.Value;
        wr.Write(IntegerLiteral(i));
      } else if (e.Value is BaseTypes.BigDec) {
        var n = (BaseTypes.BigDec)e.Value;
        if (0 <= n.Exponent) {
          wr.Write("new _dafny.BigRational(new BigNumber(\"{0}", n.Mantissa);
          for (int i = 0; i < n.Exponent; i++) {
            wr.Write("0");
          }
          wr.Write("\"))");
        } else {
          wr.Write($"new _dafny.BigRational({IntegerLiteral(n.Mantissa)}, new BigNumber(\"1");
          for (int i = n.Exponent; i < 0; i++) {
            wr.Write("0");
          }
          wr.Write("\"))");
        }
      } else {
        Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected literal
      }
    }
    string IntegerLiteral(BigInteger i) {
      if (i.IsZero) {
        return "_dafny.ZERO";
      } else if (i.IsOne) {
        return "_dafny.ONE";
      } else if (-0x20_0000_0000_0000L < i && i < 0x20_0000_0000_0000L) {  // 53 bits, plus sign
        return $"new BigNumber({i})";
      } else {
        return $"new BigNumber(\"{i}\")";
      }
    }

    protected override void EmitStringLiteral(string str, bool isVerbatim, ConcreteSyntaxTree wr) {
      var n = str.Length;
      if (!isVerbatim) {
        wr.Write($"\"{TranslateEscapes(str)}\"");
      } else {
        wr.Write("\"");
        for (var i = 0; i < n; i++) {
          if (str[i] == '\"' && i + 1 < n && str[i + 1] == '\"') {
            wr.Write("\\\"");
            i++;
          } else if (str[i] == '\\') {
            wr.Write("\\\\");
          } else if (str[i] == '\n') {
            wr.Write("\\n");
          } else if (str[i] == '\r') {
            wr.Write("\\r");
          } else {
            wr.Write(str[i]);
          }
        }
        wr.Write("\"");
      }
    }

    protected override ConcreteSyntaxTree EmitBitvectorTruncation(BitvectorType bvType, [CanBeNull] NativeType nativeType,
      bool surroundByUnchecked, ConcreteSyntaxTree wr) {

      Contract.Assert(nativeType == null || bvType.Width == 0); // JavaScript only supports "number" as a native type, and it is used just for bv0

      if (bvType.Width == 0) {
        return wr;
      }
      wr.Write("(");
      var middle = wr.Fork();
      wr.Write(").mod(new BigNumber(2).exponentiatedBy({0}))", bvType.Width);
      return middle;
    }

    protected override void EmitRotate(Expression e0, Expression e1, bool isRotateLeft, ConcreteSyntaxTree wr,
        bool inLetExprBody, ConcreteSyntaxTree wStmts, FCE_Arg_Translator tr) {
      bool needsCast = false;
      var nativeType = AsNativeType(e0.Type);
      if (nativeType != null) {
        GetNativeInfo(nativeType.Sel, out _, out _, out needsCast);
      }

      var bv = e0.Type.NormalizeToAncestorType().AsBitVectorType;
      if (bv.Width == 0) {
        tr(e0, wr, inLetExprBody, wStmts);
      } else {
        wr.Write("_dafny.{0}(", isRotateLeft ? "RotateLeft" : "RotateRight");
        tr(e0, wr, inLetExprBody, wStmts);
        wr.Write(", (");
        tr(e1, wr, inLetExprBody, wStmts);
        wr.Write(").toNumber(), {0})", bv.Width);
        if (needsCast) {
          wr.Write(".toNumber()");
        }
      }
    }

    protected override void EmitEmptyTupleList(string tupleTypeArgs, ConcreteSyntaxTree wr) {
      wr.Write("[]", tupleTypeArgs);
    }

    protected override ConcreteSyntaxTree EmitAddTupleToList(string ingredients, string tupleTypeArgs, ConcreteSyntaxTree wr) {
      wr.Write("{0}.push(_dafny.Tuple.of(", ingredients, tupleTypeArgs);
      var wrTuple = wr.Fork();
      wr.WriteLine("));");
      return wrTuple;
    }

    protected override void EmitTupleSelect(string prefix, int i, ConcreteSyntaxTree wr) {
      wr.Write("{0}[{1}]", prefix, i);
    }

    protected override string IdProtect(string name) {
      return PublicIdProtect(name);
    }
    public override string PublicIdProtect(string name) {
      Contract.Requires(name != null);
      switch (name) {
        case "arguments":
        case "await":
        case "boolean":
        case "byte":
        case "catch":
        case "continue":
        case "debugger":
        case "default":
        case "delete":
        case "do":
        case "double":
        case "enum":
        case "eval":
        case "final":
        case "finally":
        case "float":
        case "for":
        case "goto":
        case "implements":
        case "instanceof":
        case "interface":
        case "let":
        case "long":
        case "native":
        case "package":
        case "private":
        case "public":
        case "short":
        case "super":
        case "switch":
        case "synchronized":
        case "throw":
        case "throws":
        case "transient":
        case "try":
        case "typeof":
        case "void":
        case "volatile":
        case "with":
        case "toString":
        case "equals":
          return "_$$_" + name;
        default:
          return name;
      }
    }

    protected override string FullTypeName(UserDefinedType udt, MemberDecl/*?*/ member = null) {
      Contract.Assume(udt != null);  // precondition; this ought to be declared as a Requires in the superclass
      if (udt is ArrowType) {
        return ArrowType.Arrow_FullCompileName;
      }
      var cl = udt.ResolvedClass;
      if (HasQualifiedForeignOwner(cl)) {
        return FullDeclarationName(cl);
      }
      if (cl is TypeParameter) {
        return IdProtect(udt.GetCompileName(Options));
      } else if (cl is DefaultClassDecl && Attributes.Contains(cl.EnclosingModuleDefinition.Attributes, "extern") &&
                 member != null && Attributes.Contains(member.Attributes, "extern")) {
        // omit the default class name ("_default") in extern modules, when the class is used to qualify an extern member
        Contract.Assert(!cl.EnclosingModuleDefinition.TryToAvoidName); // default module is not marked ":extern"
        return IdProtect(cl.EnclosingModuleDefinition.GetCompileName(Options));
      } else {
        return cl.EnclosingModuleDefinition.RecursiveGroup == null
          ? ModuleName(cl.EnclosingModuleDefinition) + "." + IdProtect(cl.GetCompileName(Options))
          : FullDeclarationName(cl);
      }
    }

    protected override void EmitThis(ConcreteSyntaxTree wr, bool callToInheritedMember) {
      wr.Write("_this");
    }

    protected override ConcreteSyntaxTree EmitCast(ICanRender toType, ConcreteSyntaxTree wr) {
      return wr;
    }

    protected override void EmitDatatypeValue(DatatypeValue dtv, string typeDescriptorArguments, string arguments, ConcreteSyntaxTree wr) {
      var dt = dtv.Ctor.EnclosingDatatype;
      EmitDatatypeValue(dt, dtv.Ctor, dtv.IsCoCall, typeDescriptorArguments, arguments, wr);
    }

    void EmitDatatypeValue(DatatypeDecl dt, DatatypeCtor ctor, bool isCoCall, string typeDescriptorArguments, string arguments, ConcreteSyntaxTree wr) {
      var dtName = FullDeclarationName(dt);
      var sep = typeDescriptorArguments.Length != 0 && arguments.Length != 0 ? ", " : "";
      if (dt is TupleTypeDecl) {
        Contract.Assert(typeDescriptorArguments.Length == 0);
        wr.Write($"_dafny.Tuple.of({arguments})");
      } else if (!isCoCall) {
        // Ordinary constructor (that is, one that does not guard any co-recursive calls)
        // Generate: Dt.create_Ctor(arguments)
        var lazyArgument = dt is IndDatatypeDecl ? "" : arguments.Length == 0 ? "null" : "null, ";
        wr.Write($"{dtName}.{CreateName(ctor)}({lazyArgument}{typeDescriptorArguments}{sep}{arguments})");
      } else {
        var sep0 = typeDescriptorArguments.Length != 0 ? ", " : "";
        // Co-recursive call
        // Generate:  Dt.lazy_Ctor(($dt) => Dt.create_Ctor($dt, args))
        wr.Write($"{dtName}.{LazyName(ctor)}(($dt{sep0}{typeDescriptorArguments}) => ");
        wr.Write("{0}.{1}($dt{2}{3}{4}{5})", dtName, CreateName(ctor), arguments.Length == 0 ? "" : ", ", typeDescriptorArguments, sep, arguments);
        wr.Write(")");
      }
    }

    protected override void GetSpecialFieldInfo(SpecialField.ID id, object idParam, Type receiverType, out string compiledName, out string preString, out string postString) {
      compiledName = "";
      preString = "";
      postString = "";
      switch (id) {
        case SpecialField.ID.UseIdParam:
          compiledName = IdProtect((string)idParam);
          break;
        case SpecialField.ID.ArrayLength:
        case SpecialField.ID.ArrayLengthInt:
          if (idParam == null) {
            compiledName = "length";
          } else {
            compiledName = "dims[" + (int)idParam + "]";
          }
          if (id == SpecialField.ID.ArrayLength) {
            preString = "new BigNumber(";
            postString = ")";
          }
          break;
        case SpecialField.ID.Floor:
          compiledName = "toBigNumber()";
          break;
        case SpecialField.ID.IsLimit:
          preString = "_dafny.BigOrdinal.IsLimit(";
          postString = ")";
          break;
        case SpecialField.ID.IsSucc:
          preString = "_dafny.BigOrdinal.IsSucc(";
          postString = ")";
          break;
        case SpecialField.ID.Offset:
          preString = "_dafny.BigOrdinal.Offset(";
          postString = ")";
          break;
        case SpecialField.ID.IsNat:
          preString = "_dafny.BigOrdinal.IsNat(";
          postString = ")";
          break;
        case SpecialField.ID.Keys:
          compiledName = "Keys";
          break;
        case SpecialField.ID.Values:
          compiledName = "Values";
          break;
        case SpecialField.ID.Items:
          compiledName = "Items";
          break;
        case SpecialField.ID.Reads:
          compiledName = "_reads";
          break;
        case SpecialField.ID.Modifies:
          compiledName = "_modifies";
          break;
        case SpecialField.ID.New:
          compiledName = "_new";
          break;
        default:
          Contract.Assert(false); // unexpected ID
          break;
      }
    }

    protected override ILvalue EmitMemberSelect(Action<ConcreteSyntaxTree> obj, Type objType, MemberDecl member, List<TypeArgumentInstantiation> typeArgs, Dictionary<TypeParameter, Type> typeMap,
      Type expectedType, string/*?*/ additionalCustomParameter, bool internalAccess = false) {
      var memberStatus = DatatypeWrapperEraser.GetMemberStatus(Options, member);
      if (memberStatus == DatatypeWrapperEraser.MemberCompileStatus.Identity) {
        return SimpleLvalue(obj);
      } else if (memberStatus == DatatypeWrapperEraser.MemberCompileStatus.AlwaysTrue) {
        return SimpleLvalue(w => w.Write("true"));
      } else if (member is DatatypeDestructor dtor && dtor.EnclosingClass is TupleTypeDecl) {
        Contract.Assert(dtor.CorrespondingFormals.Count == 1);
        var formal = dtor.CorrespondingFormals[0];
        return SuffixLvalue(obj, "[{0}]", formal.NameForCompilation);
      } else if (member is SpecialField sf && !(member is ConstantField)) {
        GetSpecialFieldInfo(sf.SpecialId, IdParamInTarget(sf), objType, out var compiledName, out var preStr, out var postStr);
        if (compiledName.Length != 0) {
          return SuffixLvalue(obj, ".{0}", compiledName);
        } else {
          // this member selection is handled by some kind of enclosing function call, so nothing to do here
          return SimpleLvalue(obj);
        }
      } else if (member is Function fn) {
        typeArgs = typeArgs.Where(ta => NeedsTypeDescriptor(ta.Formal)).ToList();
        if (typeArgs.Count == 0 && additionalCustomParameter == null) {
          if (member.IsStatic) {
            return SuffixLvalue(obj, ".{0}", IdName(member));
          } else {
            // generate: obj.F.bind(obj)
            return SimpleLvalue(w => {
              var objWriter = new ConcreteSyntaxTree();
              obj(objWriter);
              var objString = objWriter.ToString();
              w.Write("{0}.{1}.bind({0})", objString, IdName(member));
            });
          }
        } else {
          // We need an eta conversion to adjust for the difference in arity.
          // (T0 a0, T1 a1, ...) -> obj.F(rtd0, rtd1, ..., additionalCustomParameter, a0, a1, ...)
          // Start by writing to the suffix:  F(rtd0, rtd1, ...
          var suffixWr = new ConcreteSyntaxTree();
          suffixWr.Write(additionalCustomParameter != null ? CompanionMemberIdName(member) : IdName(member));
          suffixWr.Write("(");
          var suffixSep = "";
          EmitTypeDescriptorsActuals(ForTypeDescriptors(typeArgs, member.EnclosingClass, member, false), fn.Origin, suffixWr, ref suffixSep);
          if (additionalCustomParameter != null) {
            suffixWr.Write("{0}{1}", suffixSep, additionalCustomParameter);
            suffixSep = ", ";
          }
          // Write the prefix and the rest of the suffix
          var prefixWr = new ConcreteSyntaxTree();
          var prefixSep = "";
          prefixWr.Write("(");
          foreach (var arg in fn.Ins) {
            if (!arg.IsGhost) {
              var name = idGenerator.FreshId("_eta");
              prefixWr.Write("{0}{1}", prefixSep, name);
              suffixWr.Write("{0}{1}", suffixSep, name);
              suffixSep = ", ";
              prefixSep = ", ";
            }
          }
          prefixWr.Write(") => ");
          suffixWr.Write(")");
          return EnclosedLvalue(prefixWr.ToString(), obj, $".{suffixWr.ToString()}");
        }
      } else {
        Contract.Assert(member is Field);
        if (member.IsStatic) {
          return SimpleLvalue(w => {
            w.Write("{0}.{1}", TypeName_Companion(objType, w, member.Origin, member), IdName(member));
            var sep = "(";
            EmitTypeDescriptorsActuals(ForTypeDescriptors(typeArgs, member.EnclosingClass, member, false), member.Origin, w, ref sep);
            if (sep != "(") {
              w.Write(")");
            }
          });
        } else if (NeedsCustomReceiverNotTrait(member)) {
          // instance const in a newtype or datatype
          return SimpleLvalue(w => {
            w.Write("{0}.{1}(", TypeName_Companion(objType, w, member.Origin, member), IdName(member));
            var sep = "";
            EmitTypeDescriptorsActuals(ForTypeDescriptors(typeArgs, member.EnclosingClass, member, false), member.Origin, w, ref sep);
            w.Write(sep);
            obj(w);
            w.Write(")");
          });
        } else if (internalAccess && (member is ConstantField || member.EnclosingClass is TraitDecl)) {
          return SuffixLvalue(obj, $".{InternalFieldPrefix}{member.GetCompileName(Options)}");
        } else {
          return SimpleLvalue(w => {
            obj(w);
            w.Write(".{0}", IdName(member));
            var sep = "(";
            EmitTypeDescriptorsActuals(ForTypeDescriptors(typeArgs, member.EnclosingClass, member, false), member.Origin, w, ref sep);
            if (sep != "(") {
              w.Write(")");
            }
          });
        }
      }
    }

    protected override ConcreteSyntaxTree ExprToInt(Type fromType, ConcreteSyntaxTree wr) {
      if (AsNativeType(fromType) == null) {
        return wr;
      }
      wr.Write("BigNumber");
      return wr.ForkInParens();
    }

    protected override ConcreteSyntaxTree EmitArraySelect(List<Action<ConcreteSyntaxTree>> indices, Type elmtType, ConcreteSyntaxTree wr) {
      var w = wr.Fork();
      if (indices.Count == 1) {
        wr.Write("[");
        indices[0](wr);
        wr.Write("]");
      } else {
        wr.Write(".elmts");
        foreach (var index in indices) {
          wr.Write("[");
          index(wr);
          wr.Write("]");
        }
      }
      return w;
    }

    protected override ConcreteSyntaxTree EmitArraySelect(List<Expression> indices, Type elmtType, bool inLetExprBody,
        ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      Contract.Assert(indices != null && 1 <= indices.Count);  // follows from precondition
      var w = wr.Fork();
      if (indices.Count == 1) {
        wr.Write("[");
        wr.Append(Expr(indices[0], inLetExprBody, wStmts));
        wr.Write("]");
      } else {
        wr.Write(".elmts");
        foreach (var index in indices) {
          wr.Write("[");
          wr.Append(Expr(index, inLetExprBody, wStmts));
          wr.Write("]");
        }
      }
      return w;
    }

    protected override void EmitArrayIndexToInt(ConcreteSyntaxTree wr, out ConcreteSyntaxTree wIndex) {
      wIndex = new ConcreteSyntaxTree();
      wr.Write($"new BigNumber(");
      wr.Append(wIndex);
      wr.Write(")");
    }

    protected override void EmitExprAsNativeInt(Expression expr, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      TrParenExpr(expr, wr, inLetExprBody, wStmts);
      if (AsNativeType(expr.Type) == null) {
        wr.Write(".toNumber()");
      }
    }

    protected override void EmitIndexCollectionSelect(Expression source, Expression index, bool inLetExprBody,
        ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      TrParenExpr(source, wr, inLetExprBody, wStmts);
      if (source.Type.NormalizeToAncestorType() is SeqType) {
        // seq
        wr.Write("[");
        wr.Append(Expr(index, inLetExprBody, wStmts));
        wr.Write("]");
      } else {
        // map or imap
        wr.Write(".get(");
        wr.Append(Expr(index, inLetExprBody, wStmts));
        wr.Write(")");
      }
    }

    protected override void EmitIndexCollectionUpdate(Expression source, Expression index, Expression value,
        CollectionType resultCollectionType, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      if (resultCollectionType.AsSeqType != null) {
        wr.Write($"{DafnySeqClass}.update(");
        wr.Append(Expr(source, inLetExprBody, wStmts));
        wr.Write(", ");
      } else {
        TrParenExpr(source, wr, inLetExprBody, wStmts);
        wr.Write(".update(");
      }
      wr.Append(Expr(index, inLetExprBody, wStmts));
      wr.Write(", ");
      // The multiplicity of a multiset update is a big integer, whatever the element type is
      var valueType = resultCollectionType.AsMultiSetType != null ? value.Type : resultCollectionType.ValueArg;
      wr.Append(CoercedExpr(value, valueType, inLetExprBody, wStmts));
      wr.Write(")");
    }

    protected override void EmitSeqSelectRange(Expression source, Expression lo /*?*/, Expression hi /*?*/,
        bool fromArray, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      if (fromArray) {
        // Not "of(...elements)", because the number of arguments of a call is limited
        wr.Write($"{DafnySeqClass}.from(");
      }
      TrParenExpr(source, wr, inLetExprBody, wStmts);
      if (lo != null) {
        wr.Write(".slice(");
        wr.Append(Expr(lo, inLetExprBody, wStmts));
        if (hi != null) {
          wr.Write(", ");
          wr.Append(Expr(hi, inLetExprBody, wStmts));
        }
        wr.Write(")");
      } else if (hi != null) {
        wr.Write(".slice(0, ");
        wr.Append(Expr(hi, inLetExprBody, wStmts));
        wr.Write(")");
      } else if (fromArray) {
        wr.Write(".slice()");
      }
      if (fromArray) {
        wr.Write(")");
      }
    }

    protected override void EmitSeqConstructionExpr(SeqConstructionExpr expr, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var fromType = (ArrowType)expr.Initializer.Type.NormalizeExpand();
      wr.Write($"{DafnySeqClass}.Create(");
      wr.Append(Expr(expr.N, inLetExprBody, wStmts));
      wr.Write(", ");
      wr.Append(Expr(expr.Initializer, inLetExprBody, wStmts));
      wr.Write(")");
      if (fromType.Result.IsCharType && !UnicodeCharEnabled) {
        wr.Write(".join('')");
      }
    }

    protected override void EmitMultiSetFormingExpr(MultiSetFormingExpr expr, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      TrParenExpr($"{DafnyMultiSetClass}.FromArray", expr.E, wr, inLetExprBody, wStmts);
    }

    protected override void EmitApplyExpr(Type functionType, IOrigin tok, Expression function,
        List<Expression> arguments, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      TrParenExpr(function, wr, inLetExprBody, wStmts);
      TrExprList(arguments, wr, inLetExprBody, wStmts);
    }

    protected override ConcreteSyntaxTree EmitBetaRedex(List<string> boundVars, List<Expression> arguments,
      List<Type> boundTypes, Type resultType, IOrigin tok, bool inLetExprBody, ConcreteSyntaxTree wr,
      ref ConcreteSyntaxTree wStmts) {
      wr.Write("(({0}) => ", Util.Comma(boundVars));
      var w = wr.Fork();
      wr.Write(")");
      TrExprList(arguments, wr, inLetExprBody, wStmts);
      return w;
    }

    protected override void EmitDestructor(Action<ConcreteSyntaxTree> source, Formal dtor, int formalNonGhostIndex,
      DatatypeCtor ctor, Func<List<Type>> getTypeArgs, Type bvType, ConcreteSyntaxTree wr) {
      if (DatatypeWrapperEraser.IsErasableDatatypeWrapper(Options, ctor.EnclosingDatatype, out var coreDtor)) {
        Contract.Assert(coreDtor.CorrespondingFormals.Count == 1);
        Contract.Assert(dtor == coreDtor.CorrespondingFormals[0]); // any other destructor is a ghost
        source(wr);
      } else if (ctor.EnclosingDatatype is TupleTypeDecl tupleTypeDecl) {
        Contract.Assert(tupleTypeDecl.NonGhostDims != 1); // such a tuple is an erasable-wrapper type, handled above
        wr.Write("(");
        source(wr);
        wr.Write(")[{0}]", formalNonGhostIndex);
      } else {
        var dtorName = FormalName(dtor, formalNonGhostIndex);
        wr.Write("(");
        source(wr);
        wr.Write("){0}.{1}", ctor.EnclosingDatatype is CoDatatypeDecl ? "._D()" : "", dtorName);
      }
    }

    protected override ConcreteSyntaxTree CreateLambda(List<Type> inTypes, IOrigin tok, List<string> inNames,
        Type resultType, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts, bool untyped = false) {
      wr.Write("function (");
      Contract.Assert(inTypes.Count == inNames.Count);  // guaranteed by precondition
      for (var i = 0; i < inNames.Count; i++) {
        wr.Write("{0}{1}", i == 0 ? "" : ", ", inNames[i]);
      }
      var w = wr.NewExprBlock(")");
      return w;
    }

    protected override void CreateIIFE(string bvName, Type bvType, IOrigin bvTok, Type bodyType, IOrigin bodyTok,
      ConcreteSyntaxTree wr, ref ConcreteSyntaxTree wStmts, out ConcreteSyntaxTree wrRhs, out ConcreteSyntaxTree wrBody) {
      var w = wr.NewExprBlock("function ({0})", bvName);
      wStmts = w.Fork();
      w.Write("return ");
      wrBody = w.Fork();
      w.WriteLine(";");
      wr.Write("(");
      wrRhs = wr.Fork();
      wr.Write(")");
    }

    protected override ConcreteSyntaxTree CreateIIFE0(Type resultType, IOrigin resultTok, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var w = wr.NewBigExprBlock("function ()", "()");
      return w;
    }

    protected override ConcreteSyntaxTree CreateIIFE1(int source, Type resultType, IOrigin resultTok, string bvName,
        ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var w = wr.NewExprBlock("function ({0})", bvName);
      wr.Write("({0})", source);
      return w;
    }

    protected override ConcreteSyntaxTree FromFatPointer(Type type, ConcreteSyntaxTree wr) {
      if (type.HasFatPointer) {
        var w = wr.ForkInParens();
        wr.Write("._value");
        return w;
      } else {
        return wr;
      }
    }

    protected override ConcreteSyntaxTree ToFatPointer(Type type, ConcreteSyntaxTree wr) {
      if (type.HasFatPointer) {
        wr.Write($"new {FullDeclarationName(type.AsNewtype)}");
        return EmitBoxedNewtypeArguments(type, wr);
      } else {
        return wr;
      }

    }

    protected override bool ConvertsTraitValues => true;

    protected override string UntypedLambda(string parameter, string body) {
      return $"(({parameter}) => {body})";
    }

    protected override string UntypedCases(string parameter, List<(string Test, string Result)> cases) {
      return UntypedLambda(parameter, string.Concat(cases.Select(c => c.Test == "" ? c.Result : $"{c.Test} ? {c.Result} : ")));
    }

    protected override string FunctionValue(ArrowType type, List<string> parameters, string body, ConcreteSyntaxTree wr, IOrigin tok) {
      return $"(({parameters.Comma()}) => {body})";
    }

    protected override void EmitUnaryExpr(ResolvedUnaryOp op, Expression expr, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      switch (op) {
        case ResolvedUnaryOp.BoolNot:
          TrParenExpr("!", expr, wr, inLetExprBody, wStmts);
          break;
        case ResolvedUnaryOp.BitwiseNot: {
            var exprType = expr.Type.NormalizeToAncestorType();
            if (AsNativeType(exprType) != null) {
              // JavaScript bitwise operators are weird (numeric operands are first converted into
              // signed 32-bit values), and it could be easy to forget how weird they are.
              // Therefore, as a protective measure, the following assert is here to catch against any future
              // change that would render this translation incorrect.
              Contract.Assert(exprType.AsBitVectorType.Width == 0);
              wr.Write("0");
            } else {
              wr.Write("_dafny.BitwiseNot(");
              wr.Append(Expr(expr, inLetExprBody, wStmts));
              wr.Write(", {0})", exprType.AsBitVectorType.Width);
            }
            break;
          }
        case ResolvedUnaryOp.Cardinality:
          TrParenExpr("new BigNumber(", expr, wr, inLetExprBody, wStmts);
          if (expr.Type.NormalizeToAncestorType().AsMultiSetType != null) {
            wr.Write(".cardinality())");
          } else {
            wr.Write(".length)");
          }
          break;
        default:
          Contract.Assert(false); throw new Cce.UnreachableException();  // unexpected unary expression
      }
    }

    bool IsDirectlyComparable(Type t) {
      Contract.Requires(t != null);
      return t.IsBoolType || (t.IsCharType && !UnicodeCharEnabled) || AsNativeType(t) != null || t.IsRefType;
    }

    bool IsRepresentedAsBigNumber(Type t) {
      if (AsNativeType(t) != null) {
        return false;
      } else {
        return t.IsNumericBased(Type.NumericPersuasion.Int)
          || t.NormalizeToAncestorType().IsBitVectorType
          || t.IsBigOrdinalType;
      }
    }

    protected override void CompileBinOp(BinaryExpr.ResolvedOpcode op,
      Type e0Type, Type e1Type, IOrigin tok, Type resultType,
      out string opString,
      out string preOpString,
      out string postOpString,
      out string callString,
      out string staticCallString,
      out bool reverseArguments,
      out bool truncateResult,
      out bool convertE1_to_int,
      out bool coerceE1,
      ConcreteSyntaxTree errorWr) {

      opString = null;
      preOpString = "";
      postOpString = "";
      callString = null;
      staticCallString = null;
      reverseArguments = false;
      truncateResult = false;
      convertE1_to_int = false;
      coerceE1 = false;

      switch (op) {
        case BinaryExpr.ResolvedOpcode.Iff:
          opString = "==="; break;
        case BinaryExpr.ResolvedOpcode.BitwiseAnd:
          if (AsNativeType(resultType) != null) {
            // JavaScript bitwise operators are weird (numeric operands are first converted into
            // signed 32-bit values), and it could be easy to forget how weird they are.
            // Therefore, as a protective measure, the following assert is here to catch against any future
            // change that would render this translation incorrect.
            Contract.Assert(resultType.AsBitVectorType.Width < 32);
            opString = "&";
          } else {
            staticCallString = "_dafny.BitwiseAnd";
          }
          break;
        case BinaryExpr.ResolvedOpcode.BitwiseOr:
          if (AsNativeType(resultType) != null) {
            // JavaScript bitwise operators are weird (numeric operands are first converted into
            // signed 32-bit values), and it could be easy to forget how weird they are.
            // Therefore, as a protective measure, the following assert is here to catch against any future
            // change that would render this translation incorrect.
            Contract.Assert(resultType.AsBitVectorType.Width < 32);
            opString = "|";
          } else {
            staticCallString = "_dafny.BitwiseOr";
          }
          break;
        case BinaryExpr.ResolvedOpcode.BitwiseXor:
          if (AsNativeType(resultType) != null) {
            // JavaScript bitwise operators are weird (numeric operands are first converted into
            // signed 32-bit values), and it could be easy to forget how weird they are.
            // Therefore, as a protective measure, the following assert is here to catch against any future
            // change that would render this translation incorrect.
            Contract.Assert(resultType.AsBitVectorType.Width < 32);
            opString = "^";
          } else {
            staticCallString = "_dafny.BitwiseXor";
          }
          break;

        case BinaryExpr.ResolvedOpcode.EqCommon: {
            var eqType = DatatypeWrapperEraser.SimplifyTypeAndTrimNewtypes(Options, e0Type);
            if (IsDirectlyComparable(eqType)) {
              opString = "===";
            } else if (eqType.IsIntegerType || eqType.IsBitVectorType) {
              callString = "isEqualTo";
            } else if (eqType.IsRealType) {
              callString = "equals";
            } else {
              staticCallString = "_dafny.areEqual";
            }
            break;
          }
        case BinaryExpr.ResolvedOpcode.NeqCommon: {
            var eqType = DatatypeWrapperEraser.SimplifyTypeAndTrimNewtypes(Options, e0Type);
            if (IsDirectlyComparable(eqType)) {
              opString = "!==";
            } else if (eqType.IsIntegerType) {
              preOpString = "!";
              callString = "isEqualTo";
            } else if (eqType.IsRealType) {
              preOpString = "!";
              callString = "equals";
            } else {
              preOpString = "!";
              staticCallString = "_dafny.areEqual";
            }
            break;
          }

        case BinaryExpr.ResolvedOpcode.Lt:
          if (AsNativeType(e0Type) != null) {
            opString = "<";
          } else if (IsRepresentedAsBigNumber(e0Type) || e0Type.IsNumericBased(Type.NumericPersuasion.Real)) {
            callString = "isLessThan";
          } else {
            Contract.Assert(false); throw new Cce.UnreachableException();
          }
          break;
        case BinaryExpr.ResolvedOpcode.Le:
          if (AsNativeType(e0Type) != null) {
            opString = "<=";
          } else if (IsRepresentedAsBigNumber(e0Type)) {
            callString = "isLessThanOrEqualTo";
          } else if (e0Type.IsNumericBased(Type.NumericPersuasion.Real)) {
            callString = "isAtMost";
          } else {
            Contract.Assert(false); throw new Cce.UnreachableException();
          }
          break;
        case BinaryExpr.ResolvedOpcode.Ge:
          if (AsNativeType(e0Type) != null) {
            opString = ">=";
          } else if (IsRepresentedAsBigNumber(e0Type)) {
            callString = "isLessThanOrEqualTo";
            reverseArguments = true;
          } else if (e0Type.IsNumericBased(Type.NumericPersuasion.Real)) {
            callString = "isAtMost";
            reverseArguments = true;
          } else {
            Contract.Assert(false); throw new Cce.UnreachableException();
          }
          break;
        case BinaryExpr.ResolvedOpcode.Gt:
          if (AsNativeType(e0Type) != null) {
            opString = ">";
          } else if (IsRepresentedAsBigNumber(e0Type) || e0Type.IsNumericBased(Type.NumericPersuasion.Real)) {
            callString = "isLessThan";
            reverseArguments = true;
          } else {
            Contract.Assert(false); throw new Cce.UnreachableException();
          }
          break;
        case BinaryExpr.ResolvedOpcode.LtChar when UnicodeCharEnabled:
          callString = "isLessThan";
          break;
        case BinaryExpr.ResolvedOpcode.LeChar when UnicodeCharEnabled:
          callString = "isLessThanOrEqual";
          break;
        case BinaryExpr.ResolvedOpcode.GtChar when UnicodeCharEnabled:
          callString = "isLessThan";
          reverseArguments = true;
          break;
        case BinaryExpr.ResolvedOpcode.GeChar when UnicodeCharEnabled:
          callString = "isLessThanOrEqual";
          reverseArguments = true;
          break;
        case BinaryExpr.ResolvedOpcode.LeftShift:
          if (AsNativeType(resultType) != null) {
            // JavaScript bitwise operators are weird (numeric operands are first converted into
            // signed 32-bit values), and it could be easy to forget how weird they are.
            // Therefore, as a protective measure, the following assert is here to catch against any future
            // change that would render this translation incorrect.
            Contract.Assert(resultType.AsBitVectorType.Width == 0);
            opString = "+";  // 0 + 0 == 0 == 0 << 0
            convertE1_to_int = true;
          } else {
            staticCallString = "_dafny.ShiftLeft";
            truncateResult = true; convertE1_to_int = true;
          }
          break;
        case BinaryExpr.ResolvedOpcode.RightShift:
          if (AsNativeType(resultType) != null) {
            // JavaScript bitwise operators are weird (numeric operands are first converted into
            // signed 32-bit values), and it could be easy to forget how weird they are.
            // Therefore, as a protective measure, the following assert is here to catch against any future
            // change that would render this translation incorrect.
            Contract.Assert(resultType.AsBitVectorType.Width == 0);
            opString = "+";  // 0 + 0 == 0 == 0 << 0
            convertE1_to_int = true;
          } else {
            staticCallString = "_dafny.ShiftRight";
            truncateResult = true; convertE1_to_int = true;
          }
          break;
        case BinaryExpr.ResolvedOpcode.Add:
          if (resultType.IsIntegerType || resultType.IsRealType || resultType.IsBigOrdinalType) {
            callString = "plus"; truncateResult = true;
          } else if (AsNativeType(resultType) != null) {
            opString = "+";
          } else if (resultType.IsCharType) {
            staticCallString = $"_dafny.{CharMethodQualifier}PlusChar";
          } else {
            callString = "plus"; truncateResult = true;
          }
          break;
        case BinaryExpr.ResolvedOpcode.Sub:
          if (resultType.IsIntegerType || resultType.IsRealType || resultType.IsBigOrdinalType) {
            callString = "minus"; truncateResult = true;
          } else if (AsNativeType(resultType) != null) {
            opString = "-";
          } else if (resultType.IsCharType) {
            staticCallString = $"_dafny.{CharMethodQualifier}MinusChar";
          } else {
            callString = "minus"; truncateResult = true;
          }
          break;
        case BinaryExpr.ResolvedOpcode.Mul:
          if (resultType.IsIntegerType || resultType.IsRealType) {
            callString = "multipliedBy"; truncateResult = true;
          } else if (AsNativeType(resultType) != null) {
            opString = "*";
          } else {
            callString = "multipliedBy"; truncateResult = true;
          }
          break;
        case BinaryExpr.ResolvedOpcode.Div:
          if (resultType.IsNumericBased(Type.NumericPersuasion.Real)) {
            callString = "dividedBy";
          } else if (resultType.IsIntegerType || AsNativeType(resultType) == null) {
            staticCallString = "_dafny.EuclideanDivision";
          } else if (AsNativeType(resultType).LowerBound < BigInteger.Zero) {
            staticCallString = "_dafny.EuclideanDivisionNumber";
          } else {
            opString = "/";
          }
          break;
        case BinaryExpr.ResolvedOpcode.Mod:
          if (resultType.IsIntegerType) {
            callString = "mod";
          } else if (AsNativeType(resultType) == null) {
            callString = "mod";
          } else if (AsNativeType(resultType).LowerBound < BigInteger.Zero) {
            staticCallString = "_dafny.EuclideanModuloNumber";
          } else {
            opString = "%";
          }
          break;
        case BinaryExpr.ResolvedOpcode.SetEq:
        case BinaryExpr.ResolvedOpcode.MultiSetEq:
        case BinaryExpr.ResolvedOpcode.MapEq:
          callString = "equals"; break;
        case BinaryExpr.ResolvedOpcode.SeqEq:
          // a sequence may be represented as an array or as a string
          staticCallString = "_dafny.areEqual"; break;

        case BinaryExpr.ResolvedOpcode.ProperSubset:
        case BinaryExpr.ResolvedOpcode.ProperMultiSubset:
          callString = "IsProperSubsetOf"; break;
        case BinaryExpr.ResolvedOpcode.Subset:
        case BinaryExpr.ResolvedOpcode.MultiSubset:
          callString = "IsSubsetOf"; break;
        case BinaryExpr.ResolvedOpcode.Disjoint:
        case BinaryExpr.ResolvedOpcode.MultiSetDisjoint:
          callString = "IsDisjointFrom"; break;
        case BinaryExpr.ResolvedOpcode.InSet:
        case BinaryExpr.ResolvedOpcode.InMultiSet:
        case BinaryExpr.ResolvedOpcode.InMap:
          callString = "contains"; reverseArguments = true; break;
        case BinaryExpr.ResolvedOpcode.Union:
        case BinaryExpr.ResolvedOpcode.MultiSetUnion:
          callString = "Union"; break;
        case BinaryExpr.ResolvedOpcode.MapMerge:
          callString = "Merge"; break;
        case BinaryExpr.ResolvedOpcode.Intersection:
        case BinaryExpr.ResolvedOpcode.MultiSetIntersection:
          callString = "Intersect"; break;
        case BinaryExpr.ResolvedOpcode.SetDifference:
        case BinaryExpr.ResolvedOpcode.MultiSetDifference:
          callString = "Difference"; break;
        case BinaryExpr.ResolvedOpcode.MapSubtraction:
          callString = "Subtract"; break;

        case BinaryExpr.ResolvedOpcode.ProperPrefix:
          staticCallString = $"{DafnySeqClass}.IsProperPrefixOf"; break;
        case BinaryExpr.ResolvedOpcode.Prefix:
          staticCallString = $"{DafnySeqClass}.IsPrefixOf"; break;
        case BinaryExpr.ResolvedOpcode.Concat:
          staticCallString = $"{DafnySeqClass}.Concat"; break;
        case BinaryExpr.ResolvedOpcode.InSeq:
          staticCallString = $"{DafnySeqClass}.contains"; reverseArguments = true; break;

        default:
          base.CompileBinOp(op, e0Type, e1Type, tok, resultType,
            out opString, out preOpString, out postOpString, out callString, out staticCallString, out reverseArguments, out truncateResult, out convertE1_to_int, out coerceE1,
            errorWr);
          break;
      }
    }

    protected override void EmitIsZero(string varName, ConcreteSyntaxTree wr) {
      wr.Write("{0}.isZero()", varName);
    }

    protected override ConcreteSyntaxTree EmitBigIntegerToNative(NativeType nativeType, ConcreteSyntaxTree wr) {
      var w = wr.ForkInParens();
      wr.Write(".toNumber()");
      return w;
    }

    protected override void EmitConversionExpr(Expression fromExpr, Type fromType, Type toType, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      if (fromType.IsNumericBased(Type.NumericPersuasion.Int) || fromType.NormalizeToAncestorType().IsBitVectorType || fromType.IsCharType || fromType.IsBigOrdinalType) {
        if (toType.Equals(fromType)) {
          TrParenExpr(fromExpr, wr, inLetExprBody, wStmts);
        } else if (toType.IsNumericBased(Type.NumericPersuasion.Real)) {
          // (int or bv or char) -> real
          Contract.Assert(AsNativeType(toType) == null);
          wr.Write("new _dafny.BigRational(");
          if (AsNativeType(fromType) != null || fromType.IsCharType) {
            wr.Write("new BigNumber");
          }
          if (fromType.IsCharType) {
            wr.Write("(");
          }

          TrParenExpr(fromExpr, wr, inLetExprBody, wStmts);
          if (fromType.IsCharType) {
            wr.Write(UnicodeCharEnabled ? ".value)" : ".charCodeAt(0))");
          }

          wr.Write(", new BigNumber(1))");
        } else if (toType.IsCharType) {
          if (fromType.IsCharType) {
            EmitExpr(fromExpr, inLetExprBody, wr, wStmts);
          } else {
            wr.Write($"{CharFromNumberMethodName()}(");
            TrParenExpr(fromExpr, wr, inLetExprBody, wStmts);
            if (AsNativeType(fromType) == null) {
              wr.Write(".toNumber()");
            }
            wr.Write(")");
          }
        } else {
          // (int or bv or char) -> (int or bv or ORDINAL)
          var fromNative = AsNativeType(fromType);
          var toNative = AsNativeType(toType);
          if (fromNative != null && toNative != null) {
            // from a native, to a native -- simple!
            wr.Append(Expr(fromExpr, inLetExprBody, wStmts));
          } else if (fromType.IsCharType) {
            Contract.Assert(fromNative == null);
            if (toNative == null) {
              // char -> big-integer (int or bv or ORDINAL)
              wr.Write("new BigNumber(");
              TrParenExpr(fromExpr, wr, inLetExprBody, wStmts);
              wr.Write(UnicodeCharEnabled ? ".value)" : ".charCodeAt(0))");
            } else {
              // char -> native
              TrParenExpr(fromExpr, wr, inLetExprBody, wStmts);
              wr.Write(UnicodeCharEnabled ? ".value" : ".charCodeAt(0)");
            }
          } else if (fromNative == null && toNative == null) {
            // big-integer (int or bv) -> big-integer (int or bv or ORDINAL), so identity will do
            wr.Append(Expr(fromExpr, inLetExprBody, wStmts));
          } else if (fromNative != null && toNative == null) {
            // native (int or bv) -> big-integer (int or bv)
            wr.Write("new BigNumber");
            TrParenExpr(fromExpr, wr, inLetExprBody, wStmts);
          } else {
            // any (int or bv) -> native (int or bv)
            // Consider some optimizations
            var literal = PartiallyEvaluate(fromExpr);
            UnaryOpExpr u = fromExpr.Resolved as UnaryOpExpr;
            MemberSelectExpr m = fromExpr.Resolved as MemberSelectExpr;
            if (literal != null) {
              // Optimize constant to avoid intermediate BigInteger
              wr.Write("(" + literal + ")");
            } else if (u != null && u.Op == UnaryOpExpr.Opcode.Cardinality &&
                       u.E.Type.NormalizeToAncestorType().AsMultiSetType == null) {
              // Optimize .Count to avoid intermediate BigInteger
              TrParenExpr(u.E, wr, inLetExprBody, wStmts);
              wr.Write(".length");
            } else if (m != null && m.MemberName == "Length" && m.Obj.Type.IsArrayType) {
              // Optimize .Length to avoid intermediate BigInteger
              TrParenExpr(m.Obj, wr, inLetExprBody, wStmts);
              wr.Write(".length");
            } else {
              // no optimization applies; use the standard translation
              TrParenExpr(fromExpr, wr, inLetExprBody, wStmts);
              wr.Write(".toNumber()");
            }
          }
        }
      } else if (fromType.IsNumericBased(Type.NumericPersuasion.Real)) {
        Contract.Assert(AsNativeType(fromType) == null);
        if (toType.IsNumericBased(Type.NumericPersuasion.Real)) {
          // real -> real
          Contract.Assert(AsNativeType(toType) == null);
          wr.Append(Expr(fromExpr, inLetExprBody, wStmts));
        } else if (toType.IsCharType) {
          wr.Write($"{CharFromNumberMethodName()}(");
          TrParenExpr(fromExpr, wr, inLetExprBody, wStmts);
          wr.Write(".toBigNumber().toNumber())");
        } else {
          // real -> (int or bv)
          TrParenExpr(fromExpr, wr, inLetExprBody, wStmts);
          wr.Write(".toBigNumber()");
          if (AsNativeType(toType) != null) {
            wr.Write(".toNumber()");
          }
        }
      } else if (fromType.IsBigOrdinalType) {
        if (toType.IsCharType) {
          wr.Write($"{CharFromNumberMethodName()}((");
        }

        wr.Append(Expr(fromExpr, inLetExprBody, wStmts));
        if (toType.IsCharType) {
          wr.Write(").toNumber())");
        }
      } else if (fromType.Equals(toType) || fromType.AsNewtype != null || toType.AsNewtype != null) {
        wr.Append(Expr(fromExpr, inLetExprBody, wStmts));
      } else {
        EmitExpr(fromExpr, inLetExprBody, wr, wStmts);
      }
    }

    protected override void EmitTypeTest(string localName, Type fromType, Type toType, IOrigin tok, ConcreteSyntaxTree wr) {
      if (fromType.IsRefType && !fromType.IsNonNullRefType) {
        Contract.Assert(toType.IsRefType);
        if (toType.IsNonNullRefType) {
          wr.Write($"{localName} != null && ");
        } else {
          wr.Write($"{localName} == null || ");
        }
      }

      if (toType.IsObject || toType.IsObjectQ || toType.IsArrayType) {
        // If "toType" is an array type, then so is "fromType"
        wr.Write("true");
      } else if (toType.IsTraitType) {
        wr.Write($"_dafny.InstanceOfTrait({localName}, {TypeName(toType, wr, tok)})");
      } else if (fromType.IsTraitType && toType.AsNewtype != null) {
        wr.Write($"{localName} instanceof {FullDeclarationName(toType.AsNewtype)}");
      } else {
        wr.Write($"{localName} instanceof {TypeName(toType, wr, tok)}");
      }
    }

    protected override void EmitIsIntegerTest(Expression source, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      EmitExpr(source, false, wr.ForkInParens(), wStmts);
      wr.Write(".isInteger() && ");
    }

    protected override void EmitIsUnicodeScalarValueTest(Expression source, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      wr.Write("_dafny.CodePoint.isCodePoint");
      EmitExpr(source, false, wr.ForkInParens(), wStmts);
      wr.Write(" && ");
    }

    protected override void EmitIsInIntegerRange(Expression source, BigInteger lo, BigInteger hi, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      EmitLiteralExpr(wr.ForkInParens(), new LiteralExpr(source.Origin, lo) { Type = Type.Int });
      wr.Write(".isLessThanOrEqualTo");
      EmitExpr(source, false, wr.ForkInParens(), wStmts);
      wr.Write(" && ");

      EmitExpr(source, false, wr.ForkInParens(), wStmts);
      wr.Write(".isLessThan");
      EmitLiteralExpr(wr.ForkInParens(), new LiteralExpr(source.Origin, hi) { Type = Type.Int });
      wr.Write(" && ");
    }

    protected override void EmitCollectionDisplay(CollectionType ct, IOrigin tok, List<Expression> elements,
        bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      if (ct is SetType) {
        wr.Write($"{DafnySetClass}.fromElements");
        TrExprList(elements, wr, inLetExprBody, wStmts);
      } else if (ct is MultiSetType) {
        wr.Write($"{DafnyMultiSetClass}.fromElements");
        TrExprList(elements, wr, inLetExprBody, wStmts);
      } else {
        Contract.Assert(ct is SeqType);  // follows from precondition
        ConcreteSyntaxTree wrElements;
        if (ct.Arg.IsCharType && !UnicodeCharEnabled) {
          // We're really constructing a string.
          // TODO: It may be that ct.Arg is a type parameter that may stand for char. We currently don't catch that case here.
          wr.Write("[");
          wrElements = wr.Fork();
          wr.Write("].join(\"\")");
        } else {
          wr.Write($"{DafnySeqClass}.of(");
          wrElements = wr.Fork();
          wr.Write(")");
        }
        TrExprList(elements, wrElements, inLetExprBody, wStmts, typeAt: _ => ct.Arg, parens: false);
      }
    }

    protected override void EmitMapDisplay(MapType mt, IOrigin tok, List<MapDisplayEntry> elements,
        bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      wr.Write($"{DafnyMapClass}.Empty.slice()");
      foreach (MapDisplayEntry p in elements) {
        wr.Write(".updateUnsafe(");
        wr.Append(Expr(p.A, inLetExprBody, wStmts));
        wr.Write(",");
        wr.Append(Expr(p.B, inLetExprBody, wStmts));
        wr.Write(")");
      }
    }

    protected override void EmitSetBuilder_New(ConcreteSyntaxTree wr, SetComprehension e, string collectionName) {
      var wrVarInit = DeclareLocalVar(collectionName, null, null, wr);
      wrVarInit.Write($"new {DafnySetClass}()");
    }

    protected override void EmitMapBuilder_New(ConcreteSyntaxTree wr, MapComprehension e, string collectionName) {
      var wrVarInit = DeclareLocalVar(collectionName, null, null, wr);
      wrVarInit.Write($"new {DafnyMapClass}()");
    }

    protected override void EmitSetBuilder_Add(CollectionType ct, string collName, Expression elmt, bool inLetExprBody, ConcreteSyntaxTree wr) {
      Contract.Assume(ct is SetType || ct is MultiSetType);  // follows from precondition
      var wStmts = wr.Fork();
      wr.Write("{0}.add(", collName);
      wr.Append(Expr(elmt, inLetExprBody, wStmts));
      wr.WriteLine(");");
    }

    protected override void EmitSeqBoundedPool(Expression of, bool includeDuplicates, string propertySuffix, bool inLetExprBody,
        ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      if (UnicodeCharEnabled) {
        base.EmitSeqBoundedPool(of, includeDuplicates, propertySuffix, inLetExprBody, wr, wStmts);
      } else {
        // The sequence may be a string of JavaScript
        wr.Write($"{DafnySeqClass}.{(includeDuplicates ? "ElementsOf" : "UniqueElementsOf")}(");
        wr.Append(Expr(of, inLetExprBody, wStmts));
        wr.Write($"){propertySuffix}");
      }
    }

    protected override ConcreteSyntaxTree EmitMapBuilder_Add(MapType mt, IOrigin tok, string collName, Expression term, bool inLetExprBody, ConcreteSyntaxTree wr) {
      var wStmts = wr.Fork();
      // The term may give the same key more than once
      wr.Write("{0}.updateUnsafe(", collName);
      var termLeftWriter = wr.Fork();
      wr.Write(",");
      wr.Append(Expr(term, inLetExprBody, wStmts));
      wr.WriteLine(");");
      return termLeftWriter;
    }

    protected override void GetCollectionBuilder_Build(CollectionType ct, IOrigin tok, string collName,
      ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmt) {
      // collections are built in place
      wr.Write(collName);
    }

    protected override void EmitSingleValueGenerator(Expression e, bool inLetExprBody, string type, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      TrParenExpr("_dafny.SingleValue", e, wr, inLetExprBody, wStmts);
    }

    protected override void EmitHaltRecoveryStmt(Statement body, string haltMessageVarName, Statement recoveryBody, ConcreteSyntaxTree wr) {
      var tryBlock = wr.NewBlock("try");
      TrStmt(body, tryBlock);
      var catchBlock = wr.NewBlock("catch (e)");
      var ifBlock = catchBlock.NewBlock("if (e instanceof _dafny.HaltException)");
      ifBlock.Write($"let {haltMessageVarName} = ");
      if (UnicodeCharEnabled) {
        ifBlock.Write("_dafny.Seq.UnicodeFromString(e.message)");
      } else {
        ifBlock.Write("e.message");
      }
      ifBlock.WriteLine(";");

      TrStmt(recoveryBody, ifBlock);
      var elseBlock = catchBlock.NewBlock("else");
      elseBlock.WriteLine("throw e");
    }

    public string ToStringLiteral(string s) {
      var wr = new ConcreteSyntaxTree();
      EmitStringLiteral(s, false, wr);
      return wr.ToString();
    }
  }
}
