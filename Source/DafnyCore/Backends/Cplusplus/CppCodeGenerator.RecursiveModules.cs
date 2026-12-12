// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT

using System;
using System.Collections.Generic;
using System.Linq;

namespace Microsoft.Dafny.Compilers;

partial class CppCodeGenerator {
  private bool RecursiveCompilation => Options.Get(CommonOptionBag.RecursiveModules);
  private ConcreteSyntaxTree recursiveDefaultWr;
  private ConcreteSyntaxTree recursiveHashWr;
  private ConcreteSyntaxTree recursiveBodyWr;
  private ConcreteSyntaxTree recursiveAliasWr;
  private readonly List<(TopLevelDecl Declaration, List<Type> Parents, ConcreteSyntaxTree Body)> recursiveClasses = [];

  // These factories belong to generated code, not to the shared runtime ABI.
  // Capture descriptors by value, so a forwarded default never retains a receiver.
  private bool recursiveCarrierDefaults;

  // Inherited storage has no qualified factory-placement contract. Preserve its
  // carrier-only representation and reject factory-dependent instantiations.
  private bool UsesCarrierDefaults(TopLevelDecl declaration) => declaration is ClassDecl cls &&
    cls.ParentTraitHeads.Any(parent => !parent.IsObjectTrait);

  protected override bool NeedsTypeDescriptor(TypeParameter parameter) => base.NeedsTypeDescriptor(parameter) &&
    (!RecursiveCompilation || parameter.Parent is not TopLevelDecl declaration || !UsesCarrierDefaults(declaration));
  private string DefaultFactoryName(TypeParameter parameter) => "_dafny_default_" + IdName(parameter);
  private string DefaultFactoryType(TypeParameter parameter) => "std::function<" + IdName(parameter) + "()>";
  private string DefaultFactoryFormals(IEnumerable<TypeParameter> parameters) => string.Join(", ",
    parameters.Where(NeedsTypeDescriptor).Select(tp => "[[maybe_unused]] " + DefaultFactoryType(tp) + " " + DefaultFactoryName(tp)));

  private string DefaultFactoryCapture(Type type) {
    var parameters = new HashSet<TypeParameter>();
    void Collect(Type current) {
      var normalized = current.NormalizeExpandKeepConstraints();
      if (normalized is UserDefinedType { ResolvedClass: TypeParameter parameter } && NeedsTypeDescriptor(parameter)) {
        parameters.Add(parameter);
      }
      foreach (var argument in normalized.TypeArgs) { Collect(argument); }
    }
    if (!recursiveCarrierDefaults) { Collect(type); }
    return "[" + string.Join(", ", parameters.OrderBy(IdName, StringComparer.Ordinal).Select(tp => DefaultFactoryName(tp) + " = " + DefaultFactoryName(tp))) + "]";
  }

  private string DefaultFactoryActuals(TopLevelDecl declaration, List<Type> arguments, ConcreteSyntaxTree writer, IOrigin origin) =>
    string.Join(", ", TypeArgumentInstantiation.ListFromClass(declaration, arguments)
      .Where(ta => NeedsTypeDescriptor(ta.Formal)).Select(ta => TypeDescriptor(ta.Actual, writer, origin)));

  private bool SupportsConstrainedDefaultFactories(Type type) {
    if (type.NormalizeExpandKeepConstraints() is UserDefinedType {
        ResolvedClass: SubsetTypeDecl { WitnessKind: SubsetTypeDecl.WKind.Compiled } subset
      } subsetType) {
      // A subset companion receives its own factories; its erased carrier still
      // has to satisfy the existing storage restrictions (notably inherited fields).
      var carrier = subset.RhsWithArgument(subsetType.TypeArgs);
      return !carrier.TypeArgs.Any(RequiresConstrainedDefaultDescriptor) || SupportsConstrainedDefaultFactories(carrier);
    }
    if (type.NormalizeExpand() is not UserDefinedType udt) { return type is SeqType or SetType or MapType; }
    // Trait and opaque views transport type arguments without introducing default storage.
    if (udt.ResolvedClass is TraitDecl or AbstractTypeDecl) { return true; }
    if (udt.ResolvedClass is NewtypeDecl { NativeType: not null }) { return true; }
    if (udt.ResolvedClass is DatatypeDecl datatype &&
        datatype.InvariantTypeDecl is not { WitnessKind: SubsetTypeDecl.WKind.Compiled }) { return true; }
    // An actual's default matters only when its receiving formal requests (0).
    // Keep this test per argument: another formal may legitimately need a factory.
    return TypeArgumentInstantiation.ListFromClass(udt.ResolvedClass, udt.TypeArgs)
      .All(ta => !ta.Formal.Characteristics.HasCompiledValue ||
        !RequiresConstrainedDefaultDescriptor(ta.Actual) ||
        udt.ResolvedClass is ClassDecl && NeedsTypeDescriptor(ta.Formal));
  }

  private bool RequiresConstrainedDefaultDescriptor(Type type) {
    var normalized = type.NormalizeExpandKeepConstraints();
    // The empty sequence carrier default does not consult element defaults.
    if (normalized is SeqType) { return false; }
    // A retained datatype wrapper carries its checked default in its own constructor.
    // Erasing it to its field type would lose that default without a descriptor.
    if (normalized is UserDefinedType { ResolvedClass: InvariantTypeDecl { Owner: DatatypeDecl datatype } }) {
      return DatatypeWrapperEraser.IsErasableDatatypeWrapper(Options, datatype, out _) ||
        type.TypeArgs.Any(RequiresConstrainedDefaultDescriptor);
    }
    return normalized is UserDefinedType { ResolvedClass: TypeParameter parameter } && NeedsTypeDescriptor(parameter) ||
      normalized.IsArrayType && normalized.IsNonNullRefType ||
      normalized is UserDefinedType {
      ResolvedClass: SubsetTypeDecl { WitnessKind: SubsetTypeDecl.WKind.Compiled } or
        NewtypeDecl { WitnessKind: SubsetTypeDecl.WKind.Compiled }
    } || type.TypeArgs.Any(RequiresConstrainedDefaultDescriptor);
  }

  private void FinishRecursiveDeclarations() {
    var emitted = new HashSet<TopLevelDecl>();
    void Emit(TopLevelDecl declaration) {
      if (!emitted.Add(declaration)) { return; }
      var entry = recursiveClasses.FirstOrDefault(c => ReferenceEquals(c.Declaration, declaration));
      if (entry.Body == null) { return; }
      foreach (var parent in entry.Parents) { if (parent.AsTraitType is { } trait) { Emit(trait); } }
      classDeclsWr.NewBlock("namespace " + declaration.EnclosingModuleDefinition.GetCompileName(Options)).Append(entry.Body);
    }
    foreach (var entry in recursiveClasses) { Emit(entry.Declaration); }
  }

  /// <summary>
  /// A value has one immutable, shared payload. All value wrappers are complete before
  /// any payload is defined, so every datatype edge, including a sibling or record
  /// edge, has finite layout. Copying remains a value operation, not reference equality.
  /// </summary>
  private IClassWriter DeclareRecursiveDatatype(DatatypeDecl dt, ConcreteSyntaxTree writer) {
    var name = IdProtect(dt.GetCompileName(Options));
    var args = InstantiateTemplate(dt.TypeArgs);
    var self = name + args;
    var full = dt.EnclosingModuleDefinition.GetCompileName(Options) + "::" + self;
    var template = DeclareTemplate(dt.TypeArgs);
    modDeclWr.WriteLine("{0} struct {1};", template, name);
    var declaration = dtDeclWr.NewBlock(template + " struct " + name, ";");
    declaration.WriteLine("struct Payload;");
    declaration.WriteLine("std::shared_ptr<const Payload> data;");
    declaration.WriteLine("explicit {0}(std::shared_ptr<const Payload> p) : data(std::move(p)) {{}}", name);
    declaration.WriteLine("{0}();", name);
    declaration.WriteLine("bool operator==(const {0}& other) const;", self);
    declaration.WriteLine("bool operator!=(const {0}& other) const {{ return !(*this == other); }}", self);
    declaration.WriteLine("size_t hash() const;");
    declaration.WriteLine("void print(std::ostream& out) const;");
    declaration.WriteLine("friend std::ostream& operator<<(std::ostream& out, const {0}& value) {{ value.print(out); return out; }}", self);
    var ctors = dt.Ctors.Where(c => !c.IsGhost).ToArray();
    foreach (var ctor in ctors) {
      declaration.WriteLine("static {0} create_{1}({2});", self, ctor.GetCompileName(Options), DeclareFormals(ctor.Formals));
      declaration.WriteLine("bool is_{0}() const;", DatatypeSubStructName(ctor));
      dtDeclWr.WriteLine("{0} inline bool is_{1}(const {2}& value) {{ return value.is_{1}(); }}",
        template, DatatypeSubStructName(ctor), self);
    }
    var destructors = ctors.SelectMany(c => c.Destructors).Distinct().Where(d => !d.IsGhost).ToArray();
    foreach (var destructor in destructors) {
      declaration.WriteLine("{0} dtor_{1}() const;", TypeName(destructor.Type, declaration, destructor.Origin), destructor.GetCompileName(Options));
    }
    var defaults = recursiveDefaultWr.NewBlock("template <" + TypeParameters(dt.TypeArgs) + "> struct get_default<" + full + ">", ";");
    defaults.WriteLine("static {0} call() {{ return {0}(); }}", full);
    var hash = recursiveHashWr.NewBlock("template <" + TypeParameters(dt.TypeArgs) + "> struct std::hash<" + full + ">", ";");
    hash.WriteLine("size_t operator()(const {0}& value) const {{ return value.hash(); }}", full);

    var bodies = recursiveBodyWr.NewBlock("namespace " + dt.EnclosingModuleDefinition.GetCompileName(Options));
    var payload = bodies.NewBlock(template + " struct " + self + "::Payload", ";");
    payload.WriteLine("std::variant<{0}> value;", string.Join(", ", ctors.Select(c => "std::tuple<" +
      string.Join(", ", c.Formals.Where(f => !f.IsGhost).Select(f => TypeName(f.Type, payload, f.Origin))) + ">")));
    payload.WriteLine("template<size_t I, typename... Args> explicit Payload(std::in_place_index_t<I> tag, Args... args) : value(tag, std::make_tuple(args...)) {{}}");
    for (var i = 0; i < ctors.Length; i++) {
      var ctor = ctors[i];
      var parameters = ctor.Formals.Where(f => !f.IsGhost).ToArray();
      var factory = bodies.NewBlock(template + " " + self + " " + self + "::create_" + ctor.GetCompileName(Options) + "(" + DeclareFormals(ctor.Formals) + ")");
      factory.WriteLine("return {0}(std::make_shared<Payload>(std::in_place_index<{1}>{2}));", self, i,
        string.Concat(parameters.Select((f, j) => ", " + FormalName(f, j))));
      bodies.NewBlock(template + " bool " + self + "::is_" + DatatypeSubStructName(ctor) + "() const")
        .WriteLine("return data->value.index() == {0};", i);
    }
    foreach (var destructor in destructors) {
      var body = bodies.NewBlock(template + " " + TypeName(destructor.Type, bodies, destructor.Origin) + " " + self + "::dtor_" + destructor.GetCompileName(Options) + "() const");
      for (var i = 0; i < ctors.Length; i++) {
        var fields = ctors[i].Formals.Where(f => !f.IsGhost).ToArray();
        var formal = destructor.CorrespondingFormals.FirstOrDefault(f => fields.Contains(f));
        if (formal != null) {
          body.WriteLine("if (data->value.index() == {0}) return std::get<{1}>(std::get<{0}>(data->value));", i, Array.IndexOf(fields, formal));
        }
      }
      body.WriteLine("throw std::logic_error(\"invalid datatype destructor\");");
    }
    var grounding = dt.GetGroundingCtor();
    // Keep the existing carrier-only C++ constructor available for native code.
    // Dafny defaults use the explicit grounding factory with source descriptors.
    recursiveCarrierDefaults = true;
    try {
      bodies.WriteLine(template);
      if (dt.InvariantTypeDecl is { WitnessKind: SubsetTypeDecl.WKind.Compiled } invariant) {
        var invariantType = UserDefinedType.FromTopLevelDecl(dt.Origin, invariant);
        bodies.WriteLine("{0}::{1}() : {0}({2}) {{}}", self, name, DefaultValue(invariantType, bodies, dt.Origin));
      } else {
        bodies.WriteLine("{0}::{1}() : {0}(create_{2}({3})) {{}}", self, name, grounding.GetCompileName(Options),
          string.Join(", ", grounding.Formals.Where(f => !f.IsGhost).Select(f => DefaultValue(f.Type, bodies, f.Origin))));
      }
    } finally {
      recursiveCarrierDefaults = false;
    }
    bodies.NewBlock(template + " bool " + self + "::operator==(const " + self + "& other) const")
      .WriteLine("return data == other.data || data->value == other.data->value;");
    var hashing = bodies.NewBlock(template + " size_t " + self + "::hash() const");
    hashing.WriteLine("size_t seed = data->value.index();");
    var printing = bodies.NewBlock(template + " void " + self + "::print(std::ostream& out) const");
    printing.WriteLine("out << std::boolalpha;");
    for (var i = 0; i < ctors.Length; i++) {
      var h = hashing.NewBlock("if (data->value.index() == " + i + ")");
      var p = printing.NewBlock("if (data->value.index() == " + i + ")");
      p.WriteLine("out << \"{0}.{1}\";", dt.FullDafnyName, ctors[i].Name);
      var fields = ctors[i].Formals.Where(f => !f.IsGhost).ToArray();
      for (var j = 0; j < fields.Length; j++) {
        h.WriteLine("hash_combine(seed, std::get<{0}>(std::get<{1}>(data->value)));", j, i);
        p.WriteLine("out << \"{0}\" << std::get<{1}>(std::get<{2}>(data->value));", j == 0 ? "(" : ", ", j, i);
      }
      if (fields.Length > 0) { p.WriteLine("out << \")\";"); }
    }
    hashing.WriteLine("return seed;");
    return new ClassWriter(name, this, declaration, writer, declaration, writer);
  }
}
