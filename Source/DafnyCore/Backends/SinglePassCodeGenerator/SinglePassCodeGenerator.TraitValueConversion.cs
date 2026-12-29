//-----------------------------------------------------------------------------
//
// Copyright by the contributors to the Dafny Project
// SPDX-License-Identifier: MIT
//
//-----------------------------------------------------------------------------
using System;
using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;
using static Microsoft.Dafny.GeneratorErrors;

namespace Microsoft.Dafny.Compilers {
  /// <summary>
  /// A value of a newtype that extends a trait has two representations at run time: the one of its base type and, where it is
  /// used as a value of the trait, a boxed one (see Type.HasFatPointer). This part of the code generator decides, for any two
  /// types, whether a value of the one must change its representation to become a value of the other, and emits that change.
  ///
  /// It is used by the target languages where ConvertsTraitValues holds. For C#, see CsharpCodeGenerator.EmitDowncast, which
  /// uses the DowncastClone methods of its statically typed collections and datatypes.
  /// </summary>
  public abstract partial class SinglePassCodeGenerator {

    /// <summary>
    /// Whether this part of the code generator emits the conversions between a newtype and its traits that are below the top
    /// level of a type, and those of type parameters.
    /// </summary>
    protected virtual bool ConvertsTraitValues => false;

    protected enum TraitValueConversionKind {
      /// <summary>Both types use the same representation.</summary>
      None,
      /// <summary>Some value is of a newtype on one side and of a trait on the other. EmitCoercionIfNecessary emits this conversion.</summary>
      Newtype,
      /// <summary>
      /// As Newtype, but some value is of a type parameter, whose type descriptor says how to convert it. EmitDowncastIfNecessary
      /// emits this conversion, because the types that are given to EmitCoercionIfNecessary can mention the type parameters
      /// of the callee, which are out of scope at the call.
      /// </summary>
      TypeParameter
    }

    // The conversions of recursive datatypes that are being generated, with the names of the functions that do them
    private readonly List<(Type From, Type To, string Name)> datatypeConversions = [];
    private readonly HashSet<string> usedDatatypeConversions = [];

    // How often a datatype may contain itself with ever larger type arguments. If a type exceeds this, there is probably no end to it.
    private const int MaxDatatypeConversionGrowth = 4;

    /// <summary>
    /// A type parameter that is bounded by a trait can be instantiated by a newtype. Generic code can box such a value only
    /// if it is told how. So, the type parameter gets a type descriptor. The callers of extern declarations are not affected.
    /// </summary>
    protected bool HasTraitValueConversion(TypeParameter tp) {
      if (!ConvertsTraitValues && !ConvertsBoxedTypeArguments) {
        return false;
      }
      if (!tp.TypeBounds.Any(bound => bound.IsTraitType && !bound.IsRefType)) {
        return false;
      }
      if (tp.Parent is MemberDecl member) {
        for (var m = member; m != null; m = m.OverriddenMember) {
          if (m.IsExtern(Options) || m.EnclosingClass.IsExtern(Options)) {
            return false;
          }
        }
        return true;
      }
      return tp.Parent is not TopLevelDecl decl || (!decl.IsExtern(Options) && (decl is not IteratorDecl || IteratorsHaveTypeDescriptors));
    }

    /// <summary>
    /// Whether an iterator can use the type descriptors of its type parameters.
    /// </summary>
    protected virtual bool IteratorsHaveTypeDescriptors => false;

    /// <summary>
    /// Returns "type", the type of a formal parameter of a callee, for use by the caller. There, the type parameters of the callee, which
    /// are the keys of "typeArguments", have no type descriptors. So, they are replaced by others that need none.
    /// </summary>
    private Type OutsideScope(Type type, Dictionary<TypeParameter, Type> typeArguments) {
      var replacements = typeArguments.Keys.Where(HasTraitValueConversion).ToDictionary(tp => tp,
        tp => (Type)new UserDefinedType(tp.Origin, new TypeParameter(tp.Origin, tp.NameNode, tp.VarianceSyntax) { Parent = tp.Parent }));
      return replacements.Count == 0 ? type : type.Subst(replacements);
    }

    protected TypeParameter/*?*/ TypeParameterWithTraitValueConversion(Type type) {
      return type.NormalizeExpand().AsTypeParameter is { } tp && (HasTraitValueConversion(tp) || LacksTraitValueConversion(tp)) ? tp : null;
    }

    /// <summary>
    /// Whether "tp" can be instantiated by a newtype whose values cannot be boxed.
    /// </summary>
    private bool LacksTraitValueConversion(TypeParameter/*?*/ tp) {
      return tp?.Parent is IteratorDecl && ConvertsTraitValues && !IteratorsHaveTypeDescriptors &&
             tp.TypeBounds.Any(bound => bound.IsTraitType && !bound.IsRefType);
    }

    /// <summary>
    /// Whether every type parameter in "type" has a type descriptor, so that a type descriptor of "type" can be written.
    /// </summary>
    protected bool TypeParametersHaveDescriptors(Type type) {
      type = type.NormalizeExpand();
      return type.AsTypeParameter is { } tp ? NeedsTypeDescriptor(tp) : type.TypeArgs.TrueForAll(TypeParametersHaveDescriptors);
    }

    /// <summary>
    /// The type descriptor to pass for "formal", which is instantiated with "actual" and for which HasTraitValueConversion holds.
    /// The descriptor is needed for its default value if "formal" asks for one. The descriptor of a datatype uses the default
    /// values of the type arguments that occur in the default value of the datatype, even if "formal" doesn't ask for a default
    /// value. So, the descriptor has a default value whenever that can be written.
    /// </summary>
    private string TypeDescriptorWithTraitValueConversion(TypeParameter formal, Type actual, ConcreteSyntaxTree wr, IOrigin tok) {
      var hasDefault = formal.Characteristics.HasCompiledValue || AllTypeParametersHaveDescriptors ||
                       (actual.GetAutoInit() == Type.AutoInitInfo.CompilableValue && TypeParametersHaveDescriptors(actual));
      if (actual.HasFatPointer) {
        return WithTypeKeyIfNeeded(BoxedNewtypeDescriptor(actual, hasDefault, wr, tok), actual, wr, tok);
      }
      // The descriptor of any other type is needed only for its default value and, if there is one, its key
      if (hasDefault || TypeParameterWithTraitValueConversion(actual) != null) {
        return TypeDescriptor(actual, wr, tok);
      }
      return typeDescriptorsHaveKeys ? WithTypeKeyIfNeeded(MissingTypeDescriptor(actual, wr, tok), actual, wr, tok) : NoTypeDescriptor;
    }

    /// <summary>
    /// Whether the target language passes a type descriptor for every type parameter, not just when it needs a default value.
    /// </summary>
    protected virtual bool AllTypeParametersHaveDescriptors => false;

    /// <summary>
    /// What is passed as the type descriptor of a type that has neither a default value nor a boxed representation.
    /// </summary>
    protected virtual string NoTypeDescriptor => "null";

    /// <summary>
    /// "NoTypeDescriptor" as an expression from which the target compiler can infer "type".
    /// </summary>
    protected virtual string MissingTypeDescriptor(Type type, ConcreteSyntaxTree wr, IOrigin tok) => NoTypeDescriptor;

    /// <summary>
    /// The type descriptor for "type", which is a newtype that extends a trait, together with the functions that box and unbox it.
    /// </summary>
    protected virtual string BoxedNewtypeDescriptor(Type type, bool hasDefault, ConcreteSyntaxTree wr, IOrigin tok) {
      var box = ProtectedFreshId("_x");
      var unbox = ProtectedFreshId("_x");
      return RuntimeCall("BoxedNewtypeDescriptor", hasDefault ? TypeDescriptorWithoutKey(type, wr, tok) : NoTypeDescriptor,
        UntypedLambda(box, UntypedToFatPointer(type, box, wr, tok)), UntypedLambda(unbox, UntypedFromFatPointer(type, unbox, wr, tok)));
    }

    /// <summary>
    /// Inside a member that is inherited from a generic trait, the type parameters of the trait stand for their instantiations.
    /// </summary>
    private Type InstantiateInheritedTypeParameter(Type type) {
      while (thisContext != null && type.NormalizeExpand().AsTypeParameter is { } tp &&
             thisContext.ParentFormalTypeParametersToActuals.TryGetValue(tp, out var actual)) {
        type = actual;
      }
      return type;
    }

    protected TraitValueConversionKind GetTraitValueConversion(Type/*?*/ from, Type/*?*/ to) {
      if (from == null || to == null) {
        return TraitValueConversionKind.None;
      }
      from = InstantiateInheritedTypeParameter(from);
      to = InstantiateInheritedTypeParameter(to);
      if (ChangesBoxing(from, to)) {
        return TraitValueConversionKind.Newtype;
      }
      if ((to.IsTraitType && TypeParameterWithTraitValueConversion(from) != null) ||
          (from.IsTraitType && TypeParameterWithTraitValueConversion(to) != null)) {
        return TraitValueConversionKind.TypeParameter;
      }
      if (from.IsRefType || to.IsRefType || from.TypeArgs.Count == 0 && from.NormalizeExpand().TypeArgs.Count == 0 && from.AsNewtype == null) {
        // Type arguments of reference types are invariant
        return TraitValueConversionKind.None;
      }

      var simplifiedFrom = DatatypeWrapperEraser.SimplifyType(Options, from);
      var simplifiedTo = DatatypeWrapperEraser.SimplifyType(Options, to);
      if (!simplifiedFrom.Equals(from.NormalizeExpand()) || !simplifiedTo.Equals(to.NormalizeExpand())) {
        return GetTraitValueConversion(simplifiedFrom, simplifiedTo);
      }
      from = simplifiedFrom.NormalizeToAncestorType();
      to = simplifiedTo.NormalizeToAncestorType();
      if (from.IsRefType || to.IsRefType || !Type.SameHead(from, to)) {
        return TraitValueConversionKind.None;
      }
      return Enumerable.Zip(from.TypeArgs, to.TypeArgs, GetTraitValueConversion).Prepend(TraitValueConversionKind.None).Max();
    }

    /// <summary>
    /// Whether a value of type "from" must change its representation, in full or in part, to become a value of type "to".
    /// </summary>
    protected bool ConvertsTraitValue(Type from, Type to) {
      return GetTraitValueConversion(from, to) != TraitValueConversionKind.None;
    }

    /// <summary>
    /// The type arguments of the datatype value that "pat" takes apart, where "rhsType" is the type of that value. The resolver infers the
    /// type arguments of the pattern from the types of its variables. If a variable is declared with a trait as its type and the value
    /// contains a newtype there, then the type arguments are those of the value, and the variable converts the component that it gets.
    /// </summary>
    private List<Type> PatternTypeArguments<VT>(CasePattern<VT> pat, Type rhsType, out bool convertsComponents) where VT : class, IVariable {
      var inferred = ((DatatypeValue)pat.Expr).InferredTypeArgs;
      var valueType = rhsType.AsDatatype == null ? NewtypeOperationView.Get(rhsType).BaseType ?? rhsType : rhsType;
      var actual = valueType.NormalizeExpand().TypeArgs;
      convertsComponents = valueType.AsDatatype == pat.Ctor.EnclosingDatatype && actual.Count == inferred.Count &&
                           actual.Zip(inferred).Any(pair => ConvertsPatternVariable(pair.First, pair.Second));
      return convertsComponents ? actual : inferred;
    }

    private bool ConvertsPatternVariable(Type from, Type to) {
      return (ConvertsTraitValues || ConvertsBoxedTypeArguments) && ConvertsTraitValue(from, to);
    }

    /// <summary>
    /// Emits the conversion from "from" to "to" if it converts values of a newtype below the top level of these types.
    /// </summary>
    protected bool EmitNestedNewtypeConversion(Type/*?*/ from, Type/*?*/ to, IOrigin tok, ref ConcreteSyntaxTree wr) {
      if (ConvertsTraitValues && GetTraitValueConversion(from, to) == TraitValueConversionKind.Newtype && !ChangesBoxing(from, to)) {
        wr = EmitTraitValueConversion(from, to, tok, wr);
        return true;
      }
      return false;
    }

    /// <summary>
    /// To be used after EmitCoercionIfNecessary where EmitDowncastIfNecessary is not used and where "from" and "to" are types of the
    /// current scope, which means that they mention no type parameters of a callee.
    /// </summary>
    protected ConcreteSyntaxTree EmitTypeParameterConversionIfNecessary(Type/*?*/ from, Type/*?*/ to, IOrigin tok, ConcreteSyntaxTree wr) {
      if (ConvertsTraitValues && GetTraitValueConversion(from, to) == TraitValueConversionKind.TypeParameter) {
        return EmitTraitValueConversion(from, to, tok, wr);
      }
      return wr;
    }

    /// <summary>
    /// Emits the conversion from "from" to "to", for which GetTraitValueConversion is not None. Returns a writer for the value to be converted.
    /// </summary>
    private ConcreteSyntaxTree EmitTraitValueConversion(Type from, Type to, IOrigin tok, ConcreteSyntaxTree wr) {
      const string hole = "@value@";
      from = DatatypeWrapperEraser.SimplifyType(Options, InstantiateInheritedTypeParameter(from));
      to = DatatypeWrapperEraser.SimplifyType(Options, InstantiateInheritedTypeParameter(to));
      if (ChangesBoxing(from, to)) {
        // This is a type argument of a datatype wrapper that has been erased
        return EmitDowncastIfNecessary(from, to, tok, EmitCoercionIfNecessary(from, to, tok, wr));
      }
      var conversion = CastFromUntyped(to, ConvertUntyped(from, to, ToUntyped(hole), tok, wr), wr, tok);
      var position = conversion.IndexOf(hole, StringComparison.Ordinal);
      if (position < 0) {
        // An error has been reported
        return new ConcreteSyntaxTree();
      }
      wr.Write("{0}", conversion[..position]);
      var w = wr.Fork();
      wr.Write("{0}", conversion[(position + hole.Length)..]);
      return w;
    }

    /// <summary>
    /// Returns an expression that converts "value" from "from" to "to". Both "value" and the result are expressions of the most general
    /// type in the target language. The result contains "value" once, not inside a function.
    /// </summary>
    private string ConvertUntyped(Type from, Type to, string value, IOrigin tok, ConcreteSyntaxTree wr) {
      if (GetTraitValueConversion(from, to) == TraitValueConversionKind.None) {
        return value;
      }
      from = DatatypeWrapperEraser.SimplifyType(Options, InstantiateInheritedTypeParameter(from));
      to = DatatypeWrapperEraser.SimplifyType(Options, InstantiateInheritedTypeParameter(to));
      if (from.HasFatPointer && to.IsTraitType) {
        return UntypedToFatPointer(from, value, wr, tok);
      }
      if (from.IsTraitType && to.HasFatPointer) {
        return UntypedFromFatPointer(to, value, wr, tok);
      }
      if (LacksTraitValueConversion((from.IsTraitType ? to : from).AsTypeParameter)) {
        Error(ErrorId.c_unsupported_feature, tok, wr,
          "converting '{0}' to '{1}' is not supported in an iterator, because values of a newtype and of a trait it extends are represented differently", from, to);
        return value;
      }
      if (to.IsTraitType) {
        return RuntimeCall("ToTraitValue", TypeDescriptor(from, wr, tok), value);
      }
      if (from.IsTraitType) {
        return RuntimeCall("FromTraitValue", TypeDescriptor(to, wr, tok), value);
      }

      from = from.NormalizeToAncestorType();
      to = to.NormalizeToAncestorType();
      Contract.Assert(Type.SameHead(from, to));
      if (from.IsArrowType) {
        return ConvertUntypedFunction(from.AsArrowType, to.AsArrowType, value, tok, wr);
      }
      if (from is SeqType fromSeq && to is SeqType toSeq) {
        return ConvertUntypedSequence(toSeq, value, ConverterFunction(fromSeq.Arg, toSeq.Arg, tok, wr), wr, tok);
      }
      if (from is MapType fromMap && to is MapType toMap &&
          GetTraitValueConversion(fromMap.Domain, toMap.Domain) == TraitValueConversionKind.None) {
        return RuntimeCall("ConvertMapValues", value, ConverterFunction(fromMap.Range, toMap.Range, tok, wr));
      }
      if (from.AsDatatype is IndDatatypeDecl dt) {
        return ConvertUntypedDatatype(dt, from, to, value, tok, wr);
      }
      // The elements of sets and multisets and the keys of maps are compared with each other, which the resolver does not allow for values
      // of a trait. For a codatatype, the conversion would have to be lazy.
      Error(ErrorId.c_unsupported_feature, tok, wr,
        "converting '{0}' to '{1}' is not supported, because values of a newtype and of a trait it extends are represented differently", from, to);
      return value;
    }

    private string ConverterFunction(Type from, Type to, IOrigin tok, ConcreteSyntaxTree wr) {
      var x = ProtectedFreshId("_x");
      return UntypedLambda(x, ConvertUntyped(from, to, x, tok, wr));
    }

    private string ConvertUntypedDatatype(IndDatatypeDecl dt, Type from, Type to, string value, IOrigin tok, ConcreteSyntaxTree wr) {
      foreach (var conversion in datatypeConversions) {
        if (conversion.From.Equals(from) && conversion.To.Equals(to)) {
          usedDatatypeConversions.Add(conversion.Name);
          return UntypedCall(conversion.Name, value);
        }
      }
      var size = 0;
      var growth = 0;
      foreach (var outerSize in datatypeConversions.Where(conversion => conversion.From.AsDatatype == dt).Select(conversion => TypeSize(conversion.From)).Append(TypeSize(from))) {
        if (size < outerSize) {
          size = outerSize;
          growth++;
        }
      }
      if (growth > MaxDatatypeConversionGrowth) {
        Error(ErrorId.c_unsupported_feature, tok, wr,
          "converting '{0}' to '{1}' is not supported, because the datatype refers to itself with different type arguments",
          datatypeConversions[0].From, datatypeConversions[0].To);
        return value;
      }

      var self = ProtectedFreshId("_convert");
      datatypeConversions.Add((from, to, self));
      var x = ProtectedFreshId("_x");
      var source = CastFromUntyped(from, x, wr, tok);
      var fromMap = TypeParameter.SubstitutionMap(dt.TypeArgs, from.TypeArgs);
      var toMap = TypeParameter.SubstitutionMap(dt.TypeArgs, to.TypeArgs);
      var cases = new List<(string Test, string Result)>();
      var ctors = dt.Ctors.Where(ctor => !ctor.IsGhost).ToList();
      foreach (var ctor in ctors) {
        var arguments = new List<string>();
        foreach (var formal in ctor.Formals.Where(formal => !formal.IsGhost)) {
          arguments.Add(ConvertDatatypeField(formal, arguments.Count, ctor, from, source,
            formal.Type.Subst(fromMap), formal.Type.Subst(toMap), tok, wr));
        }
        var sep = "";
        var typeDescriptors = new ConcreteSyntaxTree();
        WriteTypeDescriptors(dt, to.TypeArgs, typeDescriptors, ref sep);
        var result = new ConcreteSyntaxTree();
        var datatypeValue = new DatatypeValue(tok, dt.Name, ctor.Name, new List<ActualBinding>()) {
          Ctor = ctor,
          InferredTypeArgs = to.TypeArgs,
          Type = to
        };
        EmitDatatypeValue(datatypeValue, typeDescriptors.ToString(), string.Join(", ", arguments), result);
        var test = new ConcreteSyntaxTree();
        if (ctor != ctors[^1]) {
          EmitConstructorCheck(source, ctor, test);
        }
        cases.Add((test.ToString(), result.ToString()));
      }
      datatypeConversions.RemoveAt(datatypeConversions.Count - 1);

      var body = UntypedCases(x, cases);
      if (usedDatatypeConversions.Remove(self)) {
        return UntypedCall(RuntimeCall("RecursiveConversion", UntypedFunctional(self, body)), value);
      }
      return UntypedCall(body, value);
    }

    private static int TypeSize(Type type) {
      return 1 + type.NormalizeExpand().TypeArgs.Sum(TypeSize);
    }

    /// <summary>
    /// Returns the non-ghost argument number "index" for the constructor "ctor" of the converted datatype value.
    /// </summary>
    private string ConvertDatatypeField(Formal formal, int index, DatatypeCtor ctor, Type datatype, string source, Type from, Type to,
      IOrigin tok, ConcreteSyntaxTree wr) {
      var field = new ConcreteSyntaxTree();
      var convert = ConvertsTraitValue(from, to);
      EmitDestructor(w => w.Write("{0}", source), formal, index, ctor, () => SelectNonGhost(ctor.EnclosingDatatype, datatype.TypeArgs),
        ConvertedFieldType(formal, from, convert), field);
      return convert
        ? CastToFieldType(formal, to, ConvertUntyped(from, to, ToUntyped(field.ToString()), tok, wr), wr, tok)
        : field.ToString();
    }

    /// <summary>
    /// The type to give to EmitDestructor so that it selects a field, whose instantiated type is "from", in the form that is suitable
    /// for ConvertUntyped, if "convert" holds, or else in the form in which the field is stored.
    /// </summary>
    protected virtual Type/*?*/ ConvertedFieldType(Formal formal, Type from, bool convert) {
      return from;
    }

    /// <summary>
    /// Casts "value" from the most general type in the target language to that of the parameter "formal" of a datatype constructor.
    /// </summary>
    protected virtual string CastToFieldType(Formal formal, Type instantiatedType, string value, ConcreteSyntaxTree wr, IOrigin tok) {
      return CastFromUntyped(instantiatedType, value, wr, tok);
    }

    /// <summary>
    /// Returns "f", which converts values of type "from", as a function that converts arguments and results.
    /// </summary>
    private string ConvertUntypedFunction(ArrowType from, ArrowType to, string value, IOrigin tok, ConcreteSyntaxTree wr) {
      var f = ProtectedFreshId("_f");
      var parameters = from.Args.ConvertAll(_ => ProtectedFreshId("_a"));
      var arguments = Enumerable.Range(0, from.Arity)
        .Select(i => CastFunctionValue(from.Args[i], ConvertUntyped(to.Args[i], from.Args[i], ToUntyped(parameters[i]), tok, wr), wr, tok)).ToList();
      var call = FunctionValueCall(from, f, arguments, wr, tok);
      var result = CastFunctionValue(to.Result, ConvertUntyped(from.Result, to.Result, ToUntyped(call), tok, wr), wr, tok);
      return UntypedCall(UntypedLambda(f, FunctionValue(to, parameters, result, wr, tok)), value);
    }

    // --------------------- The following are defined by the target languages where ConvertsTraitValues holds ---------------------

    /// <summary>
    /// A call to a function of the runtime library.
    /// </summary>
    protected virtual string RuntimeCall(string function, params string[] arguments) {
      return $"_dafny.{function}({string.Join(", ", arguments)})";
    }

    /// <summary>
    /// A function from the most general type of the target language to itself.
    /// </summary>
    protected virtual string UntypedLambda(string parameter, string body) {
      throw new Cce.UnreachableException();
    }

    /// <summary>
    /// A function from functions given by UntypedLambda to functions given by UntypedLambda.
    /// </summary>
    protected virtual string UntypedFunctional(string parameter, string body) {
      return UntypedLambda(parameter, body);
    }

    /// <summary>
    /// A function from the most general type of the target language to itself that returns the result of the first case whose test holds.
    /// The last test is empty.
    /// </summary>
    protected virtual string UntypedCases(string parameter, List<(string Test, string Result)> cases) {
      throw new Cce.UnreachableException();
    }

    /// <summary>
    /// Applies a function given by UntypedLambda.
    /// </summary>
    protected virtual string UntypedCall(string function, string argument) {
      return $"({function})({argument})";
    }

    /// <summary>
    /// Starts the arguments of the constructor of the boxed representation of "type". The result is the writer for the value. A boxed
    /// value has the type descriptors of the type parameters of its newtype, because the trait members that it implements can need them.
    /// </summary>
    protected ConcreteSyntaxTree EmitBoxedNewtypeArguments(Type type, ConcreteSyntaxTree wr) {
      var udt = (UserDefinedType)type.NormalizeExpand();
      var wArguments = wr.ForkInParens();
      var separator = "";
      EmitTypeDescriptorsActuals(TypeArgumentInstantiation.ListFromClass(udt.ResolvedClass, udt.TypeArgs), udt.Origin, wArguments, ref separator);
      wArguments.Write(separator);
      return wArguments;
    }

    protected virtual string UntypedToFatPointer(Type type, string value, ConcreteSyntaxTree wr, IOrigin tok) {
      var result = new ConcreteSyntaxTree();
      ToFatPointer(type, result).Write("{0}", value);
      return result.ToString();
    }

    protected virtual string UntypedFromFatPointer(Type type, string value, ConcreteSyntaxTree wr, IOrigin tok) {
      var result = new ConcreteSyntaxTree();
      FromFatPointer(type, result).Write("{0}", value);
      return result.ToString();
    }

    /// <summary>
    /// Casts "value" from any type to the most general type of the target language.
    /// </summary>
    protected virtual string ToUntyped(string value) {
      return value;
    }

    /// <summary>
    /// Casts "value" from the most general type of the target language to "type".
    /// </summary>
    protected virtual string CastFromUntyped(Type type, string value, ConcreteSyntaxTree wr, IOrigin tok) {
      return value;
    }

    /// <summary>
    /// Casts an argument or the result of a function value.
    /// </summary>
    protected virtual string CastFunctionValue(Type type, string value, ConcreteSyntaxTree wr, IOrigin tok) {
      return CastFromUntyped(type, value, wr, tok);
    }

    /// <summary>
    /// A function value of the given type.
    /// </summary>
    protected virtual string FunctionValue(ArrowType type, List<string> parameters, string body, ConcreteSyntaxTree wr, IOrigin tok) {
      throw new Cce.UnreachableException();
    }

    /// <summary>
    /// Applies "function", which is of the most general type of the target language, but holds a function value of type "type".
    /// </summary>
    protected virtual string FunctionValueCall(ArrowType type, string function, List<string> arguments, ConcreteSyntaxTree wr, IOrigin tok) {
      return $"{function}({string.Join(", ", arguments)})";
    }

    protected virtual string ConvertUntypedSequence(SeqType to, string value, string converter, ConcreteSyntaxTree wr, IOrigin tok) {
      return RuntimeCall("ConvertSequence", value, converter);
    }
  }
}
