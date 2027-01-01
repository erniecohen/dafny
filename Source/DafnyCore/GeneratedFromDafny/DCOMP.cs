// Dafny program the_program compiled into C#
// To recompile, you will need the libraries
//     System.Runtime.Numerics.dll System.Collections.Immutable.dll
// but the 'dotnet' tool in .NET should pick those up automatically.
// Optionally, you may want to include compiler switches like
//     /debug /nowarn:162,164,168,183,219,436,1717,1718

using System;
using System.Numerics;
using System.Collections;
#pragma warning disable CS0164 // This label has not been referenced
#pragma warning disable CS0162 // Unreachable code detected
#pragma warning disable CS1717 // Assignment made to same variable

namespace DCOMP {


  public partial class COMP {
    public COMP() {
      this.recursiveForeign = false;
      this.error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.Default();
      this.optimizations = Dafny.Sequence<Func<RAST._IMod, RAST._IMod>>.Empty;
      this._rootType = Defs.RootType.Default();
      this._charType = Defs.CharType.Default();
      this._pointerType = Defs.PointerType.Default();
      this._syncType = Defs.SyncType.Default();
      this._rcDatatypeThis = RAST.Expr.Default();
      this._borrowedRcDatatypeThis = RAST.Expr.Default();
    }
    public RAST._IType Object(RAST._IType underlying) {
      if (((this).pointerType).is_Raw) {
        return RAST.__default.PtrType(underlying);
      } else {
        return RAST.__default.ObjectType(underlying);
      }
    }
    public bool recursiveForeign {get; set;}
    public Std.Wrappers._IOption<Dafny.ISequence<Dafny.Rune>> error {get; set;}
    public Dafny.ISequence<Func<RAST._IMod, RAST._IMod>> optimizations {get; set;}
    public void __ctor(Defs._ICharType charType, Defs._IPointerType pointerType, Defs._IRootType rootType, Defs._ISyncType syncType)
    {
      (this)._charType = charType;
      (this)._pointerType = pointerType;
      (this)._rootType = rootType;
      (this)._syncType = syncType;
      RAST._IPath _0_thisFilePath;
      if ((rootType).is_RootCrate) {
        _0_thisFilePath = RAST.__default.crate;
      } else {
        _0_thisFilePath = (RAST.__default.crate).MSel((rootType).dtor_moduleName);
      }
      (this).recursiveForeign = false;
      (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_None();
      (this).optimizations = Dafny.Sequence<Func<RAST._IMod, RAST._IMod>>.FromElements(ExpressionOptimization.__default.apply, FactorPathsOptimization.__default.apply(_0_thisFilePath));
      RAST._IExpr _1_rcExprLocal;
      _1_rcExprLocal = ((((syncType).is_NoSync) ? (RAST.__default.RcPath) : (RAST.__default.ArcPath))).AsExpr();
      RAST._IExpr _2_thisAsSelf;
      _2_thisAsSelf = ((_1_rcExprLocal).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("new"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements((RAST.__default.self).Clone()));
      (this)._rcDatatypeThis = _2_thisAsSelf;
      (this)._borrowedRcDatatypeThis = RAST.__default.Borrow(_2_thisAsSelf);
    }
    public bool HasAttribute(Dafny.ISequence<DAST._IAttribute> attributes, Dafny.ISequence<Dafny.Rune> name)
    {
      return Dafny.Helpers.Id<Func<Dafny.ISequence<DAST._IAttribute>, Dafny.ISequence<Dafny.Rune>, bool>>((_0_attributes, _1_name) => Dafny.Helpers.Quantifier<DAST._IAttribute>((_0_attributes).UniqueElements, false, (((_exists_var_0) => {
        DAST._IAttribute _2_attribute = (DAST._IAttribute)_exists_var_0;
        return ((_0_attributes).Contains(_2_attribute)) && ((((_2_attribute).dtor_name).Equals(_1_name)) && ((new BigInteger(((_2_attribute).dtor_args).Count)).Sign == 0));
      }))))(attributes, name);
    }
    public bool HasExternalTraitStorage(Dafny.ISequence<DAST._IAttribute> attributes) {
      return Dafny.Helpers.Id<Func<Dafny.ISequence<DAST._IAttribute>, bool>>((_0_attributes) => Dafny.Helpers.Quantifier<DAST._IAttribute>((_0_attributes).UniqueElements, false, (((_exists_var_0) => {
        DAST._IAttribute _1_attribute = (DAST._IAttribute)_exists_var_0;
        return ((_0_attributes).Contains(_1_attribute)) && ((((_1_attribute).dtor_name).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rust_trait_storage"))) && (((_1_attribute).dtor_args).Equals(Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("external")))));
      }))))(attributes);
    }
    public DafnyCompilerRustUtils._ISeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule> GenModule(DAST._IModule mod, Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> containingPath)
    {
      DafnyCompilerRustUtils._ISeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule> s = DafnyCompilerRustUtils.SeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule>.Default();
      _System._ITuple2<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISequence<Dafny.Rune>> _let_tmp_rhs0 = DafnyCompilerRustUtils.__default.DafnyNameToContainingPathAndName((mod).dtor_name, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements());
      Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _0_innerPath = _let_tmp_rhs0.dtor__0;
      Dafny.ISequence<Dafny.Rune> _1_innerName = _let_tmp_rhs0.dtor__1;
      Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _2_containingPath;
      _2_containingPath = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(containingPath, _0_innerPath);
      Dafny.ISequence<Dafny.Rune> _3_modName;
      _3_modName = Defs.__default.escapeName(_1_innerName);
      if (((mod).dtor_body).is_None) {
        s = DafnyCompilerRustUtils.GatheringModule.Wrap(Defs.__default.ContainingPathToRust(_2_containingPath), RAST.Mod.create_ExternMod(_3_modName));
      } else {
        Defs._IExternAttribute _4_optExtern;
        _4_optExtern = Defs.__default.ExtractExternMod(mod);
        Dafny.ISequence<RAST._IAttribute> _5_attributes;
        _5_attributes = Dafny.Sequence<RAST._IAttribute>.FromElements();
        if ((this).HasAttribute((mod).dtor_attributes, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rust_cfg_test"))) {
          _5_attributes = Dafny.Sequence<RAST._IAttribute>.FromElements(RAST.Attribute.CfgTest);
        }
        Dafny.ISequence<RAST._IModDecl> _6_body;
        DafnyCompilerRustUtils._ISeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule> _7_allmodules;
        Dafny.ISequence<RAST._IModDecl> _out0;
        DafnyCompilerRustUtils._ISeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule> _out1;
        (this).GenModuleBody(((mod).dtor_body).dtor_value, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(_2_containingPath, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(_1_innerName)), out _out0, out _out1);
        _6_body = _out0;
        _7_allmodules = _out1;
        if (((_4_optExtern).is_SimpleExtern) || ((this.recursiveForeign) && ((_4_optExtern).is_AdvancedExtern))) {
          if ((mod).dtor_requiresExterns) {
            _6_body = Dafny.Sequence<RAST._IModDecl>.Concat(Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_UseDecl(RAST.Use.create(RAST.Visibility.create_PUB(), ((((this).thisFile).MSel(Defs.__default.DAFNY__EXTERN__MODULE)).MSels(Defs.__default.SplitRustPathElement(Defs.__default.ReplaceDotByDoubleColon((_4_optExtern).dtor_overrideName), Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("")))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("*"))))), _6_body);
          }
        } else if ((_4_optExtern).is_AdvancedExtern) {
          (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Externs on modules can only have 1 string argument"));
        } else if ((_4_optExtern).is_UnsupportedExtern) {
          (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some((_4_optExtern).dtor_reason);
        }
        s = DafnyCompilerRustUtils.GatheringModule.MergeSeqMap(DafnyCompilerRustUtils.GatheringModule.Wrap(Defs.__default.ContainingPathToRust(_2_containingPath), RAST.Mod.create_Mod((mod).dtor_docString, _5_attributes, _3_modName, _6_body)), _7_allmodules);
      }
      return s;
    }
    public void GenModuleBody(Dafny.ISequence<DAST._IModuleItem> body, Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> containingPath, out Dafny.ISequence<RAST._IModDecl> s, out DafnyCompilerRustUtils._ISeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule> allmodules)
    {
      s = Dafny.Sequence<RAST._IModDecl>.Empty;
      allmodules = DafnyCompilerRustUtils.SeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule>.Default();
      s = Dafny.Sequence<RAST._IModDecl>.FromElements();
      allmodules = DafnyCompilerRustUtils.SeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule>.Empty();
      BigInteger _hi0 = new BigInteger((body).Count);
      for (BigInteger _0_i = BigInteger.Zero; _0_i < _hi0; _0_i++) {
        Dafny.ISequence<RAST._IModDecl> _1_generated = Dafny.Sequence<RAST._IModDecl>.Empty;
        DAST._IModuleItem _source0 = (body).Select(_0_i);
        {
          if (_source0.is_Module) {
            DAST._IModule _2_m = _source0.dtor_Module_a0;
            DafnyCompilerRustUtils._ISeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule> _3_mm;
            DafnyCompilerRustUtils._ISeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule> _out0;
            _out0 = (this).GenModule(_2_m, containingPath);
            _3_mm = _out0;
            allmodules = DafnyCompilerRustUtils.GatheringModule.MergeSeqMap(allmodules, _3_mm);
            _1_generated = Dafny.Sequence<RAST._IModDecl>.FromElements();
            goto after_match0;
          }
        }
        {
          if (_source0.is_Class) {
            DAST._IClass _4_c = _source0.dtor_Class_a0;
            Dafny.ISequence<RAST._IModDecl> _out1;
            _out1 = (this).GenClass(_4_c, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(containingPath, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements((_4_c).dtor_name)));
            _1_generated = _out1;
            goto after_match0;
          }
        }
        {
          if (_source0.is_Trait) {
            DAST._ITrait _5_t = _source0.dtor_Trait_a0;
            Dafny.ISequence<RAST._IModDecl> _out2;
            _out2 = (this).GenTrait(_5_t, containingPath);
            _1_generated = _out2;
            goto after_match0;
          }
        }
        {
          if (_source0.is_Newtype) {
            DAST._INewtype _6_n = _source0.dtor_Newtype_a0;
            Dafny.ISequence<RAST._IModDecl> _out3;
            _out3 = (this).GenNewtype(_6_n, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(containingPath, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements((_6_n).dtor_name)));
            _1_generated = _out3;
            goto after_match0;
          }
        }
        {
          if (_source0.is_SynonymType) {
            DAST._ISynonymType _7_s = _source0.dtor_SynonymType_a0;
            Dafny.ISequence<RAST._IModDecl> _out4;
            _out4 = (this).GenSynonymType(_7_s);
            _1_generated = _out4;
            goto after_match0;
          }
        }
        {
          DAST._IDatatype _8_d = _source0.dtor_Datatype_a0;
          Dafny.ISequence<RAST._IModDecl> _out5;
          _out5 = (this).GenDatatype(_8_d, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(containingPath, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements((_8_d).dtor_name)));
          _1_generated = _out5;
        }
      after_match0: ;
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, _1_generated);
      }
    }
    public void GenTypeParam(DAST._ITypeArgDecl tp, out DAST._IType typeArg, out RAST._ITypeParamDecl typeParam)
    {
      typeArg = DAST.Type.Default();
      typeParam = RAST.TypeParamDecl.Default();
      typeArg = DAST.Type.create_TypeArg((tp).dtor_name);
      bool _0_supportsEquality;
      _0_supportsEquality = false;
      bool _1_supportsDefault;
      _1_supportsDefault = false;
      Dafny.ISequence<RAST._IType> _2_genTpConstraint;
      _2_genTpConstraint = Dafny.Sequence<RAST._IType>.FromElements();
      BigInteger _hi0 = new BigInteger(((tp).dtor_bounds).Count);
      for (BigInteger _3_i = BigInteger.Zero; _3_i < _hi0; _3_i++) {
        DAST._ITypeArgBound _4_bound;
        _4_bound = ((tp).dtor_bounds).Select(_3_i);
        DAST._ITypeArgBound _source0 = _4_bound;
        {
          if (_source0.is_SupportsEquality) {
            _0_supportsEquality = true;
            goto after_match0;
          }
        }
        {
          if (_source0.is_SupportsDefault) {
            _1_supportsDefault = true;
            goto after_match0;
          }
        }
        {
          DAST._IType _5_typ = _source0.dtor_typ;
          RAST._IType _6_tpe;
          RAST._IType _out0;
          _out0 = (this).GenType(_5_typ, Defs.GenTypeContext.ForTraitParents());
          _6_tpe = _out0;
          RAST._IType _7_upcast__tpe;
          _7_upcast__tpe = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("UpcastBox"))).AsType()).Apply(Dafny.Sequence<RAST._IType>.FromElements(RAST.Type.create_DynType(_6_tpe)));
          _2_genTpConstraint = Dafny.Sequence<RAST._IType>.Concat(_2_genTpConstraint, Dafny.Sequence<RAST._IType>.FromElements(_7_upcast__tpe));
        }
      after_match0: ;
      }
      if (_1_supportsDefault) {
        _2_genTpConstraint = Dafny.Sequence<RAST._IType>.Concat(Dafny.Sequence<RAST._IType>.FromElements(RAST.__default.DefaultTrait), _2_genTpConstraint);
      }
      RAST._IType _8_dafnyType;
      if (_0_supportsEquality) {
        _8_dafnyType = RAST.__default.DafnyTypeEq;
      } else {
        _8_dafnyType = RAST.__default.DafnyType;
      }
      _2_genTpConstraint = Dafny.Sequence<RAST._IType>.Concat(Dafny.Sequence<RAST._IType>.FromElements(_8_dafnyType), _2_genTpConstraint);
      typeParam = RAST.TypeParamDecl.create(Defs.__default.escapeName(((tp).dtor_name)), _2_genTpConstraint);
    }
    public void GenTypeParameters(Dafny.ISequence<DAST._ITypeArgDecl> @params, out Dafny.ISequence<DAST._IType> typeParamsSeq, out Dafny.ISequence<RAST._IType> rTypeParams, out Dafny.ISequence<RAST._ITypeParamDecl> rTypeParamsDecls)
    {
      typeParamsSeq = Dafny.Sequence<DAST._IType>.Empty;
      rTypeParams = Dafny.Sequence<RAST._IType>.Empty;
      rTypeParamsDecls = Dafny.Sequence<RAST._ITypeParamDecl>.Empty;
      typeParamsSeq = Dafny.Sequence<DAST._IType>.FromElements();
      rTypeParams = Dafny.Sequence<RAST._IType>.FromElements();
      rTypeParamsDecls = Dafny.Sequence<RAST._ITypeParamDecl>.FromElements();
      if ((new BigInteger((@params).Count)).Sign == 1) {
        BigInteger _hi0 = new BigInteger((@params).Count);
        for (BigInteger _0_tpI = BigInteger.Zero; _0_tpI < _hi0; _0_tpI++) {
          DAST._ITypeArgDecl _1_tp;
          _1_tp = (@params).Select(_0_tpI);
          DAST._IType _2_typeArg;
          RAST._ITypeParamDecl _3_typeParam;
          DAST._IType _out0;
          RAST._ITypeParamDecl _out1;
          (this).GenTypeParam(_1_tp, out _out0, out _out1);
          _2_typeArg = _out0;
          _3_typeParam = _out1;
          RAST._IType _4_rType;
          RAST._IType _out2;
          _out2 = (this).GenType(_2_typeArg, Defs.GenTypeContext.@default());
          _4_rType = _out2;
          typeParamsSeq = Dafny.Sequence<DAST._IType>.Concat(typeParamsSeq, Dafny.Sequence<DAST._IType>.FromElements(_2_typeArg));
          rTypeParams = Dafny.Sequence<RAST._IType>.Concat(rTypeParams, Dafny.Sequence<RAST._IType>.FromElements(_4_rType));
          rTypeParamsDecls = Dafny.Sequence<RAST._ITypeParamDecl>.Concat(rTypeParamsDecls, Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(_3_typeParam));
        }
      }
    }
    public bool IsSameResolvedTypeAnyArgs(DAST._IResolvedType r1, DAST._IResolvedType r2)
    {
      return (((r1).dtor_path).Equals((r2).dtor_path)) && (object.Equals((r1).dtor_kind, (r2).dtor_kind));
    }
    public bool IsSameResolvedType(DAST._IResolvedType r1, DAST._IResolvedType r2)
    {
      return ((this).IsSameResolvedTypeAnyArgs(r1, r2)) && (((r1).dtor_typeArgs).Equals((r2).dtor_typeArgs));
    }
    public Dafny.ISet<Dafny.ISequence<Dafny.Rune>> GatherTypeParamNames(Dafny.ISet<Dafny.ISequence<Dafny.Rune>> types, RAST._IType typ)
    {
      return (typ).Fold<Dafny.ISet<Dafny.ISequence<Dafny.Rune>>>(types, ((System.Func<Dafny.ISet<Dafny.ISequence<Dafny.Rune>>, RAST._IType, Dafny.ISet<Dafny.ISequence<Dafny.Rune>>>)((_0_types, _1_currentType) => {
        return (((_1_currentType).is_TIdentifier) ? (Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_0_types, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements((_1_currentType).dtor_name))) : (_0_types));
      })));
    }
    public void GenField(DAST._IField @field, out RAST._IField rfield, out RAST._IAssignIdentifier fieldInit, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> usedTypeParams)
    {
      rfield = RAST.Field.Default();
      fieldInit = RAST.AssignIdentifier.Default();
      usedTypeParams = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      usedTypeParams = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
      RAST._IType _0_fieldType;
      RAST._IType _out0;
      _out0 = (this).GenType(((@field).dtor_formal).dtor_typ, Defs.GenTypeContext.@default());
      _0_fieldType = _out0;
      if (!((@field).dtor_isConstant)) {
        _0_fieldType = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Field"))).AsType()).Apply(Dafny.Sequence<RAST._IType>.FromElements(_0_fieldType));
      }
      usedTypeParams = (this).GatherTypeParamNames(usedTypeParams, _0_fieldType);
      Dafny.ISequence<Dafny.Rune> _1_fieldRustName;
      _1_fieldRustName = Defs.__default.escapeVar(((@field).dtor_formal).dtor_name);
      rfield = RAST.Field.create(RAST.Visibility.create_PUB(), RAST.Formal.create(_1_fieldRustName, _0_fieldType));
      Std.Wrappers._IOption<DAST._IExpression> _source0 = (@field).dtor_defaultValue;
      {
        if (_source0.is_Some) {
          DAST._IExpression _2_e = _source0.dtor_value;
          {
            RAST._IExpr _3_expr;
            Defs._IOwnership _4___v0;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _5___v1;
            RAST._IExpr _out1;
            Defs._IOwnership _out2;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out3;
            (this).GenExpr(_2_e, Defs.SelfInfo.create_NoSelf(), Defs.Environment.Empty(), Defs.Ownership.create_OwnershipOwned(), out _out1, out _out2, out _out3);
            _3_expr = _out1;
            _4___v0 = _out2;
            _5___v1 = _out3;
            fieldInit = RAST.AssignIdentifier.create(_1_fieldRustName, _3_expr);
          }
          goto after_match0;
        }
      }
      {
        {
          RAST._IExpr _6_default;
          _6_default = RAST.__default.std__default__Default__default;
          if ((_0_fieldType).IsObjectOrPointer()) {
            _6_default = (_0_fieldType).ToNullExpr();
          }
          fieldInit = RAST.AssignIdentifier.create(_1_fieldRustName, _6_default);
        }
      }
    after_match0: ;
    }
    public void GetName(Dafny.ISequence<DAST._IAttribute> attributes, Dafny.ISequence<Dafny.Rune> name, Dafny.ISequence<Dafny.Rune> kind, out Dafny.ISequence<Dafny.Rune> rName, out Defs._IExternAttribute @extern)
    {
      rName = Dafny.Sequence<Dafny.Rune>.Empty;
      @extern = Defs.ExternAttribute.Default();
      @extern = Defs.__default.ExtractExtern(attributes, name);
      if (((@extern).is_SimpleExtern) || (((this.recursiveForeign) && ((kind).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("classes")))) && ((@extern).is_AdvancedExtern))) {
        rName = (@extern).dtor_overrideName;
      } else {
        rName = Defs.__default.escapeName(name);
        if ((@extern).is_AdvancedExtern) {
          (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Multi-argument externs not supported for "), kind), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" yet")));
        }
      }
    }
    public Dafny.ISequence<RAST._IModDecl> GenTraitImplementations(Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> classPath, Dafny.ISequence<RAST._IType> rTypeParams, Dafny.ISequence<RAST._ITypeParamDecl> rTypeParamsDecls, Dafny.ISequence<DAST._IType> superTraitTypes, Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> traitBodies, Defs._IExternAttribute @extern, bool supportsEquality, Dafny.ISequence<Dafny.Rune> kind)
    {
      Dafny.ISequence<RAST._IModDecl> s = Dafny.Sequence<RAST._IModDecl>.Empty;
      s = Dafny.Sequence<RAST._IModDecl>.FromElements();
      RAST._IPath _0_genPath;
      RAST._IPath _out0;
      _out0 = (this).GenPath(classPath, true);
      _0_genPath = _out0;
      RAST._IType _1_genSelfPath;
      _1_genSelfPath = (_0_genPath).AsType();
      RAST._IExpr _2_genPathExpr;
      _2_genPathExpr = (_0_genPath).AsExpr();
      BigInteger _hi0 = new BigInteger((superTraitTypes).Count);
      for (BigInteger _3_i = BigInteger.Zero; _3_i < _hi0; _3_i++) {
        DAST._IType _4_superTraitType;
        _4_superTraitType = (superTraitTypes).Select(_3_i);
        DAST._IType _source0 = _4_superTraitType;
        {
          if (_source0.is_UserDefined) {
            DAST._IResolvedType resolved0 = _source0.dtor_resolved;
            Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _5_traitPath = resolved0.dtor_path;
            Dafny.ISequence<DAST._IType> _6_typeArgs = resolved0.dtor_typeArgs;
            DAST._IResolvedTypeBase kind0 = resolved0.dtor_kind;
            if (kind0.is_Trait) {
              DAST._ITraitType _7_traitType = kind0.dtor_traitType;
              Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _8_properMethods = resolved0.dtor_properMethods;
              {
                RAST._IPath _9_path;
                RAST._IPath _out1;
                _out1 = (this).GenPath(_5_traitPath, true);
                _9_path = _out1;
                RAST._IType _10_pathType;
                _10_pathType = (_9_path).AsType();
                Dafny.ISequence<RAST._IType> _11_typeArgs;
                Dafny.ISequence<RAST._IType> _out2;
                _out2 = (this).GenTypeArgs(_6_typeArgs, Defs.GenTypeContext.@default());
                _11_typeArgs = _out2;
                Dafny.ISequence<RAST._IImplMember> _12_body;
                _12_body = Dafny.Sequence<RAST._IImplMember>.FromElements();
                if ((traitBodies).Contains(_5_traitPath)) {
                  _12_body = Dafny.Map<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISequence<RAST._IImplMember>>.Select(traitBodies,_5_traitPath);
                }
                RAST._IType _13_fullTraitPath;
                _13_fullTraitPath = RAST.Type.create_TypeApp(_10_pathType, _11_typeArgs);
                RAST._IExpr _14_fullTraitExpr;
                _14_fullTraitExpr = ((_9_path).AsExpr()).ApplyType(_11_typeArgs);
                if (!((@extern).is_NoExtern)) {
                  if (((new BigInteger((_12_body).Count)).Sign == 0) && ((new BigInteger((_8_properMethods).Count)).Sign != 0)) {
                    goto continue_4;
                  }
                  if ((new BigInteger((_12_body).Count)) != (new BigInteger((_8_properMethods).Count))) {
                    (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Error: In the "), kind), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" ")), RAST.__default.SeqToString<Dafny.ISequence<Dafny.Rune>>(classPath, ((System.Func<Dafny.ISequence<Dafny.Rune>, Dafny.ISequence<Dafny.Rune>>)((_15_s) => {
  return ((_15_s));
})), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("."))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(", some proper methods of ")), (_13_fullTraitPath)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" are marked {:extern} and some are not.")), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" For the Rust compiler, please make all methods (")), RAST.__default.SeqToString<Dafny.ISequence<Dafny.Rune>>(_8_properMethods, ((System.Func<Dafny.ISequence<Dafny.Rune>, Dafny.ISequence<Dafny.Rune>>)((_16_s) => {
  return (_16_s);
})), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(", "))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(")  bodiless and mark as {:extern} and implement them in a Rust file, ")), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("or mark none of them as {:extern} and implement them in Dafny. ")), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Alternatively, you can insert an intermediate trait that performs the partial implementation if feasible.")));
                  }
                }
                if ((_7_traitType).is_GeneralTrait) {
                  _12_body = Dafny.Sequence<RAST._IImplMember>.Concat(_12_body, Dafny.Sequence<RAST._IImplMember>.FromElements(Defs.__default.clone__trait(_13_fullTraitPath), Defs.__default.print__trait, Defs.__default.hasher__trait(supportsEquality, (this).pointerType), Defs.__default.eq__trait(_13_fullTraitPath, _14_fullTraitExpr, supportsEquality, (this).pointerType), Defs.__default.as__any__trait));
                } else {
                  if (((kind).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("datatype"))) || ((kind).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("newtype")))) {
                    RAST._IExpr _17_dummy;
                    RAST._IExpr _out3;
                    _out3 = (this).Error(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Cannot extend non-general traits"), (this).InitEmptyExpr());
                    _17_dummy = _out3;
                  }
                }
                RAST._IModDecl _18_x;
                _18_x = RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(rTypeParamsDecls, _13_fullTraitPath, RAST.Type.create_TypeApp(_1_genSelfPath, rTypeParams), _12_body));
                s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(_18_x));
                if ((_7_traitType).is_GeneralTrait) {
                  s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(rTypeParamsDecls, (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("UpcastBox"))).AsType()).Apply1(RAST.Type.create_DynType(_13_fullTraitPath)), RAST.Type.create_TypeApp(_1_genSelfPath, rTypeParams), Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_FnDecl(RAST.__default.NoDoc, RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("upcast"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.selfBorrowed), Std.Wrappers.Option<RAST._IType>.create_Some(RAST.__default.Box(RAST.Type.create_DynType(_13_fullTraitPath))), Std.Wrappers.Option<RAST._IExpr>.create_Some(((((_9_path).AsExpr()).ApplyType(_11_typeArgs)).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_clone"))).Apply1(RAST.__default.self)))))))));
                } else {
                  s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(rTypeParamsDecls, (((RAST.__default.dafny__runtime).MSel((this).Upcast)).AsType()).Apply(Dafny.Sequence<RAST._IType>.FromElements(RAST.Type.create_DynType(_13_fullTraitPath))), RAST.Type.create_TypeApp(_1_genSelfPath, rTypeParams), Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_ImplMemberMacro((((RAST.__default.dafny__runtime).MSel((this).UpcastFnMacro)).AsExpr()).Apply1(RAST.Expr.create_ExprFromType(RAST.Type.create_DynType(_13_fullTraitPath)))))))));
                }
              }
              goto after_match0;
            }
          }
        }
        {
        }
      after_match0: ;
      continue_4: ;
      }
    after_4: ;
      return s;
    }
    public Dafny.ISequence<RAST._IModDecl> GenClass(DAST._IClass c, Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> path)
    {
      Dafny.ISequence<RAST._IModDecl> s = Dafny.Sequence<RAST._IModDecl>.Empty;
      Dafny.ISequence<DAST._IType> _0_typeParamsSeq;
      Dafny.ISequence<RAST._IType> _1_rTypeParams;
      Dafny.ISequence<RAST._ITypeParamDecl> _2_rTypeParamsDecls;
      Dafny.ISequence<DAST._IType> _out0;
      Dafny.ISequence<RAST._IType> _out1;
      Dafny.ISequence<RAST._ITypeParamDecl> _out2;
      (this).GenTypeParameters((c).dtor_typeParams, out _out0, out _out1, out _out2);
      _0_typeParamsSeq = _out0;
      _1_rTypeParams = _out1;
      _2_rTypeParamsDecls = _out2;
      Dafny.ISequence<Dafny.Rune> _3_constrainedTypeParams;
      _3_constrainedTypeParams = RAST.TypeParamDecl.ToStringMultiple(_2_rTypeParamsDecls, Dafny.Sequence<Dafny.Rune>.Concat(RAST.__default.IND, RAST.__default.IND));
      Dafny.ISequence<RAST._IField> _4_fields;
      _4_fields = Dafny.Sequence<RAST._IField>.FromElements();
      Dafny.ISequence<RAST._IAssignIdentifier> _5_fieldInits;
      _5_fieldInits = Dafny.Sequence<RAST._IAssignIdentifier>.FromElements();
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _6_usedTypeParams;
      _6_usedTypeParams = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
      BigInteger _hi0 = new BigInteger(((c).dtor_fields).Count);
      for (BigInteger _7_fieldI = BigInteger.Zero; _7_fieldI < _hi0; _7_fieldI++) {
        DAST._IField _8_field;
        _8_field = ((c).dtor_fields).Select(_7_fieldI);
        RAST._IField _9_rfield;
        RAST._IAssignIdentifier _10_fieldInit;
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _11_fieldUsedTypeParams;
        RAST._IField _out3;
        RAST._IAssignIdentifier _out4;
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out5;
        (this).GenField(_8_field, out _out3, out _out4, out _out5);
        _9_rfield = _out3;
        _10_fieldInit = _out4;
        _11_fieldUsedTypeParams = _out5;
        _4_fields = Dafny.Sequence<RAST._IField>.Concat(_4_fields, Dafny.Sequence<RAST._IField>.FromElements(_9_rfield));
        _5_fieldInits = Dafny.Sequence<RAST._IAssignIdentifier>.Concat(_5_fieldInits, Dafny.Sequence<RAST._IAssignIdentifier>.FromElements(_10_fieldInit));
        _6_usedTypeParams = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_6_usedTypeParams, _11_fieldUsedTypeParams);
      }
      BigInteger _hi1 = new BigInteger(((c).dtor_typeParams).Count);
      for (BigInteger _12_typeParamI = BigInteger.Zero; _12_typeParamI < _hi1; _12_typeParamI++) {
        DAST._IType _13_typeArg;
        RAST._ITypeParamDecl _14_typeParam;
        DAST._IType _out6;
        RAST._ITypeParamDecl _out7;
        (this).GenTypeParam(((c).dtor_typeParams).Select(_12_typeParamI), out _out6, out _out7);
        _13_typeArg = _out6;
        _14_typeParam = _out7;
        RAST._IType _15_rTypeArg;
        RAST._IType _out8;
        _out8 = (this).GenType(_13_typeArg, Defs.GenTypeContext.@default());
        _15_rTypeArg = _out8;
        if ((_6_usedTypeParams).Contains((_14_typeParam).dtor_name)) {
          goto continue_5;
        }
        _4_fields = Dafny.Sequence<RAST._IField>.Concat(_4_fields, Dafny.Sequence<RAST._IField>.FromElements(RAST.Field.create(RAST.Visibility.create_PRIV(), RAST.Formal.create(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_phantom_type_param_"), Std.Strings.__default.OfNat(_12_typeParamI)), RAST.Type.create_TypeApp((((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("marker"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("PhantomData"))).AsType(), Dafny.Sequence<RAST._IType>.FromElements(_15_rTypeArg))))));
        _5_fieldInits = Dafny.Sequence<RAST._IAssignIdentifier>.Concat(_5_fieldInits, Dafny.Sequence<RAST._IAssignIdentifier>.FromElements(RAST.AssignIdentifier.create(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_phantom_type_param_"), Std.Strings.__default.OfNat(_12_typeParamI)), (((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("marker"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("PhantomData"))).AsExpr())));
      continue_5: ;
      }
    after_5: ;
      Dafny.ISequence<Dafny.Rune> _16_className;
      Defs._IExternAttribute _17_extern;
      Dafny.ISequence<Dafny.Rune> _out9;
      Defs._IExternAttribute _out10;
      (this).GetName((c).dtor_attributes, (c).dtor_name, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("classes"), out _out9, out _out10);
      _16_className = _out9;
      _17_extern = _out10;
      RAST._IStruct _18_struct;
      _18_struct = RAST.Struct.create((c).dtor_docString, Dafny.Sequence<RAST._IAttribute>.FromElements(), _16_className, _2_rTypeParamsDecls, RAST.Fields.create_NamedFields(_4_fields));
      s = Dafny.Sequence<RAST._IModDecl>.FromElements();
      if ((_17_extern).is_NoExtern) {
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_StructDecl(_18_struct)));
      }
      Dafny.ISequence<RAST._IImplMember> _19_implBody;
      Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> _20_traitBodies;
      Dafny.ISequence<RAST._IImplMember> _out11;
      Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> _out12;
      (this).GenClassImplBody((c).dtor_body, false, DAST.Type.create_UserDefined(DAST.ResolvedType.create(path, Dafny.Sequence<DAST._IType>.FromElements(), DAST.ResolvedTypeBase.create_Class(), (c).dtor_attributes, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(), Dafny.Sequence<DAST._IType>.FromElements())), _0_typeParamsSeq, out _out11, out _out12);
      _19_implBody = _out11;
      _20_traitBodies = _out12;
      if (((_17_extern).is_NoExtern) && (!(_16_className).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_default")))) {
        _19_implBody = Dafny.Sequence<RAST._IImplMember>.Concat(Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_FnDecl(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Allocates an UNINITIALIZED instance. Only the Dafny compiler should use that."), RAST.__default.NoAttr, RAST.Visibility.create_PUB(), RAST.Fn.create((this).allocate__fn, Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(), Std.Wrappers.Option<RAST._IType>.create_Some((this).Object(RAST.__default.SelfOwned)), Std.Wrappers.Option<RAST._IExpr>.create_Some(((((RAST.__default.dafny__runtime).MSel((this).allocate)).AsExpr()).ApplyType1(RAST.__default.SelfOwned)).Apply0())))), _19_implBody);
      }
      RAST._IType _21_selfTypeForImpl = RAST.Type.Default();
      if (((_17_extern).is_NoExtern) || ((_17_extern).is_UnsupportedExtern)) {
        _21_selfTypeForImpl = RAST.Type.create_TIdentifier(_16_className);
      } else if ((_17_extern).is_AdvancedExtern) {
        RAST._IPath _22_owner;
        if (this.recursiveForeign) {
          _22_owner = ((this).thisFile).MSel(Defs.__default.DAFNY__EXTERN__MODULE);
        } else {
          _22_owner = RAST.__default.crate;
        }
        _21_selfTypeForImpl = (((_22_owner).MSels((_17_extern).dtor_enclosingModule)).MSel((_17_extern).dtor_overrideName)).AsType();
      } else if ((_17_extern).is_SimpleExtern) {
        _21_selfTypeForImpl = RAST.Type.create_TIdentifier((_17_extern).dtor_overrideName);
      }
      if ((new BigInteger((_19_implBody).Count)).Sign == 1) {
        RAST._IImpl _23_i;
        _23_i = RAST.Impl.create_Impl(_2_rTypeParamsDecls, RAST.Type.create_TypeApp(_21_selfTypeForImpl, _1_rTypeParams), _19_implBody);
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(_23_i)));
      }
      Dafny.ISequence<RAST._IModDecl> _24_testMethods;
      _24_testMethods = Dafny.Sequence<RAST._IModDecl>.FromElements();
      if ((_16_className).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_default"))) {
        BigInteger _hi2 = new BigInteger(((c).dtor_body).Count);
        for (BigInteger _25_i = BigInteger.Zero; _25_i < _hi2; _25_i++) {
          DAST._IMethod _26_m;
          DAST._IMethod _source0 = ((c).dtor_body).Select(_25_i);
          {
            DAST._IMethod _27_m = _source0;
            _26_m = _27_m;
          }
        after_match0: ;
          if (((this).HasAttribute((_26_m).dtor_attributes, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("test"))) && ((new BigInteger(((_26_m).dtor_params).Count)).Sign == 0)) {
            Dafny.ISequence<Dafny.Rune> _28_fnName;
            _28_fnName = Defs.__default.escapeName((_26_m).dtor_name);
            _24_testMethods = Dafny.Sequence<RAST._IModDecl>.Concat(_24_testMethods, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_TopFnDecl(RAST.TopFnDecl.create((_26_m).dtor_docString, Dafny.Sequence<RAST._IAttribute>.FromElements(RAST.Attribute.Name(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("test"))), RAST.Visibility.create_PUB(), RAST.Fn.create(_28_fnName, Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(), Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some(((RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_default"))).FSel(_28_fnName)).Apply(Dafny.Sequence<RAST._IExpr>.FromElements())))))));
          }
        }
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, _24_testMethods);
      }
      RAST._IType _29_genSelfPath;
      RAST._IType _out13;
      _out13 = (this).GenPathType(path);
      _29_genSelfPath = _out13;
      if ((!(_16_className).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_default"))) && (!((this.recursiveForeign) && ((this).HasExternalTraitStorage((c).dtor_attributes))))) {
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(_2_rTypeParamsDecls, (((RAST.__default.dafny__runtime).MSel((this).Upcast)).AsType()).Apply(Dafny.Sequence<RAST._IType>.FromElements((this).DynAny)), RAST.Type.create_TypeApp(_29_genSelfPath, _1_rTypeParams), Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_ImplMemberMacro((((RAST.__default.dafny__runtime).MSel((this).UpcastFnMacro)).AsExpr()).Apply1(RAST.Expr.create_ExprFromType((this).DynAny))))))));
      }
      Dafny.ISequence<DAST._IType> _30_superTraitTypes;
      if ((_16_className).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_default"))) {
        _30_superTraitTypes = Dafny.Sequence<DAST._IType>.FromElements();
      } else {
        _30_superTraitTypes = (c).dtor_superTraitTypes;
      }
      Dafny.ISequence<RAST._IModDecl> _31_superTraitImplementations;
      Dafny.ISequence<RAST._IModDecl> _out14;
      _out14 = (this).GenTraitImplementations(path, _1_rTypeParams, _2_rTypeParamsDecls, _30_superTraitTypes, _20_traitBodies, (((this.recursiveForeign) && (((this).HasAttribute((c).dtor_attributes, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rust_trait_storage"))) || ((this).HasExternalTraitStorage((c).dtor_attributes)))) ? (Defs.ExternAttribute.create_NoExtern()) : (_17_extern)), true, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("class"));
      _31_superTraitImplementations = _out14;
      s = Dafny.Sequence<RAST._IModDecl>.Concat(s, _31_superTraitImplementations);
      return s;
    }
    public Dafny.ISequence<RAST._IModDecl> GenTrait(DAST._ITrait t, Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> containingPath)
    {
      Dafny.ISequence<RAST._IModDecl> s = Dafny.Sequence<RAST._IModDecl>.Empty;
      Dafny.ISequence<DAST._IType> _0_typeParamsSeq;
      _0_typeParamsSeq = Dafny.Sequence<DAST._IType>.FromElements();
      Dafny.ISequence<RAST._ITypeParamDecl> _1_rTypeParamsDecls;
      _1_rTypeParamsDecls = Dafny.Sequence<RAST._ITypeParamDecl>.FromElements();
      Dafny.ISequence<RAST._IType> _2_typeParams;
      _2_typeParams = Dafny.Sequence<RAST._IType>.FromElements();
      if ((new BigInteger(((t).dtor_typeParams).Count)).Sign == 1) {
        BigInteger _hi0 = new BigInteger(((t).dtor_typeParams).Count);
        for (BigInteger _3_tpI = BigInteger.Zero; _3_tpI < _hi0; _3_tpI++) {
          DAST._ITypeArgDecl _4_tp;
          _4_tp = ((t).dtor_typeParams).Select(_3_tpI);
          DAST._IType _5_typeArg;
          RAST._ITypeParamDecl _6_typeParamDecl;
          DAST._IType _out0;
          RAST._ITypeParamDecl _out1;
          (this).GenTypeParam(_4_tp, out _out0, out _out1);
          _5_typeArg = _out0;
          _6_typeParamDecl = _out1;
          _0_typeParamsSeq = Dafny.Sequence<DAST._IType>.Concat(_0_typeParamsSeq, Dafny.Sequence<DAST._IType>.FromElements(_5_typeArg));
          _1_rTypeParamsDecls = Dafny.Sequence<RAST._ITypeParamDecl>.Concat(_1_rTypeParamsDecls, Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(_6_typeParamDecl));
          RAST._IType _7_typeParam;
          RAST._IType _out2;
          _out2 = (this).GenType(_5_typeArg, Defs.GenTypeContext.@default());
          _7_typeParam = _out2;
          _2_typeParams = Dafny.Sequence<RAST._IType>.Concat(_2_typeParams, Dafny.Sequence<RAST._IType>.FromElements(_7_typeParam));
        }
      }
      Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _8_fullPath;
      _8_fullPath = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(containingPath, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements((t).dtor_name));
      Dafny.ISequence<Dafny.Rune> _9_name;
      _9_name = Defs.__default.escapeName((t).dtor_name);
      RAST._IType _10_traitFullType;
      _10_traitFullType = (RAST.Type.create_TIdentifier(_9_name)).Apply(_2_typeParams);
      RAST._IExpr _11_traitFullExpr;
      _11_traitFullExpr = (RAST.Expr.create_Identifier(_9_name)).ApplyType(_2_typeParams);
      Dafny.ISequence<DAST._IMethod> _12_instanceItems;
      _12_instanceItems = Dafny.Sequence<DAST._IMethod>.FromElements();
      Dafny.ISequence<DAST._IMethod> _13_staticItems;
      _13_staticItems = Dafny.Sequence<DAST._IMethod>.FromElements();
      BigInteger _hi1 = new BigInteger(((t).dtor_body).Count);
      for (BigInteger _14_i = BigInteger.Zero; _14_i < _hi1; _14_i++) {
        DAST._IMethod _source0 = ((t).dtor_body).Select(_14_i);
        {
          DAST._IMethod _15_m = _source0;
          if (!((_15_m).dtor_isStatic)) {
            _12_instanceItems = Dafny.Sequence<DAST._IMethod>.Concat(_12_instanceItems, Dafny.Sequence<DAST._IMethod>.FromElements(((t).dtor_body).Select(_14_i)));
          } else if ((_15_m).dtor_hasBody) {
            _13_staticItems = Dafny.Sequence<DAST._IMethod>.Concat(_13_staticItems, Dafny.Sequence<DAST._IMethod>.FromElements(((t).dtor_body).Select(_14_i)));
          }
        }
      after_match0: ;
      }
      DAST._IType _16_traitType;
      _16_traitType = DAST.Type.create_UserDefined(DAST.ResolvedType.create(_8_fullPath, Dafny.Sequence<DAST._IType>.FromElements(), DAST.ResolvedTypeBase.create_Trait((t).dtor_traitType), (t).dtor_attributes, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(), Dafny.Sequence<DAST._IType>.FromElements()));
      Dafny.ISequence<RAST._IImplMember> _17_implBody;
      Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> _18_implBodyImplementingOtherTraits;
      Dafny.ISequence<RAST._IImplMember> _out3;
      Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> _out4;
      (this).GenClassImplBody(_12_instanceItems, true, _16_traitType, _0_typeParamsSeq, out _out3, out _out4);
      _17_implBody = _out3;
      _18_implBodyImplementingOtherTraits = _out4;
      Dafny.ISequence<RAST._IImplMember> _19_staticMethods;
      Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> _20___v5;
      Dafny.ISequence<RAST._IImplMember> _out5;
      Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> _out6;
      (this).GenClassImplBody(_13_staticItems, false, _16_traitType, _0_typeParamsSeq, out _out5, out _out6);
      _19_staticMethods = _out5;
      _20___v5 = _out6;
      if (((t).dtor_traitType).is_GeneralTrait) {
        _17_implBody = Dafny.Sequence<RAST._IImplMember>.Concat(_17_implBody, Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_FnDecl(RAST.__default.NoDoc, RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_clone"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.selfBorrowed), Std.Wrappers.Option<RAST._IType>.create_Some(RAST.__default.Box(RAST.Type.create_DynType(_10_traitFullType))), Std.Wrappers.Option<RAST._IExpr>.create_None())), RAST.ImplMember.create_FnDecl(RAST.__default.NoDoc, RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_fmt_print"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Defs.__default.fmt__print__parameters, Std.Wrappers.Option<RAST._IType>.create_Some(Defs.__default.fmt__print__result), Std.Wrappers.Option<RAST._IExpr>.create_None())), RAST.ImplMember.create_FnDecl(RAST.__default.NoDoc, RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_hash"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.selfBorrowed), Std.Wrappers.Option<RAST._IType>.create_Some(RAST.Type.create_U64()), Std.Wrappers.Option<RAST._IExpr>.create_None())), RAST.ImplMember.create_FnDecl(RAST.__default.NoDoc, RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_eq"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.selfBorrowed, RAST.Formal.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("other"), RAST.Type.create_Borrowed(RAST.__default.Box(RAST.Type.create_DynType(_10_traitFullType))))), Std.Wrappers.Option<RAST._IType>.create_Some(RAST.Type.create_Bool()), Std.Wrappers.Option<RAST._IExpr>.create_None())), RAST.ImplMember.create_FnDecl(RAST.__default.NoDoc, RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_as_any"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.selfBorrowed), Std.Wrappers.Option<RAST._IType>.create_Some(RAST.Type.create_Borrowed(RAST.Type.create_DynType(RAST.__default.AnyTrait))), Std.Wrappers.Option<RAST._IExpr>.create_None()))));
      }
      while ((new BigInteger((_18_implBodyImplementingOtherTraits).Count)).Sign == 1) {
        Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _21_otherTrait;
        foreach (Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _assign_such_that_0 in (_18_implBodyImplementingOtherTraits).Keys.Elements) {
          _21_otherTrait = (Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>)_assign_such_that_0;
          if ((_18_implBodyImplementingOtherTraits).Contains(_21_otherTrait)) {
            goto after__ASSIGN_SUCH_THAT_0;
          }
        }
        throw new System.Exception("assign-such-that search produced no value");
      after__ASSIGN_SUCH_THAT_0: ;
        Dafny.ISequence<RAST._IImplMember> _22_otherMethods;
        _22_otherMethods = Dafny.Map<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISequence<RAST._IImplMember>>.Select(_18_implBodyImplementingOtherTraits,_21_otherTrait);
        BigInteger _hi2 = new BigInteger((_22_otherMethods).Count);
        for (BigInteger _23_i = BigInteger.Zero; _23_i < _hi2; _23_i++) {
          _17_implBody = Dafny.Sequence<RAST._IImplMember>.Concat(_17_implBody, Dafny.Sequence<RAST._IImplMember>.FromElements((_22_otherMethods).Select(_23_i)));
        }
        _18_implBodyImplementingOtherTraits = Dafny.Map<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISequence<RAST._IImplMember>>.Subtract(_18_implBodyImplementingOtherTraits, Dafny.Set<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>>.FromElements(_21_otherTrait));
      }
      Dafny.ISequence<RAST._IType> _24_parents;
      _24_parents = Dafny.Sequence<RAST._IType>.FromElements();
      Dafny.ISequence<RAST._IModDecl> _25_upcastImplemented;
      _25_upcastImplemented = Dafny.Sequence<RAST._IModDecl>.FromElements();
      RAST._IType _26_instantiatedFullType = RAST.Type.Default();
      if (((t).dtor_traitType).is_GeneralTrait) {
        _26_instantiatedFullType = RAST.__default.Box(RAST.Type.create_DynType(_10_traitFullType));
        RAST._IModDecl _27_upcastDynTrait;
        _27_upcastDynTrait = Defs.__default.UpcastDynTraitFor(_1_rTypeParamsDecls, _26_instantiatedFullType, _10_traitFullType, _11_traitFullExpr);
        _25_upcastImplemented = Dafny.Sequence<RAST._IModDecl>.Concat(_25_upcastImplemented, Dafny.Sequence<RAST._IModDecl>.FromElements(_27_upcastDynTrait));
      }
      BigInteger _hi3 = new BigInteger(((t).dtor_parents).Count);
      for (BigInteger _28_i = BigInteger.Zero; _28_i < _hi3; _28_i++) {
        DAST._IType _29_parentTyp;
        _29_parentTyp = ((t).dtor_parents).Select(_28_i);
        RAST._IType _30_parentTpe;
        RAST._IType _out7;
        _out7 = (this).GenType(_29_parentTyp, Defs.GenTypeContext.ForTraitParents());
        _30_parentTpe = _out7;
        _24_parents = Dafny.Sequence<RAST._IType>.Concat(_24_parents, Dafny.Sequence<RAST._IType>.FromElements(_30_parentTpe));
        Dafny.ISequence<Dafny.Rune> _31_upcastTrait;
        if ((_29_parentTyp).IsGeneralTrait()) {
          _31_upcastTrait = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("UpcastBox");
        } else {
          _31_upcastTrait = (this).Upcast;
        }
        _24_parents = Dafny.Sequence<RAST._IType>.Concat(_24_parents, Dafny.Sequence<RAST._IType>.FromElements((((RAST.__default.dafny__runtime).MSel(_31_upcastTrait)).AsType()).Apply1(RAST.Type.create_DynType(_30_parentTpe))));
        if ((((_29_parentTyp).IsGeneralTrait()) && (((t).dtor_traitType).is_GeneralTrait)) && (!object.Equals(_30_parentTpe, (this).AnyTrait))) {
          Std.Wrappers._IOption<RAST._IExpr> _32_parentTpeExprMaybe;
          _32_parentTpeExprMaybe = (_30_parentTpe).ToExpr();
          RAST._IExpr _33_parentTpeExpr = RAST.Expr.Default();
          if ((_32_parentTpeExprMaybe).is_None) {
            RAST._IExpr _out8;
            _out8 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Cannot convert "), (_30_parentTpe)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" to an expression")), (this).InitEmptyExpr());
            _33_parentTpeExpr = _out8;
          } else {
            _33_parentTpeExpr = (_32_parentTpeExprMaybe).dtor_value;
          }
          RAST._IModDecl _34_upcastDynTrait;
          _34_upcastDynTrait = Defs.__default.UpcastDynTraitFor(_1_rTypeParamsDecls, _26_instantiatedFullType, _30_parentTpe, _33_parentTpeExpr);
          _25_upcastImplemented = Dafny.Sequence<RAST._IModDecl>.Concat(_25_upcastImplemented, Dafny.Sequence<RAST._IModDecl>.FromElements(_34_upcastDynTrait));
        }
      }
      Dafny.ISequence<RAST._IModDecl> _35_downcastDefinition;
      _35_downcastDefinition = Dafny.Sequence<RAST._IModDecl>.FromElements();
      if (((new BigInteger(((t).dtor_parents).Count)).Sign == 1) && (((t).dtor_traitType).is_GeneralTrait)) {
        Std.Wrappers._IOption<RAST._IModDecl> _36_downcastDefinitionOpt;
        _36_downcastDefinitionOpt = Defs.__default.DowncastTraitDeclFor(_1_rTypeParamsDecls, _26_instantiatedFullType);
        if ((_36_downcastDefinitionOpt).is_None) {
          RAST._IExpr _37_dummy;
          RAST._IExpr _out9;
          _out9 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Could not generate downcast definition for "), (_26_instantiatedFullType)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), (this).InitEmptyExpr());
          _37_dummy = _out9;
        } else {
          _35_downcastDefinition = Dafny.Sequence<RAST._IModDecl>.FromElements((_36_downcastDefinitionOpt).dtor_value);
        }
      } else if (((t).dtor_traitType).is_GeneralTrait) {
        _24_parents = Dafny.Sequence<RAST._IType>.Concat(Dafny.Sequence<RAST._IType>.FromElements(((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("AnyRef"))).AsType()), _24_parents);
      }
      if (((new BigInteger(((t).dtor_downcastableTraits).Count)).Sign == 1) && (((t).dtor_traitType).is_GeneralTrait)) {
        BigInteger _hi4 = new BigInteger(((t).dtor_downcastableTraits).Count);
        for (BigInteger _38_i = BigInteger.Zero; _38_i < _hi4; _38_i++) {
          RAST._IType _39_downcastableTrait;
          RAST._IType _out10;
          _out10 = (this).GenType(((t).dtor_downcastableTraits).Select(_38_i), Defs.GenTypeContext.ForTraitParents());
          _39_downcastableTrait = _out10;
          Std.Wrappers._IOption<RAST._IType> _40_downcastTraitOpt;
          _40_downcastTraitOpt = (_39_downcastableTrait).ToDowncast();
          if ((_40_downcastTraitOpt).is_Some) {
            _24_parents = Dafny.Sequence<RAST._IType>.Concat(_24_parents, Dafny.Sequence<RAST._IType>.FromElements((_40_downcastTraitOpt).dtor_value));
          } else {
            RAST._IExpr _41_r;
            RAST._IExpr _out11;
            _out11 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Cannot convert "), (_39_downcastableTrait)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" to its downcast version")), (this).InitEmptyExpr());
            _41_r = _out11;
          }
        }
      }
      s = Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_TraitDecl(RAST.Trait.create((t).dtor_docString, Dafny.Sequence<RAST._IAttribute>.FromElements(), _1_rTypeParamsDecls, _10_traitFullType, _24_parents, _17_implBody)));
      s = Dafny.Sequence<RAST._IModDecl>.Concat(s, _35_downcastDefinition);
      if ((new BigInteger((_19_staticMethods).Count)).Sign == 1) {
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_Impl(_1_rTypeParamsDecls, RAST.Type.create_DynType(_10_traitFullType), _19_staticMethods))));
      }
      if (((t).dtor_traitType).is_GeneralTrait) {
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(_1_rTypeParamsDecls, (((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("clone"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Clone"))).AsType(), RAST.__default.Box(RAST.Type.create_DynType(_10_traitFullType)), Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_FnDecl(RAST.__default.NoDoc, RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("clone"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.selfBorrowed), Std.Wrappers.Option<RAST._IType>.create_Some(RAST.__default.SelfOwned), Std.Wrappers.Option<RAST._IExpr>.create_Some(((_11_traitFullExpr).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_clone"))).Apply1(((RAST.__default.self).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_ref"))).Apply0()))))))), RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(_1_rTypeParamsDecls, RAST.__default.DafnyPrint, RAST.__default.Box(RAST.Type.create_DynType(_10_traitFullType)), Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_FnDecl(RAST.__default.NoDoc, RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("fmt_print"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Defs.__default.fmt__print__parameters, Std.Wrappers.Option<RAST._IType>.create_Some(Defs.__default.fmt__print__result), Std.Wrappers.Option<RAST._IExpr>.create_Some(((_11_traitFullExpr).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_fmt_print"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(((RAST.__default.self).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_ref"))).Apply0(), RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_formatter")), RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("in_seq"))))))))))));
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(_1_rTypeParamsDecls, (((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("cmp"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("PartialEq"))).AsType(), RAST.__default.Box(RAST.Type.create_DynType(_10_traitFullType)), Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_FnDecl(RAST.__default.NoDoc, RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("eq"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.selfBorrowed, RAST.Formal.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("other"), RAST.__default.SelfBorrowed)), Std.Wrappers.Option<RAST._IType>.create_Some(RAST.Type.create_Bool()), Std.Wrappers.Option<RAST._IExpr>.create_Some(((_11_traitFullExpr).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_eq"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(((RAST.__default.self).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_ref"))).Apply0(), RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("other")))))))))), RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(_1_rTypeParamsDecls, (((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("cmp"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Eq"))).AsType(), RAST.__default.Box(RAST.Type.create_DynType(_10_traitFullType)), Dafny.Sequence<RAST._IImplMember>.FromElements()))));
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(_1_rTypeParamsDecls, RAST.__default.Hash, RAST.__default.Box(RAST.Type.create_DynType(_10_traitFullType)), Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_FnDecl(RAST.__default.NoDoc, RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("hash"), Defs.__default.hash__type__parameters, Defs.__default.hash__parameters, Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some((Defs.__default.hash__function).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.__default.Borrow(((_11_traitFullExpr).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_hash"))).Apply1(((RAST.__default.self).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_ref"))).Apply0())), RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_state"))))))))))));
      }
      s = Dafny.Sequence<RAST._IModDecl>.Concat(s, _25_upcastImplemented);
      return s;
    }
    public Dafny.ISequence<RAST._IModDecl> GenNewtype(DAST._INewtype c, Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> path)
    {
      Dafny.ISequence<RAST._IModDecl> s = Dafny.Sequence<RAST._IModDecl>.Empty;
      Dafny.ISequence<DAST._IType> _0_typeParamsSeq;
      Dafny.ISequence<RAST._IType> _1_rTypeParams;
      Dafny.ISequence<RAST._ITypeParamDecl> _2_rTypeParamsDecls;
      Dafny.ISequence<DAST._IType> _out0;
      Dafny.ISequence<RAST._IType> _out1;
      Dafny.ISequence<RAST._ITypeParamDecl> _out2;
      (this).GenTypeParameters((c).dtor_typeParams, out _out0, out _out1, out _out2);
      _0_typeParamsSeq = _out0;
      _1_rTypeParams = _out1;
      _2_rTypeParamsDecls = _out2;
      Dafny.ISequence<Dafny.Rune> _3_constrainedTypeParams;
      _3_constrainedTypeParams = RAST.TypeParamDecl.ToStringMultiple(_2_rTypeParamsDecls, Dafny.Sequence<Dafny.Rune>.Concat(RAST.__default.IND, RAST.__default.IND));
      RAST._IType _4_wrappedType = RAST.Type.Default();
      Std.Wrappers._IOption<RAST._IType> _5_rustType;
      _5_rustType = Defs.__default.NewtypeRangeToUnwrappedBoundedRustType((c).dtor_base, (c).dtor_range);
      if ((_5_rustType).is_Some) {
        _4_wrappedType = (_5_rustType).dtor_value;
      } else {
        RAST._IType _out3;
        _out3 = (this).GenType((c).dtor_base, Defs.GenTypeContext.@default());
        _4_wrappedType = _out3;
      }
      DAST._IType _6_newtypeType;
      _6_newtypeType = DAST.Type.create_UserDefined(DAST.ResolvedType.create(path, _0_typeParamsSeq, DAST.ResolvedTypeBase.create_Newtype((c).dtor_base, (c).dtor_range, false), (c).dtor_attributes, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(), Dafny.Sequence<DAST._IType>.FromElements()));
      Dafny.ISequence<Dafny.Rune> _7_newtypeName;
      _7_newtypeName = Defs.__default.escapeName((c).dtor_name);
      RAST._IType _8_resultingType;
      _8_resultingType = RAST.Type.create_TypeApp(RAST.Type.create_TIdentifier(_7_newtypeName), _1_rTypeParams);
      Dafny.ISequence<Dafny.Rune> _9_attributes = Dafny.Sequence<Dafny.Rune>.Empty;
      Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _10_deriveTraits;
      _10_deriveTraits = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Clone"));
      if (Defs.__default.IsNewtypeCopy((c).dtor_range)) {
        _10_deriveTraits = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(_10_deriveTraits, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Copy")));
      }
      s = Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_StructDecl(RAST.Struct.create((c).dtor_docString, Dafny.Sequence<RAST._IAttribute>.FromElements(RAST.Attribute.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("derive"), _10_deriveTraits), RAST.Attribute.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("repr"), Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("transparent")))), _7_newtypeName, _2_rTypeParamsDecls, RAST.Fields.create_NamelessFields(Dafny.Sequence<RAST._INamelessField>.FromElements(RAST.NamelessField.create(RAST.Visibility.create_PUB(), _4_wrappedType))))));
      if (((c).dtor_equalitySupport).is_ConsultTypeArguments) {
        RAST._IExpr _11_eqImplBody;
        _11_eqImplBody = ((RAST.__default.self).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0"))).Equals((RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("other"))).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")));
        RAST._IExpr _12_hashImplBody;
        _12_hashImplBody = (Defs.__default.hash__function).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.__default.Borrow((RAST.__default.self).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0"))), RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_state"))));
        Dafny.ISequence<RAST._IModDecl> _13_impls;
        Dafny.ISequence<RAST._IModDecl> _out4;
        _out4 = (this).GenEqHashImpls((c).dtor_typeParams, _2_rTypeParamsDecls, _1_rTypeParams, _8_resultingType, _11_eqImplBody, _12_hashImplBody);
        _13_impls = _out4;
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, _13_impls);
      }
      RAST._IExpr _14_fnBody = RAST.Expr.Default();
      Std.Wrappers._IOption<DAST._IExpression> _source0 = (c).dtor_witnessExpr;
      {
        if (_source0.is_Some) {
          DAST._IExpression _15_e = _source0.dtor_value;
          {
            DAST._IExpression _16_e;
            _16_e = DAST.Expression.create_Convert(_15_e, (c).dtor_base, _6_newtypeType);
            RAST._IExpr _17_r;
            Defs._IOwnership _18___v6;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _19___v7;
            RAST._IExpr _out5;
            Defs._IOwnership _out6;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out7;
            (this).GenExpr(_16_e, Defs.SelfInfo.create_NoSelf(), Defs.Environment.Empty(), Defs.Ownership.create_OwnershipOwned(), out _out5, out _out6, out _out7);
            _17_r = _out5;
            _18___v6 = _out6;
            _19___v7 = _out7;
            _14_fnBody = _17_r;
          }
          goto after_match0;
        }
      }
      {
        {
          _14_fnBody = (RAST.Expr.create_Identifier(_7_newtypeName)).Apply1(RAST.__default.std__default__Default__default);
        }
      }
    after_match0: ;
      RAST._IImplMember _20_body;
      _20_body = RAST.ImplMember.create_FnDecl(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("An element of "), _7_newtypeName), Dafny.Sequence<RAST._IAttribute>.FromElements(), RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("default"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(), Std.Wrappers.Option<RAST._IType>.create_Some(RAST.__default.SelfOwned), Std.Wrappers.Option<RAST._IExpr>.create_Some(_14_fnBody)));
      Std.Wrappers._IOption<DAST._INewtypeConstraint> _source1 = (c).dtor_constraint;
      {
        if (_source1.is_None) {
          goto after_match1;
        }
      }
      {
        DAST._INewtypeConstraint value0 = _source1.dtor_value;
        DAST._IFormal _21_formal = value0.dtor_variable;
        Dafny.ISequence<DAST._IStatement> _22_constraintStmts = value0.dtor_constraintStmts;
        RAST._IExpr _23_rStmts;
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _24___v8;
        Defs._IEnvironment _25_newEnv;
        RAST._IExpr _out8;
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out9;
        Defs._IEnvironment _out10;
        (this).GenStmts(_22_constraintStmts, Defs.SelfInfo.create_NoSelf(), Defs.Environment.Empty(), false, Std.Wrappers.Option<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>>.create_None(), out _out8, out _out9, out _out10);
        _23_rStmts = _out8;
        _24___v8 = _out9;
        _25_newEnv = _out10;
        Dafny.ISequence<RAST._IFormal> _26_rFormals;
        Dafny.ISequence<RAST._IFormal> _out11;
        _out11 = (this).GenParams(Dafny.Sequence<DAST._IFormal>.FromElements(_21_formal), Dafny.Sequence<DAST._IFormal>.FromElements(_21_formal), false);
        _26_rFormals = _out11;
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_Impl(_2_rTypeParamsDecls, _8_resultingType, Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_FnDecl(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Constraint check"), RAST.__default.NoAttr, RAST.Visibility.create_PUB(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("is"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), _26_rFormals, Std.Wrappers.Option<RAST._IType>.create_Some(RAST.Type.create_Bool()), Std.Wrappers.Option<RAST._IExpr>.create_Some(_23_rStmts))))))));
      }
    after_match1: ;
      s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(_2_rTypeParamsDecls, RAST.__default.DefaultTrait, _8_resultingType, Dafny.Sequence<RAST._IImplMember>.FromElements(_20_body)))));
      s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(_2_rTypeParamsDecls, RAST.__default.DafnyPrint, _8_resultingType, Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_FnDecl(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("For Dafny print statements"), RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("fmt_print"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Defs.__default.fmt__print__parameters, Std.Wrappers.Option<RAST._IType>.create_Some(Defs.__default.fmt__print__result), Std.Wrappers.Option<RAST._IExpr>.create_Some(((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("DafnyPrint"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("fmt_print"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.__default.Borrow((RAST.__default.self).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0"))), RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_formatter")), RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("in_seq"))))))))))));
      s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_ImplFor(_2_rTypeParamsDecls, (((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("ops"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Deref"))).AsType(), _8_resultingType, Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_TypeDeclMember(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Target"), _4_wrappedType), RAST.ImplMember.create_FnDecl(RAST.__default.NoDoc, RAST.__default.NoAttr, RAST.Visibility.create_PRIV(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("deref"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.selfBorrowed), Std.Wrappers.Option<RAST._IType>.create_Some(RAST.Type.create_Borrowed(((RAST.Path.create_Self()).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Target"))).AsType())), Std.Wrappers.Option<RAST._IExpr>.create_Some(RAST.__default.Borrow((RAST.__default.self).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")))))))))));
      s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_Impl(_2_rTypeParamsDecls, _8_resultingType, Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_FnDecl(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("SAFETY: The newtype is marked as transparent"), RAST.__default.NoAttr, RAST.Visibility.create_PUB(), RAST.Fn.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_from_ref"), Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("o"), RAST.Type.create_Borrowed(_4_wrappedType))), Std.Wrappers.Option<RAST._IType>.create_Some(RAST.Type.create_Borrowed((RAST.Path.create_Self()).AsType())), Std.Wrappers.Option<RAST._IExpr>.create_Some(RAST.__default.Unsafe(RAST.Expr.create_Block(((((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("mem"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("transmute"))).AsExpr()).Apply1(RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("o")))))))))))));
      if ((((c).dtor_range).HasArithmeticOperations()) && ((Defs.__default.CollectionBaseType((c).dtor_base)).is_None)) {
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(Defs.__default.OpsImpl(new Dafny.Rune('+'), _2_rTypeParamsDecls, _8_resultingType, _7_newtypeName), Defs.__default.OpsImpl(new Dafny.Rune('-'), _2_rTypeParamsDecls, _8_resultingType, _7_newtypeName), Defs.__default.PartialOrdImpl(_2_rTypeParamsDecls, _8_resultingType, _7_newtypeName)));
        if (!(Defs.__default.IsBasedOnChar((c).dtor_base))) {
          s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(Defs.__default.OpsImpl(new Dafny.Rune('*'), _2_rTypeParamsDecls, _8_resultingType, _7_newtypeName), Defs.__default.OpsImpl(new Dafny.Rune('/'), _2_rTypeParamsDecls, _8_resultingType, _7_newtypeName)));
        }
      }
      if (((c).dtor_range).is_Bool) {
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(Defs.__default.UnaryOpsImpl(new Dafny.Rune('!'), _2_rTypeParamsDecls, _8_resultingType, _7_newtypeName)));
      }
      Dafny.ISequence<RAST._IImplMember> _27_implementation;
      Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> _28_traitBodies;
      Dafny.ISequence<RAST._IImplMember> _out12;
      Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> _out13;
      (this).GenClassImplBody((c).dtor_classItems, false, _6_newtypeType, _0_typeParamsSeq, out _out12, out _out13);
      _27_implementation = _out12;
      _28_traitBodies = _out13;
      if ((new BigInteger((_28_traitBodies).Count)).Sign == 1) {
        (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("No support for trait in newtypes yet"));
      }
      if ((new BigInteger((_27_implementation).Count)).Sign == 1) {
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_ImplDecl(RAST.Impl.create_Impl(_2_rTypeParamsDecls, RAST.Type.create_TypeApp(RAST.Type.create_TIdentifier(_7_newtypeName), _1_rTypeParams), _27_implementation))));
      }
      return s;
    }
    public Dafny.ISequence<RAST._IModDecl> GenSynonymType(DAST._ISynonymType c)
    {
      Dafny.ISequence<RAST._IModDecl> s = Dafny.Sequence<RAST._IModDecl>.Empty;
      Dafny.ISequence<DAST._IType> _0_typeParamsSeq;
      Dafny.ISequence<RAST._IType> _1_rTypeParams;
      Dafny.ISequence<RAST._ITypeParamDecl> _2_rTypeParamsDecls;
      Dafny.ISequence<DAST._IType> _out0;
      Dafny.ISequence<RAST._IType> _out1;
      Dafny.ISequence<RAST._ITypeParamDecl> _out2;
      (this).GenTypeParameters((c).dtor_typeParams, out _out0, out _out1, out _out2);
      _0_typeParamsSeq = _out0;
      _1_rTypeParams = _out1;
      _2_rTypeParamsDecls = _out2;
      Dafny.ISequence<Dafny.Rune> _3_synonymTypeName;
      _3_synonymTypeName = Defs.__default.escapeName((c).dtor_name);
      RAST._IType _4_resultingType;
      RAST._IType _out3;
      _out3 = (this).GenType((c).dtor_base, Defs.GenTypeContext.@default());
      _4_resultingType = _out3;
      s = Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_TypeDecl(RAST.TypeSynonym.create((c).dtor_docString, Dafny.Sequence<RAST._IAttribute>.FromElements(), _3_synonymTypeName, _2_rTypeParamsDecls, _4_resultingType)));
      Dafny.ISequence<RAST._ITypeParamDecl> _5_defaultConstrainedTypeParams;
      _5_defaultConstrainedTypeParams = RAST.TypeParamDecl.AddConstraintsMultiple(_2_rTypeParamsDecls, Dafny.Sequence<RAST._IType>.FromElements(RAST.__default.DefaultTrait));
      Std.Wrappers._IOption<DAST._IExpression> _source0 = (c).dtor_witnessExpr;
      {
        if (_source0.is_Some) {
          DAST._IExpression _6_e = _source0.dtor_value;
          {
            RAST._IExpr _7_rStmts;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _8___v9;
            Defs._IEnvironment _9_newEnv;
            RAST._IExpr _out4;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out5;
            Defs._IEnvironment _out6;
            (this).GenStmts((c).dtor_witnessStmts, Defs.SelfInfo.create_NoSelf(), Defs.Environment.Empty(), false, Std.Wrappers.Option<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>>.create_None(), out _out4, out _out5, out _out6);
            _7_rStmts = _out4;
            _8___v9 = _out5;
            _9_newEnv = _out6;
            RAST._IExpr _10_rExpr;
            Defs._IOwnership _11___v10;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _12___v11;
            RAST._IExpr _out7;
            Defs._IOwnership _out8;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out9;
            (this).GenExpr(_6_e, Defs.SelfInfo.create_NoSelf(), _9_newEnv, Defs.Ownership.create_OwnershipOwned(), out _out7, out _out8, out _out9);
            _10_rExpr = _out7;
            _11___v10 = _out8;
            _12___v11 = _out9;
            Dafny.ISequence<Dafny.Rune> _13_constantName;
            _13_constantName = Defs.__default.escapeName(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_init_"), ((c).dtor_name)));
            s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_TopFnDecl(RAST.TopFnDecl.create(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("An element of "), _3_synonymTypeName), Dafny.Sequence<RAST._IAttribute>.FromElements(), RAST.Visibility.create_PUB(), RAST.Fn.create(_13_constantName, _5_defaultConstrainedTypeParams, Dafny.Sequence<RAST._IFormal>.FromElements(), Std.Wrappers.Option<RAST._IType>.create_Some(_4_resultingType), Std.Wrappers.Option<RAST._IExpr>.create_Some((_7_rStmts).Then(_10_rExpr)))))));
          }
          goto after_match0;
        }
      }
      {
      }
    after_match0: ;
      return s;
    }
    public RAST._IExpr write(RAST._IExpr r, bool final)
    {
      RAST._IExpr _0_result = (RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("write!"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_formatter")), r));
      if (final) {
        return _0_result;
      } else {
        return RAST.Expr.create_UnaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("?"), _0_result, DAST.Format.UnaryOpFormat.create_NoFormat());
      }
    }
    public RAST._IExpr writeStr(Dafny.ISequence<Dafny.Rune> s, bool final)
    {
      return (this).write(RAST.Expr.create_LiteralString(s, false, false), false);
    }
    public Dafny.ISequence<RAST._IModDecl> GenEqHashImpls(Dafny.ISequence<DAST._ITypeArgDecl> typeParamsDecls, Dafny.ISequence<RAST._ITypeParamDecl> rTypeParamsDecls, Dafny.ISequence<RAST._IType> rTypeParams, RAST._IType datatypeType, RAST._IExpr eqImplBody, RAST._IExpr hashImplBody)
    {
      Dafny.ISequence<RAST._IModDecl> impls = Dafny.Sequence<RAST._IModDecl>.Empty;
      Dafny.ISequence<RAST._ITypeParamDecl> _0_rTypeParamsDeclsWithEq;
      _0_rTypeParamsDeclsWithEq = rTypeParamsDecls;
      Dafny.ISequence<RAST._ITypeParamDecl> _1_rTypeParamsDeclsWithHash;
      _1_rTypeParamsDeclsWithHash = rTypeParamsDecls;
      BigInteger _hi0 = new BigInteger((rTypeParamsDecls).Count);
      for (BigInteger _2_i = BigInteger.Zero; _2_i < _hi0; _2_i++) {
        if ((((typeParamsDecls).Select(_2_i)).dtor_info).dtor_necessaryForEqualitySupportOfSurroundingInductiveDatatype) {
          _0_rTypeParamsDeclsWithEq = Dafny.Sequence<RAST._ITypeParamDecl>.Update(_0_rTypeParamsDeclsWithEq, _2_i, ((_0_rTypeParamsDeclsWithEq).Select(_2_i)).AddConstraints(Dafny.Sequence<RAST._IType>.FromElements(RAST.__default.Eq, RAST.__default.Hash)));
          _1_rTypeParamsDeclsWithHash = Dafny.Sequence<RAST._ITypeParamDecl>.Update(_1_rTypeParamsDeclsWithHash, _2_i, ((_1_rTypeParamsDeclsWithHash).Select(_2_i)).AddConstraints(Dafny.Sequence<RAST._IType>.FromElements(RAST.__default.Hash)));
        }
      }
      impls = Defs.__default.EqImpl(_0_rTypeParamsDeclsWithEq, datatypeType, rTypeParams, eqImplBody);
      impls = Dafny.Sequence<RAST._IModDecl>.Concat(impls, Dafny.Sequence<RAST._IModDecl>.FromElements(Defs.__default.HashImpl(_1_rTypeParamsDeclsWithHash, datatypeType, hashImplBody)));
      return impls;
    }
    public RAST._IModDecl GenDatatypeDefault(DAST._IDatatypeDefault @default, Dafny.ISequence<Dafny.Rune> datatypeName, RAST._IType datatypeType, Dafny.ISequence<RAST._ITypeParamDecl> rTypeParamsDecls)
    {
      RAST._IModDecl s = RAST.ModDecl.Default();
      Dafny.ISequence<RAST._ITypeParamDecl> _0_constrainedTypeParams;
      _0_constrainedTypeParams = Dafny.Sequence<RAST._ITypeParamDecl>.FromElements();
      BigInteger _hi0 = new BigInteger((rTypeParamsDecls).Count);
      for (BigInteger _1_i = BigInteger.Zero; _1_i < _hi0; _1_i++) {
        RAST._ITypeParamDecl _2_typeParam;
        _2_typeParam = (rTypeParamsDecls).Select(_1_i);
        if (((_1_i) < (new BigInteger(((@default).dtor_readsDefaultOf).Count))) && (((@default).dtor_readsDefaultOf).Select(_1_i))) {
          _2_typeParam = (_2_typeParam).AddConstraints(Dafny.Sequence<RAST._IType>.FromElements(RAST.__default.DefaultTrait));
        }
        _0_constrainedTypeParams = Dafny.Sequence<RAST._ITypeParamDecl>.Concat(_0_constrainedTypeParams, Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(_2_typeParam));
      }
      RAST._IExpr _3_stmts;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _4___v12;
      Defs._IEnvironment _5_env;
      RAST._IExpr _out0;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out1;
      Defs._IEnvironment _out2;
      (this).GenStmts((@default).dtor_stmts, Defs.SelfInfo.create_NoSelf(), Defs.Environment.Empty(), false, Std.Wrappers.Option<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>>.create_None(), out _out0, out _out1, out _out2);
      _3_stmts = _out0;
      _4___v12 = _out1;
      _5_env = _out2;
      Dafny.ISequence<RAST._IAssignIdentifier> _6_assignments;
      _6_assignments = Dafny.Sequence<RAST._IAssignIdentifier>.FromElements();
      BigInteger _hi1 = new BigInteger(((@default).dtor_fields).Count);
      for (BigInteger _7_i = BigInteger.Zero; _7_i < _hi1; _7_i++) {
        RAST._IExpr _8_value;
        Defs._IOwnership _9___v13;
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _10___v14;
        RAST._IExpr _out3;
        Defs._IOwnership _out4;
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out5;
        (this).GenExpr((((@default).dtor_fields).Select(_7_i)).dtor__1, Defs.SelfInfo.create_NoSelf(), _5_env, Defs.Ownership.create_OwnershipOwned(), out _out3, out _out4, out _out5);
        _8_value = _out3;
        _9___v13 = _out4;
        _10___v14 = _out5;
        _6_assignments = Dafny.Sequence<RAST._IAssignIdentifier>.Concat(_6_assignments, Dafny.Sequence<RAST._IAssignIdentifier>.FromElements(RAST.AssignIdentifier.create(Defs.__default.escapeVar((((@default).dtor_fields).Select(_7_i)).dtor__0), _8_value)));
      }
      s = Defs.__default.DefaultDatatypeImpl(_0_constrainedTypeParams, datatypeType, (_3_stmts).Then(RAST.Expr.create_StructBuild((RAST.Expr.create_Identifier(datatypeName)).FSel(Defs.__default.escapeName((@default).dtor_ctorName)), _6_assignments)));
      return s;
    }
    public Dafny.ISequence<RAST._IModDecl> GenDatatype(DAST._IDatatype c, Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> path)
    {
      Dafny.ISequence<RAST._IModDecl> s = Dafny.Sequence<RAST._IModDecl>.Empty;
      bool _0_isRcWrapped;
      _0_isRcWrapped = Defs.__default.IsRcWrapped((c).dtor_attributes);
      Dafny.ISequence<DAST._IType> _1_typeParamsSeq;
      Dafny.ISequence<RAST._IType> _2_rTypeParams;
      Dafny.ISequence<RAST._ITypeParamDecl> _3_rTypeParamsDecls;
      Dafny.ISequence<DAST._IType> _out0;
      Dafny.ISequence<RAST._IType> _out1;
      Dafny.ISequence<RAST._ITypeParamDecl> _out2;
      (this).GenTypeParameters((c).dtor_typeParams, out _out0, out _out1, out _out2);
      _1_typeParamsSeq = _out0;
      _2_rTypeParams = _out1;
      _3_rTypeParamsDecls = _out2;
      Dafny.ISequence<Dafny.Rune> _4_datatypeName;
      Defs._IExternAttribute _5_extern;
      Dafny.ISequence<Dafny.Rune> _out3;
      Defs._IExternAttribute _out4;
      (this).GetName((c).dtor_attributes, (c).dtor_name, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("datatypes"), out _out3, out _out4);
      _4_datatypeName = _out3;
      _5_extern = _out4;
      Dafny.ISequence<RAST._IEnumCase> _6_ctors;
      _6_ctors = Dafny.Sequence<RAST._IEnumCase>.FromElements();
      Dafny.ISequence<DAST._ITypeParameterInfo> _7_typeParamInfos;
      _7_typeParamInfos = Std.Collections.Seq.__default.Map<DAST._ITypeArgDecl, DAST._ITypeParameterInfo>(((System.Func<DAST._ITypeArgDecl, DAST._ITypeParameterInfo>)((_8_typeParamDecl) => {
        return (_8_typeParamDecl).dtor_info;
      })), (c).dtor_typeParams);
      Dafny.ISequence<RAST._IExpr> _9_singletonConstructors;
      _9_singletonConstructors = Dafny.Sequence<RAST._IExpr>.FromElements();
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _10_usedTypeParams;
      _10_usedTypeParams = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
      BigInteger _hi0 = new BigInteger(((c).dtor_ctors).Count);
      for (BigInteger _11_i = BigInteger.Zero; _11_i < _hi0; _11_i++) {
        DAST._IDatatypeCtor _12_ctor;
        _12_ctor = ((c).dtor_ctors).Select(_11_i);
        Dafny.ISequence<RAST._IField> _13_ctorArgs;
        _13_ctorArgs = Dafny.Sequence<RAST._IField>.FromElements();
        bool _14_isNumeric;
        _14_isNumeric = false;
        if ((new BigInteger(((_12_ctor).dtor_args).Count)).Sign == 0) {
          RAST._IExpr _15_instantiation;
          _15_instantiation = RAST.Expr.create_StructBuild((RAST.Expr.create_Identifier(_4_datatypeName)).FSel(Defs.__default.escapeName((_12_ctor).dtor_name)), Dafny.Sequence<RAST._IAssignIdentifier>.FromElements());
          if (_0_isRcWrapped) {
            _15_instantiation = Dafny.Helpers.Id<Func<RAST._IExpr, RAST._IExpr>>((this).rcNew)(_15_instantiation);
          }
          _9_singletonConstructors = Dafny.Sequence<RAST._IExpr>.Concat(_9_singletonConstructors, Dafny.Sequence<RAST._IExpr>.FromElements(_15_instantiation));
        }
        BigInteger _hi1 = new BigInteger(((_12_ctor).dtor_args).Count);
        for (BigInteger _16_j = BigInteger.Zero; _16_j < _hi1; _16_j++) {
          DAST._IDatatypeDtor _17_dtor;
          _17_dtor = ((_12_ctor).dtor_args).Select(_16_j);
          RAST._IType _18_formalType;
          RAST._IType _out5;
          _out5 = (this).GenType(((_17_dtor).dtor_formal).dtor_typ, Defs.GenTypeContext.@default());
          _18_formalType = _out5;
          _10_usedTypeParams = (this).GatherTypeParamNames(_10_usedTypeParams, _18_formalType);
          Dafny.ISequence<Dafny.Rune> _19_formalName;
          _19_formalName = Defs.__default.escapeVar(((_17_dtor).dtor_formal).dtor_name);
          if (((_16_j).Sign == 0) && ((Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")).Equals(_19_formalName))) {
            _14_isNumeric = true;
          }
          if ((((_16_j).Sign != 0) && (_14_isNumeric)) && (!(Std.Strings.__default.OfNat(_16_j)).Equals(_19_formalName))) {
            (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Formal extern names were supposed to be numeric but got "), _19_formalName), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" instead of ")), Std.Strings.__default.OfNat(_16_j)));
            _14_isNumeric = false;
          }
          if ((c).dtor_isCo) {
            _13_ctorArgs = Dafny.Sequence<RAST._IField>.Concat(_13_ctorArgs, Dafny.Sequence<RAST._IField>.FromElements(RAST.Field.create(RAST.Visibility.create_PRIV(), RAST.Formal.create(_19_formalName, RAST.Type.create_TypeApp(((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("LazyFieldWrapper"))).AsType(), Dafny.Sequence<RAST._IType>.FromElements(_18_formalType))))));
          } else {
            _13_ctorArgs = Dafny.Sequence<RAST._IField>.Concat(_13_ctorArgs, Dafny.Sequence<RAST._IField>.FromElements(RAST.Field.create(RAST.Visibility.create_PRIV(), RAST.Formal.create(_19_formalName, _18_formalType))));
          }
        }
        RAST._IFields _20_namedFields;
        _20_namedFields = RAST.Fields.create_NamedFields(_13_ctorArgs);
        if (_14_isNumeric) {
          _20_namedFields = (_20_namedFields).ToNamelessFields();
        }
        _6_ctors = Dafny.Sequence<RAST._IEnumCase>.Concat(_6_ctors, Dafny.Sequence<RAST._IEnumCase>.FromElements(RAST.EnumCase.create((_12_ctor).dtor_docString, Defs.__default.escapeName((_12_ctor).dtor_name), _20_namedFields)));
      }
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _21_unusedTypeParams;
      _21_unusedTypeParams = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Difference(Dafny.Helpers.Id<Func<Dafny.ISequence<RAST._ITypeParamDecl>, Dafny.ISet<Dafny.ISequence<Dafny.Rune>>>>((_22_rTypeParamsDecls) => ((System.Func<Dafny.ISet<Dafny.ISequence<Dafny.Rune>>>)(() => {
        var _coll0 = new System.Collections.Generic.List<Dafny.ISequence<Dafny.Rune>>();
        foreach (RAST._ITypeParamDecl _compr_0 in (_22_rTypeParamsDecls).CloneAsArray()) {
          RAST._ITypeParamDecl _23_tp = (RAST._ITypeParamDecl)_compr_0;
          if ((_22_rTypeParamsDecls).Contains(_23_tp)) {
            _coll0.Add((_23_tp).dtor_name);
          }
        }
        return Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromCollection(_coll0);
      }))())(_3_rTypeParamsDecls), _10_usedTypeParams);
      Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _24_selfPath;
      _24_selfPath = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements((c).dtor_name);
      Dafny.ISequence<RAST._IImplMember> _25_implBodyRaw;
      Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> _26_traitBodies;
      Dafny.ISequence<RAST._IImplMember> _out6;
      Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> _out7;
      (this).GenClassImplBody((c).dtor_body, false, DAST.Type.create_UserDefined(DAST.ResolvedType.create(_24_selfPath, _1_typeParamsSeq, DAST.ResolvedTypeBase.create_Datatype((c).dtor_equalitySupport, _7_typeParamInfos), (c).dtor_attributes, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(), Dafny.Sequence<DAST._IType>.FromElements())), _1_typeParamsSeq, out _out6, out _out7);
      _25_implBodyRaw = _out6;
      _26_traitBodies = _out7;
      Dafny.ISequence<RAST._IImplMember> _27_implBody;
      _27_implBody = _25_implBodyRaw;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _28_emittedFields;
      _28_emittedFields = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
      BigInteger _hi2 = new BigInteger(((c).dtor_ctors).Count);
      for (BigInteger _29_i = BigInteger.Zero; _29_i < _hi2; _29_i++) {
        DAST._IDatatypeCtor _30_ctor;
        _30_ctor = ((c).dtor_ctors).Select(_29_i);
        BigInteger _hi3 = new BigInteger(((_30_ctor).dtor_args).Count);
        for (BigInteger _31_j = BigInteger.Zero; _31_j < _hi3; _31_j++) {
          DAST._IDatatypeDtor _32_dtor;
          _32_dtor = ((_30_ctor).dtor_args).Select(_31_j);
          Dafny.ISequence<Dafny.Rune> _33_callName;
          _33_callName = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.GetOr((_32_dtor).dtor_callName, Defs.__default.escapeVar(((_32_dtor).dtor_formal).dtor_name));
          if (!((_28_emittedFields).Contains(_33_callName))) {
            _28_emittedFields = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_28_emittedFields, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(_33_callName));
            RAST._IType _34_formalType;
            RAST._IType _out8;
            _out8 = (this).GenType(((_32_dtor).dtor_formal).dtor_typ, Defs.GenTypeContext.@default());
            _34_formalType = _out8;
            Dafny.ISequence<RAST._IMatchCase> _35_cases;
            _35_cases = Dafny.Sequence<RAST._IMatchCase>.FromElements();
            BigInteger _hi4 = new BigInteger(((c).dtor_ctors).Count);
            for (BigInteger _36_k = BigInteger.Zero; _36_k < _hi4; _36_k++) {
              DAST._IDatatypeCtor _37_ctor2;
              _37_ctor2 = ((c).dtor_ctors).Select(_36_k);
              Dafny.ISequence<Dafny.Rune> _38_pattern;
              _38_pattern = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_4_datatypeName, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("::")), Defs.__default.escapeName((_37_ctor2).dtor_name));
              RAST._IExpr _39_rhs = RAST.Expr.Default();
              Std.Wrappers._IOption<Dafny.ISequence<Dafny.Rune>> _40_hasMatchingField;
              _40_hasMatchingField = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_None();
              Dafny.ISequence<Dafny.Rune> _41_patternInner;
              _41_patternInner = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("");
              bool _42_isNumeric;
              _42_isNumeric = false;
              BigInteger _hi5 = new BigInteger(((_37_ctor2).dtor_args).Count);
              for (BigInteger _43_l = BigInteger.Zero; _43_l < _hi5; _43_l++) {
                DAST._IDatatypeDtor _44_dtor2;
                _44_dtor2 = ((_37_ctor2).dtor_args).Select(_43_l);
                Dafny.ISequence<Dafny.Rune> _45_patternName;
                _45_patternName = Defs.__default.escapeVar(((_44_dtor2).dtor_formal).dtor_name);
                if (((_43_l).Sign == 0) && ((_45_patternName).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")))) {
                  _42_isNumeric = true;
                }
                if (_42_isNumeric) {
                  _45_patternName = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.GetOr((_44_dtor2).dtor_callName, Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("v"), Std.Strings.__default.OfNat(_43_l)));
                }
                if (object.Equals(((_32_dtor).dtor_formal).dtor_name, ((_44_dtor2).dtor_formal).dtor_name)) {
                  _40_hasMatchingField = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(_45_patternName);
                }
                _41_patternInner = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_41_patternInner, _45_patternName), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(", "));
              }
              if (_42_isNumeric) {
                _38_pattern = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_38_pattern, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("(")), _41_patternInner), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(")"));
              } else {
                _38_pattern = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_38_pattern, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("{")), _41_patternInner), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("}"));
              }
              if ((_40_hasMatchingField).is_Some) {
                if ((c).dtor_isCo) {
                  _39_rhs = (((((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("ops"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Deref"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("deref"))).Apply1(RAST.__default.Borrow((RAST.Expr.create_Identifier((_40_hasMatchingField).dtor_value)).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0"))));
                } else {
                  _39_rhs = RAST.Expr.create_Identifier((_40_hasMatchingField).dtor_value);
                }
              } else {
                _39_rhs = Defs.__default.UnreachablePanicIfVerified((this).pointerType, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("field does not exist on this variant"));
              }
              RAST._IMatchCase _46_ctorMatch;
              _46_ctorMatch = RAST.MatchCase.create(_38_pattern, _39_rhs);
              _35_cases = Dafny.Sequence<RAST._IMatchCase>.Concat(_35_cases, Dafny.Sequence<RAST._IMatchCase>.FromElements(_46_ctorMatch));
            }
            if (((new BigInteger(((c).dtor_typeParams).Count)).Sign == 1) && ((new BigInteger((_21_unusedTypeParams).Count)).Sign == 1)) {
              _35_cases = Dafny.Sequence<RAST._IMatchCase>.Concat(_35_cases, Dafny.Sequence<RAST._IMatchCase>.FromElements(RAST.MatchCase.create(Dafny.Sequence<Dafny.Rune>.Concat(_4_datatypeName, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("::_PhantomVariant(..)")), Defs.__default.UnreachablePanicIfVerified((this).pointerType, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("")))));
            }
            RAST._IExpr _47_methodBody;
            _47_methodBody = RAST.Expr.create_Match(RAST.__default.self, _35_cases);
            _27_implBody = Dafny.Sequence<RAST._IImplMember>.Concat(_27_implBody, Dafny.Sequence<RAST._IImplMember>.FromElements(RAST.ImplMember.create_FnDecl((((new BigInteger(((c).dtor_ctors).Count)) == (BigInteger.One)) ? (Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Returns a borrow of the field "), _33_callName)) : (Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Gets the field "), _33_callName), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" for all enum members which have it")))), Dafny.Sequence<RAST._IAttribute>.FromElements(), RAST.Visibility.create_PUB(), RAST.Fn.create(_33_callName, Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(), Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.selfBorrowed), Std.Wrappers.Option<RAST._IType>.create_Some(RAST.Type.create_Borrowed(_34_formalType)), Std.Wrappers.Option<RAST._IExpr>.create_Some(_47_methodBody)))));
          }
        }
      }
      Dafny.ISequence<RAST._IType> _48_coerceTypes;
      _48_coerceTypes = Dafny.Sequence<RAST._IType>.FromElements();
      Dafny.ISequence<RAST._ITypeParamDecl> _49_rCoerceTypeParams;
      _49_rCoerceTypeParams = Dafny.Sequence<RAST._ITypeParamDecl>.FromElements();
      Dafny.ISequence<RAST._IFormal> _50_coerceArguments;
      _50_coerceArguments = Dafny.Sequence<RAST._IFormal>.FromElements();
      Dafny.IMap<DAST._IType,DAST._IType> _51_coerceMap;
      _51_coerceMap = Dafny.Map<DAST._IType, DAST._IType>.FromElements();
      Dafny.IMap<RAST._IType,RAST._IType> _52_rCoerceMap;
      _52_rCoerceMap = Dafny.Map<RAST._IType, RAST._IType>.FromElements();
      Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr> _53_coerceMapToArg;
      _53_coerceMapToArg = Dafny.Map<_System._ITuple2<RAST._IType, RAST._IType>, RAST._IExpr>.FromElements();
      if ((new BigInteger(((c).dtor_typeParams).Count)).Sign == 1) {
        Dafny.ISequence<RAST._IType> _54_types;
        _54_types = Dafny.Sequence<RAST._IType>.FromElements();
        BigInteger _hi6 = new BigInteger(((c).dtor_typeParams).Count);
        for (BigInteger _55_typeI = BigInteger.Zero; _55_typeI < _hi6; _55_typeI++) {
          DAST._ITypeArgDecl _56_typeParam;
          _56_typeParam = ((c).dtor_typeParams).Select(_55_typeI);
          DAST._IType _57_typeArg;
          RAST._ITypeParamDecl _58_rTypeParamDecl;
          DAST._IType _out9;
          RAST._ITypeParamDecl _out10;
          (this).GenTypeParam(_56_typeParam, out _out9, out _out10);
          _57_typeArg = _out9;
          _58_rTypeParamDecl = _out10;
          RAST._IType _59_rTypeArg;
          RAST._IType _out11;
          _out11 = (this).GenType(_57_typeArg, Defs.GenTypeContext.@default());
          _59_rTypeArg = _out11;
          _54_types = Dafny.Sequence<RAST._IType>.Concat(_54_types, Dafny.Sequence<RAST._IType>.FromElements(RAST.Type.create_TypeApp((((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("marker"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("PhantomData"))).AsType(), Dafny.Sequence<RAST._IType>.FromElements(_59_rTypeArg))));
          if (((_55_typeI) < (new BigInteger((_7_typeParamInfos).Count))) && ((((_7_typeParamInfos).Select(_55_typeI)).dtor_variance).is_Nonvariant)) {
            _48_coerceTypes = Dafny.Sequence<RAST._IType>.Concat(_48_coerceTypes, Dafny.Sequence<RAST._IType>.FromElements(_59_rTypeArg));
            goto continue_6;
          }
          DAST._ITypeArgDecl _60_coerceTypeParam;
          DAST._ITypeArgDecl _61_dt__update__tmp_hMyj563y__0 = _56_typeParam;
          Dafny.ISequence<Dafny.Rune> _62_dt__update_hname_hMyj563y__0 = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_T"), Std.Strings.__default.OfNat(_55_typeI));
          _60_coerceTypeParam = DAST.TypeArgDecl.create(_62_dt__update_hname_hMyj563y__0, (_61_dt__update__tmp_hMyj563y__0).dtor_bounds, (_61_dt__update__tmp_hMyj563y__0).dtor_info);
          DAST._IType _63_coerceTypeArg;
          RAST._ITypeParamDecl _64_rCoerceTypeParamDecl;
          DAST._IType _out12;
          RAST._ITypeParamDecl _out13;
          (this).GenTypeParam(_60_coerceTypeParam, out _out12, out _out13);
          _63_coerceTypeArg = _out12;
          _64_rCoerceTypeParamDecl = _out13;
          _51_coerceMap = Dafny.Map<DAST._IType, DAST._IType>.Merge(_51_coerceMap, Dafny.Map<DAST._IType, DAST._IType>.FromElements(new Dafny.Pair<DAST._IType, DAST._IType>(_57_typeArg, _63_coerceTypeArg)));
          RAST._IType _65_rCoerceType;
          RAST._IType _out14;
          _out14 = (this).GenType(_63_coerceTypeArg, Defs.GenTypeContext.@default());
          _65_rCoerceType = _out14;
          _52_rCoerceMap = Dafny.Map<RAST._IType, RAST._IType>.Merge(_52_rCoerceMap, Dafny.Map<RAST._IType, RAST._IType>.FromElements(new Dafny.Pair<RAST._IType, RAST._IType>(_59_rTypeArg, _65_rCoerceType)));
          _48_coerceTypes = Dafny.Sequence<RAST._IType>.Concat(_48_coerceTypes, Dafny.Sequence<RAST._IType>.FromElements(_65_rCoerceType));
          _49_rCoerceTypeParams = Dafny.Sequence<RAST._ITypeParamDecl>.Concat(_49_rCoerceTypeParams, Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(_64_rCoerceTypeParamDecl));
          Dafny.ISequence<Dafny.Rune> _66_coerceFormal;
          _66_coerceFormal = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("f_"), Std.Strings.__default.OfNat(_55_typeI));
          _53_coerceMapToArg = Dafny.Map<_System._ITuple2<RAST._IType, RAST._IType>, RAST._IExpr>.Merge(_53_coerceMapToArg, Dafny.Map<_System._ITuple2<RAST._IType, RAST._IType>, RAST._IExpr>.FromElements(new Dafny.Pair<_System._ITuple2<RAST._IType, RAST._IType>, RAST._IExpr>(_System.Tuple2<RAST._IType, RAST._IType>.create(_59_rTypeArg, _65_rCoerceType), (RAST.Expr.create_Identifier(_66_coerceFormal)).Clone())));
          _50_coerceArguments = Dafny.Sequence<RAST._IFormal>.Concat(_50_coerceArguments, Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.create(_66_coerceFormal, Dafny.Helpers.Id<Func<RAST._IType, RAST._IType>>((this).rc)(RAST.Type.create_IntersectionType(RAST.Type.create_ImplType(RAST.Type.create_FnType(Dafny.Sequence<RAST._IType>.FromElements(_59_rTypeArg), _65_rCoerceType)), RAST.__default.StaticTrait)))));
        continue_6: ;
        }
      after_6: ;
        if ((new BigInteger((_21_unusedTypeParams).Count)).Sign == 1) {
          _6_ctors = Dafny.Sequence<RAST._IEnumCase>.Concat(_6_ctors, Dafny.Sequence<RAST._IEnumCase>.FromElements(RAST.EnumCase.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_PhantomVariant"), RAST.Fields.create_NamelessFields(Std.Collections.Seq.__default.Map<RAST._IType, RAST._INamelessField>(((System.Func<RAST._IType, RAST._INamelessField>)((_67_tpe) => {
  return RAST.NamelessField.create(RAST.Visibility.create_PRIV(), _67_tpe);
})), _54_types)))));
        }
      }
      bool _68_cIsAlwaysEq;
      _68_cIsAlwaysEq = (((c).dtor_equalitySupport).is_ConsultTypeArguments) && (Dafny.Helpers.Id<Func<DAST._IDatatype, bool>>((_69_c) => Dafny.Helpers.Quantifier<DAST._ITypeArgDecl>(((_69_c).dtor_typeParams).UniqueElements, true, (((_forall_var_0) => {
        DAST._ITypeArgDecl _70_t = (DAST._ITypeArgDecl)_forall_var_0;
        return !(((_69_c).dtor_typeParams).Contains(_70_t)) || (!(((_70_t).dtor_info).dtor_necessaryForEqualitySupportOfSurroundingInductiveDatatype));
      }))))(c));
      RAST._IType _71_datatypeType;
      _71_datatypeType = RAST.Type.create_TypeApp(RAST.Type.create_TIdentifier(_4_datatypeName), _2_rTypeParams);
      s = Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_EnumDecl(RAST.Enum.create((c).dtor_docString, Dafny.Sequence<RAST._IAttribute>.FromElements(RAST.Attribute.DeriveClone), _4_datatypeName, _3_rTypeParamsDecls, _6_ctors)), RAST.ModDecl.create_ImplDecl(RAST.Impl.create_Impl(_3_rTypeParamsDecls, _71_datatypeType, _27_implBody)));
      if ((new BigInteger(((c).dtor_superTraitTypes).Count)).Sign == 1) {
        RAST._IType _72_fullType;
        if (_0_isRcWrapped) {
          _72_fullType = Dafny.Helpers.Id<Func<RAST._IType, RAST._IType>>((this).rc)(_71_datatypeType);
        } else {
          _72_fullType = _71_datatypeType;
        }
        Std.Wrappers._IOption<RAST._IModDecl> _73_downcastDefinitionOpt;
        _73_downcastDefinitionOpt = Defs.__default.DowncastTraitDeclFor(_3_rTypeParamsDecls, _72_fullType);
        if ((_73_downcastDefinitionOpt).is_None) {
          RAST._IExpr _74_dummy;
          RAST._IExpr _out15;
          _out15 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Could not generate downcast definition for "), (_72_fullType)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), (this).InitEmptyExpr());
          _74_dummy = _out15;
        } else {
          s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements((_73_downcastDefinitionOpt).dtor_value));
        }
        Std.Wrappers._IOption<RAST._IModDecl> _75_downcastImplementationsOpt;
        _75_downcastImplementationsOpt = Defs.__default.DowncastImplFor((this).rcNew, _3_rTypeParamsDecls, _72_fullType);
        if ((_75_downcastImplementationsOpt).is_None) {
          RAST._IExpr _76_dummy;
          RAST._IExpr _out16;
          _out16 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Could not generate downcast implementation for "), (_72_fullType)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), (this).InitEmptyExpr());
          _76_dummy = _out16;
        } else {
          s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements((_75_downcastImplementationsOpt).dtor_value));
        }
        BigInteger _hi7 = new BigInteger(((c).dtor_superTraitNegativeTypes).Count);
        for (BigInteger _77_i = BigInteger.Zero; _77_i < _hi7; _77_i++) {
          RAST._IType _78_negativeTraitType;
          RAST._IType _out17;
          _out17 = (this).GenType(((c).dtor_superTraitNegativeTypes).Select(_77_i), Defs.GenTypeContext.@default());
          _78_negativeTraitType = _out17;
          Std.Wrappers._IOption<RAST._IModDecl> _79_downcastDefinitionOpt;
          _79_downcastDefinitionOpt = Defs.__default.DowncastNotImplFor(_3_rTypeParamsDecls, _78_negativeTraitType, _72_fullType);
          if ((_79_downcastDefinitionOpt).is_None) {
            RAST._IExpr _80_dummy;
            RAST._IExpr _out18;
            _out18 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Could not generate negative downcast definition for "), (_72_fullType)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), (this).InitEmptyExpr());
            _80_dummy = _out18;
          } else {
            s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements((_79_downcastDefinitionOpt).dtor_value));
          }
        }
        BigInteger _hi8 = new BigInteger(((c).dtor_superTraitTypes).Count);
        for (BigInteger _81_i = BigInteger.Zero; _81_i < _hi8; _81_i++) {
          DAST._IType _82_c;
          _82_c = ((c).dtor_superTraitTypes).Select(_81_i);
          if ((((_82_c).is_UserDefined) && ((((_82_c).dtor_resolved).dtor_kind).is_Trait)) && ((new BigInteger((((_82_c).dtor_resolved).dtor_extendedTypes).Count)).Sign == 0)) {
            goto continue_7;
          }
          RAST._IType _83_cType;
          RAST._IType _out19;
          _out19 = (this).GenType(_82_c, Defs.GenTypeContext.@default());
          _83_cType = _out19;
          bool _84_isImplementing;
          _84_isImplementing = true;
          Std.Wrappers._IOption<RAST._IModDecl> _85_downcastImplementationsOpt;
          _85_downcastImplementationsOpt = Defs.__default.DowncastImplTraitFor(_3_rTypeParamsDecls, _83_cType, _84_isImplementing, _72_fullType);
          if ((_85_downcastImplementationsOpt).is_None) {
            RAST._IExpr _86_dummy;
            RAST._IExpr _out20;
            _out20 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Could not generate downcast implementation of "), (_83_cType)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" for ")), (_72_fullType)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), (this).InitEmptyExpr());
            _86_dummy = _out20;
          } else {
            s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements((_85_downcastImplementationsOpt).dtor_value));
          }
        continue_7: ;
        }
      after_7: ;
      }
      Dafny.ISequence<RAST._IMatchCase> _87_printImplBodyCases;
      _87_printImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.FromElements();
      Dafny.ISequence<RAST._IMatchCase> _88_hashImplBodyCases;
      _88_hashImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.FromElements();
      Dafny.ISequence<RAST._IMatchCase> _89_coerceImplBodyCases;
      _89_coerceImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.FromElements();
      Dafny.ISequence<RAST._IMatchCase> _90_partialEqImplBodyCases;
      _90_partialEqImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.FromElements();
      BigInteger _hi9 = new BigInteger(((c).dtor_ctors).Count);
      for (BigInteger _91_i = BigInteger.Zero; _91_i < _hi9; _91_i++) {
        DAST._IDatatypeCtor _92_ctor;
        _92_ctor = ((c).dtor_ctors).Select(_91_i);
        Dafny.ISequence<Dafny.Rune> _93_ctorMatch;
        _93_ctorMatch = Defs.__default.escapeName((_92_ctor).dtor_name);
        Dafny.ISequence<Dafny.Rune> _94_modulePrefix;
        if (((((c).dtor_enclosingModule))).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_module"))) {
          _94_modulePrefix = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("");
        } else {
          _94_modulePrefix = Dafny.Sequence<Dafny.Rune>.Concat((((c).dtor_enclosingModule)), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("."));
        }
        Dafny.ISequence<Dafny.Rune> _95_ctorName;
        _95_ctorName = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_94_modulePrefix, ((c).dtor_name)), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(".")), ((_92_ctor).dtor_name));
        if (((new BigInteger((_95_ctorName).Count)) >= (new BigInteger(13))) && (((_95_ctorName).Subsequence(BigInteger.Zero, new BigInteger(13))).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_System.Tuple")))) {
          _95_ctorName = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("");
        }
        RAST._IExpr _96_printRhs;
        _96_printRhs = (this).writeStr(Dafny.Sequence<Dafny.Rune>.Concat(_95_ctorName, (((_92_ctor).dtor_hasAnyArgs) ? (Dafny.Sequence<Dafny.Rune>.UnicodeFromString("(")) : (Dafny.Sequence<Dafny.Rune>.UnicodeFromString("")))), false);
        RAST._IExpr _97_hashRhs;
        _97_hashRhs = (this).InitEmptyExpr();
        RAST._IExpr _98_partialEqRhs;
        _98_partialEqRhs = RAST.Expr.create_LiteralBool(true);
        Dafny.ISequence<RAST._IAssignIdentifier> _99_coerceRhsArgs;
        _99_coerceRhsArgs = Dafny.Sequence<RAST._IAssignIdentifier>.FromElements();
        bool _100_isNumeric;
        _100_isNumeric = false;
        Dafny.ISequence<Dafny.Rune> _101_ctorMatchInner;
        _101_ctorMatchInner = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("");
        Dafny.ISequence<Dafny.Rune> _102_ctorMatchInner2;
        _102_ctorMatchInner2 = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("");
        BigInteger _hi10 = new BigInteger(((_92_ctor).dtor_args).Count);
        for (BigInteger _103_j = BigInteger.Zero; _103_j < _hi10; _103_j++) {
          DAST._IDatatypeDtor _104_dtor;
          _104_dtor = ((_92_ctor).dtor_args).Select(_103_j);
          Dafny.ISequence<Dafny.Rune> _105_patternName;
          _105_patternName = Defs.__default.escapeVar(((_104_dtor).dtor_formal).dtor_name);
          DAST._IType _106_formalType;
          _106_formalType = ((_104_dtor).dtor_formal).dtor_typ;
          if (((_103_j).Sign == 0) && ((_105_patternName).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")))) {
            _100_isNumeric = true;
          }
          if (_100_isNumeric) {
            _105_patternName = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.GetOr((_104_dtor).dtor_callName, Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("v"), Std.Strings.__default.OfNat(_103_j)));
          }
          if ((_106_formalType).is_Arrow) {
            _97_hashRhs = (_97_hashRhs).Then(((RAST.Expr.create_LiteralInt(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0"))).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("hash"))).Apply1(RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_state"))));
          } else {
            _97_hashRhs = (_97_hashRhs).Then((Defs.__default.hash__function).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.Expr.create_Identifier(_105_patternName), RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_state")))));
          }
          _101_ctorMatchInner = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_101_ctorMatchInner, _105_patternName), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(", "));
          Dafny.ISequence<Dafny.Rune> _107_matchingVariable2;
          _107_matchingVariable2 = Defs.__default.prefixWith2(_105_patternName);
          Dafny.ISequence<Dafny.Rune> _108_patternPrefix;
          if (_100_isNumeric) {
            _108_patternPrefix = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("");
          } else {
            _108_patternPrefix = Dafny.Sequence<Dafny.Rune>.Concat(_105_patternName, Dafny.Sequence<Dafny.Rune>.UnicodeFromString(": "));
          }
          _102_ctorMatchInner2 = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_102_ctorMatchInner2, _108_patternPrefix), _107_matchingVariable2), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(", "));
          if ((_106_formalType).is_Arrow) {
            _98_partialEqRhs = (_98_partialEqRhs).And(RAST.Expr.create_LiteralBool(false));
          } else {
            _98_partialEqRhs = (_98_partialEqRhs).And((RAST.Expr.create_Identifier(_105_patternName)).Equals(RAST.Expr.create_Identifier(_107_matchingVariable2)));
          }
          if ((_103_j).Sign == 1) {
            _96_printRhs = (_96_printRhs).Then((this).writeStr(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(", "), false));
          }
          _96_printRhs = (_96_printRhs).Then((((_106_formalType).is_Arrow) ? ((this).writeStr(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("<function>"), false)) : (RAST.Expr.create_UnaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("?"), ((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("DafnyPrint"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("fmt_print"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.Expr.create_Identifier(_105_patternName), RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_formatter")), RAST.Expr.create_LiteralBool(false))), DAST.Format.UnaryOpFormat.create_NoFormat()))));
          RAST._IExpr _109_coerceRhsArg = RAST.Expr.Default();
          RAST._IType _110_formalTpe;
          RAST._IType _out21;
          _out21 = (this).GenType(_106_formalType, Defs.GenTypeContext.@default());
          _110_formalTpe = _out21;
          DAST._IType _111_newFormalType;
          _111_newFormalType = (_106_formalType).Replace(_51_coerceMap);
          RAST._IType _112_newFormalTpe;
          _112_newFormalTpe = (_110_formalTpe).ReplaceMap(_52_rCoerceMap);
          Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>> _113_upcastConverter;
          _113_upcastConverter = (this).UpcastConversionLambda(_106_formalType, _110_formalTpe, _111_newFormalType, _112_newFormalTpe, _53_coerceMapToArg);
          if ((_113_upcastConverter).is_Success) {
            RAST._IExpr _114_coercionFunction;
            _114_coercionFunction = (_113_upcastConverter).dtor_value;
            _109_coerceRhsArg = (_114_coercionFunction).Apply1(RAST.Expr.create_Identifier(_105_patternName));
          } else {
            (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Could not generate coercion function for contructor "), Std.Strings.__default.OfNat(_103_j)), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" of ")), _4_datatypeName));
            _109_coerceRhsArg = (RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("todo!"))).Apply1(RAST.Expr.create_LiteralString((this.error).dtor_value, false, false));
          }
          _99_coerceRhsArgs = Dafny.Sequence<RAST._IAssignIdentifier>.Concat(_99_coerceRhsArgs, Dafny.Sequence<RAST._IAssignIdentifier>.FromElements(RAST.AssignIdentifier.create(_105_patternName, _109_coerceRhsArg)));
        }
        RAST._IExpr _115_coerceRhs;
        _115_coerceRhs = RAST.Expr.create_StructBuild((RAST.Expr.create_Identifier(_4_datatypeName)).FSel(Defs.__default.escapeName((_92_ctor).dtor_name)), _99_coerceRhsArgs);
        Dafny.ISequence<Dafny.Rune> _116_pattern = Dafny.Sequence<Dafny.Rune>.Empty;
        Dafny.ISequence<Dafny.Rune> _117_pattern2 = Dafny.Sequence<Dafny.Rune>.Empty;
        if (_100_isNumeric) {
          _116_pattern = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_93_ctorMatch, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("(")), _101_ctorMatchInner), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(")"));
          _117_pattern2 = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_93_ctorMatch, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("(")), _102_ctorMatchInner2), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(")"));
        } else {
          _116_pattern = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_93_ctorMatch, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("{")), _101_ctorMatchInner), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("}"));
          _117_pattern2 = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_93_ctorMatch, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("{")), _102_ctorMatchInner2), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("}"));
        }
        if ((_92_ctor).dtor_hasAnyArgs) {
          _96_printRhs = (_96_printRhs).Then((this).writeStr(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(")"), false));
        }
        _96_printRhs = (_96_printRhs).Then((RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Ok"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.Expr.create_Tuple(Dafny.Sequence<RAST._IExpr>.FromElements()))));
        _87_printImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.Concat(_87_printImplBodyCases, Dafny.Sequence<RAST._IMatchCase>.FromElements(RAST.MatchCase.create(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_4_datatypeName, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("::")), _116_pattern), RAST.Expr.create_Block(_96_printRhs))));
        _88_hashImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.Concat(_88_hashImplBodyCases, Dafny.Sequence<RAST._IMatchCase>.FromElements(RAST.MatchCase.create(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_4_datatypeName, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("::")), _116_pattern), RAST.Expr.create_Block(_97_hashRhs))));
        _90_partialEqImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.Concat(_90_partialEqImplBodyCases, Dafny.Sequence<RAST._IMatchCase>.FromElements(RAST.MatchCase.create(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("("), _4_datatypeName), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("::")), _116_pattern), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(", ")), _4_datatypeName), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("::")), _117_pattern2), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(")")), RAST.Expr.create_Block(_98_partialEqRhs))));
        _89_coerceImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.Concat(_89_coerceImplBodyCases, Dafny.Sequence<RAST._IMatchCase>.FromElements(RAST.MatchCase.create(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(_4_datatypeName, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("::")), _116_pattern), RAST.Expr.create_Block(_115_coerceRhs))));
      }
      _90_partialEqImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.Concat(_90_partialEqImplBodyCases, Dafny.Sequence<RAST._IMatchCase>.FromElements(RAST.MatchCase.create(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_"), RAST.Expr.create_Block(RAST.Expr.create_LiteralBool(false)))));
      if (((new BigInteger(((c).dtor_typeParams).Count)).Sign == 1) && ((new BigInteger((_21_unusedTypeParams).Count)).Sign == 1)) {
        Dafny.ISequence<RAST._IMatchCase> _118_extraCases;
        _118_extraCases = Dafny.Sequence<RAST._IMatchCase>.FromElements(RAST.MatchCase.create(Dafny.Sequence<Dafny.Rune>.Concat(_4_datatypeName, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("::_PhantomVariant(..)")), RAST.Expr.create_Block(Defs.__default.UnreachablePanicIfVerified((this).pointerType, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("")))));
        _87_printImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.Concat(_87_printImplBodyCases, _118_extraCases);
        _88_hashImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.Concat(_88_hashImplBodyCases, _118_extraCases);
        _89_coerceImplBodyCases = Dafny.Sequence<RAST._IMatchCase>.Concat(_89_coerceImplBodyCases, _118_extraCases);
      }
      RAST._IExpr _119_printImplBody;
      _119_printImplBody = RAST.Expr.create_Match(RAST.__default.self, _87_printImplBodyCases);
      RAST._IExpr _120_hashImplBody;
      _120_hashImplBody = RAST.Expr.create_Match(RAST.__default.self, _88_hashImplBodyCases);
      RAST._IExpr _121_eqImplBody;
      _121_eqImplBody = RAST.Expr.create_Match(RAST.Expr.create_Tuple(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.__default.self, RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("other")))), _90_partialEqImplBodyCases);
      s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(Defs.__default.DebugImpl(_3_rTypeParamsDecls, _71_datatypeType, _2_rTypeParams), Defs.__default.PrintImpl(_3_rTypeParamsDecls, _71_datatypeType, _2_rTypeParams, _119_printImplBody)));
      if ((new BigInteger((_49_rCoerceTypeParams).Count)).Sign == 1) {
        RAST._IExpr _122_coerceImplBody;
        _122_coerceImplBody = RAST.Expr.create_Match(RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this")), _89_coerceImplBodyCases);
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(Defs.__default.CoerceImpl((this).rc, (this).rcNew, _3_rTypeParamsDecls, _4_datatypeName, _71_datatypeType, _49_rCoerceTypeParams, _50_coerceArguments, _48_coerceTypes, _122_coerceImplBody)));
      }
      if ((new BigInteger((_9_singletonConstructors).Count)) == (new BigInteger(((c).dtor_ctors).Count))) {
        RAST._IType _123_instantiationType;
        if (_0_isRcWrapped) {
          _123_instantiationType = Dafny.Helpers.Id<Func<RAST._IType, RAST._IType>>((this).rc)(_71_datatypeType);
        } else {
          _123_instantiationType = _71_datatypeType;
        }
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(Defs.__default.SingletonsImpl(_3_rTypeParamsDecls, _71_datatypeType, _123_instantiationType, _9_singletonConstructors)));
      }
      if (((c).dtor_equalitySupport).is_ConsultTypeArguments) {
        Dafny.ISequence<RAST._IModDecl> _124_impls;
        Dafny.ISequence<RAST._IModDecl> _out22;
        _out22 = (this).GenEqHashImpls((c).dtor_typeParams, _3_rTypeParamsDecls, _2_rTypeParams, _71_datatypeType, _121_eqImplBody, _120_hashImplBody);
        _124_impls = _out22;
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, _124_impls);
      }
      Std.Wrappers._IOption<DAST._IDatatypeDefault> _source0 = (c).dtor_defaultValue;
      {
        if (_source0.is_Some) {
          DAST._IDatatypeDefault _125_default = _source0.dtor_value;
          {
            RAST._IModDecl _126_defaultImpl;
            RAST._IModDecl _out23;
            _out23 = (this).GenDatatypeDefault(_125_default, _4_datatypeName, _71_datatypeType, _3_rTypeParamsDecls);
            _126_defaultImpl = _out23;
            s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(_126_defaultImpl));
          }
          goto after_match0;
        }
      }
      {
      }
    after_match0: ;
      if ((new BigInteger(((c).dtor_ctors).Count)).Sign == 1) {
        s = Dafny.Sequence<RAST._IModDecl>.Concat(s, Dafny.Sequence<RAST._IModDecl>.FromElements(Defs.__default.AsRefDatatypeImpl(_3_rTypeParamsDecls, _71_datatypeType)));
      }
      Dafny.ISequence<RAST._IModDecl> _127_superTraitImplementations;
      Dafny.ISequence<RAST._IModDecl> _out24;
      _out24 = (this).GenTraitImplementations(path, _2_rTypeParams, _3_rTypeParamsDecls, (c).dtor_superTraitTypes, _26_traitBodies, _5_extern, _68_cIsAlwaysEq, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("datatype"));
      _127_superTraitImplementations = _out24;
      s = Dafny.Sequence<RAST._IModDecl>.Concat(s, _127_superTraitImplementations);
      return s;
    }
    public RAST._IPath GenPath(Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> p, bool escape)
    {
      RAST._IPath r = RAST.Path.Default();
      if ((new BigInteger((p).Count)).Sign == 0) {
        r = RAST.Path.create_Self();
        return r;
      } else {
        Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _0_p;
        _0_p = p;
        Dafny.ISequence<Dafny.Rune> _1_name;
        _1_name = (((_0_p).Select(BigInteger.Zero)));
        if (((new BigInteger((_1_name).Count)) >= (new BigInteger(2))) && (((_1_name).Subsequence(BigInteger.Zero, new BigInteger(2))).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("::")))) {
          r = RAST.Path.create_Global();
          _0_p = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Update(_0_p, BigInteger.Zero, (_1_name).Drop(new BigInteger(2)));
        } else if (((((_0_p).Select(BigInteger.Zero)))).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_System"))) {
          r = RAST.__default.dafny__runtime;
        } else {
          r = (this).thisFile;
        }
        BigInteger _hi0 = new BigInteger((_0_p).Count);
        for (BigInteger _2_i = BigInteger.Zero; _2_i < _hi0; _2_i++) {
          Dafny.ISequence<Dafny.Rune> _3_name;
          _3_name = ((_0_p).Select(_2_i));
          if (escape) {
            _System._ITuple2<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISequence<Dafny.Rune>> _let_tmp_rhs0 = DafnyCompilerRustUtils.__default.DafnyNameToContainingPathAndName(_3_name, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements());
            Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _4_modules = _let_tmp_rhs0.dtor__0;
            Dafny.ISequence<Dafny.Rune> _5_finalName = _let_tmp_rhs0.dtor__1;
            BigInteger _hi1 = new BigInteger((_4_modules).Count);
            for (BigInteger _6_j = BigInteger.Zero; _6_j < _hi1; _6_j++) {
              r = (r).MSel(Defs.__default.escapeName(((_4_modules).Select(_6_j))));
            }
            r = (r).MSel(Defs.__default.escapeName(_5_finalName));
          } else {
            r = (r).MSels(Defs.__default.SplitRustPathElement(Defs.__default.ReplaceDotByDoubleColon((_3_name)), Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("")));
          }
        }
      }
      return r;
    }
    public RAST._IType GenPathType(Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> p)
    {
      RAST._IType t = RAST.Type.Default();
      RAST._IPath _0_p;
      RAST._IPath _out0;
      _out0 = (this).GenPath(p, true);
      _0_p = _out0;
      t = (_0_p).AsType();
      return t;
    }
    public RAST._IExpr GenPathExpr(Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> p, bool escape)
    {
      RAST._IExpr e = RAST.Expr.Default();
      if ((new BigInteger((p).Count)).Sign == 0) {
        e = RAST.__default.self;
        return e;
      }
      RAST._IPath _0_p;
      RAST._IPath _out0;
      _out0 = (this).GenPath(p, escape);
      _0_p = _out0;
      e = (_0_p).AsExpr();
      return e;
    }
    public Dafny.ISequence<RAST._IType> GenTypeArgs(Dafny.ISequence<DAST._IType> @args, bool genTypeContext)
    {
      Dafny.ISequence<RAST._IType> s = Dafny.Sequence<RAST._IType>.Empty;
      s = Dafny.Sequence<RAST._IType>.FromElements();
      BigInteger _hi0 = new BigInteger((@args).Count);
      for (BigInteger _0_i = BigInteger.Zero; _0_i < _hi0; _0_i++) {
        RAST._IType _1_genTp;
        RAST._IType _out0;
        _out0 = (this).GenType((@args).Select(_0_i), genTypeContext);
        _1_genTp = _out0;
        s = Dafny.Sequence<RAST._IType>.Concat(s, Dafny.Sequence<RAST._IType>.FromElements(_1_genTp));
      }
      return s;
    }
    public RAST._IType GenType(DAST._IType c, bool genTypeContext)
    {
      RAST._IType s = RAST.Type.Default();
      DAST._IType _source0 = c;
      {
        if (_source0.is_UserDefined) {
          DAST._IResolvedType _0_resolved = _source0.dtor_resolved;
          {
            RAST._IType _1_t;
            RAST._IType _out0;
            _out0 = (this).GenPathType((_0_resolved).dtor_path);
            _1_t = _out0;
            Dafny.ISequence<RAST._IType> _2_typeArgs;
            Dafny.ISequence<RAST._IType> _out1;
            _out1 = (this).GenTypeArgs((_0_resolved).dtor_typeArgs, false);
            _2_typeArgs = _out1;
            if ((new BigInteger((_2_typeArgs).Count)).Sign == 1) {
              s = RAST.Type.create_TypeApp(_1_t, _2_typeArgs);
            } else {
              s = _1_t;
            }
            DAST._IResolvedTypeBase _source1 = (_0_resolved).dtor_kind;
            {
              if (_source1.is_Class) {
                {
                  s = (this).Object(s);
                }
                goto after_match1;
              }
            }
            {
              if (_source1.is_Datatype) {
                {
                  if (Defs.__default.IsRcWrapped((_0_resolved).dtor_attributes)) {
                    s = Dafny.Helpers.Id<Func<RAST._IType, RAST._IType>>((this).rc)(s);
                  }
                }
                goto after_match1;
              }
            }
            {
              if (_source1.is_Trait) {
                DAST._ITraitType traitType0 = _source1.dtor_traitType;
                if (traitType0.is_GeneralTrait) {
                  {
                    if (!((genTypeContext))) {
                      s = RAST.__default.Box(RAST.Type.create_DynType(s));
                    }
                  }
                  goto after_match1;
                }
              }
            }
            {
              if (_source1.is_Trait) {
                DAST._ITraitType traitType1 = _source1.dtor_traitType;
                if (traitType1.is_ObjectTrait) {
                  {
                    if (((_0_resolved).dtor_path).Equals(Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_System"), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("object")))) {
                      s = (this).AnyTrait;
                    }
                    if (!((genTypeContext))) {
                      s = (this).Object(RAST.Type.create_DynType(s));
                    }
                  }
                  goto after_match1;
                }
              }
            }
            {
              if (_source1.is_SynonymType) {
                DAST._IType _3_base = _source1.dtor_baseType;
                {
                  RAST._IType _4_underlying;
                  RAST._IType _out2;
                  _out2 = (this).GenType(_3_base, Defs.GenTypeContext.@default());
                  _4_underlying = _out2;
                  s = RAST.Type.create_TSynonym(s, _4_underlying);
                }
                goto after_match1;
              }
            }
            {
              DAST._IType _5_base = _source1.dtor_baseType;
              DAST._INewtypeRange _6_range = _source1.dtor_range;
              bool _7_erased = _source1.dtor_erase;
              {
                if (_7_erased) {
                  Std.Wrappers._IOption<RAST._IType> _8_unwrappedType;
                  _8_unwrappedType = Defs.__default.NewtypeRangeToUnwrappedBoundedRustType(_5_base, _6_range);
                  if ((_8_unwrappedType).is_Some) {
                    s = (_8_unwrappedType).dtor_value;
                  } else {
                    RAST._IType _9_unwrappedType;
                    RAST._IType _out3;
                    _out3 = (this).GenType(_5_base, Defs.GenTypeContext.@default());
                    _9_unwrappedType = _out3;
                    s = _9_unwrappedType;
                  }
                } else if (Defs.__default.IsNewtypeCopy(_6_range)) {
                  s = RAST.Type.create_TMetaData(s, true, (_6_range).CanOverflow());
                }
              }
            }
          after_match1: ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Object) {
          {
            s = (this).AnyTrait;
            if (!((genTypeContext))) {
              s = (this).Object(RAST.Type.create_DynType(s));
            }
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Tuple) {
          Dafny.ISequence<DAST._IType> _10_types = _source0.dtor_Tuple_a0;
          {
            Dafny.ISequence<RAST._IType> _11_args;
            _11_args = Dafny.Sequence<RAST._IType>.FromElements();
            BigInteger _12_i;
            _12_i = BigInteger.Zero;
            while ((_12_i) < (new BigInteger((_10_types).Count))) {
              RAST._IType _13_generated;
              RAST._IType _out4;
              _out4 = (this).GenType((_10_types).Select(_12_i), false);
              _13_generated = _out4;
              _11_args = Dafny.Sequence<RAST._IType>.Concat(_11_args, Dafny.Sequence<RAST._IType>.FromElements(_13_generated));
              _12_i = (_12_i) + (BigInteger.One);
            }
            if ((new BigInteger((_10_types).Count)) <= (RAST.__default.MAX__TUPLE__SIZE)) {
              s = RAST.Type.create_TupleType(_11_args);
            } else {
              s = RAST.__default.SystemTupleType(_11_args);
            }
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Array) {
          DAST._IType _14_element = _source0.dtor_element;
          BigInteger _15_dims = _source0.dtor_dims;
          {
            if ((_15_dims) > (new BigInteger(16))) {
              s = RAST.__default.RawType(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("<i>Array of dimensions greater than 16</i>"));
            } else {
              RAST._IType _16_elem;
              RAST._IType _out5;
              _out5 = (this).GenType(_14_element, false);
              _16_elem = _out5;
              if ((_15_dims) == (BigInteger.One)) {
                s = RAST.Type.create_Array(_16_elem, Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_None());
                s = (this).Object(s);
              } else {
                Dafny.ISequence<Dafny.Rune> _17_n;
                _17_n = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Array"), Std.Strings.__default.OfNat(_15_dims));
                s = (((RAST.__default.dafny__runtime).MSel(_17_n)).AsType()).Apply(Dafny.Sequence<RAST._IType>.FromElements(_16_elem));
                s = (this).Object(s);
              }
            }
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Seq) {
          DAST._IType _18_element = _source0.dtor_element;
          {
            RAST._IType _19_elem;
            RAST._IType _out6;
            _out6 = (this).GenType(_18_element, false);
            _19_elem = _out6;
            s = RAST.Type.create_TypeApp(((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Sequence"))).AsType(), Dafny.Sequence<RAST._IType>.FromElements(_19_elem));
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Set) {
          DAST._IType _20_element = _source0.dtor_element;
          {
            RAST._IType _21_elem;
            RAST._IType _out7;
            _out7 = (this).GenType(_20_element, false);
            _21_elem = _out7;
            s = RAST.Type.create_TypeApp(((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Set"))).AsType(), Dafny.Sequence<RAST._IType>.FromElements(_21_elem));
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Multiset) {
          DAST._IType _22_element = _source0.dtor_element;
          {
            RAST._IType _23_elem;
            RAST._IType _out8;
            _out8 = (this).GenType(_22_element, false);
            _23_elem = _out8;
            s = RAST.Type.create_TypeApp(((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Multiset"))).AsType(), Dafny.Sequence<RAST._IType>.FromElements(_23_elem));
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Map) {
          DAST._IType _24_key = _source0.dtor_key;
          DAST._IType _25_value = _source0.dtor_value;
          {
            RAST._IType _26_keyType;
            RAST._IType _out9;
            _out9 = (this).GenType(_24_key, false);
            _26_keyType = _out9;
            RAST._IType _27_valueType;
            RAST._IType _out10;
            _out10 = (this).GenType(_25_value, genTypeContext);
            _27_valueType = _out10;
            s = RAST.Type.create_TypeApp(((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Map"))).AsType(), Dafny.Sequence<RAST._IType>.FromElements(_26_keyType, _27_valueType));
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MapBuilder) {
          DAST._IType _28_key = _source0.dtor_key;
          DAST._IType _29_value = _source0.dtor_value;
          {
            RAST._IType _30_keyType;
            RAST._IType _out11;
            _out11 = (this).GenType(_28_key, false);
            _30_keyType = _out11;
            RAST._IType _31_valueType;
            RAST._IType _out12;
            _out12 = (this).GenType(_29_value, genTypeContext);
            _31_valueType = _out12;
            s = RAST.Type.create_TypeApp(((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("MapBuilder"))).AsType(), Dafny.Sequence<RAST._IType>.FromElements(_30_keyType, _31_valueType));
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SetBuilder) {
          DAST._IType _32_elem = _source0.dtor_element;
          {
            RAST._IType _33_elemType;
            RAST._IType _out13;
            _out13 = (this).GenType(_32_elem, false);
            _33_elemType = _out13;
            s = RAST.Type.create_TypeApp(((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("SetBuilder"))).AsType(), Dafny.Sequence<RAST._IType>.FromElements(_33_elemType));
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Arrow) {
          Dafny.ISequence<DAST._IType> _34_args = _source0.dtor_args;
          DAST._IType _35_result = _source0.dtor_result;
          {
            Dafny.ISequence<RAST._IType> _36_argTypes;
            _36_argTypes = Dafny.Sequence<RAST._IType>.FromElements();
            BigInteger _37_i;
            _37_i = BigInteger.Zero;
            while ((_37_i) < (new BigInteger((_34_args).Count))) {
              RAST._IType _38_generated;
              RAST._IType _out14;
              _out14 = (this).GenType((_34_args).Select(_37_i), false);
              _38_generated = _out14;
              _36_argTypes = Dafny.Sequence<RAST._IType>.Concat(_36_argTypes, Dafny.Sequence<RAST._IType>.FromElements(RAST.Type.create_Borrowed(_38_generated)));
              _37_i = (_37_i) + (BigInteger.One);
            }
            RAST._IType _39_resultType;
            RAST._IType _out15;
            _out15 = (this).GenType(_35_result, Defs.GenTypeContext.@default());
            _39_resultType = _out15;
            RAST._IType _40_fnType;
            _40_fnType = RAST.Type.create_DynType(RAST.Type.create_FnType(_36_argTypes, _39_resultType));
            if (((this).syncType).is_Sync) {
              _40_fnType = RAST.Type.create_IntersectionType(_40_fnType, (this).SyncSendType);
            }
            s = Dafny.Helpers.Id<Func<RAST._IType, RAST._IType>>((this).rc)(_40_fnType);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_TypeArg) {
          Dafny.ISequence<Dafny.Rune> _h90 = _source0.dtor_TypeArg_a0;
          Dafny.ISequence<Dafny.Rune> _41_name = _h90;
          s = RAST.Type.create_TIdentifier(Defs.__default.escapeName(_41_name));
          goto after_match0;
        }
      }
      {
        if (_source0.is_Primitive) {
          DAST._IPrimitive _42_p = _source0.dtor_Primitive_a0;
          {
            DAST._IPrimitive _source2 = _42_p;
            {
              if (_source2.is_Int) {
                s = ((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("DafnyInt"))).AsType();
                goto after_match2;
              }
            }
            {
              if (_source2.is_Real) {
                s = ((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("BigRational"))).AsType();
                goto after_match2;
              }
            }
            {
              if (_source2.is_String) {
                s = RAST.Type.create_TypeApp(((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Sequence"))).AsType(), Dafny.Sequence<RAST._IType>.FromElements(((RAST.__default.dafny__runtime).MSel((this).DafnyChar)).AsType()));
                goto after_match2;
              }
            }
            {
              if (_source2.is_Native) {
                s = RAST.Type.create_USIZE();
                goto after_match2;
              }
            }
            {
              if (_source2.is_Bool) {
                s = RAST.Type.create_Bool();
                goto after_match2;
              }
            }
            {
              s = ((RAST.__default.dafny__runtime).MSel((this).DafnyChar)).AsType();
            }
          after_match2: ;
          }
          goto after_match0;
        }
      }
      {
        Dafny.ISequence<Dafny.Rune> _43_v = _source0.dtor_Passthrough_a0;
        s = RAST.__default.RawType(_43_v);
      }
    after_match0: ;
      return s;
    }
    public bool EnclosingIsTrait(DAST._IType tpe) {
      return ((tpe).is_UserDefined) && ((((tpe).dtor_resolved).dtor_kind).is_Trait);
    }
    public void GenClassImplBody(Dafny.ISequence<DAST._IMethod> body, bool forTrait, DAST._IType enclosingType, Dafny.ISequence<DAST._IType> enclosingTypeParams, out Dafny.ISequence<RAST._IImplMember> s, out Dafny.IMap<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>,Dafny.ISequence<RAST._IImplMember>> traitBodies)
    {
      s = Dafny.Sequence<RAST._IImplMember>.Empty;
      traitBodies = Dafny.Map<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISequence<RAST._IImplMember>>.Empty;
      s = Dafny.Sequence<RAST._IImplMember>.FromElements();
      traitBodies = Dafny.Map<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISequence<RAST._IImplMember>>.FromElements();
      BigInteger _hi0 = new BigInteger((body).Count);
      for (BigInteger _0_i = BigInteger.Zero; _0_i < _hi0; _0_i++) {
        DAST._IMethod _source0 = (body).Select(_0_i);
        {
          DAST._IMethod _1_m = _source0;
          {
            if ((((this.recursiveForeign) && (!(forTrait))) && (!((_1_m).dtor_hasBody))) && ((!(((_1_m).dtor_overridingPath).is_Some)) || (!(Dafny.Helpers.Id<Func<Dafny.ISequence<DAST._IMethod>, DAST._IMethod, bool>>((_2_body, _3_m) => Dafny.Helpers.Quantifier<DAST._IMethod>((_2_body).UniqueElements, false, (((_exists_var_0) => {
              DAST._IMethod _4_item = (DAST._IMethod)_exists_var_0;
              return ((_2_body).Contains(_4_item)) && (((System.Func<bool>)(() => {
                DAST._IMethod _source1 = _4_item;
                {
                  DAST._IMethod _5_other = _source1;
                  return ((_5_other).dtor_hasBody) && (object.Equals((_5_other).dtor_overridingPath, (_3_m).dtor_overridingPath));
                }
              }))());
            }))))(body, _1_m))))) {
              goto continue_8;
            }
            Std.Wrappers._IOption<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>> _source2 = (_1_m).dtor_overridingPath;
            {
              if (_source2.is_Some) {
                Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _6_p = _source2.dtor_value;
                {
                  Dafny.ISequence<RAST._IImplMember> _7_existing;
                  _7_existing = Dafny.Sequence<RAST._IImplMember>.FromElements();
                  if ((traitBodies).Contains(_6_p)) {
                    _7_existing = Dafny.Map<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISequence<RAST._IImplMember>>.Select(traitBodies,_6_p);
                  }
                  if (((new BigInteger(((_1_m).dtor_typeParams).Count)).Sign == 1) && ((this).EnclosingIsTrait(enclosingType))) {
                    (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Error: Rust does not support method with generic type parameters in traits"));
                  }
                  RAST._IImplMember _8_genMethod;
                  RAST._IImplMember _out0;
                  _out0 = (this).GenMethod(_1_m, true, enclosingType, enclosingTypeParams);
                  _8_genMethod = _out0;
                  _7_existing = Dafny.Sequence<RAST._IImplMember>.Concat(_7_existing, Dafny.Sequence<RAST._IImplMember>.FromElements(_8_genMethod));
                  traitBodies = Dafny.Map<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISequence<RAST._IImplMember>>.Merge(traitBodies, Dafny.Map<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISequence<RAST._IImplMember>>.FromElements(new Dafny.Pair<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISequence<RAST._IImplMember>>(_6_p, _7_existing)));
                }
                goto after_match1;
              }
            }
            {
              {
                RAST._IImplMember _9_generated;
                RAST._IImplMember _out1;
                _out1 = (this).GenMethod(_1_m, forTrait, enclosingType, enclosingTypeParams);
                _9_generated = _out1;
                s = Dafny.Sequence<RAST._IImplMember>.Concat(s, Dafny.Sequence<RAST._IImplMember>.FromElements(_9_generated));
              }
            }
          after_match1: ;
          }
        }
      after_match0: ;
      continue_8: ;
      }
    after_8: ;
    }
    public Dafny.ISequence<RAST._IFormal> GenParams(Dafny.ISequence<DAST._IFormal> @params, Dafny.ISequence<DAST._IFormal> inheritedParams, bool forLambda)
    {
      Dafny.ISequence<RAST._IFormal> s = Dafny.Sequence<RAST._IFormal>.Empty;
      s = Dafny.Sequence<RAST._IFormal>.FromElements();
      BigInteger _hi0 = new BigInteger((@params).Count);
      for (BigInteger _0_i = BigInteger.Zero; _0_i < _hi0; _0_i++) {
        DAST._IFormal _1_param;
        _1_param = (@params).Select(_0_i);
        DAST._IFormal _2_inheritedParam;
        if ((_0_i) < (new BigInteger((inheritedParams).Count))) {
          _2_inheritedParam = (inheritedParams).Select(_0_i);
        } else {
          _2_inheritedParam = _1_param;
        }
        RAST._IType _3_paramType;
        RAST._IType _out0;
        _out0 = (this).GenType((_1_param).dtor_typ, Defs.GenTypeContext.@default());
        _3_paramType = _out0;
        RAST._IType _4_inheritedParamType;
        RAST._IType _out1;
        _out1 = (this).GenType((_2_inheritedParam).dtor_typ, Defs.GenTypeContext.@default());
        _4_inheritedParamType = _out1;
        if (((!((_4_inheritedParamType).CanReadWithoutClone())) || (forLambda)) && (!((_1_param).dtor_attributes).Contains(Defs.__default.AttributeOwned))) {
          _3_paramType = RAST.Type.create_Borrowed(_3_paramType);
        }
        s = Dafny.Sequence<RAST._IFormal>.Concat(s, Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.create(Defs.__default.escapeVar((_1_param).dtor_name), _3_paramType)));
      }
      return s;
    }
    public RAST._IImplMember GenMethod(DAST._IMethod m, bool forTrait, DAST._IType enclosingType, Dafny.ISequence<DAST._IType> enclosingTypeParams)
    {
      RAST._IImplMember s = RAST.ImplMember.Default();
      Dafny.ISequence<RAST._IFormal> _0_params;
      Dafny.ISequence<RAST._IFormal> _out0;
      _out0 = (this).GenParams((m).dtor_params, (m).dtor_inheritedParams, false);
      _0_params = _out0;
      Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _1_paramNames;
      _1_paramNames = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements();
      Dafny.IMap<Dafny.ISequence<Dafny.Rune>,RAST._IType> _2_paramTypes;
      _2_paramTypes = Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.FromElements();
      BigInteger _hi0 = new BigInteger(((m).dtor_params).Count);
      for (BigInteger _3_paramI = BigInteger.Zero; _3_paramI < _hi0; _3_paramI++) {
        DAST._IFormal _4_dafny__formal;
        _4_dafny__formal = ((m).dtor_params).Select(_3_paramI);
        RAST._IFormal _5_formal;
        _5_formal = (_0_params).Select(_3_paramI);
        Dafny.ISequence<Dafny.Rune> _6_name;
        _6_name = (_5_formal).dtor_name;
        _1_paramNames = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(_1_paramNames, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(_6_name));
        _2_paramTypes = Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.Update(_2_paramTypes, _6_name, (_5_formal).dtor_tpe);
      }
      Dafny.ISequence<Dafny.Rune> _7_fnName;
      _7_fnName = Defs.__default.escapeName((m).dtor_name);
      Defs._ISelfInfo _8_selfIdent;
      _8_selfIdent = Defs.SelfInfo.create_NoSelf();
      if (!((m).dtor_isStatic)) {
        Dafny.ISequence<Dafny.Rune> _9_selfId;
        _9_selfId = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self");
        if ((m).dtor_outVarsAreUninitFieldsToAssign) {
          _9_selfId = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this");
        }
        var _pat_let_tv0 = enclosingTypeParams;
        DAST._IType _10_instanceType;
        DAST._IType _source0 = enclosingType;
        {
          if (_source0.is_UserDefined) {
            DAST._IResolvedType _11_r = _source0.dtor_resolved;
            _10_instanceType = DAST.Type.create_UserDefined(Dafny.Helpers.Let<DAST._IResolvedType, DAST._IResolvedType>(_11_r, _pat_let72_0 => Dafny.Helpers.Let<DAST._IResolvedType, DAST._IResolvedType>(_pat_let72_0, _12_dt__update__tmp_hMyj563y__0 => Dafny.Helpers.Let<Dafny.ISequence<DAST._IType>, DAST._IResolvedType>(_pat_let_tv0, _pat_let73_0 => Dafny.Helpers.Let<Dafny.ISequence<DAST._IType>, DAST._IResolvedType>(_pat_let73_0, _13_dt__update_htypeArgs_hMyj563y__0 => DAST.ResolvedType.create((_12_dt__update__tmp_hMyj563y__0).dtor_path, _13_dt__update_htypeArgs_hMyj563y__0, (_12_dt__update__tmp_hMyj563y__0).dtor_kind, (_12_dt__update__tmp_hMyj563y__0).dtor_attributes, (_12_dt__update__tmp_hMyj563y__0).dtor_properMethods, (_12_dt__update__tmp_hMyj563y__0).dtor_extendedTypes))))));
            goto after_match0;
          }
        }
        {
          _10_instanceType = enclosingType;
        }
      after_match0: ;
        if (forTrait) {
          RAST._IFormal _14_selfFormal;
          _14_selfFormal = RAST.Formal.selfBorrowed;
          _0_params = Dafny.Sequence<RAST._IFormal>.Concat(Dafny.Sequence<RAST._IFormal>.FromElements(_14_selfFormal), _0_params);
        } else {
          RAST._IType _15_tpe;
          RAST._IType _out1;
          _out1 = (this).GenType(_10_instanceType, Defs.GenTypeContext.@default());
          _15_tpe = _out1;
          if ((_9_selfId).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this"))) {
            if (((this).pointerType).is_RcMut) {
              _15_tpe = RAST.Type.create_Borrowed(_15_tpe);
            }
          } else if ((_9_selfId).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self"))) {
            if ((_15_tpe).IsObjectOrPointer()) {
              _15_tpe = RAST.__default.SelfBorrowed;
            } else {
              if (((((enclosingType).is_UserDefined) && ((((enclosingType).dtor_resolved).dtor_kind).is_Newtype)) && (Defs.__default.IsNewtypeCopy((((enclosingType).dtor_resolved).dtor_kind).dtor_range))) && (!(forTrait))) {
                _15_tpe = RAST.Type.create_TMetaData(RAST.__default.SelfOwned, true, ((((enclosingType).dtor_resolved).dtor_kind).dtor_range).CanOverflow());
              } else {
                _15_tpe = RAST.__default.SelfBorrowed;
              }
            }
          }
          RAST._IFormal _16_formal;
          _16_formal = RAST.Formal.create(_9_selfId, _15_tpe);
          _0_params = Dafny.Sequence<RAST._IFormal>.Concat(Dafny.Sequence<RAST._IFormal>.FromElements(_16_formal), _0_params);
          Dafny.ISequence<Dafny.Rune> _17_name;
          _17_name = (_16_formal).dtor_name;
          _1_paramNames = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(_17_name), _1_paramNames);
          _2_paramTypes = Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.Update(_2_paramTypes, _17_name, (_16_formal).dtor_tpe);
        }
        _8_selfIdent = Defs.SelfInfo.create_ThisTyped(_9_selfId, _10_instanceType);
      }
      Dafny.ISequence<RAST._IType> _18_retTypeArgs;
      _18_retTypeArgs = Dafny.Sequence<RAST._IType>.FromElements();
      BigInteger _19_typeI;
      _19_typeI = BigInteger.Zero;
      while ((_19_typeI) < (new BigInteger(((m).dtor_outTypes).Count))) {
        RAST._IType _20_typeExpr;
        RAST._IType _out2;
        _out2 = (this).GenType(((m).dtor_outTypes).Select(_19_typeI), Defs.GenTypeContext.@default());
        _20_typeExpr = _out2;
        _18_retTypeArgs = Dafny.Sequence<RAST._IType>.Concat(_18_retTypeArgs, Dafny.Sequence<RAST._IType>.FromElements(_20_typeExpr));
        _19_typeI = (_19_typeI) + (BigInteger.One);
      }
      RAST._IVisibility _21_visibility;
      if (forTrait) {
        _21_visibility = RAST.Visibility.create_PRIV();
      } else {
        _21_visibility = RAST.Visibility.create_PUB();
      }
      Dafny.ISequence<DAST._ITypeArgDecl> _22_typeParamsFiltered;
      _22_typeParamsFiltered = Dafny.Sequence<DAST._ITypeArgDecl>.FromElements();
      BigInteger _hi1 = new BigInteger(((m).dtor_typeParams).Count);
      for (BigInteger _23_typeParamI = BigInteger.Zero; _23_typeParamI < _hi1; _23_typeParamI++) {
        DAST._ITypeArgDecl _24_typeParam;
        _24_typeParam = ((m).dtor_typeParams).Select(_23_typeParamI);
        if (!((enclosingTypeParams).Contains(DAST.Type.create_TypeArg((_24_typeParam).dtor_name)))) {
          _22_typeParamsFiltered = Dafny.Sequence<DAST._ITypeArgDecl>.Concat(_22_typeParamsFiltered, Dafny.Sequence<DAST._ITypeArgDecl>.FromElements(_24_typeParam));
        }
      }
      Dafny.ISequence<RAST._ITypeParamDecl> _25_typeParams;
      _25_typeParams = Dafny.Sequence<RAST._ITypeParamDecl>.FromElements();
      if ((new BigInteger((_22_typeParamsFiltered).Count)).Sign == 1) {
        BigInteger _hi2 = new BigInteger((_22_typeParamsFiltered).Count);
        for (BigInteger _26_i = BigInteger.Zero; _26_i < _hi2; _26_i++) {
          DAST._IType _27_typeArg;
          RAST._ITypeParamDecl _28_rTypeParamDecl;
          DAST._IType _out3;
          RAST._ITypeParamDecl _out4;
          (this).GenTypeParam((_22_typeParamsFiltered).Select(_26_i), out _out3, out _out4);
          _27_typeArg = _out3;
          _28_rTypeParamDecl = _out4;
          RAST._ITypeParamDecl _29_dt__update__tmp_hMyj563y__1 = _28_rTypeParamDecl;
          Dafny.ISequence<RAST._IType> _30_dt__update_hconstraints_hMyj563y__0 = (_28_rTypeParamDecl).dtor_constraints;
          _28_rTypeParamDecl = RAST.TypeParamDecl.create((_29_dt__update__tmp_hMyj563y__1).dtor_name, _30_dt__update_hconstraints_hMyj563y__0);
          _25_typeParams = Dafny.Sequence<RAST._ITypeParamDecl>.Concat(_25_typeParams, Dafny.Sequence<RAST._ITypeParamDecl>.FromElements(_28_rTypeParamDecl));
        }
      }
      Std.Wrappers._IOption<RAST._IExpr> _31_fBody = Std.Wrappers.Option<RAST._IExpr>.Default();
      Defs._IEnvironment _32_env = Defs.Environment.Default();
      RAST._IExpr _33_preBody;
      _33_preBody = (this).InitEmptyExpr();
      Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _34_preAssignNames;
      _34_preAssignNames = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements();
      Dafny.IMap<Dafny.ISequence<Dafny.Rune>,RAST._IType> _35_preAssignTypes;
      _35_preAssignTypes = Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.FromElements();
      if ((m).dtor_hasBody) {
        Std.Wrappers._IOption<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>> _36_earlyReturn;
        _36_earlyReturn = Std.Wrappers.Option<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>>.create_None();
        Std.Wrappers._IOption<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>> _source1 = (m).dtor_outVars;
        {
          if (_source1.is_Some) {
            Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _37_outVars = _source1.dtor_value;
            {
              if ((m).dtor_outVarsAreUninitFieldsToAssign) {
                _36_earlyReturn = Std.Wrappers.Option<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>>.create_Some(Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements());
                BigInteger _hi3 = new BigInteger((_37_outVars).Count);
                for (BigInteger _38_outI = BigInteger.Zero; _38_outI < _hi3; _38_outI++) {
                  Dafny.ISequence<Dafny.Rune> _39_outVar;
                  _39_outVar = (_37_outVars).Select(_38_outI);
                  Dafny.ISequence<Dafny.Rune> _40_outName;
                  _40_outName = Defs.__default.escapeVar(_39_outVar);
                  Dafny.ISequence<Dafny.Rune> _41_tracker__name;
                  _41_tracker__name = Defs.__default.AddAssignedPrefix(_40_outName);
                  _34_preAssignNames = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(_34_preAssignNames, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(_41_tracker__name));
                  _35_preAssignTypes = Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.Update(_35_preAssignTypes, _41_tracker__name, RAST.Type.create_Bool());
                  _33_preBody = (_33_preBody).Then(RAST.Expr.create_DeclareVar(RAST.DeclareType.create_MUT(), _41_tracker__name, Std.Wrappers.Option<RAST._IType>.create_Some(RAST.Type.create_Bool()), Std.Wrappers.Option<RAST._IExpr>.create_Some(RAST.Expr.create_LiteralBool(false))));
                }
              } else {
                Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _42_tupleArgs;
                _42_tupleArgs = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements();
                bool _43_isTailRecursive;
                _43_isTailRecursive = ((new BigInteger(((m).dtor_body).Count)) == (BigInteger.One)) && ((((m).dtor_body).Select(BigInteger.Zero)).is_TailRecursive);
                BigInteger _hi4 = new BigInteger((_37_outVars).Count);
                for (BigInteger _44_outI = BigInteger.Zero; _44_outI < _hi4; _44_outI++) {
                  Dafny.ISequence<Dafny.Rune> _45_outVar;
                  _45_outVar = (_37_outVars).Select(_44_outI);
                  DAST._IType _46_outTyp;
                  _46_outTyp = ((m).dtor_outTypes).Select(_44_outI);
                  RAST._IType _47_outType;
                  RAST._IType _out5;
                  _out5 = (this).GenType(_46_outTyp, Defs.GenTypeContext.@default());
                  _47_outType = _out5;
                  Dafny.ISequence<Dafny.Rune> _48_outName;
                  _48_outName = Defs.__default.escapeVar(_45_outVar);
                  if (!(_43_isTailRecursive)) {
                    _1_paramNames = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(_1_paramNames, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(_48_outName));
                    RAST._IType _49_outMaybeType;
                    if ((_47_outType).CanReadWithoutClone()) {
                      _49_outMaybeType = _47_outType;
                    } else {
                      _49_outMaybeType = RAST.__default.MaybePlaceboType(_47_outType);
                    }
                    _2_paramTypes = Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.Update(_2_paramTypes, _48_outName, _49_outMaybeType);
                  }
                  _42_tupleArgs = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(_42_tupleArgs, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(_48_outName));
                }
                _36_earlyReturn = Std.Wrappers.Option<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>>.create_Some(_42_tupleArgs);
              }
            }
            goto after_match1;
          }
        }
        {
        }
      after_match1: ;
        _32_env = Defs.Environment.create(Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(_34_preAssignNames, _1_paramNames), Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.Merge(_35_preAssignTypes, _2_paramTypes), Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements());
        RAST._IExpr _50_body;
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _51___v18;
        Defs._IEnvironment _52___v19;
        RAST._IExpr _out6;
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out7;
        Defs._IEnvironment _out8;
        (this).GenStmts((m).dtor_body, _8_selfIdent, _32_env, true, _36_earlyReturn, out _out6, out _out7, out _out8);
        _50_body = _out6;
        _51___v18 = _out7;
        _52___v19 = _out8;
        _31_fBody = Std.Wrappers.Option<RAST._IExpr>.create_Some((_33_preBody).Then(_50_body));
      } else {
        _32_env = Defs.Environment.create(_1_paramNames, _2_paramTypes, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements());
        _31_fBody = Std.Wrappers.Option<RAST._IExpr>.create_None();
        if ((((this.recursiveForeign) && (forTrait)) && (!((this).EnclosingIsTrait(enclosingType)))) && (((m).dtor_overridingPath).is_Some)) {
          Defs._IExternAttribute _53_native;
          _53_native = Defs.__default.ExtractExtern((m).dtor_attributes, (m).dtor_name);
          if ((_53_native).is_SimpleExtern) {
            Dafny.ISequence<RAST._IExpr> _54_args;
            _54_args = ((System.Func<Dafny.ISequence<RAST._IExpr>>) (() => {
              BigInteger dim17 = new BigInteger((_0_params).Count);
              var arr17 = new RAST._IExpr[Dafny.Helpers.ToIntChecked(dim17, "array size exceeds memory limit")];
              for (int i17 = 0; i17 < dim17; i17++) {
                var _55_i = (BigInteger) i17;
                arr17[(int)(_55_i)] = RAST.Expr.create_Identifier(((_0_params).Select(_55_i)).dtor_name);
              }
              return Dafny.Sequence<RAST._IExpr>.FromArray(arr17);
            }))();
            _31_fBody = Std.Wrappers.Option<RAST._IExpr>.create_Some(((RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Self"))).FSel((_53_native).dtor_overrideName)).Apply(_54_args));
          } else {
            (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("A foreign slot in a mixed Rust trait implementation must have an unqualified extern name"));
          }
        }
      }
      s = RAST.ImplMember.create_FnDecl((m).dtor_docString, RAST.__default.NoAttr, _21_visibility, RAST.Fn.create(_7_fnName, _25_typeParams, _0_params, Std.Wrappers.Option<RAST._IType>.create_Some((((new BigInteger((_18_retTypeArgs).Count)) == (BigInteger.One)) ? ((_18_retTypeArgs).Select(BigInteger.Zero)) : (RAST.Type.create_TupleType(_18_retTypeArgs)))), _31_fBody));
      return s;
    }
    public void GenStmts(Dafny.ISequence<DAST._IStatement> stmts, Defs._ISelfInfo selfIdent, Defs._IEnvironment env, bool isLast, Std.Wrappers._IOption<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>> earlyReturn, out RAST._IExpr generated, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> readIdents, out Defs._IEnvironment newEnv)
    {
      generated = RAST.Expr.Default();
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      newEnv = Defs.Environment.Default();
      generated = (this).InitEmptyExpr();
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _0_declarations;
      _0_declarations = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
      BigInteger _1_i;
      _1_i = BigInteger.Zero;
      newEnv = env;
      while ((_1_i) < (new BigInteger((stmts).Count))) {
        DAST._IStatement _2_stmt;
        _2_stmt = (stmts).Select(_1_i);
        if (((((((_2_stmt).is_DeclareVar) && (((_2_stmt).dtor_maybeValue).is_None)) && (((_1_i) + (BigInteger.One)) < (new BigInteger((stmts).Count)))) && (((stmts).Select((_1_i) + (BigInteger.One))).is_Assign)) && ((((stmts).Select((_1_i) + (BigInteger.One))).dtor_lhs).is_Ident)) && (object.Equals((((stmts).Select((_1_i) + (BigInteger.One))).dtor_lhs).dtor_ident, (_2_stmt).dtor_name))) {
          Dafny.ISequence<Dafny.Rune> _3_name;
          _3_name = (_2_stmt).dtor_name;
          DAST._IType _4_typ;
          _4_typ = (_2_stmt).dtor_typ;
          RAST._IExpr _5_stmtExpr;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _6_recIdents;
          Defs._IEnvironment _7_newEnv2;
          RAST._IExpr _out0;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out1;
          Defs._IEnvironment _out2;
          (this).GenDeclareVarAssign(_3_name, _4_typ, ((stmts).Select((_1_i) + (BigInteger.One))).dtor_value, selfIdent, newEnv, out _out0, out _out1, out _out2);
          _5_stmtExpr = _out0;
          _6_recIdents = _out1;
          _7_newEnv2 = _out2;
          newEnv = _7_newEnv2;
          readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Difference(_6_recIdents, _0_declarations));
          _0_declarations = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_0_declarations, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(Defs.__default.escapeVar(_3_name)));
          generated = (generated).Then(_5_stmtExpr);
          _1_i = (_1_i) + (new BigInteger(2));
        } else {
          DAST._IStatement _source0 = _2_stmt;
          {
            if (_source0.is_DeclareVar) {
              Dafny.ISequence<Dafny.Rune> _8_name = _source0.dtor_name;
              DAST._IType _9_optType = _source0.dtor_typ;
              Std.Wrappers._IOption<DAST._IExpression> maybeValue0 = _source0.dtor_maybeValue;
              if (maybeValue0.is_None) {
                Defs._IAssignmentStatus _10_laterAssignmentStatus;
                _10_laterAssignmentStatus = Defs.__default.DetectAssignmentStatus((stmts).Drop((_1_i) + (BigInteger.One)), _8_name);
                newEnv = (newEnv).AddAssignmentStatus(Defs.__default.escapeVar(_8_name), _10_laterAssignmentStatus);
                goto after_match0;
              }
            }
          }
          {
            if (_source0.is_DeclareVar) {
              Dafny.ISequence<Dafny.Rune> _11_name = _source0.dtor_name;
              DAST._IType _12_optType = _source0.dtor_typ;
              Std.Wrappers._IOption<DAST._IExpression> maybeValue1 = _source0.dtor_maybeValue;
              if (maybeValue1.is_Some) {
                DAST._IExpression value0 = maybeValue1.dtor_value;
                if (value0.is_InitializationValue) {
                  DAST._IType _13_typ = value0.dtor_typ;
                  RAST._IType _14_tpe;
                  RAST._IType _out3;
                  _out3 = (this).GenType(_13_typ, Defs.GenTypeContext.@default());
                  _14_tpe = _out3;
                  Dafny.ISequence<Dafny.Rune> _15_varName;
                  _15_varName = Defs.__default.escapeVar(_11_name);
                  Defs._IAssignmentStatus _16_laterAssignmentStatus;
                  _16_laterAssignmentStatus = Defs.__default.DetectAssignmentStatus((stmts).Drop((_1_i) + (BigInteger.One)), _11_name);
                  newEnv = (newEnv).AddAssignmentStatus(_15_varName, _16_laterAssignmentStatus);
                  goto after_match0;
                }
              }
            }
          }
          {
          }
        after_match0: ;
          RAST._IExpr _17_stmtExpr;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _18_recIdents;
          Defs._IEnvironment _19_newEnv2;
          RAST._IExpr _out4;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out5;
          Defs._IEnvironment _out6;
          (this).GenStmt(_2_stmt, selfIdent, newEnv, (isLast) && ((_1_i) == ((new BigInteger((stmts).Count)) - (BigInteger.One))), earlyReturn, out _out4, out _out5, out _out6);
          _17_stmtExpr = _out4;
          _18_recIdents = _out5;
          _19_newEnv2 = _out6;
          newEnv = _19_newEnv2;
          DAST._IStatement _source1 = _2_stmt;
          {
            if (_source1.is_DeclareVar) {
              Dafny.ISequence<Dafny.Rune> _20_name = _source1.dtor_name;
              {
                _0_declarations = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_0_declarations, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(Defs.__default.escapeVar(_20_name)));
              }
              goto after_match1;
            }
          }
          {
          }
        after_match1: ;
          readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Difference(_18_recIdents, _0_declarations));
          generated = (generated).Then(_17_stmtExpr);
          if ((_17_stmtExpr).is_Return) {
            goto after_9;
          }
          _1_i = (_1_i) + (BigInteger.One);
        }
      continue_9: ;
      }
    after_9: ;
    }
    public void GenDeclareVarAssign(Dafny.ISequence<Dafny.Rune> name, DAST._IType typ, DAST._IExpression rhs, Defs._ISelfInfo selfIdent, Defs._IEnvironment env, out RAST._IExpr generated, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> readIdents, out Defs._IEnvironment newEnv)
    {
      generated = RAST.Expr.Default();
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      newEnv = Defs.Environment.Default();
      RAST._IType _0_tpe;
      RAST._IType _out0;
      _out0 = (this).GenType(typ, Defs.GenTypeContext.@default());
      _0_tpe = _out0;
      Dafny.ISequence<Dafny.Rune> _1_varName;
      _1_varName = Defs.__default.escapeVar(name);
      RAST._IExpr _2_exprRhs = RAST.Expr.Default();
      if (((rhs).is_InitializationValue) && ((_0_tpe).IsObjectOrPointer())) {
        readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
        if ((rhs).is_NewUninitArray) {
          _0_tpe = (_0_tpe).TypeAtInitialization();
        } else {
          _0_tpe = _0_tpe;
        }
        _2_exprRhs = (_0_tpe).ToNullExpr();
      } else {
        RAST._IExpr _3_expr = RAST.Expr.Default();
        Defs._IOwnership _4_exprOwnership = Defs.Ownership.Default();
        RAST._IExpr _out1;
        Defs._IOwnership _out2;
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out3;
        (this).GenExpr(rhs, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out1, out _out2, out _out3);
        _3_expr = _out1;
        _4_exprOwnership = _out2;
        readIdents = _out3;
        if ((rhs).is_NewUninitArray) {
          _0_tpe = (_0_tpe).TypeAtInitialization();
        } else {
          _0_tpe = _0_tpe;
        }
        _2_exprRhs = _3_expr;
      }
      generated = RAST.Expr.create_DeclareVar(RAST.DeclareType.create_MUT(), _1_varName, Std.Wrappers.Option<RAST._IType>.create_Some(_0_tpe), Std.Wrappers.Option<RAST._IExpr>.create_Some(_2_exprRhs));
      newEnv = (env).AddAssigned(_1_varName, _0_tpe);
    }
    public void GenAssignLhs(DAST._IAssignLhs lhs, RAST._IExpr rhs, Defs._ISelfInfo selfIdent, Defs._IEnvironment env, out RAST._IExpr generated, out bool needsIIFE, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> readIdents, out Defs._IEnvironment newEnv)
    {
      generated = RAST.Expr.Default();
      needsIIFE = false;
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      newEnv = Defs.Environment.Default();
      newEnv = env;
      DAST._IAssignLhs _source0 = lhs;
      {
        if (_source0.is_Ident) {
          Dafny.ISequence<Dafny.Rune> _0_id = _source0.dtor_ident;
          {
            Dafny.ISequence<Dafny.Rune> _1_idRust;
            _1_idRust = Defs.__default.escapeVar(_0_id);
            if (((env).IsBorrowed(_1_idRust)) || ((env).IsBorrowedMut(_1_idRust))) {
              generated = RAST.__default.AssignVar(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("*"), _1_idRust), rhs);
            } else {
              generated = RAST.__default.AssignVar(_1_idRust, rhs);
            }
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(_1_idRust);
            needsIIFE = false;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Select) {
          DAST._IExpression _2_on = _source0.dtor_expr;
          Dafny.ISequence<Dafny.Rune> _3_field = _source0.dtor_field;
          bool _4_isConstant = _source0.dtor_isConstant;
          {
            Dafny.ISequence<Dafny.Rune> _5_fieldName;
            _5_fieldName = Defs.__default.escapeVar(_3_field);
            RAST._IExpr _6_onExpr;
            Defs._IOwnership _7_onOwned;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _8_recIdents;
            RAST._IExpr _out0;
            Defs._IOwnership _out1;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out2;
            (this).GenExpr(_2_on, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out0, out _out1, out _out2);
            _6_onExpr = _out0;
            _7_onOwned = _out1;
            _8_recIdents = _out2;
            RAST._IExpr _source1 = _6_onExpr;
            {
              bool disjunctiveMatch0 = false;
              if (_source1.is_Call) {
                RAST._IExpr obj0 = _source1.dtor_obj;
                if (obj0.is_Select) {
                  RAST._IExpr obj1 = obj0.dtor_obj;
                  if (obj1.is_Identifier) {
                    Dafny.ISequence<Dafny.Rune> name0 = obj1.dtor_name;
                    if (object.Equals(name0, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this"))) {
                      Dafny.ISequence<Dafny.Rune> name1 = obj0.dtor_name;
                      if (object.Equals(name1, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("clone"))) {
                        disjunctiveMatch0 = true;
                      }
                    }
                  }
                }
              }
              if (_source1.is_Identifier) {
                Dafny.ISequence<Dafny.Rune> name2 = _source1.dtor_name;
                if (object.Equals(name2, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this"))) {
                  disjunctiveMatch0 = true;
                }
              }
              if (_source1.is_UnaryOp) {
                Dafny.ISequence<Dafny.Rune> op10 = _source1.dtor_op1;
                if (object.Equals(op10, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("&"))) {
                  RAST._IExpr underlying0 = _source1.dtor_underlying;
                  if (underlying0.is_Identifier) {
                    Dafny.ISequence<Dafny.Rune> name3 = underlying0.dtor_name;
                    if (object.Equals(name3, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this"))) {
                      disjunctiveMatch0 = true;
                    }
                  }
                }
              }
              if (disjunctiveMatch0) {
                Dafny.ISequence<Dafny.Rune> _9_isAssignedVar;
                _9_isAssignedVar = Defs.__default.AddAssignedPrefix(_5_fieldName);
                if (((newEnv).dtor_names).Contains(_9_isAssignedVar)) {
                  Dafny.ISequence<Dafny.Rune> _10_update__field__uninit;
                  if (_4_isConstant) {
                    _10_update__field__uninit = (this).update__field__uninit__macro;
                  } else {
                    _10_update__field__uninit = (this).update__field__mut__uninit__macro;
                  }
                  generated = (((RAST.__default.dafny__runtime).MSel(_10_update__field__uninit)).AsExpr()).Apply(Dafny.Sequence<RAST._IExpr>.FromElements((this).thisInConstructor, RAST.Expr.create_Identifier(_5_fieldName), RAST.Expr.create_Identifier(_9_isAssignedVar), rhs));
                  newEnv = (newEnv).RemoveAssigned(_9_isAssignedVar);
                } else {
                  generated = ((this).modify__mutable__field__macro).Apply(Dafny.Sequence<RAST._IExpr>.FromElements((((this).read__macro).Apply1((this).thisInConstructor)).Sel(_5_fieldName), rhs));
                }
                goto after_match1;
              }
            }
            {
              if (!object.Equals(_6_onExpr, RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self")))) {
                _6_onExpr = ((this).read__macro).Apply1(_6_onExpr);
              }
              generated = ((this).modify__mutable__field__macro).Apply(Dafny.Sequence<RAST._IExpr>.FromElements((_6_onExpr).Sel(_5_fieldName), rhs));
            }
          after_match1: ;
            readIdents = _8_recIdents;
            needsIIFE = false;
          }
          goto after_match0;
        }
      }
      {
        DAST._IExpression _11_on = _source0.dtor_expr;
        Dafny.ISequence<DAST._IExpression> _12_indices = _source0.dtor_indices;
        {
          RAST._IExpr _13_onExpr;
          Defs._IOwnership _14_onOwned;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _15_recIdents;
          RAST._IExpr _out3;
          Defs._IOwnership _out4;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out5;
          (this).GenExpr(_11_on, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out3, out _out4, out _out5);
          _13_onExpr = _out3;
          _14_onOwned = _out4;
          _15_recIdents = _out5;
          readIdents = _15_recIdents;
          _13_onExpr = ((this).modify__macro).Apply1(_13_onExpr);
          RAST._IExpr _16_r;
          _16_r = (this).InitEmptyExpr();
          Dafny.ISequence<RAST._IExpr> _17_indicesExpr;
          _17_indicesExpr = Dafny.Sequence<RAST._IExpr>.FromElements();
          BigInteger _hi0 = new BigInteger((_12_indices).Count);
          for (BigInteger _18_i = BigInteger.Zero; _18_i < _hi0; _18_i++) {
            RAST._IExpr _19_idx;
            Defs._IOwnership _20___v27;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _21_recIdentsIdx;
            RAST._IExpr _out6;
            Defs._IOwnership _out7;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out8;
            (this).GenExpr((_12_indices).Select(_18_i), selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out6, out _out7, out _out8);
            _19_idx = _out6;
            _20___v27 = _out7;
            _21_recIdentsIdx = _out8;
            Dafny.ISequence<Dafny.Rune> _22_varName;
            _22_varName = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("__idx"), Std.Strings.__default.OfNat(_18_i));
            _17_indicesExpr = Dafny.Sequence<RAST._IExpr>.Concat(_17_indicesExpr, Dafny.Sequence<RAST._IExpr>.FromElements(RAST.Expr.create_Identifier(_22_varName)));
            _16_r = (_16_r).Then(RAST.Expr.create_DeclareVar(RAST.DeclareType.create_CONST(), _22_varName, Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some(RAST.__default.IntoUsize(_19_idx))));
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _21_recIdentsIdx);
          }
          if ((new BigInteger((_12_indices).Count)) > (BigInteger.One)) {
            _13_onExpr = (_13_onExpr).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("data"));
          }
          generated = (_16_r).Then(RAST.Expr.create_Assign(Std.Wrappers.Option<RAST._IAssignLhs>.create_Some(RAST.AssignLhs.create_Index(_13_onExpr, _17_indicesExpr)), rhs));
          needsIIFE = true;
        }
      }
    after_match0: ;
    }
    public RAST._IExpr FromGeneralBorrowToSelfBorrow(RAST._IExpr onExpr, Defs._IOwnership onExprOwnership, Defs._IEnvironment env)
    {
      if (((onExpr).is_Identifier) && ((env).NeedsAsRefForBorrow((onExpr).dtor_name))) {
        return ((onExpr).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_ref"))).Apply0();
      } else if (((object.Equals(onExpr, RAST.__default.self)) || (object.Equals(onExpr, (this).rcDatatypeThis))) || (object.Equals(onExpr, (this).borrowedRcDatatypeThis))) {
        return RAST.__default.self;
      } else if ((onExprOwnership).is_OwnershipBorrowed) {
        return (((((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("convert"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("AsRef"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_ref"))).Apply1(onExpr);
      } else {
        return onExpr;
      }
    }
    public void GenCall(DAST._IExpression @on, Defs._ISelfInfo selfIdent, DAST._ICallName name, Dafny.ISequence<DAST._IType> typeArgs, Dafny.ISequence<DAST._IExpression> @args, Defs._IEnvironment env, out RAST._IExpr r, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> readIdents)
    {
      r = RAST.Expr.Default();
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      Dafny.ISequence<RAST._IExpr> _0_argExprs;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _1_recIdents;
      Dafny.ISequence<RAST._IType> _2_typeExprs;
      Std.Wrappers._IOption<DAST._IResolvedType> _3_fullNameQualifier;
      Dafny.ISequence<RAST._IExpr> _out0;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out1;
      Dafny.ISequence<RAST._IType> _out2;
      Std.Wrappers._IOption<DAST._IResolvedType> _out3;
      (this).GenArgs(selfIdent, name, typeArgs, @args, env, out _out0, out _out1, out _out2, out _out3);
      _0_argExprs = _out0;
      _1_recIdents = _out1;
      _2_typeExprs = _out2;
      _3_fullNameQualifier = _out3;
      readIdents = _1_recIdents;
      if ((((((selfIdent).IsSelf()) && ((name).is_CallName)) && (((name).dtor_receiverArg).is_Some)) && ((new BigInteger((_0_argExprs).Count)).Sign == 1)) && (RAST.__default.IsBorrowUpcastBox((_0_argExprs).Select(BigInteger.Zero)))) {
        _0_argExprs = Dafny.Sequence<RAST._IExpr>.Concat(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self"))), (_0_argExprs).Drop(BigInteger.One));
      }
      Std.Wrappers._IOption<DAST._IResolvedType> _source0 = _3_fullNameQualifier;
      {
        if (_source0.is_Some) {
          DAST._IResolvedType value0 = _source0.dtor_value;
          Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _4_path = value0.dtor_path;
          Dafny.ISequence<DAST._IType> _5_onTypeArgs = value0.dtor_typeArgs;
          DAST._IResolvedTypeBase _6_base = value0.dtor_kind;
          RAST._IExpr _7_fullPath;
          RAST._IExpr _out4;
          _out4 = (this).GenPathExpr(_4_path, true);
          _7_fullPath = _out4;
          Dafny.ISequence<RAST._IType> _8_onTypeExprs;
          Dafny.ISequence<RAST._IType> _out5;
          _out5 = (this).GenTypeArgs(_5_onTypeArgs, Defs.GenTypeContext.@default());
          _8_onTypeExprs = _out5;
          RAST._IExpr _9_onExpr = RAST.Expr.Default();
          Defs._IOwnership _10_recOwnership = Defs.Ownership.Default();
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _11_recIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
          if ((((_6_base).is_Trait) && (((_6_base).dtor_traitType).is_ObjectTrait)) || ((_6_base).is_Class)) {
            if (((((@on).IsThisUpcast()) && ((selfIdent).IsSelf())) && (((selfIdent).dtor_dafnyType).is_UserDefined)) && (((((selfIdent).dtor_dafnyType).dtor_resolved).dtor_kind).is_Trait)) {
              _9_onExpr = RAST.__default.self;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self")));
            } else {
              RAST._IExpr _out6;
              Defs._IOwnership _out7;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out8;
              (this).GenExpr(@on, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out6, out _out7, out _out8);
              _9_onExpr = _out6;
              _10_recOwnership = _out7;
              _11_recIdents = _out8;
              _9_onExpr = ((this).read__macro).Apply1(_9_onExpr);
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _11_recIdents);
            }
          } else if (((_6_base).is_Trait) && (((_6_base).dtor_traitType).is_GeneralTrait)) {
            if ((@on).IsThisUpcast()) {
              _9_onExpr = RAST.__default.self;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self")));
            } else {
              RAST._IExpr _out9;
              Defs._IOwnership _out10;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out11;
              (this).GenExpr(@on, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out9, out _out10, out _out11);
              _9_onExpr = _out9;
              _10_recOwnership = _out10;
              _11_recIdents = _out11;
              _9_onExpr = (this).FromGeneralBorrowToSelfBorrow(_9_onExpr, _10_recOwnership, env);
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _11_recIdents);
            }
          } else if (((_6_base).is_Newtype) && (Defs.__default.IsNewtypeCopy((_6_base).dtor_range))) {
            RAST._IExpr _out12;
            Defs._IOwnership _out13;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out14;
            (this).GenExpr(@on, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out12, out _out13, out _out14);
            _9_onExpr = _out12;
            _10_recOwnership = _out13;
            _11_recIdents = _out14;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _11_recIdents);
          } else {
            RAST._IExpr _out15;
            Defs._IOwnership _out16;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out17;
            (this).GenExpr(@on, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out15, out _out16, out _out17);
            _9_onExpr = _out15;
            _10_recOwnership = _out16;
            _11_recIdents = _out17;
            _9_onExpr = (this).FromGeneralBorrowToSelfBorrow(_9_onExpr, _10_recOwnership, env);
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _11_recIdents);
          }
          r = ((((_7_fullPath).ApplyType(_8_onTypeExprs)).FSel(Defs.__default.escapeName((name).dtor_name))).ApplyType(_2_typeExprs)).Apply(Dafny.Sequence<RAST._IExpr>.Concat(Dafny.Sequence<RAST._IExpr>.FromElements(_9_onExpr), _0_argExprs));
          goto after_match0;
        }
      }
      {
        RAST._IExpr _12_onExpr = RAST.Expr.Default();
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _13_recIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
        Defs._IOwnership _14_dummy = Defs.Ownership.Default();
        if ((@on).IsThisUpcast()) {
          _12_onExpr = RAST.__default.self;
          _13_recIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self"));
        } else {
          RAST._IExpr _out18;
          Defs._IOwnership _out19;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out20;
          (this).GenExpr(@on, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out18, out _out19, out _out20);
          _12_onExpr = _out18;
          _14_dummy = _out19;
          _13_recIdents = _out20;
        }
        readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _13_recIdents);
        Dafny.ISequence<Dafny.Rune> _15_renderedName;
        _15_renderedName = (this).GetMethodName(@on, name);
        DAST._IExpression _source1 = @on;
        {
          bool disjunctiveMatch0 = false;
          if (_source1.is_Companion) {
            disjunctiveMatch0 = true;
          }
          if (_source1.is_ExternCompanion) {
            disjunctiveMatch0 = true;
          }
          if (disjunctiveMatch0) {
            {
              _12_onExpr = (_12_onExpr).FSel(_15_renderedName);
            }
            goto after_match1;
          }
        }
        {
          {
            if (!object.Equals(_12_onExpr, RAST.__default.self)) {
              DAST._ICallName _source2 = name;
              {
                if (_source2.is_CallName) {
                  Std.Wrappers._IOption<DAST._IType> onType0 = _source2.dtor_onType;
                  if (onType0.is_Some) {
                    DAST._IType _16_tpe = onType0.dtor_value;
                    RAST._IType _17_typ;
                    RAST._IType _out21;
                    _out21 = (this).GenType(_16_tpe, Defs.GenTypeContext.@default());
                    _17_typ = _out21;
                    if (((_17_typ).IsObjectOrPointer()) && (!object.Equals(_12_onExpr, RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self"))))) {
                      _12_onExpr = ((this).read__macro).Apply1(_12_onExpr);
                    }
                    goto after_match2;
                  }
                }
              }
              {
              }
            after_match2: ;
            }
            _12_onExpr = (_12_onExpr).Sel(_15_renderedName);
          }
        }
      after_match1: ;
        r = ((_12_onExpr).ApplyType(_2_typeExprs)).Apply(_0_argExprs);
      }
    after_match0: ;
    }
    public void GenStmt(DAST._IStatement stmt, Defs._ISelfInfo selfIdent, Defs._IEnvironment env, bool isLast, Std.Wrappers._IOption<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>> earlyReturn, out RAST._IExpr generated, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> readIdents, out Defs._IEnvironment newEnv)
    {
      generated = RAST.Expr.Default();
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      newEnv = Defs.Environment.Default();
      DAST._IStatement _source0 = stmt;
      {
        if (_source0.is_ConstructorNewSeparator) {
          Dafny.ISequence<DAST._IField> _0_fields = _source0.dtor_fields;
          {
            generated = (this).InitEmptyExpr();
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            newEnv = env;
            BigInteger _hi0 = new BigInteger((_0_fields).Count);
            for (BigInteger _1_i = BigInteger.Zero; _1_i < _hi0; _1_i++) {
              DAST._IField _2_field;
              _2_field = (_0_fields).Select(_1_i);
              Dafny.ISequence<Dafny.Rune> _3_fieldName;
              _3_fieldName = Defs.__default.escapeVar(((_2_field).dtor_formal).dtor_name);
              RAST._IType _4_fieldTyp;
              RAST._IType _out0;
              _out0 = (this).GenType(((_2_field).dtor_formal).dtor_typ, Defs.GenTypeContext.@default());
              _4_fieldTyp = _out0;
              Dafny.ISequence<Dafny.Rune> _5_isAssignedVar;
              _5_isAssignedVar = Defs.__default.AddAssignedPrefix(_3_fieldName);
              if (((newEnv).dtor_names).Contains(_5_isAssignedVar)) {
                Dafny.ISequence<Dafny.Rune> _6_panicked;
                _6_panicked = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Field "), _3_fieldName), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" is not initialized"));
                RAST._IExpr _7_rhs;
                _7_rhs = Defs.__default.UnreachablePanicIfVerified((this).pointerType, _6_panicked);
                readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(_5_isAssignedVar));
                Dafny.ISequence<Dafny.Rune> _8_update__if__uninit;
                if ((_2_field).dtor_isConstant) {
                  _8_update__if__uninit = (this).update__field__if__uninit__macro;
                } else {
                  _8_update__if__uninit = (this).update__field__mut__if__uninit__macro;
                }
                generated = (generated).Then((((RAST.__default.dafny__runtime).MSel(_8_update__if__uninit)).AsExpr()).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this")), RAST.Expr.create_Identifier(_3_fieldName), RAST.Expr.create_Identifier(_5_isAssignedVar), _7_rhs)));
                newEnv = (newEnv).RemoveAssigned(_5_isAssignedVar);
              }
            }
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_DeclareVar) {
          Dafny.ISequence<Dafny.Rune> _9_name = _source0.dtor_name;
          DAST._IType _10_typ = _source0.dtor_typ;
          Std.Wrappers._IOption<DAST._IExpression> maybeValue0 = _source0.dtor_maybeValue;
          if (maybeValue0.is_Some) {
            DAST._IExpression _11_expression = maybeValue0.dtor_value;
            {
              RAST._IType _12_tpe;
              RAST._IType _out1;
              _out1 = (this).GenType(_10_typ, Defs.GenTypeContext.@default());
              _12_tpe = _out1;
              Dafny.ISequence<Dafny.Rune> _13_varName;
              _13_varName = Defs.__default.escapeVar(_9_name);
              bool _14_hasCopySemantics;
              _14_hasCopySemantics = (_12_tpe).CanReadWithoutClone();
              if (((_11_expression).is_InitializationValue) && (!(_14_hasCopySemantics))) {
                if ((env).IsAssignmentStatusKnown(_13_varName)) {
                  generated = RAST.Expr.create_DeclareVar(RAST.DeclareType.create_MUT(), _13_varName, Std.Wrappers.Option<RAST._IType>.create_Some(_12_tpe), Std.Wrappers.Option<RAST._IExpr>.create_None());
                } else {
                  generated = RAST.Expr.create_DeclareVar(RAST.DeclareType.create_MUT(), _13_varName, Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some(((((RAST.__default.MaybePlaceboPath).AsExpr()).ApplyType1(_12_tpe)).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("new"))).Apply0()));
                  _12_tpe = RAST.__default.MaybePlaceboType(_12_tpe);
                }
                readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
                newEnv = (env).AddAssigned(_13_varName, _12_tpe);
              } else {
                RAST._IExpr _out2;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out3;
                Defs._IEnvironment _out4;
                (this).GenDeclareVarAssign(_9_name, _10_typ, _11_expression, selfIdent, env, out _out2, out _out3, out _out4);
                generated = _out2;
                readIdents = _out3;
                newEnv = _out4;
                return ;
              }
            }
            goto after_match0;
          }
        }
      }
      {
        if (_source0.is_DeclareVar) {
          Dafny.ISequence<Dafny.Rune> _15_name = _source0.dtor_name;
          DAST._IType _16_typ = _source0.dtor_typ;
          Std.Wrappers._IOption<DAST._IExpression> maybeValue1 = _source0.dtor_maybeValue;
          if (maybeValue1.is_None) {
            {
              Dafny.ISequence<Dafny.Rune> _17_varName;
              _17_varName = Defs.__default.escapeVar(_15_name);
              if ((env).IsAssignmentStatusKnown(_17_varName)) {
                RAST._IType _18_tpe;
                RAST._IType _out5;
                _out5 = (this).GenType(_16_typ, Defs.GenTypeContext.@default());
                _18_tpe = _out5;
                generated = RAST.Expr.create_DeclareVar(RAST.DeclareType.create_MUT(), _17_varName, Std.Wrappers.Option<RAST._IType>.create_Some(_18_tpe), Std.Wrappers.Option<RAST._IExpr>.create_None());
                readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
                newEnv = (env).AddAssigned(_17_varName, _18_tpe);
              } else {
                DAST._IStatement _19_newStmt;
                _19_newStmt = DAST.Statement.create_DeclareVar(_15_name, _16_typ, Std.Wrappers.Option<DAST._IExpression>.create_Some(DAST.Expression.create_InitializationValue(_16_typ)));
                RAST._IExpr _out6;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out7;
                Defs._IEnvironment _out8;
                (this).GenStmt(_19_newStmt, selfIdent, env, isLast, earlyReturn, out _out6, out _out7, out _out8);
                generated = _out6;
                readIdents = _out7;
                newEnv = _out8;
              }
            }
            goto after_match0;
          }
        }
      }
      {
        if (_source0.is_Assign) {
          DAST._IAssignLhs _20_lhs = _source0.dtor_lhs;
          DAST._IExpression _21_expression = _source0.dtor_value;
          {
            RAST._IExpr _22_exprGen;
            Defs._IOwnership _23___v42;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _24_exprIdents;
            RAST._IExpr _out9;
            Defs._IOwnership _out10;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out11;
            (this).GenExpr(_21_expression, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out9, out _out10, out _out11);
            _22_exprGen = _out9;
            _23___v42 = _out10;
            _24_exprIdents = _out11;
            if ((_20_lhs).is_Ident) {
              Dafny.ISequence<Dafny.Rune> _25_rustId;
              _25_rustId = Defs.__default.escapeVar((_20_lhs).dtor_ident);
              Std.Wrappers._IOption<RAST._IType> _26_tpe;
              _26_tpe = (env).GetType(_25_rustId);
              if (((_26_tpe).is_Some) && ((((_26_tpe).dtor_value).ExtractMaybePlacebo()).is_Some)) {
                _22_exprGen = RAST.__default.MaybePlacebo(_22_exprGen);
              }
            }
            if (((_20_lhs).is_Index) && (((_20_lhs).dtor_expr).is_Ident)) {
              Dafny.ISequence<Dafny.Rune> _27_rustId;
              _27_rustId = Defs.__default.escapeVar(((_20_lhs).dtor_expr).dtor_name);
              Std.Wrappers._IOption<RAST._IType> _28_tpe;
              _28_tpe = (env).GetType(_27_rustId);
              if (((_28_tpe).is_Some) && ((((_28_tpe).dtor_value).ExtractMaybeUninitArrayElement()).is_Some)) {
                _22_exprGen = RAST.__default.MaybeUninitNew(_22_exprGen);
              }
            }
            RAST._IExpr _29_lhsGen;
            bool _30_needsIIFE;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _31_recIdents;
            Defs._IEnvironment _32_resEnv;
            RAST._IExpr _out12;
            bool _out13;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out14;
            Defs._IEnvironment _out15;
            (this).GenAssignLhs(_20_lhs, _22_exprGen, selfIdent, env, out _out12, out _out13, out _out14, out _out15);
            _29_lhsGen = _out12;
            _30_needsIIFE = _out13;
            _31_recIdents = _out14;
            _32_resEnv = _out15;
            generated = _29_lhsGen;
            newEnv = _32_resEnv;
            if (_30_needsIIFE) {
              generated = RAST.Expr.create_Block(generated);
            }
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_31_recIdents, _24_exprIdents);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_If) {
          DAST._IExpression _33_cond = _source0.dtor_cond;
          Dafny.ISequence<DAST._IStatement> _34_thnDafny = _source0.dtor_thn;
          Dafny.ISequence<DAST._IStatement> _35_elsDafny = _source0.dtor_els;
          {
            RAST._IExpr _36_cond;
            Defs._IOwnership _37___v43;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _38_recIdents;
            RAST._IExpr _out16;
            Defs._IOwnership _out17;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out18;
            (this).GenExpr(_33_cond, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out16, out _out17, out _out18);
            _36_cond = _out16;
            _37___v43 = _out17;
            _38_recIdents = _out18;
            Dafny.ISequence<Dafny.Rune> _39_condString;
            _39_condString = (_36_cond)._ToString(Defs.__default.IND);
            readIdents = _38_recIdents;
            RAST._IExpr _40_thn;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _41_thnIdents;
            Defs._IEnvironment _42_thnEnv;
            RAST._IExpr _out19;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out20;
            Defs._IEnvironment _out21;
            (this).GenStmts(_34_thnDafny, selfIdent, env, isLast, earlyReturn, out _out19, out _out20, out _out21);
            _40_thn = _out19;
            _41_thnIdents = _out20;
            _42_thnEnv = _out21;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _41_thnIdents);
            RAST._IExpr _43_els;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _44_elsIdents;
            Defs._IEnvironment _45_elsEnv;
            RAST._IExpr _out22;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out23;
            Defs._IEnvironment _out24;
            (this).GenStmts(_35_elsDafny, selfIdent, env, isLast, earlyReturn, out _out22, out _out23, out _out24);
            _43_els = _out22;
            _44_elsIdents = _out23;
            _45_elsEnv = _out24;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _44_elsIdents);
            newEnv = (env).Join(_42_thnEnv, _45_elsEnv);
            generated = RAST.Expr.create_IfExpr(_36_cond, _40_thn, _43_els);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Labeled) {
          Dafny.ISequence<Dafny.Rune> _46_lbl = _source0.dtor_lbl;
          Dafny.ISequence<DAST._IStatement> _47_body = _source0.dtor_body;
          {
            RAST._IExpr _48_body;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _49_bodyIdents;
            Defs._IEnvironment _50_env2;
            RAST._IExpr _out25;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out26;
            Defs._IEnvironment _out27;
            (this).GenStmts(_47_body, selfIdent, env, isLast, earlyReturn, out _out25, out _out26, out _out27);
            _48_body = _out25;
            _49_bodyIdents = _out26;
            _50_env2 = _out27;
            readIdents = _49_bodyIdents;
            generated = RAST.Expr.create_Labelled(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("label_"), _46_lbl), RAST.Expr.create_Loop(Std.Wrappers.Option<RAST._IExpr>.create_None(), RAST.Expr.create_StmtExpr(_48_body, RAST.Expr.create_Break(Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_None()))));
            newEnv = env;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_While) {
          DAST._IExpression _51_cond = _source0.dtor_cond;
          Dafny.ISequence<DAST._IStatement> _52_body = _source0.dtor_body;
          {
            RAST._IExpr _53_cond;
            Defs._IOwnership _54___v44;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _55_recIdents;
            RAST._IExpr _out28;
            Defs._IOwnership _out29;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out30;
            (this).GenExpr(_51_cond, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out28, out _out29, out _out30);
            _53_cond = _out28;
            _54___v44 = _out29;
            _55_recIdents = _out30;
            readIdents = _55_recIdents;
            RAST._IExpr _56_bodyExpr;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _57_bodyIdents;
            Defs._IEnvironment _58_bodyEnv;
            RAST._IExpr _out31;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out32;
            Defs._IEnvironment _out33;
            (this).GenStmts(_52_body, selfIdent, env, false, earlyReturn, out _out31, out _out32, out _out33);
            _56_bodyExpr = _out31;
            _57_bodyIdents = _out32;
            _58_bodyEnv = _out33;
            newEnv = env;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _57_bodyIdents);
            generated = RAST.Expr.create_Loop(Std.Wrappers.Option<RAST._IExpr>.create_Some(_53_cond), _56_bodyExpr);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Foreach) {
          Dafny.ISequence<Dafny.Rune> _59_boundName = _source0.dtor_boundName;
          DAST._IType _60_boundType = _source0.dtor_boundType;
          DAST._IExpression _61_overExpr = _source0.dtor_over;
          Dafny.ISequence<DAST._IStatement> _62_body = _source0.dtor_body;
          {
            RAST._IExpr _63_over;
            Defs._IOwnership _64___v45;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _65_recIdents;
            RAST._IExpr _out34;
            Defs._IOwnership _out35;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out36;
            (this).GenExpr(_61_overExpr, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out34, out _out35, out _out36);
            _63_over = _out34;
            _64___v45 = _out35;
            _65_recIdents = _out36;
            if (((_61_overExpr).is_MapBoundedPool) || ((_61_overExpr).is_SetBoundedPool)) {
              _63_over = ((_63_over).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("cloned"))).Apply0();
            }
            RAST._IType _66_boundTpe;
            RAST._IType _out37;
            _out37 = (this).GenType(_60_boundType, Defs.GenTypeContext.@default());
            _66_boundTpe = _out37;
            readIdents = _65_recIdents;
            Dafny.ISequence<Dafny.Rune> _67_boundRName;
            _67_boundRName = Defs.__default.escapeVar(_59_boundName);
            RAST._IExpr _68_bodyExpr;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _69_bodyIdents;
            Defs._IEnvironment _70_bodyEnv;
            RAST._IExpr _out38;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out39;
            Defs._IEnvironment _out40;
            (this).GenStmts(_62_body, selfIdent, (env).AddAssigned(_67_boundRName, _66_boundTpe), false, earlyReturn, out _out38, out _out39, out _out40);
            _68_bodyExpr = _out38;
            _69_bodyIdents = _out39;
            _70_bodyEnv = _out40;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Difference(Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _69_bodyIdents), Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(_67_boundRName));
            newEnv = env;
            generated = RAST.Expr.create_For(_67_boundRName, _63_over, _68_bodyExpr);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Break) {
          Std.Wrappers._IOption<Dafny.ISequence<Dafny.Rune>> _71_toLabel = _source0.dtor_toLabel;
          {
            Std.Wrappers._IOption<Dafny.ISequence<Dafny.Rune>> _source1 = _71_toLabel;
            {
              if (_source1.is_Some) {
                Dafny.ISequence<Dafny.Rune> _72_lbl = _source1.dtor_value;
                {
                  generated = RAST.Expr.create_Break(Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("label_"), _72_lbl)));
                }
                goto after_match1;
              }
            }
            {
              {
                generated = RAST.Expr.create_Break(Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_None());
              }
            }
          after_match1: ;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            newEnv = env;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_TailRecursive) {
          Dafny.ISequence<DAST._IStatement> _73_body = _source0.dtor_body;
          {
            generated = (this).InitEmptyExpr();
            Defs._IEnvironment _74_oldEnv;
            _74_oldEnv = env;
            if (!object.Equals(selfIdent, Defs.SelfInfo.create_NoSelf())) {
              RAST._IExpr _75_selfClone;
              Defs._IOwnership _76___v46;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _77___v47;
              RAST._IExpr _out41;
              Defs._IOwnership _out42;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out43;
              (this).GenIdent((selfIdent).dtor_rSelfName, selfIdent, Defs.Environment.Empty(), Defs.Ownership.create_OwnershipOwned(), out _out41, out _out42, out _out43);
              _75_selfClone = _out41;
              _76___v46 = _out42;
              _77___v47 = _out43;
              generated = (generated).Then(RAST.Expr.create_DeclareVar(RAST.DeclareType.create_MUT(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_this"), Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some(_75_selfClone)));
              if (((_74_oldEnv).dtor_names).Contains((selfIdent).dtor_rSelfName)) {
                _74_oldEnv = (_74_oldEnv).RemoveAssigned((selfIdent).dtor_rSelfName);
              }
            }
            RAST._IExpr _78_loopBegin;
            _78_loopBegin = RAST.Expr.create_RawExpr(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""));
            newEnv = env;
            BigInteger _hi1 = new BigInteger(((_74_oldEnv).dtor_names).Count);
            for (BigInteger _79_paramI = BigInteger.Zero; _79_paramI < _hi1; _79_paramI++) {
              Dafny.ISequence<Dafny.Rune> _80_param;
              _80_param = ((_74_oldEnv).dtor_names).Select(_79_paramI);
              if ((_80_param).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_accumulator"))) {
                goto continue_10;
              }
              RAST._IExpr _81_paramInit;
              Defs._IOwnership _82___v48;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _83___v49;
              RAST._IExpr _out44;
              Defs._IOwnership _out45;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out46;
              (this).GenIdent(_80_param, selfIdent, _74_oldEnv, Defs.Ownership.create_OwnershipOwned(), out _out44, out _out45, out _out46);
              _81_paramInit = _out44;
              _82___v48 = _out45;
              _83___v49 = _out46;
              Dafny.ISequence<Dafny.Rune> _84_recVar;
              _84_recVar = Dafny.Sequence<Dafny.Rune>.Concat(Defs.__default.TailRecursionPrefix, Std.Strings.__default.OfNat(_79_paramI));
              generated = (generated).Then(RAST.Expr.create_DeclareVar(RAST.DeclareType.create_MUT(), _84_recVar, Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some(_81_paramInit)));
              if (((_74_oldEnv).dtor_types).Contains(_80_param)) {
                RAST._IType _85_declaredType;
                _85_declaredType = (Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.Select((_74_oldEnv).dtor_types,_80_param)).ToOwned();
                newEnv = (newEnv).AddAssigned(_80_param, _85_declaredType);
                newEnv = (newEnv).AddAssigned(_84_recVar, _85_declaredType);
              }
              _78_loopBegin = (_78_loopBegin).Then(RAST.Expr.create_DeclareVar(RAST.DeclareType.create_CONST(), _80_param, Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some(RAST.Expr.create_Identifier(_84_recVar))));
            continue_10: ;
            }
          after_10: ;
            RAST._IExpr _86_bodyExpr;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _87_bodyIdents;
            Defs._IEnvironment _88_bodyEnv;
            RAST._IExpr _out47;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out48;
            Defs._IEnvironment _out49;
            (this).GenStmts(_73_body, ((!object.Equals(selfIdent, Defs.SelfInfo.create_NoSelf())) ? (Defs.SelfInfo.create_ThisTyped(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_this"), (selfIdent).dtor_dafnyType)) : (Defs.SelfInfo.create_NoSelf())), newEnv, false, earlyReturn, out _out47, out _out48, out _out49);
            _86_bodyExpr = _out47;
            _87_bodyIdents = _out48;
            _88_bodyEnv = _out49;
            readIdents = _87_bodyIdents;
            generated = (generated).Then(RAST.Expr.create_Labelled(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("TAIL_CALL_START"), RAST.Expr.create_Loop(Std.Wrappers.Option<RAST._IExpr>.create_None(), (_78_loopBegin).Then(_86_bodyExpr))));
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_JumpTailCallStart) {
          {
            generated = RAST.Expr.create_Continue(Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("TAIL_CALL_START")));
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            newEnv = env;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Call) {
          DAST._IExpression _89_on = _source0.dtor_on;
          DAST._ICallName _90_name = _source0.dtor_callName;
          Dafny.ISequence<DAST._IType> _91_typeArgs = _source0.dtor_typeArgs;
          Dafny.ISequence<DAST._IExpression> _92_args = _source0.dtor_args;
          Std.Wrappers._IOption<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>> _93_maybeOutVars = _source0.dtor_outs;
          {
            RAST._IExpr _out50;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out51;
            (this).GenCall(_89_on, selfIdent, _90_name, _91_typeArgs, _92_args, env, out _out50, out _out51);
            generated = _out50;
            readIdents = _out51;
            newEnv = env;
            if (((_93_maybeOutVars).is_Some) && ((new BigInteger(((_93_maybeOutVars).dtor_value).Count)) == (BigInteger.One))) {
              Dafny.ISequence<Dafny.Rune> _94_outVar;
              _94_outVar = Defs.__default.escapeVar(((_93_maybeOutVars).dtor_value).Select(BigInteger.Zero));
              if ((env).IsMaybePlacebo(_94_outVar)) {
                generated = RAST.__default.MaybePlacebo(generated);
              }
              generated = RAST.__default.AssignVar(_94_outVar, generated);
            } else if (((_93_maybeOutVars).is_None) || ((new BigInteger(((_93_maybeOutVars).dtor_value).Count)).Sign == 0)) {
            } else {
              Dafny.ISequence<Dafny.Rune> _95_tmpVar;
              _95_tmpVar = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_x");
              RAST._IExpr _96_tmpId;
              _96_tmpId = RAST.Expr.create_Identifier(_95_tmpVar);
              generated = RAST.Expr.create_DeclareVar(RAST.DeclareType.create_CONST(), _95_tmpVar, Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some(generated));
              Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _97_outVars;
              _97_outVars = (_93_maybeOutVars).dtor_value;
              BigInteger _hi2 = new BigInteger((_97_outVars).Count);
              for (BigInteger _98_outI = BigInteger.Zero; _98_outI < _hi2; _98_outI++) {
                Dafny.ISequence<Dafny.Rune> _99_outVar;
                _99_outVar = Defs.__default.escapeVar((_97_outVars).Select(_98_outI));
                RAST._IExpr _100_rhs;
                _100_rhs = (_96_tmpId).Sel(Std.Strings.__default.OfNat(_98_outI));
                if ((env).IsMaybePlacebo(_99_outVar)) {
                  _100_rhs = RAST.__default.MaybePlacebo(_100_rhs);
                }
                generated = (generated).Then(RAST.__default.AssignVar(_99_outVar, _100_rhs));
              }
            }
            newEnv = env;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Return) {
          DAST._IExpression _101_exprDafny = _source0.dtor_expr;
          {
            RAST._IExpr _102_expr;
            Defs._IOwnership _103___v50;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _104_recIdents;
            RAST._IExpr _out52;
            Defs._IOwnership _out53;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out54;
            (this).GenExpr(_101_exprDafny, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out52, out _out53, out _out54);
            _102_expr = _out52;
            _103___v50 = _out53;
            _104_recIdents = _out54;
            readIdents = _104_recIdents;
            if (isLast) {
              generated = _102_expr;
            } else {
              generated = RAST.Expr.create_Return(Std.Wrappers.Option<RAST._IExpr>.create_Some(_102_expr));
            }
            newEnv = env;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_EarlyReturn) {
          {
            Std.Wrappers._IOption<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>> _source2 = earlyReturn;
            {
              if (_source2.is_None) {
                generated = RAST.Expr.create_Return(Std.Wrappers.Option<RAST._IExpr>.create_None());
                goto after_match2;
              }
            }
            {
              Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _105_rustIdents = _source2.dtor_value;
              Dafny.ISequence<RAST._IExpr> _106_tupleArgs;
              _106_tupleArgs = Dafny.Sequence<RAST._IExpr>.FromElements();
              BigInteger _hi3 = new BigInteger((_105_rustIdents).Count);
              for (BigInteger _107_i = BigInteger.Zero; _107_i < _hi3; _107_i++) {
                RAST._IExpr _108_rIdent;
                Defs._IOwnership _109___v51;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _110___v52;
                RAST._IExpr _out55;
                Defs._IOwnership _out56;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out57;
                (this).GenIdent((_105_rustIdents).Select(_107_i), selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out55, out _out56, out _out57);
                _108_rIdent = _out55;
                _109___v51 = _out56;
                _110___v52 = _out57;
                _106_tupleArgs = Dafny.Sequence<RAST._IExpr>.Concat(_106_tupleArgs, Dafny.Sequence<RAST._IExpr>.FromElements(_108_rIdent));
              }
              if ((new BigInteger((_106_tupleArgs).Count)) == (BigInteger.One)) {
                generated = RAST.Expr.create_Return(Std.Wrappers.Option<RAST._IExpr>.create_Some((_106_tupleArgs).Select(BigInteger.Zero)));
              } else {
                generated = RAST.Expr.create_Return(Std.Wrappers.Option<RAST._IExpr>.create_Some(RAST.Expr.create_Tuple(_106_tupleArgs)));
              }
            }
          after_match2: ;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            newEnv = env;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Halt) {
          {
            generated = (RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("panic!"))).Apply1(RAST.Expr.create_LiteralString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Halt"), false, false));
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            newEnv = env;
          }
          goto after_match0;
        }
      }
      {
        DAST._IExpression _111_e = _source0.dtor_Print_a0;
        {
          RAST._IExpr _112_printedExpr;
          Defs._IOwnership _113_recOwnership;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _114_recIdents;
          RAST._IExpr _out58;
          Defs._IOwnership _out59;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out60;
          (this).GenExpr(_111_e, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out58, out _out59, out _out60);
          _112_printedExpr = _out58;
          _113_recOwnership = _out59;
          _114_recIdents = _out60;
          generated = (RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("print!"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.Expr.create_LiteralString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("{}"), false, false), (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("DafnyPrintWrapper"))).AsExpr()).Apply1(_112_printedExpr)));
          readIdents = _114_recIdents;
          newEnv = env;
        }
      }
    after_match0: ;
    }
    public void FromOwned(RAST._IExpr r, Defs._IOwnership expectedOwnership, out RAST._IExpr @out, out Defs._IOwnership resultingOwnership)
    {
      @out = RAST.Expr.Default();
      resultingOwnership = Defs.Ownership.Default();
      if ((object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipOwned())) || (object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipAutoBorrowed()))) {
        @out = r;
        resultingOwnership = Defs.Ownership.create_OwnershipOwned();
      } else if (object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipBorrowed())) {
        @out = RAST.__default.Borrow(r);
        resultingOwnership = Defs.Ownership.create_OwnershipBorrowed();
      } else {
        RAST._IExpr _out0;
        _out0 = (this).Error(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Conversion from Borrowed or BorrowedMut to BorrowedMut"), r);
        @out = _out0;
        @out = ((this).modify__macro).Apply1(@out);
        resultingOwnership = Defs.Ownership.create_OwnershipBorrowedMut();
      }
    }
    public void FromOwnership(RAST._IExpr r, Defs._IOwnership ownership, Defs._IOwnership expectedOwnership, out RAST._IExpr @out, out Defs._IOwnership resultingOwnership)
    {
      @out = RAST.Expr.Default();
      resultingOwnership = Defs.Ownership.Default();
      if (object.Equals(ownership, expectedOwnership)) {
        @out = r;
        resultingOwnership = expectedOwnership;
        return ;
      }
      if (object.Equals(ownership, Defs.Ownership.create_OwnershipOwned())) {
        RAST._IExpr _out0;
        Defs._IOwnership _out1;
        (this).FromOwned(r, expectedOwnership, out _out0, out _out1);
        @out = _out0;
        resultingOwnership = _out1;
        return ;
      } else if ((object.Equals(ownership, Defs.Ownership.create_OwnershipBorrowed())) || (object.Equals(ownership, Defs.Ownership.create_OwnershipBorrowedMut()))) {
        if (object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipOwned())) {
          resultingOwnership = Defs.Ownership.create_OwnershipOwned();
          @out = (r).Clone();
        } else if ((object.Equals(expectedOwnership, ownership)) || (object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipAutoBorrowed()))) {
          resultingOwnership = ownership;
          @out = r;
        } else if ((object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipBorrowed())) && (object.Equals(ownership, Defs.Ownership.create_OwnershipBorrowedMut()))) {
          resultingOwnership = Defs.Ownership.create_OwnershipBorrowed();
          @out = r;
        } else {
          resultingOwnership = Defs.Ownership.create_OwnershipBorrowedMut();
          @out = RAST.__default.BorrowMut(r);
        }
        return ;
      } else {
      }
    }
    public static Dafny.ISequence<Dafny.Rune> TranslateStringEscapes(Dafny.ISequence<Dafny.Rune> literal)
    {
      Dafny.ISequence<Dafny.Rune> result = Dafny.Sequence<Dafny.Rune>.Empty;
      if (!(literal).Contains(new Dafny.Rune('\\'))) {
        result = literal;
        return result;
      }
      result = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("");
      BigInteger _0_start;
      _0_start = BigInteger.Zero;
      bool _1_afterBackslash;
      _1_afterBackslash = false;
      BigInteger _hi0 = new BigInteger((literal).Count);
      for (BigInteger _2_i = BigInteger.Zero; _2_i < _hi0; _2_i++) {
        Dafny.Rune _3_c;
        _3_c = (literal).Select(_2_i);
        if ((_1_afterBackslash) && ((_3_c) == (new Dafny.Rune('U')))) {
          result = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(result, (literal).Subsequence(_0_start, _2_i)), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("u"));
          _0_start = (_2_i) + (BigInteger.One);
        }
        _1_afterBackslash = (!(_1_afterBackslash)) && ((_3_c) == (new Dafny.Rune('\\')));
      }
      result = Dafny.Sequence<Dafny.Rune>.Concat(result, (literal).Drop(_0_start));
      return result;
    }
    public void GenExprLiteral(DAST._IExpression e, Defs._ISelfInfo selfIdent, Defs._IEnvironment env, Defs._IOwnership expectedOwnership, out RAST._IExpr r, out Defs._IOwnership resultingOwnership, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> readIdents)
    {
      r = RAST.Expr.Default();
      resultingOwnership = Defs.Ownership.Default();
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      DAST._IExpression _source0 = e;
      {
        if (_source0.is_Literal) {
          DAST._ILiteral _h670 = _source0.dtor_Literal_a0;
          if (_h670.is_BoolLiteral) {
            bool _0_b = _h670.dtor_BoolLiteral_a0;
            {
              RAST._IExpr _out0;
              Defs._IOwnership _out1;
              (this).FromOwned(RAST.Expr.create_LiteralBool(_0_b), expectedOwnership, out _out0, out _out1);
              r = _out0;
              resultingOwnership = _out1;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
              return ;
            }
            goto after_match0;
          }
        }
      }
      {
        if (_source0.is_Literal) {
          DAST._ILiteral _h671 = _source0.dtor_Literal_a0;
          if (_h671.is_IntLiteral) {
            Dafny.ISequence<Dafny.Rune> _1_i = _h671.dtor_IntLiteral_a0;
            DAST._IType _2_t = _h671.dtor_IntLiteral_a1;
            {
              DAST._IType _source1 = _2_t;
              {
                if (_source1.is_Primitive) {
                  DAST._IPrimitive _h70 = _source1.dtor_Primitive_a0;
                  if (_h70.is_Int) {
                    {
                      if ((new BigInteger((_1_i).Count)) <= (new BigInteger(4))) {
                        r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("int!"))).AsExpr()).Apply1(RAST.Expr.create_LiteralInt(_1_i));
                      } else {
                        r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("int!"))).AsExpr()).Apply1(RAST.Expr.create_LiteralString(_1_i, true, false));
                      }
                    }
                    goto after_match1;
                  }
                }
              }
              {
                DAST._IType _3_o = _source1;
                {
                  RAST._IType _4_genType;
                  RAST._IType _out2;
                  _out2 = (this).GenType(_3_o, Defs.GenTypeContext.@default());
                  _4_genType = _out2;
                  r = RAST.Expr.create_TypeAscription(RAST.Expr.create_LiteralInt(_1_i), _4_genType);
                }
              }
            after_match1: ;
              RAST._IExpr _out3;
              Defs._IOwnership _out4;
              (this).FromOwned(r, expectedOwnership, out _out3, out _out4);
              r = _out3;
              resultingOwnership = _out4;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
              return ;
            }
            goto after_match0;
          }
        }
      }
      {
        if (_source0.is_Literal) {
          DAST._ILiteral _h672 = _source0.dtor_Literal_a0;
          if (_h672.is_DecLiteral) {
            Dafny.ISequence<Dafny.Rune> _5_n = _h672.dtor_DecLiteral_a0;
            Dafny.ISequence<Dafny.Rune> _6_d = _h672.dtor_DecLiteral_a1;
            DAST._IType _7_t = _h672.dtor_DecLiteral_a2;
            {
              DAST._IType _source2 = _7_t;
              {
                if (_source2.is_Primitive) {
                  DAST._IPrimitive _h71 = _source2.dtor_Primitive_a0;
                  if (_h71.is_Real) {
                    {
                      r = ((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("BigRational"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("new"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(((((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("BigInt"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("parse_bytes"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.Expr.create_LiteralString(_5_n, true, false), RAST.Expr.create_LiteralInt(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("10"))))).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unwrap"))).Apply0(), ((((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("BigInt"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("parse_bytes"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(RAST.Expr.create_LiteralString(_6_d, true, false), RAST.Expr.create_LiteralInt(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("10"))))).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unwrap"))).Apply0()));
                    }
                    goto after_match2;
                  }
                }
              }
              {
                DAST._IType _8_o = _source2;
                {
                  RAST._IType _9_genType;
                  RAST._IType _out5;
                  _out5 = (this).GenType(_8_o, Defs.GenTypeContext.@default());
                  _9_genType = _out5;
                  r = RAST.Expr.create_TypeAscription(RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("/"), (RAST.Expr.create_LiteralInt(_5_n)).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")), (RAST.Expr.create_LiteralInt(_6_d)).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")), DAST.Format.BinaryOpFormat.create_NoFormat()), _9_genType);
                }
              }
            after_match2: ;
              RAST._IExpr _out6;
              Defs._IOwnership _out7;
              (this).FromOwned(r, expectedOwnership, out _out6, out _out7);
              r = _out6;
              resultingOwnership = _out7;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
              return ;
            }
            goto after_match0;
          }
        }
      }
      {
        if (_source0.is_Literal) {
          DAST._ILiteral _h673 = _source0.dtor_Literal_a0;
          if (_h673.is_StringLiteral) {
            Dafny.ISequence<Dafny.Rune> _10_l = _h673.dtor_StringLiteral_a0;
            bool _11_verbatim = _h673.dtor_verbatim;
            {
              Dafny.ISequence<Dafny.Rune> _12_characters;
              _12_characters = _10_l;
              if (!(_11_verbatim)) {
                Dafny.ISequence<Dafny.Rune> _out8;
                _out8 = DCOMP.COMP.TranslateStringEscapes(_10_l);
                _12_characters = _out8;
              }
              r = (((RAST.__default.dafny__runtime).MSel((this).string__of)).AsExpr()).Apply1(RAST.Expr.create_LiteralString(_12_characters, false, _11_verbatim));
              RAST._IExpr _out9;
              Defs._IOwnership _out10;
              (this).FromOwned(r, expectedOwnership, out _out9, out _out10);
              r = _out9;
              resultingOwnership = _out10;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
              return ;
            }
            goto after_match0;
          }
        }
      }
      {
        if (_source0.is_Literal) {
          DAST._ILiteral _h674 = _source0.dtor_Literal_a0;
          if (_h674.is_CharLiteralUTF16) {
            BigInteger _13_c = _h674.dtor_CharLiteralUTF16_a0;
            {
              r = RAST.Expr.create_LiteralInt(Std.Strings.__default.OfNat(_13_c));
              r = RAST.Expr.create_TypeAscription(r, RAST.Type.create_U16());
              r = (((RAST.__default.dafny__runtime).MSel((this).DafnyChar)).AsExpr()).Apply1(r);
              RAST._IExpr _out11;
              Defs._IOwnership _out12;
              (this).FromOwned(r, expectedOwnership, out _out11, out _out12);
              r = _out11;
              resultingOwnership = _out12;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
              return ;
            }
            goto after_match0;
          }
        }
      }
      {
        if (_source0.is_Literal) {
          DAST._ILiteral _h675 = _source0.dtor_Literal_a0;
          if (_h675.is_CharLiteral) {
            Dafny.Rune _14_c = _h675.dtor_CharLiteral_a0;
            {
              r = RAST.Expr.create_LiteralInt(Std.Strings.__default.OfNat(new BigInteger((_14_c).Value)));
              if (!(((this).charType).is_UTF32)) {
                r = RAST.Expr.create_TypeAscription(r, RAST.Type.create_U16());
              } else {
                r = (((((((RAST.__default.@global).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("std"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("primitive"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("char"))).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("from_u32"))).Apply1(r)).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unwrap"))).Apply0();
              }
              r = (((RAST.__default.dafny__runtime).MSel((this).DafnyChar)).AsExpr()).Apply1(r);
              RAST._IExpr _out13;
              Defs._IOwnership _out14;
              (this).FromOwned(r, expectedOwnership, out _out13, out _out14);
              r = _out13;
              resultingOwnership = _out14;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
              return ;
            }
            goto after_match0;
          }
        }
      }
      {
        DAST._ILiteral _h676 = _source0.dtor_Literal_a0;
        DAST._IType _15_tpe = _h676.dtor_Null_a0;
        {
          RAST._IType _16_tpeGen;
          RAST._IType _out15;
          _out15 = (this).GenType(_15_tpe, Defs.GenTypeContext.@default());
          _16_tpeGen = _out15;
          if (((this).pointerType).is_Raw) {
            r = ((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Ptr"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("null"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements());
          } else {
            r = RAST.Expr.create_TypeAscription((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Object"))).AsExpr()).Apply1(RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("None"))), _16_tpeGen);
          }
          RAST._IExpr _out16;
          Defs._IOwnership _out17;
          (this).FromOwned(r, expectedOwnership, out _out16, out _out17);
          r = _out16;
          resultingOwnership = _out17;
          readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
          return ;
        }
      }
    after_match0: ;
    }
    public RAST._IExpr ToPrimitive(RAST._IExpr r, DAST._IType typ, DAST._IType primitiveType, Defs._IEnvironment env)
    {
      RAST._IExpr @out = RAST.Expr.Default();
      @out = r;
      if (!object.Equals(typ, primitiveType)) {
        Defs._IOwnership _0_dummy = Defs.Ownership.Default();
        RAST._IExpr _out0;
        Defs._IOwnership _out1;
        (this).GenExprConvertTo(r, Defs.Ownership.create_OwnershipOwned(), typ, primitiveType, env, Defs.Ownership.create_OwnershipOwned(), out _out0, out _out1);
        @out = _out0;
        _0_dummy = _out1;
      }
      return @out;
    }
    public RAST._IExpr ToBool(RAST._IExpr r, DAST._IType typ, Defs._IEnvironment env)
    {
      RAST._IExpr @out = RAST.Expr.Default();
      RAST._IExpr _out0;
      _out0 = (this).ToPrimitive(r, typ, DAST.Type.create_Primitive(DAST.Primitive.create_Bool()), env);
      @out = _out0;
      return @out;
    }
    public RAST._IExpr ToInt(RAST._IExpr r, DAST._IType typ, Defs._IEnvironment env)
    {
      RAST._IExpr @out = RAST.Expr.Default();
      RAST._IExpr _out0;
      _out0 = (this).ToPrimitive(r, typ, DAST.Type.create_Primitive(DAST.Primitive.create_Int()), env);
      @out = _out0;
      return @out;
    }
    public RAST._IExpr FromPrimitive(RAST._IExpr r, DAST._IType primitiveType, DAST._IType typ, Defs._IEnvironment env)
    {
      RAST._IExpr @out = RAST.Expr.Default();
      @out = r;
      if (!object.Equals(typ, primitiveType)) {
        Defs._IOwnership _0_dummy = Defs.Ownership.Default();
        RAST._IExpr _out0;
        Defs._IOwnership _out1;
        (this).GenExprConvertTo(r, Defs.Ownership.create_OwnershipOwned(), primitiveType, typ, env, Defs.Ownership.create_OwnershipOwned(), out _out0, out _out1);
        @out = _out0;
        _0_dummy = _out1;
      }
      return @out;
    }
    public RAST._IExpr FromBool(RAST._IExpr r, DAST._IType typ, Defs._IEnvironment env)
    {
      RAST._IExpr @out = RAST.Expr.Default();
      RAST._IExpr _out0;
      _out0 = (this).FromPrimitive(r, DAST.Type.create_Primitive(DAST.Primitive.create_Bool()), typ, env);
      @out = _out0;
      return @out;
    }
    public RAST._IExpr FromInt(RAST._IExpr r, DAST._IType typ, Defs._IEnvironment env)
    {
      RAST._IExpr @out = RAST.Expr.Default();
      RAST._IExpr _out0;
      _out0 = (this).FromPrimitive(r, DAST.Type.create_Primitive(DAST.Primitive.create_Int()), typ, env);
      @out = _out0;
      return @out;
    }
    public RAST._IExpr AscribeLiteral(RAST._IExpr r, DAST._IType typ)
    {
      RAST._IExpr @out = RAST.Expr.Default();
      @out = r;
      RAST._IExpr _source0 = r;
      {
        if (_source0.is_Call) {
          RAST._IExpr _0_obj = _source0.dtor_obj;
          Dafny.ISequence<RAST._IExpr> _1_arguments = _source0.dtor_arguments;
          if ((((object.Equals(_0_obj, ((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("truncate!"))).AsExpr())) && ((new BigInteger((_1_arguments).Count)) == (new BigInteger(2)))) && (((_1_arguments).Select(BigInteger.Zero)).is_Call)) && (object.Equals(((_1_arguments).Select(BigInteger.Zero)).dtor_obj, ((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("int!"))).AsExpr()))) {
            RAST._IType _2_tpe;
            RAST._IType _out0;
            _out0 = (this).GenType(typ, Defs.GenTypeContext.@default());
            _2_tpe = _out0;
            @out = RAST.Expr.create_TypeAscription(r, _2_tpe);
          }
          goto after_match0;
        }
      }
      {
      }
    after_match0: ;
      return @out;
    }
    public RAST._IExpr GenShift(Dafny.ISequence<Dafny.Rune> name, RAST._IExpr left, DAST._IType leftType, RAST._IExpr amount)
    {
      RAST._IExpr r = RAST.Expr.Default();
      RAST._IExpr _out0;
      _out0 = (this).AscribeLiteral(left, leftType);
      r = _out0;
      r = ((((r).Sel(name)).Apply1(amount)).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unwrap_or"))).Apply1(RAST.Expr.create_LiteralInt(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")));
      return r;
    }
    public void GenExprBinary(DAST._IExpression e, Defs._ISelfInfo selfIdent, Defs._IEnvironment env, Defs._IOwnership expectedOwnership, out RAST._IExpr r, out Defs._IOwnership resultingOwnership, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> readIdents)
    {
      r = RAST.Expr.Default();
      resultingOwnership = Defs.Ownership.Default();
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      DAST._IExpression _let_tmp_rhs0 = e;
      DAST._ITypedBinOp _let_tmp_rhs1 = _let_tmp_rhs0.dtor_op;
      DAST._IBinOp _0_op = _let_tmp_rhs1.dtor_op;
      DAST._IType _1_lType = _let_tmp_rhs1.dtor_leftType;
      DAST._IType _2_rType = _let_tmp_rhs1.dtor_rightType;
      DAST._IType _3_resType = _let_tmp_rhs1.dtor_resultType;
      DAST._IExpression _4_lExpr = _let_tmp_rhs0.dtor_left;
      DAST._IExpression _5_rExpr = _let_tmp_rhs0.dtor_right;
      DAST.Format._IBinaryOpFormat _6_format = _let_tmp_rhs0.dtor_format2;
      bool _7_becomesLeftCallsRight;
      _7_becomesLeftCallsRight = Defs.__default.BecomesLeftCallsRight(_0_op);
      bool _8_becomesRightCallsLeft;
      _8_becomesRightCallsLeft = Defs.__default.BecomesRightCallsLeft(_0_op);
      Defs._IOwnership _9_expectedLeftOwnership;
      if (_7_becomesLeftCallsRight) {
        _9_expectedLeftOwnership = Defs.Ownership.create_OwnershipAutoBorrowed();
      } else if (_8_becomesRightCallsLeft) {
        _9_expectedLeftOwnership = Defs.Ownership.create_OwnershipBorrowed();
      } else {
        _9_expectedLeftOwnership = Defs.Ownership.create_OwnershipOwned();
      }
      Defs._IOwnership _10_expectedRightOwnership;
      if (_7_becomesLeftCallsRight) {
        _10_expectedRightOwnership = Defs.Ownership.create_OwnershipBorrowed();
      } else if (_8_becomesRightCallsLeft) {
        _10_expectedRightOwnership = Defs.Ownership.create_OwnershipAutoBorrowed();
      } else {
        _10_expectedRightOwnership = Defs.Ownership.create_OwnershipOwned();
      }
      RAST._IExpr _11_left;
      Defs._IOwnership _12___v54;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _13_recIdentsL;
      RAST._IExpr _out0;
      Defs._IOwnership _out1;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out2;
      (this).GenExpr(_4_lExpr, selfIdent, env, _9_expectedLeftOwnership, out _out0, out _out1, out _out2);
      _11_left = _out0;
      _12___v54 = _out1;
      _13_recIdentsL = _out2;
      RAST._IExpr _14_right;
      Defs._IOwnership _15___v55;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _16_recIdentsR;
      RAST._IExpr _out3;
      Defs._IOwnership _out4;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out5;
      (this).GenExpr(_5_rExpr, selfIdent, env, _10_expectedRightOwnership, out _out3, out _out4, out _out5);
      _14_right = _out3;
      _15___v55 = _out4;
      _16_recIdentsR = _out5;
      if (((((((_0_op).is_SeqProperPrefix) || ((_0_op).is_SeqPrefix)) || ((_0_op).is_Subset)) || ((_0_op).is_ProperSubset)) || ((_0_op).is_Submultiset)) || ((_0_op).is_ProperSubmultiset)) {
        Std.Wrappers._IOption<DAST._IType> _17_leftBase;
        _17_leftBase = Defs.__default.CollectionBaseType(_1_lType);
        Std.Wrappers._IOption<DAST._IType> _18_rightBase;
        _18_rightBase = Defs.__default.CollectionBaseType(_2_rType);
        if (((_17_leftBase).is_Some) && (!object.Equals((_17_leftBase).dtor_value, _1_lType))) {
          RAST._IExpr _19_converted;
          Defs._IOwnership _20___v56;
          RAST._IExpr _out6;
          Defs._IOwnership _out7;
          (this).GenExprConvertTo(_11_left, Defs.Ownership.create_OwnershipOwned(), _1_lType, (_17_leftBase).dtor_value, env, Defs.Ownership.create_OwnershipOwned(), out _out6, out _out7);
          _19_converted = _out6;
          _20___v56 = _out7;
          _11_left = _19_converted;
        }
        if (((_18_rightBase).is_Some) && (!object.Equals((_18_rightBase).dtor_value, _2_rType))) {
          RAST._IExpr _21_converted;
          Defs._IOwnership _22___v57;
          RAST._IExpr _out8;
          Defs._IOwnership _out9;
          (this).GenExprConvertTo(_14_right, Defs.Ownership.create_OwnershipOwned(), _2_rType, (_18_rightBase).dtor_value, env, Defs.Ownership.create_OwnershipOwned(), out _out8, out _out9);
          _21_converted = _out8;
          _22___v57 = _out9;
          _14_right = _21_converted;
        }
      }
      DAST._IBinOp _source0 = _0_op;
      {
        if (_source0.is_In) {
          {
            r = ((_14_right).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("contains"))).Apply1(_11_left);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SeqProperPrefix) {
          r = RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("<"), _11_left, _14_right, _6_format);
          goto after_match0;
        }
      }
      {
        if (_source0.is_SeqPrefix) {
          r = RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("<="), _11_left, _14_right, _6_format);
          goto after_match0;
        }
      }
      {
        if (_source0.is_SetMerge) {
          {
            r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("merge"))).Apply1(_14_right);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SetSubtraction) {
          {
            r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("subtract"))).Apply1(_14_right);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SetIntersection) {
          {
            r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("intersect"))).Apply1(_14_right);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Subset) {
          {
            r = RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("<="), _11_left, _14_right, _6_format);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_ProperSubset) {
          {
            r = RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("<"), _11_left, _14_right, _6_format);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SetDisjoint) {
          {
            r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("disjoint"))).Apply1(_14_right);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MapMerge) {
          {
            r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("merge"))).Apply1(_14_right);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MapSubtraction) {
          {
            r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("subtract"))).Apply1(_14_right);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MultisetMerge) {
          {
            r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("merge"))).Apply1(_14_right);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MultisetSubtraction) {
          {
            r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("subtract"))).Apply1(_14_right);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MultisetIntersection) {
          {
            r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("intersect"))).Apply1(_14_right);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Submultiset) {
          {
            r = RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("<="), _11_left, _14_right, _6_format);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_ProperSubmultiset) {
          {
            r = RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("<"), _11_left, _14_right, _6_format);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MultisetDisjoint) {
          {
            r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("disjoint"))).Apply1(_14_right);
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Concat) {
          {
            r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("concat"))).Apply1(_14_right);
          }
          goto after_match0;
        }
      }
      {
        {
          if ((Defs.__default.OpTable).Contains(_0_op)) {
            if (Defs.__default.IsBooleanOperator(_0_op)) {
              RAST._IExpr _out10;
              _out10 = (this).ToBool(_11_left, _1_lType, env);
              _11_left = _out10;
              RAST._IExpr _out11;
              _out11 = (this).ToBool(_14_right, _2_rType, env);
              _14_right = _out11;
            }
            r = RAST.Expr.create_BinaryOp(Dafny.Map<DAST._IBinOp, Dafny.ISequence<Dafny.Rune>>.Select(Defs.__default.OpTable,_0_op), _11_left, _14_right, _6_format);
            if (Defs.__default.IsBooleanOperator(_0_op)) {
              RAST._IExpr _out12;
              _out12 = (this).FromBool(r, _3_resType, env);
              r = _out12;
            }
          } else {
            if (Defs.__default.IsComplexArithmetic(_0_op)) {
              RAST._IExpr _out13;
              _out13 = (this).ToInt(_11_left, _1_lType, env);
              _11_left = _out13;
              RAST._IExpr _out14;
              _out14 = (this).ToInt(_14_right, _2_rType, env);
              _14_right = _out14;
            }
            DAST._IBinOp _source1 = _0_op;
            {
              if (_source1.is_Eq) {
                bool _23_referential = _source1.dtor_referential;
                {
                  if (_23_referential) {
                    if (((this).pointerType).is_Raw) {
                      RAST._IExpr _out15;
                      _out15 = (this).Error(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Raw pointer comparison not properly implemented yet"), (this).InitEmptyExpr());
                      r = _out15;
                    } else {
                      r = RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("=="), _11_left, _14_right, DAST.Format.BinaryOpFormat.create_NoFormat());
                    }
                  } else {
                    if (((_5_rExpr).is_SeqValue) && ((new BigInteger(((_5_rExpr).dtor_elements).Count)).Sign == 0)) {
                      r = RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("=="), ((((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("to_array"))).Apply0()).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("len"))).Apply0(), RAST.Expr.create_LiteralInt(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")), DAST.Format.BinaryOpFormat.create_NoFormat());
                    } else if (((_4_lExpr).is_SeqValue) && ((new BigInteger(((_4_lExpr).dtor_elements).Count)).Sign == 0)) {
                      r = RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("=="), RAST.Expr.create_LiteralInt(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")), ((((_14_right).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("to_array"))).Apply0()).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("len"))).Apply0(), DAST.Format.BinaryOpFormat.create_NoFormat());
                    } else {
                      r = RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("=="), _11_left, _14_right, DAST.Format.BinaryOpFormat.create_NoFormat());
                      if (!object.Equals(_3_resType, DAST.Type.create_Primitive(DAST.Primitive.create_Bool()))) {
                        RAST._IExpr _out16;
                        Defs._IOwnership _out17;
                        (this).GenExprConvertTo(r, Defs.Ownership.create_OwnershipOwned(), DAST.Type.create_Primitive(DAST.Primitive.create_Bool()), _3_resType, env, Defs.Ownership.create_OwnershipOwned(), out _out16, out _out17);
                        r = _out16;
                        resultingOwnership = _out17;
                      }
                    }
                  }
                }
                goto after_match1;
              }
            }
            {
              if (_source1.is_Div) {
                bool overflow0 = _source1.dtor_overflow;
                if ((overflow0) == (true)) {
                  RAST._IExpr _out18;
                  _out18 = (this).AscribeLiteral(_11_left, _1_lType);
                  _11_left = _out18;
                  r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("wrapping_div"))).Apply1(_14_right);
                  goto after_match1;
                }
              }
            }
            {
              if (_source1.is_Plus) {
                bool overflow1 = _source1.dtor_overflow;
                if ((overflow1) == (true)) {
                  RAST._IExpr _out19;
                  _out19 = (this).AscribeLiteral(_11_left, _1_lType);
                  _11_left = _out19;
                  r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("wrapping_add"))).Apply1(_14_right);
                  goto after_match1;
                }
              }
            }
            {
              if (_source1.is_Times) {
                bool overflow2 = _source1.dtor_overflow;
                if ((overflow2) == (true)) {
                  RAST._IExpr _out20;
                  _out20 = (this).AscribeLiteral(_11_left, _1_lType);
                  _11_left = _out20;
                  r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("wrapping_mul"))).Apply1(_14_right);
                  goto after_match1;
                }
              }
            }
            {
              if (_source1.is_Minus) {
                bool overflow3 = _source1.dtor_overflow;
                if ((overflow3) == (true)) {
                  RAST._IExpr _out21;
                  _out21 = (this).AscribeLiteral(_11_left, _1_lType);
                  _11_left = _out21;
                  r = ((_11_left).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("wrapping_sub"))).Apply1(_14_right);
                  goto after_match1;
                }
              }
            }
            {
              if (_source1.is_BitwiseShiftLeft) {
                RAST._IExpr _out22;
                _out22 = (this).GenShift(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("checked_shl"), _11_left, _1_lType, _14_right);
                r = _out22;
                goto after_match1;
              }
            }
            {
              if (_source1.is_BitwiseShiftRight) {
                RAST._IExpr _out23;
                _out23 = (this).GenShift(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("checked_shr"), _11_left, _1_lType, _14_right);
                r = _out23;
                goto after_match1;
              }
            }
            {
              if (_source1.is_EuclidianDiv) {
                {
                  r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("euclidian_division"))).AsExpr()).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(_11_left, _14_right));
                }
                goto after_match1;
              }
            }
            {
              if (_source1.is_EuclidianMod) {
                {
                  r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("euclidian_modulo"))).AsExpr()).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(_11_left, _14_right));
                }
                goto after_match1;
              }
            }
            {
              Dafny.ISequence<Dafny.Rune> _24_op = _source1.dtor_Passthrough_a0;
              {
                r = RAST.Expr.create_BinaryOp(_24_op, _11_left, _14_right, _6_format);
              }
            }
          after_match1: ;
            if (Defs.__default.IsComplexArithmetic(_0_op)) {
              RAST._IExpr _out24;
              _out24 = (this).FromInt(r, _3_resType, env);
              r = _out24;
            }
          }
        }
      }
    after_match0: ;
      Std.Wrappers._IOption<DAST._IType> _25_collectionBase;
      _25_collectionBase = Defs.__default.CollectionBaseType(_3_resType);
      if (((_7_becomesLeftCallsRight) && ((_25_collectionBase).is_Some)) && (Defs.__default.IsNewtype((_3_resType).RemoveSynonyms()))) {
        RAST._IExpr _out25;
        Defs._IOwnership _out26;
        (this).GenExprConvertTo(r, Defs.Ownership.create_OwnershipOwned(), (_25_collectionBase).dtor_value, _3_resType, env, expectedOwnership, out _out25, out _out26);
        r = _out25;
        resultingOwnership = _out26;
      } else {
        RAST._IExpr _out27;
        Defs._IOwnership _out28;
        (this).FromOwned(r, expectedOwnership, out _out27, out _out28);
        r = _out27;
        resultingOwnership = _out28;
      }
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_13_recIdentsL, _16_recIdentsR);
      return ;
    }
    public RAST._IExpr UnwrapNewtype(RAST._IExpr expr, Defs._IOwnership exprOwnership, DAST._IType fromTpe)
    {
      RAST._IExpr r = RAST.Expr.Default();
      r = expr;
      if (!((((fromTpe).dtor_resolved).dtor_kind).dtor_erase)) {
        r = (r).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0"));
        if (object.Equals(exprOwnership, Defs.Ownership.create_OwnershipBorrowed())) {
          r = RAST.__default.Borrow(r);
        }
      }
      return r;
    }
    public RAST._IExpr WrapWithNewtype(RAST._IExpr expr, Defs._IOwnership exprOwnership, DAST._IType toTpe)
    {
      RAST._IExpr r = RAST.Expr.Default();
      r = expr;
      DAST._IResolvedTypeBase _0_toKind;
      _0_toKind = ((toTpe).dtor_resolved).dtor_kind;
      if (!((_0_toKind).dtor_erase)) {
        RAST._IExpr _1_fullPath;
        RAST._IExpr _out0;
        _out0 = (this).GenPathExpr(((toTpe).dtor_resolved).dtor_path, true);
        _1_fullPath = _out0;
        if (object.Equals(exprOwnership, Defs.Ownership.create_OwnershipOwned())) {
          r = (_1_fullPath).Apply1(r);
        } else {
          r = ((_1_fullPath).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_from_ref"))).Apply1(r);
        }
      }
      return r;
    }
    public void GenExprConvertTo(RAST._IExpr expr, Defs._IOwnership exprOwnership, DAST._IType fromTpeWithSynonyms, DAST._IType toTpeWithSynonyms, Defs._IEnvironment env, Defs._IOwnership expectedOwnership, out RAST._IExpr r, out Defs._IOwnership resultingOwnership)
    {
      r = RAST.Expr.Default();
      resultingOwnership = Defs.Ownership.Default();
      DAST._IType _0_fromTpe;
      _0_fromTpe = (fromTpeWithSynonyms).RemoveSynonyms();
      DAST._IType _1_toTpe;
      _1_toTpe = (toTpeWithSynonyms).RemoveSynonyms();
      RAST._IExpr _out0;
      Defs._IOwnership _out1;
      (this).GenExprConvertToWithoutSynonyms(expr, exprOwnership, _0_fromTpe, _1_toTpe, env, expectedOwnership, out _out0, out _out1);
      r = _out0;
      resultingOwnership = _out1;
    }
    public void GenExprConvertToWithoutSynonyms(RAST._IExpr expr, Defs._IOwnership exprOwnership, DAST._IType fromTpe, DAST._IType toTpe, Defs._IEnvironment env, Defs._IOwnership expectedOwnership, out RAST._IExpr r, out Defs._IOwnership resultingOwnership)
    {
      r = RAST.Expr.Default();
      resultingOwnership = Defs.Ownership.Default();
      r = expr;
      if (object.Equals(fromTpe, toTpe)) {
        RAST._IExpr _out0;
        Defs._IOwnership _out1;
        (this).FromOwnership(r, exprOwnership, expectedOwnership, out _out0, out _out1);
        r = _out0;
        resultingOwnership = _out1;
        return ;
      }
      if (Defs.__default.NeedsUnwrappingConversion(fromTpe)) {
        RAST._IExpr _out2;
        _out2 = (this).UnwrapNewtype(r, exprOwnership, fromTpe);
        r = _out2;
        RAST._IExpr _out3;
        Defs._IOwnership _out4;
        (this).GenExprConvertToWithoutSynonyms(r, exprOwnership, (((fromTpe).dtor_resolved).dtor_kind).dtor_baseType, toTpe, env, expectedOwnership, out _out3, out _out4);
        r = _out3;
        resultingOwnership = _out4;
        return ;
      }
      if (Defs.__default.NeedsUnwrappingConversion(toTpe)) {
        DAST._IResolvedTypeBase _0_toKind;
        _0_toKind = ((toTpe).dtor_resolved).dtor_kind;
        RAST._IExpr _out5;
        Defs._IOwnership _out6;
        (this).GenExprConvertToWithoutSynonyms(r, exprOwnership, fromTpe, (_0_toKind).dtor_baseType, env, expectedOwnership, out _out5, out _out6);
        r = _out5;
        resultingOwnership = _out6;
        RAST._IExpr _out7;
        _out7 = (this).WrapWithNewtype(r, resultingOwnership, toTpe);
        r = _out7;
        RAST._IExpr _out8;
        Defs._IOwnership _out9;
        (this).FromOwnership(r, resultingOwnership, expectedOwnership, out _out8, out _out9);
        r = _out8;
        resultingOwnership = _out9;
        return ;
      }
      Std.Wrappers._IOption<RAST._IType> _1_unwrappedFromType;
      _1_unwrappedFromType = Defs.__default.GetUnwrappedBoundedRustType(fromTpe);
      Std.Wrappers._IOption<RAST._IType> _2_unwrappedToType;
      _2_unwrappedToType = Defs.__default.GetUnwrappedBoundedRustType(toTpe);
      if ((_2_unwrappedToType).is_Some) {
        RAST._IType _3_boundedToType;
        _3_boundedToType = (_2_unwrappedToType).dtor_value;
        if ((_1_unwrappedFromType).is_Some) {
          RAST._IExpr _out10;
          _out10 = (this).UnwrapNewtype(r, exprOwnership, fromTpe);
          r = _out10;
          Defs._IOwnership _4_inOwnership;
          _4_inOwnership = exprOwnership;
          if (!object.Equals((_1_unwrappedFromType).dtor_value, (_2_unwrappedToType).dtor_value)) {
            RAST._IType _5_asType;
            _5_asType = _3_boundedToType;
            if (object.Equals(_4_inOwnership, Defs.Ownership.create_OwnershipBorrowed())) {
              RAST._IExpr _source0 = r;
              {
                if (_source0.is_UnaryOp) {
                  Dafny.ISequence<Dafny.Rune> op10 = _source0.dtor_op1;
                  if (object.Equals(op10, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("&"))) {
                    RAST._IExpr _6_underlying = _source0.dtor_underlying;
                    r = _6_underlying;
                    goto after_match0;
                  }
                }
              }
              {
                r = (r).Clone();
              }
            after_match0: ;
            }
            r = RAST.Expr.create_TypeAscription(r, _5_asType);
            _4_inOwnership = Defs.Ownership.create_OwnershipOwned();
          }
          RAST._IExpr _out11;
          _out11 = (this).WrapWithNewtype(r, Defs.Ownership.create_OwnershipOwned(), toTpe);
          r = _out11;
          RAST._IExpr _out12;
          Defs._IOwnership _out13;
          (this).FromOwnership(r, _4_inOwnership, expectedOwnership, out _out12, out _out13);
          r = _out12;
          resultingOwnership = _out13;
          return ;
        }
        if ((fromTpe).IsPrimitiveInt()) {
          if (object.Equals(exprOwnership, Defs.Ownership.create_OwnershipBorrowed())) {
            r = (r).Clone();
          }
          r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("truncate!"))).AsExpr()).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(r, RAST.Expr.create_ExprFromType(_3_boundedToType)));
          RAST._IExpr _out14;
          _out14 = (this).WrapWithNewtype(r, Defs.Ownership.create_OwnershipOwned(), toTpe);
          r = _out14;
          RAST._IExpr _out15;
          Defs._IOwnership _out16;
          (this).FromOwned(r, expectedOwnership, out _out15, out _out16);
          r = _out15;
          resultingOwnership = _out16;
          return ;
        }
        if (object.Equals(fromTpe, DAST.Type.create_Primitive(DAST.Primitive.create_Char()))) {
          r = RAST.Expr.create_TypeAscription((r).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")), _3_boundedToType);
          RAST._IExpr _out17;
          _out17 = (this).WrapWithNewtype(r, Defs.Ownership.create_OwnershipOwned(), toTpe);
          r = _out17;
          RAST._IExpr _out18;
          Defs._IOwnership _out19;
          (this).FromOwned(r, expectedOwnership, out _out18, out _out19);
          r = _out18;
          resultingOwnership = _out19;
          return ;
        }
        RAST._IType _7_fromTpeRust;
        RAST._IType _out20;
        _out20 = (this).GenType(fromTpe, Defs.GenTypeContext.@default());
        _7_fromTpeRust = _out20;
        RAST._IExpr _out21;
        _out21 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("No conversion available from "), (_7_fromTpeRust)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" to ")), (_3_boundedToType)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), (this).InitEmptyExpr());
        r = _out21;
        RAST._IExpr _out22;
        Defs._IOwnership _out23;
        (this).FromOwned(r, expectedOwnership, out _out22, out _out23);
        r = _out22;
        resultingOwnership = _out23;
        return ;
      }
      if ((_1_unwrappedFromType).is_Some) {
        if (!((((fromTpe).dtor_resolved).dtor_kind).dtor_erase)) {
          r = (r).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0"));
        }
        if (object.Equals(toTpe, DAST.Type.create_Primitive(DAST.Primitive.create_Char()))) {
          if (object.Equals(exprOwnership, Defs.Ownership.create_OwnershipBorrowed())) {
            RAST._IExpr _source1 = r;
            {
              if (_source1.is_UnaryOp) {
                Dafny.ISequence<Dafny.Rune> op11 = _source1.dtor_op1;
                if (object.Equals(op11, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("&"))) {
                  RAST._IExpr _8_underlying = _source1.dtor_underlying;
                  r = _8_underlying;
                  goto after_match1;
                }
              }
            }
            {
              r = (r).Clone();
            }
          after_match1: ;
          }
          if (((this).charType).is_UTF16) {
            r = RAST.Expr.create_TypeAscription(r, RAST.Type.create_U16());
          } else if (object.Equals(((_1_unwrappedFromType).dtor_value).Expand(), RAST.Type.create_U8())) {
            r = RAST.Expr.create_TypeAscription(r, (this).DafnyCharUnderlying);
          } else {
            r = (((((((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("primitive"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("char"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("from_u32"))).Apply1(RAST.Expr.create_TypeAscription(r, RAST.Type.create_U32()))).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unwrap"))).Apply0();
          }
          RAST._IExpr _out24;
          Defs._IOwnership _out25;
          (this).FromOwned((((RAST.__default.dafny__runtime).MSel((this).DafnyChar)).AsExpr()).Apply1(r), expectedOwnership, out _out24, out _out25);
          r = _out24;
          resultingOwnership = _out25;
          return ;
        }
        if ((toTpe).IsPrimitiveInt()) {
          RAST._IExpr _out26;
          Defs._IOwnership _out27;
          (this).FromOwnership(r, exprOwnership, Defs.Ownership.create_OwnershipOwned(), out _out26, out _out27);
          r = _out26;
          resultingOwnership = _out27;
          r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("int!"))).AsExpr()).Apply1(r);
          RAST._IExpr _out28;
          Defs._IOwnership _out29;
          (this).FromOwned(r, expectedOwnership, out _out28, out _out29);
          r = _out28;
          resultingOwnership = _out29;
          return ;
        }
        RAST._IType _9_toTpeRust;
        RAST._IType _out30;
        _out30 = (this).GenType(toTpe, Defs.GenTypeContext.@default());
        _9_toTpeRust = _out30;
        RAST._IExpr _out31;
        _out31 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("No conversion available from "), ((_1_unwrappedFromType).dtor_value)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" to ")), (_9_toTpeRust)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), (this).InitEmptyExpr());
        r = _out31;
        RAST._IExpr _out32;
        Defs._IOwnership _out33;
        (this).FromOwned(r, expectedOwnership, out _out32, out _out33);
        r = _out32;
        resultingOwnership = _out33;
        return ;
      }
      _System._ITuple2<DAST._IType, DAST._IType> _source2 = _System.Tuple2<DAST._IType, DAST._IType>.create(fromTpe, toTpe);
      {
        DAST._IType _00 = _source2.dtor__0;
        if (_00.is_Primitive) {
          DAST._IPrimitive _h70 = _00.dtor_Primitive_a0;
          if (_h70.is_Int) {
            DAST._IType _10 = _source2.dtor__1;
            if (_10.is_Primitive) {
              DAST._IPrimitive _h71 = _10.dtor_Primitive_a0;
              if (_h71.is_Real) {
                {
                  r = Dafny.Helpers.Id<Func<RAST._IExpr, RAST._IExpr>>((this).rcNew)(((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("BigRational"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("from_integer"))).Apply1(r));
                  RAST._IExpr _out34;
                  Defs._IOwnership _out35;
                  (this).FromOwned(r, expectedOwnership, out _out34, out _out35);
                  r = _out34;
                  resultingOwnership = _out35;
                }
                goto after_match2;
              }
            }
          }
        }
      }
      {
        DAST._IType _01 = _source2.dtor__0;
        if (_01.is_Primitive) {
          DAST._IPrimitive _h72 = _01.dtor_Primitive_a0;
          if (_h72.is_Real) {
            DAST._IType _11 = _source2.dtor__1;
            if (_11.is_Primitive) {
              DAST._IPrimitive _h73 = _11.dtor_Primitive_a0;
              if (_h73.is_Int) {
                {
                  r = (((RAST.__default.dafny__runtime).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("dafny_rational_to_int"))).Apply1(r);
                  RAST._IExpr _out36;
                  Defs._IOwnership _out37;
                  (this).FromOwned(r, expectedOwnership, out _out36, out _out37);
                  r = _out36;
                  resultingOwnership = _out37;
                }
                goto after_match2;
              }
            }
          }
        }
      }
      {
        DAST._IType _02 = _source2.dtor__0;
        if (_02.is_Primitive) {
          DAST._IPrimitive _h74 = _02.dtor_Primitive_a0;
          if (_h74.is_Int) {
            DAST._IType _12 = _source2.dtor__1;
            if (_12.is_Primitive) {
              DAST._IPrimitive _h75 = _12.dtor_Primitive_a0;
              if (_h75.is_Char) {
                {
                  RAST._IType _10_rhsType;
                  RAST._IType _out38;
                  _out38 = (this).GenType(toTpe, Defs.GenTypeContext.@default());
                  _10_rhsType = _out38;
                  RAST._IType _11_uType;
                  if (((this).charType).is_UTF32) {
                    _11_uType = RAST.Type.create_U32();
                  } else {
                    _11_uType = RAST.Type.create_U16();
                  }
                  if (!object.Equals(exprOwnership, Defs.Ownership.create_OwnershipOwned())) {
                    r = (r).Clone();
                  }
                  r = ((((RAST.Expr.create_TraitCast(_11_uType, ((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("NumCast"))).AsType())).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("from"))).Apply1(r)).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unwrap"))).Apply0();
                  if (((this).charType).is_UTF32) {
                    r = ((((RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("char"))).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("from_u32"))).Apply1(r)).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unwrap"))).Apply0();
                  }
                  r = (((RAST.__default.dafny__runtime).MSel((this).DafnyChar)).AsExpr()).Apply1(r);
                  RAST._IExpr _out39;
                  Defs._IOwnership _out40;
                  (this).FromOwned(r, expectedOwnership, out _out39, out _out40);
                  r = _out39;
                  resultingOwnership = _out40;
                }
                goto after_match2;
              }
            }
          }
        }
      }
      {
        DAST._IType _03 = _source2.dtor__0;
        if (_03.is_Primitive) {
          DAST._IPrimitive _h76 = _03.dtor_Primitive_a0;
          if (_h76.is_Char) {
            DAST._IType _13 = _source2.dtor__1;
            if (_13.is_Primitive) {
              DAST._IPrimitive _h77 = _13.dtor_Primitive_a0;
              if (_h77.is_Int) {
                {
                  RAST._IType _12_rhsType;
                  RAST._IType _out41;
                  _out41 = (this).GenType(fromTpe, Defs.GenTypeContext.@default());
                  _12_rhsType = _out41;
                  r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("int!"))).AsExpr()).Apply1((r).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("0")));
                  RAST._IExpr _out42;
                  Defs._IOwnership _out43;
                  (this).FromOwned(r, expectedOwnership, out _out42, out _out43);
                  r = _out42;
                  resultingOwnership = _out43;
                }
                goto after_match2;
              }
            }
          }
        }
      }
      {
        {
          RAST._IExpr _out44;
          Defs._IOwnership _out45;
          (this).GenExprConvertOther(expr, exprOwnership, fromTpe, toTpe, env, expectedOwnership, out _out44, out _out45);
          r = _out44;
          resultingOwnership = _out45;
        }
      }
    after_match2: ;
    }
    public bool IsBuiltinCollection(DAST._IType typ) {
      return ((((typ).is_Seq) || ((typ).is_Set)) || ((typ).is_Map)) || ((typ).is_Multiset);
    }
    public DAST._IType GetBuiltinCollectionElement(DAST._IType typ) {
      if ((typ).is_Map) {
        return (typ).dtor_value;
      } else {
        return (typ).dtor_element;
      }
    }
    public bool SameTypesButDifferentTypeParameters(DAST._IType fromType, RAST._IType fromTpe, DAST._IType toType, RAST._IType toTpe)
    {
      return (((((((fromTpe).is_TypeApp) && ((toTpe).is_TypeApp)) && (object.Equals((fromTpe).dtor_baseName, (toTpe).dtor_baseName))) && ((fromType).is_UserDefined)) && ((toType).is_UserDefined)) && ((this).IsSameResolvedTypeAnyArgs((fromType).dtor_resolved, (toType).dtor_resolved))) && ((((new BigInteger((((fromType).dtor_resolved).dtor_typeArgs).Count)) == (new BigInteger((((toType).dtor_resolved).dtor_typeArgs).Count))) && ((new BigInteger((((toType).dtor_resolved).dtor_typeArgs).Count)) == (new BigInteger(((fromTpe).dtor_arguments).Count)))) && ((new BigInteger(((fromTpe).dtor_arguments).Count)) == (new BigInteger(((toTpe).dtor_arguments).Count))));
    }
    public Std.Wrappers._IResult<Dafny.ISequence<__T>, __E> SeqResultToResultSeq<__T, __E>(Dafny.ISequence<Std.Wrappers._IResult<__T, __E>> xs) {
      if ((new BigInteger((xs).Count)).Sign == 0) {
        return Std.Wrappers.Result<Dafny.ISequence<__T>, __E>.create_Success(Dafny.Sequence<__T>.FromElements());
      } else {
        Std.Wrappers._IResult<__T, __E> _0_valueOrErrorMyj563y__0 = (xs).Select(BigInteger.Zero);
        if ((_0_valueOrErrorMyj563y__0).IsFailure()) {
          return (_0_valueOrErrorMyj563y__0).PropagateFailure<Dafny.ISequence<__T>>();
        } else {
          __T _1_head = (_0_valueOrErrorMyj563y__0).Extract();
          Std.Wrappers._IResult<Dafny.ISequence<__T>, __E> _2_valueOrErrorMyj563y__1 = (this).SeqResultToResultSeq<__T, __E>((xs).Drop(BigInteger.One));
          if ((_2_valueOrErrorMyj563y__1).IsFailure()) {
            return (_2_valueOrErrorMyj563y__1).PropagateFailure<Dafny.ISequence<__T>>();
          } else {
            Dafny.ISequence<__T> _3_tail = (_2_valueOrErrorMyj563y__1).Extract();
            return Std.Wrappers.Result<Dafny.ISequence<__T>, __E>.create_Success(Dafny.Sequence<__T>.Concat(Dafny.Sequence<__T>.FromElements(_1_head), _3_tail));
          }
        }
      }
    }
    public Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>> UpcastConversionLambda(DAST._IType fromType, RAST._IType fromTpe, DAST._IType toType, RAST._IType toTpe, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr> typeParams)
    {
      var _pat_let_tv0 = fromType;
      var _pat_let_tv1 = fromTpe;
      var _pat_let_tv2 = toType;
      var _pat_let_tv3 = toTpe;
      var _pat_let_tv4 = typeParams;
      if (object.Equals(fromTpe, toTpe)) {
        return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Success(((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("upcast_id"))).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(fromTpe))).Apply0());
      } else if ((toTpe).IsBox()) {
        RAST._IType _0_toTpeUnderlying = (toTpe).BoxUnderlying();
        if (!((_0_toTpeUnderlying).is_DynType)) {
          return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Failure(_System.Tuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>.create(fromType, fromTpe, toType, toTpe, typeParams));
        } else if ((fromTpe).IsBox()) {
          RAST._IType _1_fromTpeUnderlying = (fromTpe).BoxUnderlying();
          if (!((_1_fromTpeUnderlying).is_DynType)) {
            return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Failure(_System.Tuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>.create(fromType, fromTpe, toType, toTpe, typeParams));
          } else {
            return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Success(((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("upcast_box_box"))).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(_1_fromTpeUnderlying, _0_toTpeUnderlying))).Apply0());
          }
        } else {
          return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Success(((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("upcast_box"))).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(fromTpe, _0_toTpeUnderlying))).Apply0());
        }
      } else if (((fromTpe).IsObjectOrPointer()) && ((toTpe).IsObjectOrPointer())) {
        RAST._IType _2_toTpeUnderlying = (toTpe).ObjectOrPointerUnderlying();
        if (!((_2_toTpeUnderlying).is_DynType)) {
          return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Failure(_System.Tuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>.create(fromType, fromTpe, toType, toTpe, typeParams));
        } else {
          RAST._IType _3_fromTpeUnderlying = (fromTpe).ObjectOrPointerUnderlying();
          return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Success(((((RAST.__default.dafny__runtime).MSel((this).upcast)).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(_3_fromTpeUnderlying, _2_toTpeUnderlying))).Apply0());
        }
      } else if ((typeParams).Contains(_System.Tuple2<RAST._IType, RAST._IType>.create(fromTpe, toTpe))) {
        return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Success(Dafny.Map<_System._ITuple2<RAST._IType, RAST._IType>, RAST._IExpr>.Select(typeParams,_System.Tuple2<RAST._IType, RAST._IType>.create(fromTpe, toTpe)));
      } else if (((fromTpe).IsRc()) && ((toTpe).IsRc())) {
        Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>> _4_valueOrErrorMyj563y__0 = (this).UpcastConversionLambda(fromType, (fromTpe).RcUnderlying(), toType, (toTpe).RcUnderlying(), typeParams);
        if ((_4_valueOrErrorMyj563y__0).IsFailure()) {
          return (_4_valueOrErrorMyj563y__0).PropagateFailure<RAST._IExpr>();
        } else {
          RAST._IExpr _5_lambda = (_4_valueOrErrorMyj563y__0).Extract();
          if ((fromType).is_Arrow) {
            return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Success(_5_lambda);
          } else {
            return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Success((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rc_coerce"))).AsExpr()).Apply1(_5_lambda));
          }
        }
      } else if ((this).SameTypesButDifferentTypeParameters(fromType, fromTpe, toType, toTpe)) {
        Dafny.ISequence<BigInteger> _6_indices = ((((fromType).is_UserDefined) && ((((fromType).dtor_resolved).dtor_kind).is_Datatype)) ? (Std.Collections.Seq.__default.Filter<BigInteger>(Dafny.Helpers.Id<Func<RAST._IType, DAST._IType, Func<BigInteger, bool>>>((_7_fromTpe, _8_fromType) => ((System.Func<BigInteger, bool>)((_9_i) => {
          return ((((_9_i).Sign != -1) && ((_9_i) < (new BigInteger(((_7_fromTpe).dtor_arguments).Count)))) ? (!(((_9_i).Sign != -1) && ((_9_i) < (new BigInteger(((((_8_fromType).dtor_resolved).dtor_kind).dtor_info).Count)))) || (!(((((((_8_fromType).dtor_resolved).dtor_kind).dtor_info).Select(_9_i)).dtor_variance).is_Nonvariant))) : (false));
        })))(fromTpe, fromType), ((System.Func<Dafny.ISequence<BigInteger>>) (() => {
          BigInteger dim18 = new BigInteger(((fromTpe).dtor_arguments).Count);
          var arr18 = new BigInteger[Dafny.Helpers.ToIntChecked(dim18, "array size exceeds memory limit")];
          for (int i18 = 0; i18 < dim18; i18++) {
            var _10_i = (BigInteger) i18;
            arr18[(int)(_10_i)] = _10_i;
          }
          return Dafny.Sequence<BigInteger>.FromArray(arr18);
        }))())) : (((System.Func<Dafny.ISequence<BigInteger>>) (() => {
          BigInteger dim19 = new BigInteger(((fromTpe).dtor_arguments).Count);
          var arr19 = new BigInteger[Dafny.Helpers.ToIntChecked(dim19, "array size exceeds memory limit")];
          for (int i19 = 0; i19 < dim19; i19++) {
            var _11_i = (BigInteger) i19;
            arr19[(int)(_11_i)] = _11_i;
          }
          return Dafny.Sequence<BigInteger>.FromArray(arr19);
        }))()));
        Std.Wrappers._IResult<Dafny.ISequence<RAST._IExpr>, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>> _12_valueOrErrorMyj563y__1 = (this).SeqResultToResultSeq<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>(((System.Func<Dafny.ISequence<Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>>>) (() => {
          BigInteger dim20 = new BigInteger((_6_indices).Count);
          var arr20 = new Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>[Dafny.Helpers.ToIntChecked(dim20, "array size exceeds memory limit")];
          for (int i20 = 0; i20 < dim20; i20++) {
            var _13_j = (BigInteger) i20;
            arr20[(int)(_13_j)] = Dafny.Helpers.Let<BigInteger, Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>>((_6_indices).Select(_13_j), _pat_let74_0 => Dafny.Helpers.Let<BigInteger, Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>>(_pat_let74_0, _14_i => (this).UpcastConversionLambda((((_pat_let_tv0).dtor_resolved).dtor_typeArgs).Select(_14_i), ((_pat_let_tv1).dtor_arguments).Select(_14_i), (((_pat_let_tv2).dtor_resolved).dtor_typeArgs).Select(_14_i), ((_pat_let_tv3).dtor_arguments).Select(_14_i), _pat_let_tv4)));
          }
          return Dafny.Sequence<Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>>.FromArray(arr20);
        }))());
        if ((_12_valueOrErrorMyj563y__1).IsFailure()) {
          return (_12_valueOrErrorMyj563y__1).PropagateFailure<RAST._IExpr>();
        } else {
          Dafny.ISequence<RAST._IExpr> _15_lambdas = (_12_valueOrErrorMyj563y__1).Extract();
          return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Success((((RAST.Expr.create_ExprFromType((fromTpe).dtor_baseName)).ApplyType(((System.Func<Dafny.ISequence<RAST._IType>>) (() => {
  BigInteger dim21 = new BigInteger(((fromTpe).dtor_arguments).Count);
  var arr21 = new RAST._IType[Dafny.Helpers.ToIntChecked(dim21, "array size exceeds memory limit")];
  for (int i21 = 0; i21 < dim21; i21++) {
    var _16_i = (BigInteger) i21;
    arr21[(int)(_16_i)] = ((fromTpe).dtor_arguments).Select(_16_i);
  }
  return Dafny.Sequence<RAST._IType>.FromArray(arr21);
}))())).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("coerce"))).Apply(_15_lambdas));
        }
      } else if (((((fromTpe).IsBuiltinCollection()) && ((toTpe).IsBuiltinCollection())) && ((this).IsBuiltinCollection(fromType))) && ((this).IsBuiltinCollection(toType))) {
        RAST._IType _17_newFromTpe = (fromTpe).GetBuiltinCollectionElement();
        RAST._IType _18_newToTpe = (toTpe).GetBuiltinCollectionElement();
        DAST._IType _19_newFromType = (this).GetBuiltinCollectionElement(fromType);
        DAST._IType _20_newToType = (this).GetBuiltinCollectionElement(toType);
        Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>> _21_valueOrErrorMyj563y__2 = (this).UpcastConversionLambda(_19_newFromType, _17_newFromTpe, _20_newToType, _18_newToTpe, typeParams);
        if ((_21_valueOrErrorMyj563y__2).IsFailure()) {
          return (_21_valueOrErrorMyj563y__2).PropagateFailure<RAST._IExpr>();
        } else {
          RAST._IExpr _22_coerceArg = (_21_valueOrErrorMyj563y__2).Extract();
          RAST._IPath _23_collectionType = (RAST.__default.dafny__runtime).MSel(((((fromTpe).Expand()).dtor_baseName).dtor_path).dtor_name);
          RAST._IExpr _24_baseType = (((((((fromTpe).Expand()).dtor_baseName).dtor_path).dtor_name).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Map"))) ? (((_23_collectionType).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements((((fromTpe).Expand()).dtor_arguments).Select(BigInteger.Zero), _17_newFromTpe))) : (((_23_collectionType).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(_17_newFromTpe))));
          return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Success(((_24_baseType).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("coerce"))).Apply1(_22_coerceArg));
        }
      } else if ((((((((((fromTpe).is_DynType) && (((fromTpe).dtor_underlying).is_FnType)) && ((toTpe).is_DynType)) && (((toTpe).dtor_underlying).is_FnType)) && ((((fromTpe).dtor_underlying).dtor_arguments).Equals(((toTpe).dtor_underlying).dtor_arguments))) && ((fromType).is_Arrow)) && ((toType).is_Arrow)) && ((new BigInteger((((fromTpe).dtor_underlying).dtor_arguments).Count)) == (BigInteger.One))) && (((((fromTpe).dtor_underlying).dtor_arguments).Select(BigInteger.Zero)).is_Borrowed)) {
        Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>> _25_valueOrErrorMyj563y__3 = (this).UpcastConversionLambda((fromType).dtor_result, ((fromTpe).dtor_underlying).dtor_returnType, (toType).dtor_result, ((toTpe).dtor_underlying).dtor_returnType, typeParams);
        if ((_25_valueOrErrorMyj563y__3).IsFailure()) {
          return (_25_valueOrErrorMyj563y__3).PropagateFailure<RAST._IExpr>();
        } else {
          RAST._IExpr _26_lambda = (_25_valueOrErrorMyj563y__3).Extract();
          return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Success(((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("fn1_coerce"))).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(((((fromTpe).dtor_underlying).dtor_arguments).Select(BigInteger.Zero)).dtor_underlying, ((fromTpe).dtor_underlying).dtor_returnType, ((toTpe).dtor_underlying).dtor_returnType))).Apply1(_26_lambda));
        }
      } else {
        return Std.Wrappers.Result<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>>.create_Failure(_System.Tuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>.create(fromType, fromTpe, toType, toTpe, typeParams));
      }
    }
    public bool IsDowncastConversion(RAST._IType fromTpe, RAST._IType toTpe)
    {
      if (((fromTpe).IsObjectOrPointer()) && ((toTpe).IsObjectOrPointer())) {
        return (((fromTpe).ObjectOrPointerUnderlying()).is_DynType) && (!(((toTpe).ObjectOrPointerUnderlying()).is_DynType));
      } else {
        return false;
      }
    }
    public RAST._IExpr BorrowedToOwned(RAST._IExpr expr, Defs._IEnvironment env)
    {
      RAST._IExpr _source0 = expr;
      {
        if (_source0.is_UnaryOp) {
          Dafny.ISequence<Dafny.Rune> op10 = _source0.dtor_op1;
          if (object.Equals(op10, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("&"))) {
            RAST._IExpr _0_underlying = _source0.dtor_underlying;
            if (((_0_underlying).is_Identifier) && ((env).CanReadWithoutClone((_0_underlying).dtor_name))) {
              return _0_underlying;
            } else {
              return (_0_underlying).Clone();
            }
          }
        }
      }
      {
        return (expr).Clone();
      }
    }
    public void GenExprConvertOther(RAST._IExpr expr, Defs._IOwnership exprOwnership, DAST._IType fromTyp, DAST._IType toTyp, Defs._IEnvironment env, Defs._IOwnership expectedOwnership, out RAST._IExpr r, out Defs._IOwnership resultingOwnership)
    {
      r = RAST.Expr.Default();
      resultingOwnership = Defs.Ownership.Default();
      r = expr;
      resultingOwnership = exprOwnership;
      RAST._IType _0_fromTpeGen;
      RAST._IType _out0;
      _out0 = (this).GenType(fromTyp, Defs.GenTypeContext.@default());
      _0_fromTpeGen = _out0;
      RAST._IType _1_toTpeGen;
      RAST._IType _out1;
      _out1 = (this).GenType(toTyp, Defs.GenTypeContext.@default());
      _1_toTpeGen = _out1;
      bool _2_isDatatype;
      _2_isDatatype = (toTyp).IsDatatype();
      bool _3_isGeneralTrait;
      _3_isGeneralTrait = (!(_2_isDatatype)) && ((toTyp).IsGeneralTrait());
      if ((_2_isDatatype) || (_3_isGeneralTrait)) {
        bool _4_isDowncast;
        _4_isDowncast = (toTyp).Extends(fromTyp);
        if (_4_isDowncast) {
          DAST._IType _5_underlyingType;
          if (_2_isDatatype) {
            _5_underlyingType = (toTyp).GetDatatypeType();
          } else {
            _5_underlyingType = (toTyp).GetGeneralTraitType();
          }
          RAST._IType _6_toTpeRaw;
          RAST._IType _out2;
          _out2 = (this).GenType(_5_underlyingType, Defs.GenTypeContext.@default());
          _6_toTpeRaw = _out2;
          Std.Wrappers._IOption<RAST._IExpr> _7_toTpeRawDowncastOpt;
          _7_toTpeRawDowncastOpt = (_6_toTpeRaw).ToDowncastExpr();
          if ((_7_toTpeRawDowncastOpt).is_Some) {
            RAST._IExpr _8_newExpr;
            _8_newExpr = expr;
            if ((exprOwnership).is_OwnershipOwned) {
              RAST._IExpr _source0 = _8_newExpr;
              {
                if (_source0.is_Call) {
                  RAST._IExpr obj0 = _source0.dtor_obj;
                  if (obj0.is_Select) {
                    RAST._IExpr obj1 = obj0.dtor_obj;
                    if (obj1.is_Identifier) {
                      Dafny.ISequence<Dafny.Rune> _9_name = obj1.dtor_name;
                      Dafny.ISequence<Dafny.Rune> name0 = obj0.dtor_name;
                      if (object.Equals(name0, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("clone"))) {
                        Dafny.ISequence<RAST._IExpr> _10_arguments = _source0.dtor_arguments;
                        if ((new BigInteger((_10_arguments).Count)).Sign == 0) {
                          _8_newExpr = RAST.Expr.create_Identifier(_9_name);
                          if (!((env).IsBorrowed(_9_name))) {
                            _8_newExpr = RAST.__default.Borrow(_8_newExpr);
                          }
                        } else {
                          RAST._IExpr _out3;
                          Defs._IOwnership _out4;
                          (this).FromOwnership(_8_newExpr, Defs.Ownership.create_OwnershipOwned(), Defs.Ownership.create_OwnershipBorrowed(), out _out3, out _out4);
                          _8_newExpr = _out3;
                          resultingOwnership = _out4;
                        }
                        goto after_match0;
                      }
                    }
                  }
                }
              }
              {
                {
                  RAST._IExpr _out5;
                  Defs._IOwnership _out6;
                  (this).FromOwnership(_8_newExpr, Defs.Ownership.create_OwnershipOwned(), Defs.Ownership.create_OwnershipBorrowed(), out _out5, out _out6);
                  _8_newExpr = _out5;
                  resultingOwnership = _out6;
                }
              }
            after_match0: ;
            }
            _8_newExpr = (this).FromGeneralBorrowToSelfBorrow(_8_newExpr, Defs.Ownership.create_OwnershipBorrowed(), env);
            if (_2_isDatatype) {
              _8_newExpr = ((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("AnyRef"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_any_ref"))).Apply1(_8_newExpr);
            }
            r = (((_7_toTpeRawDowncastOpt).dtor_value).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_as"))).Apply1(_8_newExpr);
            RAST._IExpr _out7;
            Defs._IOwnership _out8;
            (this).FromOwnership(r, Defs.Ownership.create_OwnershipOwned(), expectedOwnership, out _out7, out _out8);
            r = _out7;
            resultingOwnership = _out8;
            return ;
          } else {
            RAST._IExpr _out9;
            _out9 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Could not convert "), (_6_toTpeRaw)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" to a Downcast trait")), (this).InitEmptyExpr());
            r = _out9;
            RAST._IExpr _out10;
            Defs._IOwnership _out11;
            (this).FromOwned(r, expectedOwnership, out _out10, out _out11);
            r = _out10;
            resultingOwnership = _out11;
            return ;
          }
        }
      }
      Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>> _11_upcastConverter;
      _11_upcastConverter = (this).UpcastConversionLambda(fromTyp, _0_fromTpeGen, toTyp, _1_toTpeGen, Dafny.Map<_System._ITuple2<RAST._IType, RAST._IType>, RAST._IExpr>.FromElements());
      if ((_11_upcastConverter).is_Success) {
        RAST._IExpr _12_conversionLambda;
        _12_conversionLambda = (_11_upcastConverter).dtor_value;
        if (object.Equals(resultingOwnership, Defs.Ownership.create_OwnershipBorrowed())) {
          if (((fromTyp).IsGeneralTrait()) && (object.Equals(r, RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self"))))) {
            RAST._IType _13_traitType;
            RAST._IType _out12;
            _out12 = (this).GenType(fromTyp, Defs.GenTypeContext.ForTraitParents());
            _13_traitType = _out12;
            Std.Wrappers._IOption<RAST._IExpr> _14_traitExpr;
            _14_traitExpr = (_13_traitType).ToExpr();
            if ((_14_traitExpr).is_None) {
              RAST._IExpr _out13;
              _out13 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Could not convert "), (_13_traitType)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" to an expression")), (this).InitEmptyExpr());
              r = _out13;
            } else {
              r = (((_14_traitExpr).dtor_value).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_clone"))).Apply1(r);
            }
          } else {
            r = (this).BorrowedToOwned(r, env);
          }
          resultingOwnership = Defs.Ownership.create_OwnershipOwned();
        }
        r = (_12_conversionLambda).Apply1(r);
        RAST._IExpr _out14;
        Defs._IOwnership _out15;
        (this).FromOwnership(r, resultingOwnership, expectedOwnership, out _out14, out _out15);
        r = _out14;
        resultingOwnership = _out15;
      } else if ((this).IsDowncastConversion(_0_fromTpeGen, _1_toTpeGen)) {
        _1_toTpeGen = (_1_toTpeGen).ObjectOrPointerUnderlying();
        if (object.Equals(resultingOwnership, Defs.Ownership.create_OwnershipBorrowed())) {
          r = (this).BorrowedToOwned(r, env);
          resultingOwnership = Defs.Ownership.create_OwnershipOwned();
        }
        r = (((RAST.__default.dafny__runtime).MSel((this).downcast)).AsExpr()).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(r, RAST.Expr.create_ExprFromType(_1_toTpeGen)));
        RAST._IExpr _out16;
        Defs._IOwnership _out17;
        (this).FromOwnership(r, Defs.Ownership.create_OwnershipOwned(), expectedOwnership, out _out16, out _out17);
        r = _out16;
        resultingOwnership = _out17;
      } else {
        Std.Wrappers._IResult<RAST._IExpr, _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>>> _let_tmp_rhs0 = _11_upcastConverter;
        _System._ITuple5<DAST._IType, RAST._IType, DAST._IType, RAST._IType, Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr>> _let_tmp_rhs1 = _let_tmp_rhs0.dtor_error;
        DAST._IType _15_fromType = _let_tmp_rhs1.dtor__0;
        RAST._IType _16_fromTpeGen = _let_tmp_rhs1.dtor__1;
        DAST._IType _17_toType = _let_tmp_rhs1.dtor__2;
        RAST._IType _18_toTpeGen = _let_tmp_rhs1.dtor__3;
        Dafny.IMap<_System._ITuple2<RAST._IType, RAST._IType>,RAST._IExpr> _19_m = _let_tmp_rhs1.dtor__4;
        RAST._IExpr _out18;
        _out18 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("<i>Coercion from "), (_16_fromTpeGen)._ToString(Defs.__default.IND)), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" to ")), (_18_toTpeGen)._ToString(Defs.__default.IND)), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("</i> not yet implemented")), r);
        r = _out18;
        RAST._IExpr _out19;
        Defs._IOwnership _out20;
        (this).FromOwned(r, expectedOwnership, out _out19, out _out20);
        r = _out19;
        resultingOwnership = _out20;
      }
    }
    public void GenExprConvert(DAST._IExpression e, Defs._ISelfInfo selfIdent, Defs._IEnvironment env, Defs._IOwnership expectedOwnership, out RAST._IExpr r, out Defs._IOwnership resultingOwnership, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> readIdents)
    {
      r = RAST.Expr.Default();
      resultingOwnership = Defs.Ownership.Default();
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      DAST._IExpression _let_tmp_rhs0 = e;
      DAST._IExpression _0_expr = _let_tmp_rhs0.dtor_value;
      DAST._IType _1_fromTpe = _let_tmp_rhs0.dtor_from;
      DAST._IType _2_toTpe = _let_tmp_rhs0.dtor_typ;
      Defs._IOwnership _3_argumentOwnership;
      _3_argumentOwnership = expectedOwnership;
      if (object.Equals(_3_argumentOwnership, Defs.Ownership.create_OwnershipAutoBorrowed())) {
        _3_argumentOwnership = Defs.Ownership.create_OwnershipBorrowed();
      }
      RAST._IExpr _4_recursiveGen;
      Defs._IOwnership _5_recOwned;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _6_recIdents;
      RAST._IExpr _out0;
      Defs._IOwnership _out1;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out2;
      (this).GenExpr(_0_expr, selfIdent, env, _3_argumentOwnership, out _out0, out _out1, out _out2);
      _4_recursiveGen = _out0;
      _5_recOwned = _out1;
      _6_recIdents = _out2;
      r = _4_recursiveGen;
      readIdents = _6_recIdents;
      RAST._IExpr _out3;
      Defs._IOwnership _out4;
      (this).GenExprConvertTo(r, _5_recOwned, _1_fromTpe, _2_toTpe, env, expectedOwnership, out _out3, out _out4);
      r = _out3;
      resultingOwnership = _out4;
      return ;
    }
    public void GenIdent(Dafny.ISequence<Dafny.Rune> rName, Defs._ISelfInfo selfIdent, Defs._IEnvironment env, Defs._IOwnership expectedOwnership, out RAST._IExpr r, out Defs._IOwnership resultingOwnership, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> readIdents)
    {
      r = RAST.Expr.Default();
      resultingOwnership = Defs.Ownership.Default();
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      r = RAST.Expr.create_Identifier(rName);
      Std.Wrappers._IOption<RAST._IType> _0_tpe;
      _0_tpe = (env).GetType(rName);
      Std.Wrappers._IOption<RAST._IType> _1_placeboOpt;
      if ((_0_tpe).is_Some) {
        _1_placeboOpt = ((_0_tpe).dtor_value).ExtractMaybePlacebo();
      } else {
        _1_placeboOpt = Std.Wrappers.Option<RAST._IType>.create_None();
      }
      bool _2_currentlyBorrowed;
      _2_currentlyBorrowed = (env).IsBorrowed(rName);
      bool _3_noNeedOfClone;
      _3_noNeedOfClone = (env).CanReadWithoutClone(rName);
      bool _4_isSelf;
      _4_isSelf = (((selfIdent).is_ThisTyped) && ((selfIdent).IsSelf())) && (((selfIdent).dtor_rSelfName).Equals(rName));
      if ((_1_placeboOpt).is_Some) {
        r = ((r).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("read"))).Apply0();
        _2_currentlyBorrowed = false;
        _3_noNeedOfClone = true;
        _0_tpe = Std.Wrappers.Option<RAST._IType>.create_Some((_1_placeboOpt).dtor_value);
      }
      if (object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipAutoBorrowed())) {
        if (_2_currentlyBorrowed) {
          resultingOwnership = Defs.Ownership.create_OwnershipBorrowed();
        } else {
          resultingOwnership = Defs.Ownership.create_OwnershipOwned();
        }
      } else if (object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipBorrowedMut())) {
        if ((rName).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self"))) {
          resultingOwnership = Defs.Ownership.create_OwnershipBorrowedMut();
        } else {
          if (((_0_tpe).is_Some) && (((_0_tpe).dtor_value).IsObjectOrPointer())) {
            r = ((this).modify__macro).Apply1(r);
          } else {
            r = RAST.__default.BorrowMut(r);
          }
        }
        resultingOwnership = Defs.Ownership.create_OwnershipBorrowedMut();
      } else if (object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipOwned())) {
        bool _5_needsObjectFromRef;
        _5_needsObjectFromRef = (_4_isSelf) && ((selfIdent).IsClassOrObjectTrait());
        bool _6_needsRcWrapping;
        _6_needsRcWrapping = (_4_isSelf) && ((selfIdent).IsRcWrappedDatatype());
        if (_5_needsObjectFromRef) {
          r = (((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Object"))).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(RAST.Type.create_TIdentifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_"))))).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("from_ref"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(r));
        } else if (_6_needsRcWrapping) {
          r = Dafny.Helpers.Id<Func<RAST._IExpr, RAST._IExpr>>((this).rcNew)((r).Clone());
        } else {
          if (!(_3_noNeedOfClone)) {
            bool _7_needUnderscoreClone;
            _7_needUnderscoreClone = (_4_isSelf) && ((selfIdent).IsGeneralTrait());
            if (_7_needUnderscoreClone) {
              RAST._IType _8_traitType;
              RAST._IType _out0;
              _out0 = (this).GenType((selfIdent).dtor_dafnyType, Defs.GenTypeContext.ForTraitParents());
              _8_traitType = _out0;
              Std.Wrappers._IOption<RAST._IExpr> _9_traitExpr;
              _9_traitExpr = (_8_traitType).ToExpr();
              if ((_9_traitExpr).is_None) {
                RAST._IExpr _out1;
                _out1 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Could not convert "), (_8_traitType)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" to an expression")), (this).InitEmptyExpr());
                r = _out1;
              } else {
                r = (((_9_traitExpr).dtor_value).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_clone"))).Apply1(r);
              }
            } else {
              r = (r).Clone();
            }
          }
        }
        resultingOwnership = Defs.Ownership.create_OwnershipOwned();
      } else if (_2_currentlyBorrowed) {
        bool _10_needsRcWrapping;
        _10_needsRcWrapping = (_4_isSelf) && ((selfIdent).IsRcWrappedDatatype());
        if (_10_needsRcWrapping) {
          r = RAST.__default.Borrow(Dafny.Helpers.Id<Func<RAST._IExpr, RAST._IExpr>>((this).rcNew)((r).Clone()));
        }
        resultingOwnership = Defs.Ownership.create_OwnershipBorrowed();
      } else {
        bool _11_selfIsGeneralTrait;
        _11_selfIsGeneralTrait = (_4_isSelf) && (((System.Func<bool>)(() => {
          DAST._IType _source0 = (selfIdent).dtor_dafnyType;
          {
            if (_source0.is_UserDefined) {
              DAST._IResolvedType resolved0 = _source0.dtor_resolved;
              DAST._IResolvedTypeBase _12_base = resolved0.dtor_kind;
              Dafny.ISequence<DAST._IAttribute> _13_attributes = resolved0.dtor_attributes;
              return ((_12_base).is_Trait) && (((_12_base).dtor_traitType).is_GeneralTrait);
            }
          }
          {
            return false;
          }
        }))());
        if (!(rName).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self"))) {
          if (((_0_tpe).is_Some) && (((_0_tpe).dtor_value).IsPointer())) {
            r = ((this).read__macro).Apply1(r);
          } else {
            r = RAST.__default.Borrow(r);
          }
        }
        resultingOwnership = Defs.Ownership.create_OwnershipBorrowed();
      }
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(rName);
      return ;
    }
    public bool HasExternAttributeRenamingModule(Dafny.ISequence<DAST._IAttribute> attributes) {
      return Dafny.Helpers.Id<Func<Dafny.ISequence<DAST._IAttribute>, bool>>((_0_attributes) => Dafny.Helpers.Quantifier<DAST._IAttribute>((_0_attributes).UniqueElements, false, (((_exists_var_0) => {
        DAST._IAttribute _1_attribute = (DAST._IAttribute)_exists_var_0;
        return ((_0_attributes).Contains(_1_attribute)) && ((((_1_attribute).dtor_name).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("extern"))) && ((new BigInteger(((_1_attribute).dtor_args).Count)) == (new BigInteger(2))));
      }))))(attributes);
    }
    public void GenArgs(Defs._ISelfInfo selfIdent, DAST._ICallName name, Dafny.ISequence<DAST._IType> typeArgs, Dafny.ISequence<DAST._IExpression> @args, Defs._IEnvironment env, out Dafny.ISequence<RAST._IExpr> argExprs, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> readIdents, out Dafny.ISequence<RAST._IType> typeExprs, out Std.Wrappers._IOption<DAST._IResolvedType> fullNameQualifier)
    {
      argExprs = Dafny.Sequence<RAST._IExpr>.Empty;
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      typeExprs = Dafny.Sequence<RAST._IType>.Empty;
      fullNameQualifier = Std.Wrappers.Option<DAST._IResolvedType>.Default();
      argExprs = Dafny.Sequence<RAST._IExpr>.FromElements();
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
      Dafny.ISequence<DAST._IFormal> _0_borrowSignature = Dafny.Sequence<DAST._IFormal>.Empty;
      if ((name).is_CallName) {
        if ((((name).dtor_receiverArg).is_Some) && ((name).dtor_receiverAsArgument)) {
          _0_borrowSignature = Dafny.Sequence<DAST._IFormal>.Concat(Dafny.Sequence<DAST._IFormal>.FromElements(((name).dtor_receiverArg).dtor_value), ((name).dtor_signature).dtor_inheritedParams);
        } else {
          _0_borrowSignature = ((name).dtor_signature).dtor_inheritedParams;
        }
      } else {
        _0_borrowSignature = Dafny.Sequence<DAST._IFormal>.FromElements();
      }
      BigInteger _hi0 = new BigInteger((@args).Count);
      for (BigInteger _1_i = BigInteger.Zero; _1_i < _hi0; _1_i++) {
        Defs._IOwnership _2_argOwnership;
        _2_argOwnership = Defs.Ownership.create_OwnershipBorrowed();
        if ((_1_i) < (new BigInteger((_0_borrowSignature).Count))) {
          RAST._IType _3_tpe;
          RAST._IType _out0;
          _out0 = (this).GenType(((_0_borrowSignature).Select(_1_i)).dtor_typ, Defs.GenTypeContext.@default());
          _3_tpe = _out0;
          if ((_3_tpe).CanReadWithoutClone()) {
            _2_argOwnership = Defs.Ownership.create_OwnershipOwned();
          }
        }
        RAST._IExpr _4_argExpr;
        Defs._IOwnership _5___v72;
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _6_argIdents;
        RAST._IExpr _out1;
        Defs._IOwnership _out2;
        Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out3;
        (this).GenExpr((@args).Select(_1_i), selfIdent, env, _2_argOwnership, out _out1, out _out2, out _out3);
        _4_argExpr = _out1;
        _5___v72 = _out2;
        _6_argIdents = _out3;
        argExprs = Dafny.Sequence<RAST._IExpr>.Concat(argExprs, Dafny.Sequence<RAST._IExpr>.FromElements(_4_argExpr));
        readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _6_argIdents);
      }
      typeExprs = Dafny.Sequence<RAST._IType>.FromElements();
      BigInteger _hi1 = new BigInteger((typeArgs).Count);
      for (BigInteger _7_typeI = BigInteger.Zero; _7_typeI < _hi1; _7_typeI++) {
        RAST._IType _8_typeExpr;
        RAST._IType _out4;
        _out4 = (this).GenType((typeArgs).Select(_7_typeI), Defs.GenTypeContext.@default());
        _8_typeExpr = _out4;
        typeExprs = Dafny.Sequence<RAST._IType>.Concat(typeExprs, Dafny.Sequence<RAST._IType>.FromElements(_8_typeExpr));
      }
      DAST._ICallName _source0 = name;
      {
        if (_source0.is_CallName) {
          Dafny.ISequence<Dafny.Rune> _9_nameIdent = _source0.dtor_name;
          Std.Wrappers._IOption<DAST._IType> onType0 = _source0.dtor_onType;
          if (onType0.is_Some) {
            DAST._IType value0 = onType0.dtor_value;
            if (value0.is_UserDefined) {
              DAST._IResolvedType _10_resolvedType = value0.dtor_resolved;
              if (((((_10_resolvedType).dtor_kind).is_Trait) || ((Defs.__default.builtin__trait__preferred__methods).Contains((_9_nameIdent)))) || (Dafny.Helpers.Id<Func<DAST._IResolvedType, Dafny.ISequence<Dafny.Rune>, bool>>((_11_resolvedType, _12_nameIdent) => Dafny.Helpers.Quantifier<Dafny.ISequence<Dafny.Rune>>(Dafny.Helpers.SingleValue<Dafny.ISequence<Dafny.Rune>>(_12_nameIdent), true, (((_forall_var_0) => {
                Dafny.ISequence<Dafny.Rune> _13_m = (Dafny.ISequence<Dafny.Rune>)_forall_var_0;
                return !(((_11_resolvedType).dtor_properMethods).Contains(_13_m)) || (!object.Equals(_13_m, _12_nameIdent));
              }))))(_10_resolvedType, _9_nameIdent))) {
                fullNameQualifier = Std.Wrappers.Option<DAST._IResolvedType>.create_Some(Std.Wrappers.Option<DAST._IResolvedType>.GetOr(Defs.__default.TraitTypeContainingMethod(_10_resolvedType, (_9_nameIdent)), _10_resolvedType));
              } else {
                fullNameQualifier = Std.Wrappers.Option<DAST._IResolvedType>.create_None();
              }
              goto after_match0;
            }
          }
        }
      }
      {
        fullNameQualifier = Std.Wrappers.Option<DAST._IResolvedType>.create_None();
      }
    after_match0: ;
      if ((((((fullNameQualifier).is_Some) && ((selfIdent).is_ThisTyped)) && (((selfIdent).dtor_dafnyType).is_UserDefined)) && ((this).IsSameResolvedType(((selfIdent).dtor_dafnyType).dtor_resolved, (fullNameQualifier).dtor_value))) && (!((this).HasExternAttributeRenamingModule(((fullNameQualifier).dtor_value).dtor_attributes)))) {
        fullNameQualifier = Std.Wrappers.Option<DAST._IResolvedType>.create_None();
      }
    }
    public Dafny.ISequence<Dafny.Rune> GetMethodName(DAST._IExpression @on, DAST._ICallName name)
    {
      DAST._ICallName _source0 = name;
      {
        if (_source0.is_CallName) {
          Dafny.ISequence<Dafny.Rune> _0_ident = _source0.dtor_name;
          if ((@on).is_ExternCompanion) {
            return (_0_ident);
          } else {
            return Defs.__default.escapeName(_0_ident);
          }
        }
      }
      {
        bool disjunctiveMatch0 = false;
        if (_source0.is_MapBuilderAdd) {
          disjunctiveMatch0 = true;
        }
        if (_source0.is_SetBuilderAdd) {
          disjunctiveMatch0 = true;
        }
        if (disjunctiveMatch0) {
          return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("add");
        }
      }
      {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("build");
      }
    }
    public RAST._IExpr LambdaWrapRc(RAST._IExpr rInput)
    {
      RAST._IExpr r = RAST.Expr.Default();
      Dafny.ISequence<RAST._IType> _0_typeShapeArgs;
      _0_typeShapeArgs = Dafny.Sequence<RAST._IType>.FromElements();
      BigInteger _hi0 = new BigInteger(((rInput).dtor_params).Count);
      for (BigInteger _1_i = BigInteger.Zero; _1_i < _hi0; _1_i++) {
        RAST._IType _2_typeShapeArg;
        if (((((rInput).dtor_params).Select(_1_i)).dtor_tpe).is_Borrowed) {
          _2_typeShapeArg = RAST.Type.create_Borrowed(RAST.Type.create_TIdentifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_")));
        } else {
          _2_typeShapeArg = RAST.Type.create_TIdentifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_"));
        }
        _0_typeShapeArgs = Dafny.Sequence<RAST._IType>.Concat(_0_typeShapeArgs, Dafny.Sequence<RAST._IType>.FromElements(_2_typeShapeArg));
      }
      RAST._IType _3_resultShape;
      if (((rInput).dtor_retType).is_Some) {
        _3_resultShape = ((rInput).dtor_retType).dtor_value;
      } else {
        _3_resultShape = RAST.Type.create_TIdentifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_"));
      }
      RAST._IType _4_typeShape;
      _4_typeShape = RAST.Type.create_DynType(RAST.Type.create_FnType(_0_typeShapeArgs, _3_resultShape));
      if (((this).syncType).is_Sync) {
        _4_typeShape = RAST.Type.create_IntersectionType(_4_typeShape, (this).SyncSendType);
      }
      r = RAST.Expr.create_TypeAscription(Dafny.Helpers.Id<Func<RAST._IExpr, RAST._IExpr>>((this).rcNew)(rInput), Dafny.Helpers.Id<Func<RAST._IType, RAST._IType>>((this).rc)(_4_typeShape));
      return r;
    }
    public void GenExpr(DAST._IExpression e, Defs._ISelfInfo selfIdent, Defs._IEnvironment env, Defs._IOwnership expectedOwnership, out RAST._IExpr r, out Defs._IOwnership resultingOwnership, out Dafny.ISet<Dafny.ISequence<Dafny.Rune>> readIdents)
    {
      r = RAST.Expr.Default();
      resultingOwnership = Defs.Ownership.Default();
      readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
      DAST._IExpression _source0 = e;
      {
        if (_source0.is_Literal) {
          RAST._IExpr _out0;
          Defs._IOwnership _out1;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out2;
          (this).GenExprLiteral(e, selfIdent, env, expectedOwnership, out _out0, out _out1, out _out2);
          r = _out0;
          resultingOwnership = _out1;
          readIdents = _out2;
          goto after_match0;
        }
      }
      {
        if (_source0.is_Ident) {
          Dafny.ISequence<Dafny.Rune> _0_name = _source0.dtor_name;
          {
            RAST._IExpr _out3;
            Defs._IOwnership _out4;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out5;
            (this).GenIdent(Defs.__default.escapeVar(_0_name), selfIdent, env, expectedOwnership, out _out3, out _out4, out _out5);
            r = _out3;
            resultingOwnership = _out4;
            readIdents = _out5;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_ExternCompanion) {
          Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _1_path = _source0.dtor_ExternCompanion_a0;
          {
            RAST._IExpr _out6;
            _out6 = (this).GenPathExpr(_1_path, false);
            r = _out6;
            if (object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipBorrowed())) {
              resultingOwnership = Defs.Ownership.create_OwnershipBorrowed();
            } else if (object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipOwned())) {
              resultingOwnership = Defs.Ownership.create_OwnershipOwned();
            } else {
              RAST._IExpr _out7;
              Defs._IOwnership _out8;
              (this).FromOwned(r, expectedOwnership, out _out7, out _out8);
              r = _out7;
              resultingOwnership = _out8;
            }
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Companion) {
          Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _2_path = _source0.dtor_Companion_a0;
          Dafny.ISequence<DAST._IType> _3_typeArgs = _source0.dtor_typeArgs;
          bool _4_isTrait = _source0.dtor_isTrait;
          {
            RAST._IExpr _out9;
            _out9 = (this).GenPathExpr(_2_path, true);
            r = _out9;
            if ((new BigInteger((_3_typeArgs).Count)).Sign == 1) {
              Dafny.ISequence<RAST._IType> _5_typeExprs;
              _5_typeExprs = Dafny.Sequence<RAST._IType>.FromElements();
              BigInteger _hi0 = new BigInteger((_3_typeArgs).Count);
              for (BigInteger _6_i = BigInteger.Zero; _6_i < _hi0; _6_i++) {
                RAST._IType _7_typeExpr;
                RAST._IType _out10;
                _out10 = (this).GenType((_3_typeArgs).Select(_6_i), Defs.GenTypeContext.@default());
                _7_typeExpr = _out10;
                _5_typeExprs = Dafny.Sequence<RAST._IType>.Concat(_5_typeExprs, Dafny.Sequence<RAST._IType>.FromElements(_7_typeExpr));
              }
              r = (r).ApplyType(_5_typeExprs);
            }
            if (_4_isTrait) {
              Dafny.ISequence<RAST._IType> _8_traitTypeArgs;
              Dafny.ISequence<RAST._IType> _out11;
              _out11 = (this).GenTypeArgs(_3_typeArgs, Defs.GenTypeContext.@default());
              _8_traitTypeArgs = _out11;
              RAST._IType _9_traitTpe;
              RAST._IType _out12;
              _out12 = (this).GenPathType(_2_path);
              _9_traitTpe = _out12;
              r = RAST.Expr.create_ExprFromType(RAST.__default.RawType(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("<"), (RAST.Type.create_DynType((_9_traitTpe).Apply(_8_traitTypeArgs)))._ToString(RAST.__default.IND)), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(">"))));
            }
            if (object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipBorrowed())) {
              resultingOwnership = Defs.Ownership.create_OwnershipBorrowed();
            } else if (object.Equals(expectedOwnership, Defs.Ownership.create_OwnershipOwned())) {
              resultingOwnership = Defs.Ownership.create_OwnershipOwned();
            } else {
              RAST._IExpr _out13;
              Defs._IOwnership _out14;
              (this).FromOwned(r, expectedOwnership, out _out13, out _out14);
              r = _out13;
              resultingOwnership = _out14;
            }
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_InitializationValue) {
          DAST._IType _10_typ = _source0.dtor_typ;
          {
            RAST._IType _11_typExpr;
            RAST._IType _out15;
            _out15 = (this).GenType(_10_typ, Defs.GenTypeContext.@default());
            _11_typExpr = _out15;
            r = ((RAST.Expr.create_TraitCast(_11_typExpr, RAST.__default.DefaultTrait)).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("default"))).Apply0();
            RAST._IExpr _out16;
            Defs._IOwnership _out17;
            (this).FromOwned(r, expectedOwnership, out _out16, out _out17);
            r = _out16;
            resultingOwnership = _out17;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Tuple) {
          Dafny.ISequence<DAST._IExpression> _12_values = _source0.dtor_Tuple_a0;
          {
            Dafny.ISequence<RAST._IExpr> _13_exprs;
            _13_exprs = Dafny.Sequence<RAST._IExpr>.FromElements();
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            BigInteger _hi1 = new BigInteger((_12_values).Count);
            for (BigInteger _14_i = BigInteger.Zero; _14_i < _hi1; _14_i++) {
              RAST._IExpr _15_recursiveGen;
              Defs._IOwnership _16___v82;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _17_recIdents;
              RAST._IExpr _out18;
              Defs._IOwnership _out19;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out20;
              (this).GenExpr((_12_values).Select(_14_i), selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out18, out _out19, out _out20);
              _15_recursiveGen = _out18;
              _16___v82 = _out19;
              _17_recIdents = _out20;
              _13_exprs = Dafny.Sequence<RAST._IExpr>.Concat(_13_exprs, Dafny.Sequence<RAST._IExpr>.FromElements(_15_recursiveGen));
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _17_recIdents);
            }
            if ((new BigInteger((_12_values).Count)) <= (RAST.__default.MAX__TUPLE__SIZE)) {
              r = RAST.Expr.create_Tuple(_13_exprs);
            } else {
              r = RAST.__default.SystemTuple(_13_exprs);
            }
            RAST._IExpr _out21;
            Defs._IOwnership _out22;
            (this).FromOwned(r, expectedOwnership, out _out21, out _out22);
            r = _out21;
            resultingOwnership = _out22;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_New) {
          Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _18_path = _source0.dtor_path;
          Dafny.ISequence<DAST._IType> _19_typeArgs = _source0.dtor_typeArgs;
          Dafny.ISequence<DAST._IExpression> _20_args = _source0.dtor_args;
          {
            RAST._IExpr _out23;
            _out23 = (this).GenPathExpr(_18_path, true);
            r = _out23;
            if ((new BigInteger((_19_typeArgs).Count)).Sign == 1) {
              Dafny.ISequence<RAST._IType> _21_typeExprs;
              _21_typeExprs = Dafny.Sequence<RAST._IType>.FromElements();
              BigInteger _hi2 = new BigInteger((_19_typeArgs).Count);
              for (BigInteger _22_i = BigInteger.Zero; _22_i < _hi2; _22_i++) {
                RAST._IType _23_typeExpr;
                RAST._IType _out24;
                _out24 = (this).GenType((_19_typeArgs).Select(_22_i), Defs.GenTypeContext.@default());
                _23_typeExpr = _out24;
                _21_typeExprs = Dafny.Sequence<RAST._IType>.Concat(_21_typeExprs, Dafny.Sequence<RAST._IType>.FromElements(_23_typeExpr));
              }
              r = (r).ApplyType(_21_typeExprs);
            }
            r = (r).FSel((this).allocate__fn);
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            Dafny.ISequence<RAST._IExpr> _24_arguments;
            _24_arguments = Dafny.Sequence<RAST._IExpr>.FromElements();
            BigInteger _hi3 = new BigInteger((_20_args).Count);
            for (BigInteger _25_i = BigInteger.Zero; _25_i < _hi3; _25_i++) {
              RAST._IExpr _26_recursiveGen;
              Defs._IOwnership _27___v83;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _28_recIdents;
              RAST._IExpr _out25;
              Defs._IOwnership _out26;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out27;
              (this).GenExpr((_20_args).Select(_25_i), selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out25, out _out26, out _out27);
              _26_recursiveGen = _out25;
              _27___v83 = _out26;
              _28_recIdents = _out27;
              _24_arguments = Dafny.Sequence<RAST._IExpr>.Concat(_24_arguments, Dafny.Sequence<RAST._IExpr>.FromElements(_26_recursiveGen));
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _28_recIdents);
            }
            r = (r).Apply(_24_arguments);
            RAST._IExpr _out28;
            Defs._IOwnership _out29;
            (this).FromOwned(r, expectedOwnership, out _out28, out _out29);
            r = _out28;
            resultingOwnership = _out29;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_NewUninitArray) {
          Dafny.ISequence<DAST._IExpression> _29_dims = _source0.dtor_dims;
          DAST._IType _30_typ = _source0.dtor_typ;
          {
            if ((new BigInteger(16)) < (new BigInteger((_29_dims).Count))) {
              RAST._IExpr _out30;
              _out30 = (this).Error(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Unsupported: Creation of arrays of more than 16 dimensions"), (this).InitEmptyExpr());
              r = _out30;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            } else {
              r = (this).InitEmptyExpr();
              RAST._IType _31_typeGen;
              RAST._IType _out31;
              _out31 = (this).GenType(_30_typ, Defs.GenTypeContext.@default());
              _31_typeGen = _out31;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
              Dafny.ISequence<RAST._IExpr> _32_dimExprs;
              _32_dimExprs = Dafny.Sequence<RAST._IExpr>.FromElements();
              BigInteger _hi4 = new BigInteger((_29_dims).Count);
              for (BigInteger _33_i = BigInteger.Zero; _33_i < _hi4; _33_i++) {
                RAST._IExpr _34_recursiveGen;
                Defs._IOwnership _35___v84;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _36_recIdents;
                RAST._IExpr _out32;
                Defs._IOwnership _out33;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out34;
                (this).GenExpr((_29_dims).Select(_33_i), selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out32, out _out33, out _out34);
                _34_recursiveGen = _out32;
                _35___v84 = _out33;
                _36_recIdents = _out34;
                _32_dimExprs = Dafny.Sequence<RAST._IExpr>.Concat(_32_dimExprs, Dafny.Sequence<RAST._IExpr>.FromElements(RAST.__default.IntoUsize(_34_recursiveGen)));
                readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _36_recIdents);
              }
              if ((new BigInteger((_29_dims).Count)) > (BigInteger.One)) {
                Dafny.ISequence<Dafny.Rune> _37_class__name;
                _37_class__name = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Array"), Std.Strings.__default.OfNat(new BigInteger((_29_dims).Count)));
                r = (((((RAST.__default.dafny__runtime).MSel(_37_class__name)).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(_31_typeGen))).FSel((this).placebos__usize)).Apply(_32_dimExprs);
              } else {
                r = (((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("array"))).AsExpr()).FSel((this).placebos__usize)).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(_31_typeGen))).Apply(_32_dimExprs);
              }
            }
            RAST._IExpr _out35;
            Defs._IOwnership _out36;
            (this).FromOwned(r, expectedOwnership, out _out35, out _out36);
            r = _out35;
            resultingOwnership = _out36;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_ArrayIndexToInt) {
          DAST._IExpression _38_underlying = _source0.dtor_value;
          {
            RAST._IExpr _39_recursiveGen;
            Defs._IOwnership _40___v85;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _41_recIdents;
            RAST._IExpr _out37;
            Defs._IOwnership _out38;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out39;
            (this).GenExpr(_38_underlying, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out37, out _out38, out _out39);
            _39_recursiveGen = _out37;
            _40___v85 = _out38;
            _41_recIdents = _out39;
            r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("int!"))).AsExpr()).Apply1(_39_recursiveGen);
            readIdents = _41_recIdents;
            RAST._IExpr _out40;
            Defs._IOwnership _out41;
            (this).FromOwned(r, expectedOwnership, out _out40, out _out41);
            r = _out40;
            resultingOwnership = _out41;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_FinalizeNewArray) {
          DAST._IExpression _42_underlying = _source0.dtor_value;
          DAST._IType _43_typ = _source0.dtor_typ;
          {
            RAST._IType _44_tpe;
            RAST._IType _out42;
            _out42 = (this).GenType(_43_typ, Defs.GenTypeContext.@default());
            _44_tpe = _out42;
            RAST._IExpr _45_recursiveGen;
            Defs._IOwnership _46___v86;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _47_recIdents;
            RAST._IExpr _out43;
            Defs._IOwnership _out44;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out45;
            (this).GenExpr(_42_underlying, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out43, out _out44, out _out45);
            _45_recursiveGen = _out43;
            _46___v86 = _out44;
            _47_recIdents = _out45;
            readIdents = _47_recIdents;
            if ((_44_tpe).IsObjectOrPointer()) {
              RAST._IType _48_t;
              _48_t = (_44_tpe).ObjectOrPointerUnderlying();
              if ((_48_t).is_Array) {
                r = ((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("array"))).AsExpr()).FSel((this).array__construct)).Apply1(_45_recursiveGen);
              } else if ((_48_t).IsMultiArray()) {
                Dafny.ISequence<Dafny.Rune> _49_c;
                _49_c = (_48_t).MultiArrayClass();
                r = ((((RAST.__default.dafny__runtime).MSel(_49_c)).AsExpr()).FSel((this).array__construct)).Apply1(_45_recursiveGen);
              } else {
                RAST._IExpr _out46;
                _out46 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Finalize New Array with a pointer or object type to something that is not an array or a multi array: "), (_44_tpe)._ToString(Defs.__default.IND)), (this).InitEmptyExpr());
                r = _out46;
              }
            } else {
              RAST._IExpr _out47;
              _out47 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Finalize New Array with a type that is not a pointer or an object: "), (_44_tpe)._ToString(Defs.__default.IND)), (this).InitEmptyExpr());
              r = _out47;
            }
            RAST._IExpr _out48;
            Defs._IOwnership _out49;
            (this).FromOwned(r, expectedOwnership, out _out48, out _out49);
            r = _out48;
            resultingOwnership = _out49;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_DatatypeValue) {
          DAST._IResolvedType _50_datatypeType = _source0.dtor_datatypeType;
          Dafny.ISequence<DAST._IType> _51_typeArgs = _source0.dtor_typeArgs;
          Dafny.ISequence<Dafny.Rune> _52_variant = _source0.dtor_variant;
          bool _53_isCo = _source0.dtor_isCo;
          Dafny.ISequence<_System._ITuple2<Dafny.ISequence<Dafny.Rune>, DAST._IExpression>> _54_values = _source0.dtor_contents;
          {
            RAST._IExpr _out50;
            _out50 = (this).GenPathExpr((_50_datatypeType).dtor_path, true);
            r = _out50;
            Dafny.ISequence<RAST._IType> _55_genTypeArgs;
            _55_genTypeArgs = Dafny.Sequence<RAST._IType>.FromElements();
            BigInteger _hi5 = new BigInteger((_51_typeArgs).Count);
            for (BigInteger _56_i = BigInteger.Zero; _56_i < _hi5; _56_i++) {
              RAST._IType _57_typeExpr;
              RAST._IType _out51;
              _out51 = (this).GenType((_51_typeArgs).Select(_56_i), Defs.GenTypeContext.@default());
              _57_typeExpr = _out51;
              _55_genTypeArgs = Dafny.Sequence<RAST._IType>.Concat(_55_genTypeArgs, Dafny.Sequence<RAST._IType>.FromElements(_57_typeExpr));
            }
            r = (r).FSel(Defs.__default.escapeName(_52_variant));
            if ((new BigInteger((_51_typeArgs).Count)).Sign == 1) {
              r = (r).ApplyType(_55_genTypeArgs);
            }
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            Dafny.ISequence<RAST._IAssignIdentifier> _58_assignments;
            _58_assignments = Dafny.Sequence<RAST._IAssignIdentifier>.FromElements();
            BigInteger _hi6 = new BigInteger((_54_values).Count);
            for (BigInteger _59_i = BigInteger.Zero; _59_i < _hi6; _59_i++) {
              _System._ITuple2<Dafny.ISequence<Dafny.Rune>, DAST._IExpression> _let_tmp_rhs0 = (_54_values).Select(_59_i);
              Dafny.ISequence<Dafny.Rune> _60_name = _let_tmp_rhs0.dtor__0;
              DAST._IExpression _61_value = _let_tmp_rhs0.dtor__1;
              if (_53_isCo) {
                RAST._IExpr _62_recursiveGen;
                Defs._IOwnership _63___v87;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _64_recIdents;
                RAST._IExpr _out52;
                Defs._IOwnership _out53;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out54;
                (this).GenExpr(_61_value, selfIdent, Defs.Environment.Empty(), Defs.Ownership.create_OwnershipOwned(), out _out52, out _out53, out _out54);
                _62_recursiveGen = _out52;
                _63___v87 = _out53;
                _64_recIdents = _out54;
                readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _64_recIdents);
                RAST._IExpr _65_allReadCloned;
                _65_allReadCloned = (this).InitEmptyExpr();
                while (!(_64_recIdents).Equals(Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements())) {
                  Dafny.ISequence<Dafny.Rune> _66_next;
                  foreach (Dafny.ISequence<Dafny.Rune> _assign_such_that_0 in (_64_recIdents).Elements) {
                    _66_next = (Dafny.ISequence<Dafny.Rune>)_assign_such_that_0;
                    if ((_64_recIdents).Contains(_66_next)) {
                      goto after__ASSIGN_SUCH_THAT_0;
                    }
                  }
                  throw new System.Exception("assign-such-that search produced no value");
                after__ASSIGN_SUCH_THAT_0: ;
                  _65_allReadCloned = (_65_allReadCloned).Then(RAST.Expr.create_DeclareVar(RAST.DeclareType.create_CONST(), _66_next, Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some((RAST.Expr.create_Identifier(_66_next)).Clone())));
                  _64_recIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Difference(_64_recIdents, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(_66_next));
                }
                RAST._IExpr _67_wasAssigned;
                _67_wasAssigned = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("LazyFieldWrapper"))).AsExpr()).Apply1(((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Lazy"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("new"))).Apply1((((((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("boxed"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Box"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("new"))).Apply1((_65_allReadCloned).Then(RAST.Expr.create_Lambda(Dafny.Sequence<RAST._IFormal>.FromElements(), Std.Wrappers.Option<RAST._IType>.create_None(), _62_recursiveGen)))));
                _58_assignments = Dafny.Sequence<RAST._IAssignIdentifier>.Concat(_58_assignments, Dafny.Sequence<RAST._IAssignIdentifier>.FromElements(RAST.AssignIdentifier.create(Defs.__default.escapeVar(_60_name), _67_wasAssigned)));
              } else {
                RAST._IExpr _68_recursiveGen;
                Defs._IOwnership _69___v88;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _70_recIdents;
                RAST._IExpr _out55;
                Defs._IOwnership _out56;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out57;
                (this).GenExpr(_61_value, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out55, out _out56, out _out57);
                _68_recursiveGen = _out55;
                _69___v88 = _out56;
                _70_recIdents = _out57;
                _58_assignments = Dafny.Sequence<RAST._IAssignIdentifier>.Concat(_58_assignments, Dafny.Sequence<RAST._IAssignIdentifier>.FromElements(RAST.AssignIdentifier.create(Defs.__default.escapeVar(_60_name), _68_recursiveGen)));
                readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _70_recIdents);
              }
            }
            r = RAST.Expr.create_StructBuild(r, _58_assignments);
            if (Defs.__default.IsRcWrapped((_50_datatypeType).dtor_attributes)) {
              r = Dafny.Helpers.Id<Func<RAST._IExpr, RAST._IExpr>>((this).rcNew)(r);
            }
            RAST._IExpr _out58;
            Defs._IOwnership _out59;
            (this).FromOwned(r, expectedOwnership, out _out58, out _out59);
            r = _out58;
            resultingOwnership = _out59;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Convert) {
          {
            RAST._IExpr _out60;
            Defs._IOwnership _out61;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out62;
            (this).GenExprConvert(e, selfIdent, env, expectedOwnership, out _out60, out _out61, out _out62);
            r = _out60;
            resultingOwnership = _out61;
            readIdents = _out62;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SeqConstruct) {
          DAST._IExpression _71_length = _source0.dtor_length;
          DAST._IExpression _72_expr = _source0.dtor_elem;
          {
            RAST._IExpr _73_recursiveGen;
            Defs._IOwnership _74___v92;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _75_recIdents;
            RAST._IExpr _out63;
            Defs._IOwnership _out64;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out65;
            (this).GenExpr(_72_expr, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out63, out _out64, out _out65);
            _73_recursiveGen = _out63;
            _74___v92 = _out64;
            _75_recIdents = _out65;
            RAST._IExpr _76_lengthGen;
            Defs._IOwnership _77___v93;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _78_lengthIdents;
            RAST._IExpr _out66;
            Defs._IOwnership _out67;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out68;
            (this).GenExpr(_71_length, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out66, out _out67, out _out68);
            _76_lengthGen = _out66;
            _77___v93 = _out67;
            _78_lengthIdents = _out68;
            r = RAST.Expr.create_DeclareVar(RAST.DeclareType.create_CONST(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_initializer"), Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some(_73_recursiveGen));
            RAST._IExpr _79_range;
            _79_range = ((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("integer_range"))).AsExpr();
            _79_range = (_79_range).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Zero"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("zero"))).Apply0(), _76_lengthGen));
            _79_range = (_79_range).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("map"));
            RAST._IExpr _80_rangeMap;
            _80_rangeMap = RAST.Expr.create_Lambda(Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.ImplicitlyTyped(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("i"))), Std.Wrappers.Option<RAST._IType>.create_None(), (RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_initializer"))).Apply1(RAST.__default.Borrow(RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("i")))));
            _79_range = (_79_range).Apply1(_80_rangeMap);
            _79_range = (((_79_range).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("collect"))).ApplyType(Dafny.Sequence<RAST._IType>.FromElements((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Sequence"))).AsType()).Apply(Dafny.Sequence<RAST._IType>.FromElements(RAST.Type.create_TIdentifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_"))))))).Apply0();
            r = RAST.Expr.create_Block((r).Then(_79_range));
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_75_recIdents, _78_lengthIdents);
            RAST._IExpr _out69;
            Defs._IOwnership _out70;
            (this).FromOwned(r, expectedOwnership, out _out69, out _out70);
            r = _out69;
            resultingOwnership = _out70;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SeqValue) {
          Dafny.ISequence<DAST._IExpression> _81_exprs = _source0.dtor_elements;
          DAST._IType _82_typ = _source0.dtor_typ;
          {
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            RAST._IType _83_genTpe;
            RAST._IType _out71;
            _out71 = (this).GenType(_82_typ, Defs.GenTypeContext.@default());
            _83_genTpe = _out71;
            BigInteger _84_i;
            _84_i = BigInteger.Zero;
            Dafny.ISequence<RAST._IExpr> _85_args;
            _85_args = Dafny.Sequence<RAST._IExpr>.FromElements();
            while ((_84_i) < (new BigInteger((_81_exprs).Count))) {
              RAST._IExpr _86_recursiveGen;
              Defs._IOwnership _87___v94;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _88_recIdents;
              RAST._IExpr _out72;
              Defs._IOwnership _out73;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out74;
              (this).GenExpr((_81_exprs).Select(_84_i), selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out72, out _out73, out _out74);
              _86_recursiveGen = _out72;
              _87___v94 = _out73;
              _88_recIdents = _out74;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _88_recIdents);
              _85_args = Dafny.Sequence<RAST._IExpr>.Concat(_85_args, Dafny.Sequence<RAST._IExpr>.FromElements(_86_recursiveGen));
              _84_i = (_84_i) + (BigInteger.One);
            }
            r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("seq!"))).AsExpr()).Apply(_85_args);
            if ((new BigInteger((_85_args).Count)).Sign == 0) {
              r = RAST.Expr.create_TypeAscription(r, (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Sequence"))).AsType()).Apply1(_83_genTpe));
            }
            RAST._IExpr _out75;
            Defs._IOwnership _out76;
            (this).FromOwned(r, expectedOwnership, out _out75, out _out76);
            r = _out75;
            resultingOwnership = _out76;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SetValue) {
          Dafny.ISequence<DAST._IExpression> _89_exprs = _source0.dtor_elements;
          {
            Dafny.ISequence<RAST._IExpr> _90_generatedValues;
            _90_generatedValues = Dafny.Sequence<RAST._IExpr>.FromElements();
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            BigInteger _91_i;
            _91_i = BigInteger.Zero;
            while ((_91_i) < (new BigInteger((_89_exprs).Count))) {
              RAST._IExpr _92_recursiveGen;
              Defs._IOwnership _93___v95;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _94_recIdents;
              RAST._IExpr _out77;
              Defs._IOwnership _out78;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out79;
              (this).GenExpr((_89_exprs).Select(_91_i), selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out77, out _out78, out _out79);
              _92_recursiveGen = _out77;
              _93___v95 = _out78;
              _94_recIdents = _out79;
              _90_generatedValues = Dafny.Sequence<RAST._IExpr>.Concat(_90_generatedValues, Dafny.Sequence<RAST._IExpr>.FromElements(_92_recursiveGen));
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _94_recIdents);
              _91_i = (_91_i) + (BigInteger.One);
            }
            r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("set!"))).AsExpr()).Apply(_90_generatedValues);
            RAST._IExpr _out80;
            Defs._IOwnership _out81;
            (this).FromOwned(r, expectedOwnership, out _out80, out _out81);
            r = _out80;
            resultingOwnership = _out81;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MultisetValue) {
          Dafny.ISequence<DAST._IExpression> _95_exprs = _source0.dtor_elements;
          {
            Dafny.ISequence<RAST._IExpr> _96_generatedValues;
            _96_generatedValues = Dafny.Sequence<RAST._IExpr>.FromElements();
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            BigInteger _97_i;
            _97_i = BigInteger.Zero;
            while ((_97_i) < (new BigInteger((_95_exprs).Count))) {
              RAST._IExpr _98_recursiveGen;
              Defs._IOwnership _99___v96;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _100_recIdents;
              RAST._IExpr _out82;
              Defs._IOwnership _out83;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out84;
              (this).GenExpr((_95_exprs).Select(_97_i), selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out82, out _out83, out _out84);
              _98_recursiveGen = _out82;
              _99___v96 = _out83;
              _100_recIdents = _out84;
              _96_generatedValues = Dafny.Sequence<RAST._IExpr>.Concat(_96_generatedValues, Dafny.Sequence<RAST._IExpr>.FromElements(_98_recursiveGen));
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _100_recIdents);
              _97_i = (_97_i) + (BigInteger.One);
            }
            r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("multiset!"))).AsExpr()).Apply(_96_generatedValues);
            RAST._IExpr _out85;
            Defs._IOwnership _out86;
            (this).FromOwned(r, expectedOwnership, out _out85, out _out86);
            r = _out85;
            resultingOwnership = _out86;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_ToMultiset) {
          DAST._IExpression _101_expr = _source0.dtor_ToMultiset_a0;
          {
            RAST._IExpr _102_recursiveGen;
            Defs._IOwnership _103___v97;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _104_recIdents;
            RAST._IExpr _out87;
            Defs._IOwnership _out88;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out89;
            (this).GenExpr(_101_expr, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out87, out _out88, out _out89);
            _102_recursiveGen = _out87;
            _103___v97 = _out88;
            _104_recIdents = _out89;
            r = ((_102_recursiveGen).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_dafny_multiset"))).Apply0();
            readIdents = _104_recIdents;
            RAST._IExpr _out90;
            Defs._IOwnership _out91;
            (this).FromOwned(r, expectedOwnership, out _out90, out _out91);
            r = _out90;
            resultingOwnership = _out91;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MapValue) {
          Dafny.ISequence<_System._ITuple2<DAST._IExpression, DAST._IExpression>> _105_mapElems = _source0.dtor_mapElems;
          DAST._IType _106_rangeType = _source0.dtor_domainType;
          DAST._IType _107_domainType = _source0.dtor_rangeType;
          {
            Dafny.ISequence<_System._ITuple2<RAST._IExpr, RAST._IExpr>> _108_generatedValues;
            _108_generatedValues = Dafny.Sequence<_System._ITuple2<RAST._IExpr, RAST._IExpr>>.FromElements();
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            BigInteger _hi7 = new BigInteger((_105_mapElems).Count);
            for (BigInteger _109_i = BigInteger.Zero; _109_i < _hi7; _109_i++) {
              RAST._IExpr _110_recursiveGenKey;
              Defs._IOwnership _111___v98;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _112_recIdentsKey;
              RAST._IExpr _out92;
              Defs._IOwnership _out93;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out94;
              (this).GenExpr(((_105_mapElems).Select(_109_i)).dtor__0, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out92, out _out93, out _out94);
              _110_recursiveGenKey = _out92;
              _111___v98 = _out93;
              _112_recIdentsKey = _out94;
              RAST._IExpr _113_recursiveGenValue;
              Defs._IOwnership _114___v99;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _115_recIdentsValue;
              RAST._IExpr _out95;
              Defs._IOwnership _out96;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out97;
              (this).GenExpr(((_105_mapElems).Select(_109_i)).dtor__1, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out95, out _out96, out _out97);
              _113_recursiveGenValue = _out95;
              _114___v99 = _out96;
              _115_recIdentsValue = _out97;
              _108_generatedValues = Dafny.Sequence<_System._ITuple2<RAST._IExpr, RAST._IExpr>>.Concat(_108_generatedValues, Dafny.Sequence<_System._ITuple2<RAST._IExpr, RAST._IExpr>>.FromElements(_System.Tuple2<RAST._IExpr, RAST._IExpr>.create(_110_recursiveGenKey, _113_recursiveGenValue)));
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _112_recIdentsKey), _115_recIdentsValue);
            }
            Dafny.ISequence<RAST._IExpr> _116_arguments;
            _116_arguments = Dafny.Sequence<RAST._IExpr>.FromElements();
            BigInteger _hi8 = new BigInteger((_108_generatedValues).Count);
            for (BigInteger _117_i = BigInteger.Zero; _117_i < _hi8; _117_i++) {
              RAST._IExpr _118_genKey;
              _118_genKey = ((_108_generatedValues).Select(_117_i)).dtor__0;
              RAST._IExpr _119_genValue;
              _119_genValue = ((_108_generatedValues).Select(_117_i)).dtor__1;
              _116_arguments = Dafny.Sequence<RAST._IExpr>.Concat(_116_arguments, Dafny.Sequence<RAST._IExpr>.FromElements(RAST.Expr.create_BinaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("=>"), _118_genKey, _119_genValue, DAST.Format.BinaryOpFormat.create_NoFormat())));
            }
            r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("map!"))).AsExpr()).Apply(_116_arguments);
            if ((new BigInteger((_108_generatedValues).Count)).Sign == 0) {
              RAST._IType _120_rangeTpe;
              RAST._IType _out98;
              _out98 = (this).GenType(_106_rangeType, Defs.GenTypeContext.@default());
              _120_rangeTpe = _out98;
              RAST._IType _121_domainTpe;
              RAST._IType _out99;
              _out99 = (this).GenType(_107_domainType, Defs.GenTypeContext.@default());
              _121_domainTpe = _out99;
              r = RAST.Expr.create_TypeAscription(r, (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Map"))).AsType()).Apply(Dafny.Sequence<RAST._IType>.FromElements(_120_rangeTpe, _121_domainTpe)));
            }
            RAST._IExpr _out100;
            Defs._IOwnership _out101;
            (this).FromOwned(r, expectedOwnership, out _out100, out _out101);
            r = _out100;
            resultingOwnership = _out101;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SeqUpdate) {
          DAST._IExpression _122_expr = _source0.dtor_expr;
          DAST._IExpression _123_index = _source0.dtor_indexExpr;
          DAST._IExpression _124_value = _source0.dtor_value;
          DAST._IType _125_collectionType = _source0.dtor_collectionType;
          DAST._IType _126_exprType = _source0.dtor_exprType;
          {
            RAST._IExpr _127_exprR;
            Defs._IOwnership _128___v100;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _129_exprIdents;
            RAST._IExpr _out102;
            Defs._IOwnership _out103;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out104;
            (this).GenExpr(_122_expr, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out102, out _out103, out _out104);
            _127_exprR = _out102;
            _128___v100 = _out103;
            _129_exprIdents = _out104;
            RAST._IExpr _130_indexR;
            Defs._IOwnership _131_indexOwnership;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _132_indexIdents;
            RAST._IExpr _out105;
            Defs._IOwnership _out106;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out107;
            (this).GenExpr(_123_index, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out105, out _out106, out _out107);
            _130_indexR = _out105;
            _131_indexOwnership = _out106;
            _132_indexIdents = _out107;
            RAST._IExpr _133_valueR;
            Defs._IOwnership _134_valueOwnership;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _135_valueIdents;
            RAST._IExpr _out108;
            Defs._IOwnership _out109;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out110;
            (this).GenExpr(_124_value, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out108, out _out109, out _out110);
            _133_valueR = _out108;
            _134_valueOwnership = _out109;
            _135_valueIdents = _out110;
            r = ((_127_exprR).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("update_index"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(_130_indexR, _133_valueR));
            RAST._IExpr _out111;
            Defs._IOwnership _out112;
            (this).GenExprConvertTo(r, Defs.Ownership.create_OwnershipOwned(), _125_collectionType, _126_exprType, env, expectedOwnership, out _out111, out _out112);
            r = _out111;
            resultingOwnership = _out112;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_129_exprIdents, _132_indexIdents), _135_valueIdents);
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MapUpdate) {
          DAST._IExpression _136_expr = _source0.dtor_expr;
          DAST._IExpression _137_index = _source0.dtor_indexExpr;
          DAST._IExpression _138_value = _source0.dtor_value;
          DAST._IType _139_collectionType = _source0.dtor_collectionType;
          DAST._IType _140_exprType = _source0.dtor_exprType;
          {
            RAST._IExpr _141_exprR;
            Defs._IOwnership _142___v101;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _143_exprIdents;
            RAST._IExpr _out113;
            Defs._IOwnership _out114;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out115;
            (this).GenExpr(_136_expr, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out113, out _out114, out _out115);
            _141_exprR = _out113;
            _142___v101 = _out114;
            _143_exprIdents = _out115;
            RAST._IExpr _144_indexR;
            Defs._IOwnership _145_indexOwnership;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _146_indexIdents;
            RAST._IExpr _out116;
            Defs._IOwnership _out117;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out118;
            (this).GenExpr(_137_index, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out116, out _out117, out _out118);
            _144_indexR = _out116;
            _145_indexOwnership = _out117;
            _146_indexIdents = _out118;
            RAST._IExpr _147_valueR;
            Defs._IOwnership _148_valueOwnership;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _149_valueIdents;
            RAST._IExpr _out119;
            Defs._IOwnership _out120;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out121;
            (this).GenExpr(_138_value, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out119, out _out120, out _out121);
            _147_valueR = _out119;
            _148_valueOwnership = _out120;
            _149_valueIdents = _out121;
            r = ((_141_exprR).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("update_index"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(_144_indexR, _147_valueR));
            RAST._IExpr _out122;
            Defs._IOwnership _out123;
            (this).GenExprConvertTo(r, Defs.Ownership.create_OwnershipOwned(), _139_collectionType, _140_exprType, env, expectedOwnership, out _out122, out _out123);
            r = _out122;
            resultingOwnership = _out123;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_143_exprIdents, _146_indexIdents), _149_valueIdents);
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MultisetUpdate) {
          DAST._IExpression _150_expr = _source0.dtor_expr;
          DAST._IExpression _151_index = _source0.dtor_indexExpr;
          DAST._IExpression _152_value = _source0.dtor_value;
          DAST._IType _153_collectionType = _source0.dtor_collectionType;
          DAST._IType _154_exprType = _source0.dtor_exprType;
          {
            RAST._IExpr _155_exprR;
            Defs._IOwnership _156___v102;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _157_exprIdents;
            RAST._IExpr _out124;
            Defs._IOwnership _out125;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out126;
            (this).GenExpr(_150_expr, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out124, out _out125, out _out126);
            _155_exprR = _out124;
            _156___v102 = _out125;
            _157_exprIdents = _out126;
            RAST._IExpr _158_indexR;
            Defs._IOwnership _159___v103;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _160_indexIdents;
            RAST._IExpr _out127;
            Defs._IOwnership _out128;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out129;
            (this).GenExpr(_151_index, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out127, out _out128, out _out129);
            _158_indexR = _out127;
            _159___v103 = _out128;
            _160_indexIdents = _out129;
            RAST._IExpr _161_valueR;
            Defs._IOwnership _162___v104;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _163_valueIdents;
            RAST._IExpr _out130;
            Defs._IOwnership _out131;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out132;
            (this).GenExpr(_152_value, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out130, out _out131, out _out132);
            _161_valueR = _out130;
            _162___v104 = _out131;
            _163_valueIdents = _out132;
            r = ((_155_exprR).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("update_count"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(_158_indexR, _161_valueR));
            RAST._IExpr _out133;
            Defs._IOwnership _out134;
            (this).GenExprConvertTo(r, Defs.Ownership.create_OwnershipOwned(), _153_collectionType, _154_exprType, env, expectedOwnership, out _out133, out _out134);
            r = _out133;
            resultingOwnership = _out134;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_157_exprIdents, _160_indexIdents), _163_valueIdents);
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_This) {
          {
            Defs._ISelfInfo _source1 = selfIdent;
            {
              if (_source1.is_ThisTyped) {
                Dafny.ISequence<Dafny.Rune> _164_id = _source1.dtor_rSelfName;
                DAST._IType _165_dafnyType = _source1.dtor_dafnyType;
                {
                  RAST._IExpr _out135;
                  Defs._IOwnership _out136;
                  Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out137;
                  (this).GenIdent(_164_id, selfIdent, env, expectedOwnership, out _out135, out _out136, out _out137);
                  r = _out135;
                  resultingOwnership = _out136;
                  readIdents = _out137;
                  return ;
                }
                goto after_match1;
              }
            }
            {
              Defs._ISelfInfo _166_None = _source1;
              {
                RAST._IExpr _out138;
                _out138 = (this).Error(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this outside of a method"), (this).InitEmptyExpr());
                r = _out138;
                RAST._IExpr _out139;
                Defs._IOwnership _out140;
                (this).FromOwned(r, expectedOwnership, out _out139, out _out140);
                r = _out139;
                resultingOwnership = _out140;
                readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
              }
            }
          after_match1: ;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Ite) {
          DAST._IExpression _167_cond = _source0.dtor_cond;
          DAST._IExpression _168_t = _source0.dtor_thn;
          DAST._IExpression _169_f = _source0.dtor_els;
          {
            RAST._IExpr _170_cond;
            Defs._IOwnership _171___v105;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _172_recIdentsCond;
            RAST._IExpr _out141;
            Defs._IOwnership _out142;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out143;
            (this).GenExpr(_167_cond, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out141, out _out142, out _out143);
            _170_cond = _out141;
            _171___v105 = _out142;
            _172_recIdentsCond = _out143;
            RAST._IExpr _173_fExpr;
            Defs._IOwnership _174_fOwned;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _175_recIdentsF;
            RAST._IExpr _out144;
            Defs._IOwnership _out145;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out146;
            (this).GenExpr(_169_f, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out144, out _out145, out _out146);
            _173_fExpr = _out144;
            _174_fOwned = _out145;
            _175_recIdentsF = _out146;
            RAST._IExpr _176_tExpr;
            Defs._IOwnership _177___v106;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _178_recIdentsT;
            RAST._IExpr _out147;
            Defs._IOwnership _out148;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out149;
            (this).GenExpr(_168_t, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out147, out _out148, out _out149);
            _176_tExpr = _out147;
            _177___v106 = _out148;
            _178_recIdentsT = _out149;
            r = RAST.Expr.create_IfExpr(_170_cond, _176_tExpr, _173_fExpr);
            RAST._IExpr _out150;
            Defs._IOwnership _out151;
            (this).FromOwnership(r, Defs.Ownership.create_OwnershipOwned(), expectedOwnership, out _out150, out _out151);
            r = _out150;
            resultingOwnership = _out151;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_172_recIdentsCond, _178_recIdentsT), _175_recIdentsF);
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_UnOp) {
          DAST._IUnaryOp unOp0 = _source0.dtor_unOp;
          if (unOp0.is_Not) {
            DAST._IExpression _179_e = _source0.dtor_expr;
            DAST.Format._IUnaryOpFormat _180_format = _source0.dtor_format1;
            {
              RAST._IExpr _181_recursiveGen;
              Defs._IOwnership _182___v107;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _183_recIdents;
              RAST._IExpr _out152;
              Defs._IOwnership _out153;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out154;
              (this).GenExpr(_179_e, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out152, out _out153, out _out154);
              _181_recursiveGen = _out152;
              _182___v107 = _out153;
              _183_recIdents = _out154;
              r = RAST.Expr.create_UnaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("!"), _181_recursiveGen, _180_format);
              RAST._IExpr _out155;
              Defs._IOwnership _out156;
              (this).FromOwned(r, expectedOwnership, out _out155, out _out156);
              r = _out155;
              resultingOwnership = _out156;
              readIdents = _183_recIdents;
              return ;
            }
            goto after_match0;
          }
        }
      }
      {
        if (_source0.is_UnOp) {
          DAST._IUnaryOp unOp1 = _source0.dtor_unOp;
          if (unOp1.is_BitwiseNot) {
            DAST._IExpression _184_e = _source0.dtor_expr;
            DAST.Format._IUnaryOpFormat _185_format = _source0.dtor_format1;
            {
              RAST._IExpr _186_recursiveGen;
              Defs._IOwnership _187___v108;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _188_recIdents;
              RAST._IExpr _out157;
              Defs._IOwnership _out158;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out159;
              (this).GenExpr(_184_e, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out157, out _out158, out _out159);
              _186_recursiveGen = _out157;
              _187___v108 = _out158;
              _188_recIdents = _out159;
              r = RAST.Expr.create_UnaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("!"), _186_recursiveGen, _185_format);
              RAST._IExpr _out160;
              Defs._IOwnership _out161;
              (this).FromOwned(r, expectedOwnership, out _out160, out _out161);
              r = _out160;
              resultingOwnership = _out161;
              readIdents = _188_recIdents;
              return ;
            }
            goto after_match0;
          }
        }
      }
      {
        if (_source0.is_UnOp) {
          DAST._IUnaryOp unOp2 = _source0.dtor_unOp;
          if (unOp2.is_Cardinality) {
            DAST._IExpression _189_e = _source0.dtor_expr;
            DAST.Format._IUnaryOpFormat _190_format = _source0.dtor_format1;
            {
              RAST._IExpr _191_recursiveGen;
              Defs._IOwnership _192_recOwned;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _193_recIdents;
              RAST._IExpr _out162;
              Defs._IOwnership _out163;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out164;
              (this).GenExpr(_189_e, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out162, out _out163, out _out164);
              _191_recursiveGen = _out162;
              _192_recOwned = _out163;
              _193_recIdents = _out164;
              r = ((_191_recursiveGen).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("cardinality"))).Apply0();
              RAST._IExpr _out165;
              Defs._IOwnership _out166;
              (this).FromOwned(r, expectedOwnership, out _out165, out _out166);
              r = _out165;
              resultingOwnership = _out166;
              readIdents = _193_recIdents;
              return ;
            }
            goto after_match0;
          }
        }
      }
      {
        if (_source0.is_BinOp) {
          RAST._IExpr _out167;
          Defs._IOwnership _out168;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out169;
          (this).GenExprBinary(e, selfIdent, env, expectedOwnership, out _out167, out _out168, out _out169);
          r = _out167;
          resultingOwnership = _out168;
          readIdents = _out169;
          goto after_match0;
        }
      }
      {
        if (_source0.is_ArrayLen) {
          DAST._IExpression _194_expr = _source0.dtor_expr;
          DAST._IType _195_exprType = _source0.dtor_exprType;
          BigInteger _196_dim = _source0.dtor_dim;
          bool _197_native = _source0.dtor_native;
          {
            RAST._IExpr _198_recursiveGen;
            Defs._IOwnership _199___v113;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _200_recIdents;
            RAST._IExpr _out170;
            Defs._IOwnership _out171;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out172;
            (this).GenExpr(_194_expr, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out170, out _out171, out _out172);
            _198_recursiveGen = _out170;
            _199___v113 = _out171;
            _200_recIdents = _out172;
            RAST._IType _201_arrayType;
            RAST._IType _out173;
            _out173 = (this).GenType(_195_exprType, Defs.GenTypeContext.@default());
            _201_arrayType = _out173;
            if (!((_201_arrayType).IsObjectOrPointer())) {
              RAST._IExpr _out174;
              _out174 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Array length of something not an array but "), (_201_arrayType)._ToString(Defs.__default.IND)), (this).InitEmptyExpr());
              r = _out174;
            } else {
              RAST._IType _202_underlying;
              _202_underlying = (_201_arrayType).ObjectOrPointerUnderlying();
              if (((_196_dim).Sign == 0) && ((_202_underlying).is_Array)) {
                r = ((((this).read__macro).Apply1(_198_recursiveGen)).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("len"))).Apply0();
              } else {
                if ((_196_dim).Sign == 0) {
                  r = (((((this).read__macro).Apply1(_198_recursiveGen)).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("data"))).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("len"))).Apply0();
                } else {
                  r = ((((this).read__macro).Apply1(_198_recursiveGen)).Sel(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("length"), Std.Strings.__default.OfNat(_196_dim)), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_usize")))).Apply0();
                }
              }
              if (!(_197_native)) {
                r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("int!"))).AsExpr()).Apply1(r);
              }
            }
            RAST._IExpr _out175;
            Defs._IOwnership _out176;
            (this).FromOwned(r, expectedOwnership, out _out175, out _out176);
            r = _out175;
            resultingOwnership = _out176;
            readIdents = _200_recIdents;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MapKeys) {
          DAST._IExpression _203_expr = _source0.dtor_expr;
          {
            RAST._IExpr _204_recursiveGen;
            Defs._IOwnership _205___v114;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _206_recIdents;
            RAST._IExpr _out177;
            Defs._IOwnership _out178;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out179;
            (this).GenExpr(_203_expr, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out177, out _out178, out _out179);
            _204_recursiveGen = _out177;
            _205___v114 = _out178;
            _206_recIdents = _out179;
            readIdents = _206_recIdents;
            r = ((_204_recursiveGen).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("keys"))).Apply0();
            RAST._IExpr _out180;
            Defs._IOwnership _out181;
            (this).FromOwned(r, expectedOwnership, out _out180, out _out181);
            r = _out180;
            resultingOwnership = _out181;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MapValues) {
          DAST._IExpression _207_expr = _source0.dtor_expr;
          {
            RAST._IExpr _208_recursiveGen;
            Defs._IOwnership _209___v115;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _210_recIdents;
            RAST._IExpr _out182;
            Defs._IOwnership _out183;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out184;
            (this).GenExpr(_207_expr, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out182, out _out183, out _out184);
            _208_recursiveGen = _out182;
            _209___v115 = _out183;
            _210_recIdents = _out184;
            readIdents = _210_recIdents;
            r = ((_208_recursiveGen).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("values"))).Apply0();
            RAST._IExpr _out185;
            Defs._IOwnership _out186;
            (this).FromOwned(r, expectedOwnership, out _out185, out _out186);
            r = _out185;
            resultingOwnership = _out186;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MapItems) {
          DAST._IExpression _211_expr = _source0.dtor_expr;
          {
            RAST._IExpr _212_recursiveGen;
            Defs._IOwnership _213___v116;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _214_recIdents;
            RAST._IExpr _out187;
            Defs._IOwnership _out188;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out189;
            (this).GenExpr(_211_expr, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out187, out _out188, out _out189);
            _212_recursiveGen = _out187;
            _213___v116 = _out188;
            _214_recIdents = _out189;
            readIdents = _214_recIdents;
            r = ((_212_recursiveGen).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("items"))).Apply0();
            RAST._IExpr _out190;
            Defs._IOwnership _out191;
            (this).FromOwned(r, expectedOwnership, out _out190, out _out191);
            r = _out190;
            resultingOwnership = _out191;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SelectFn) {
          DAST._IExpression _215_on = _source0.dtor_expr;
          Dafny.ISequence<Dafny.Rune> _216_field = _source0.dtor_field;
          bool _217_isDatatype = _source0.dtor_onDatatype;
          bool _218_isStatic = _source0.dtor_isStatic;
          bool _219_isConstant = _source0.dtor_isConstant;
          Dafny.ISequence<DAST._IType> _220_arguments = _source0.dtor_arguments;
          Dafny.ISequence<DAST._IType> _221_typeArgs = _source0.dtor_typeArgs;
          Dafny.ISequence<DAST._IFormal> _222_formals = _source0.dtor_formals;
          Dafny.ISequence<DAST._IFormal> _223_inheritedFormals = _source0.dtor_inheritedFormals;
          {
            RAST._IExpr _224_onExpr;
            Defs._IOwnership _225_onOwned;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _226_recIdents;
            RAST._IExpr _out192;
            Defs._IOwnership _out193;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out194;
            (this).GenExpr(_215_on, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out192, out _out193, out _out194);
            _224_onExpr = _out192;
            _225_onOwned = _out193;
            _226_recIdents = _out194;
            Defs._IEnvironment _227_lEnv;
            _227_lEnv = env;
            Dafny.ISequence<_System._ITuple2<Dafny.ISequence<Dafny.Rune>, RAST._IType>> _228_args;
            _228_args = Dafny.Sequence<_System._ITuple2<Dafny.ISequence<Dafny.Rune>, RAST._IType>>.FromElements();
            Dafny.ISequence<RAST._IFormal> _229_parameters;
            _229_parameters = Dafny.Sequence<RAST._IFormal>.FromElements();
            BigInteger _hi9 = new BigInteger((_220_arguments).Count);
            for (BigInteger _230_i = BigInteger.Zero; _230_i < _hi9; _230_i++) {
              RAST._IType _231_ty;
              RAST._IType _out195;
              _out195 = (this).GenType((_220_arguments).Select(_230_i), Defs.GenTypeContext.@default());
              _231_ty = _out195;
              RAST._IType _232_bTy;
              _232_bTy = RAST.Type.create_Borrowed(_231_ty);
              Dafny.ISequence<Dafny.Rune> _233_name;
              _233_name = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("x"), Std.Strings.__default.OfInt(_230_i));
              _227_lEnv = (_227_lEnv).AddAssigned(_233_name, _232_bTy);
              _229_parameters = Dafny.Sequence<RAST._IFormal>.Concat(_229_parameters, Dafny.Sequence<RAST._IFormal>.FromElements(RAST.Formal.create(_233_name, _232_bTy)));
              _228_args = Dafny.Sequence<_System._ITuple2<Dafny.ISequence<Dafny.Rune>, RAST._IType>>.Concat(_228_args, Dafny.Sequence<_System._ITuple2<Dafny.ISequence<Dafny.Rune>, RAST._IType>>.FromElements(_System.Tuple2<Dafny.ISequence<Dafny.Rune>, RAST._IType>.create(_233_name, _231_ty)));
            }
            RAST._IExpr _234_body = RAST.Expr.Default();
            if (_218_isStatic) {
              _234_body = (_224_onExpr).FSel(Defs.__default.escapeVar(_216_field));
            } else {
              _234_body = RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("callTarget"));
              if (!(_217_isDatatype)) {
                _234_body = ((this).read__macro).Apply1(_234_body);
              }
              _234_body = (_234_body).Sel(Defs.__default.escapeVar(_216_field));
            }
            if (_219_isConstant) {
              _234_body = (_234_body).Apply0();
            }
            if ((new BigInteger((_221_typeArgs).Count)).Sign == 1) {
              Dafny.ISequence<RAST._IType> _235_typeExprs;
              Dafny.ISequence<RAST._IType> _out196;
              _out196 = (this).GenTypeArgs(_221_typeArgs, Defs.GenTypeContext.@default());
              _235_typeExprs = _out196;
              _234_body = (_234_body).ApplyType(_235_typeExprs);
            }
            Dafny.ISequence<RAST._IFormal> _236_rFormals;
            Dafny.ISequence<RAST._IFormal> _out197;
            _out197 = (this).GenParams(_222_formals, _223_inheritedFormals, false);
            _236_rFormals = _out197;
            Dafny.ISequence<RAST._IExpr> _237_onExprArgs;
            _237_onExprArgs = Dafny.Sequence<RAST._IExpr>.FromElements();
            BigInteger _hi10 = new BigInteger((_228_args).Count);
            for (BigInteger _238_i = BigInteger.Zero; _238_i < _hi10; _238_i++) {
              _System._ITuple2<Dafny.ISequence<Dafny.Rune>, RAST._IType> _let_tmp_rhs1 = (_228_args).Select(_238_i);
              Dafny.ISequence<Dafny.Rune> _239_name = _let_tmp_rhs1.dtor__0;
              RAST._IType _240_ty = _let_tmp_rhs1.dtor__1;
              bool _241_owned;
              _241_owned = ((!(_219_isConstant)) && ((_238_i) < (new BigInteger((_236_rFormals).Count)))) && (!((((_236_rFormals).Select(_238_i)).dtor_tpe).is_Borrowed));
              RAST._IExpr _242_rIdent;
              Defs._IOwnership _243___v117;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _244___v118;
              RAST._IExpr _out198;
              Defs._IOwnership _out199;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out200;
              (this).GenIdent(_239_name, selfIdent, _227_lEnv, ((_241_owned) ? (Defs.Ownership.create_OwnershipOwned()) : (Defs.Ownership.create_OwnershipBorrowed())), out _out198, out _out199, out _out200);
              _242_rIdent = _out198;
              _243___v117 = _out199;
              _244___v118 = _out200;
              _237_onExprArgs = Dafny.Sequence<RAST._IExpr>.Concat(_237_onExprArgs, Dafny.Sequence<RAST._IExpr>.FromElements(_242_rIdent));
            }
            _234_body = (_234_body).Apply(_237_onExprArgs);
            r = RAST.Expr.create_Lambda(_229_parameters, Std.Wrappers.Option<RAST._IType>.create_None(), _234_body);
            RAST._IExpr _out201;
            _out201 = (this).LambdaWrapRc(r);
            r = _out201;
            if (_218_isStatic) {
            } else {
              RAST._IExpr _245_target;
              if (object.Equals(_225_onOwned, Defs.Ownership.create_OwnershipOwned())) {
                _245_target = _224_onExpr;
              } else {
                _245_target = (_224_onExpr).Clone();
              }
              r = RAST.Expr.create_Block((RAST.Expr.create_DeclareVar(RAST.DeclareType.create_CONST(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("callTarget"), Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some(_245_target))).Then(r));
            }
            RAST._IExpr _out202;
            Defs._IOwnership _out203;
            (this).FromOwned(r, expectedOwnership, out _out202, out _out203);
            r = _out202;
            resultingOwnership = _out203;
            readIdents = _226_recIdents;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Select) {
          DAST._IExpression _246_on = _source0.dtor_expr;
          Dafny.ISequence<Dafny.Rune> _247_field = _source0.dtor_field;
          DAST._IFieldMutability _248_fieldMutability = _source0.dtor_fieldMutability;
          DAST._ISelectContext _249_selectContext = _source0.dtor_selectContext;
          DAST._IType _250_fieldType = _source0.dtor_isfieldType;
          {
            if (((_246_on).is_Companion) || ((_246_on).is_ExternCompanion)) {
              RAST._IExpr _251_onExpr;
              Defs._IOwnership _252_onOwned;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _253_recIdents;
              RAST._IExpr _out204;
              Defs._IOwnership _out205;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out206;
              (this).GenExpr(_246_on, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out204, out _out205, out _out206);
              _251_onExpr = _out204;
              _252_onOwned = _out205;
              _253_recIdents = _out206;
              r = ((_251_onExpr).FSel(Defs.__default.escapeVar(_247_field))).Apply0();
              RAST._IExpr _out207;
              Defs._IOwnership _out208;
              (this).FromOwned(r, expectedOwnership, out _out207, out _out208);
              r = _out207;
              resultingOwnership = _out208;
              readIdents = _253_recIdents;
              return ;
            } else if ((_249_selectContext).is_SelectContextDatatype) {
              RAST._IExpr _254_onExpr;
              Defs._IOwnership _255_onOwned;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _256_recIdents;
              RAST._IExpr _out209;
              Defs._IOwnership _out210;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out211;
              (this).GenExpr(_246_on, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out209, out _out210, out _out211);
              _254_onExpr = _out209;
              _255_onOwned = _out210;
              _256_recIdents = _out211;
              r = ((_254_onExpr).Sel(Defs.__default.escapeVar(_247_field))).Apply0();
              Defs._IOwnership _257_originalMutability;
              _257_originalMutability = Defs.Ownership.create_OwnershipOwned();
              DAST._IFieldMutability _source2 = _248_fieldMutability;
              {
                if (_source2.is_ConstantField) {
                  goto after_match2;
                }
              }
              {
                if (_source2.is_InternalClassConstantFieldOrDatatypeDestructor) {
                  _257_originalMutability = Defs.Ownership.create_OwnershipBorrowed();
                  goto after_match2;
                }
              }
              {
                RAST._IExpr _out212;
                _out212 = (this).Error(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("datatypes don't have mutable fields"), (this).InitEmptyExpr());
                r = _out212;
              }
            after_match2: ;
              RAST._IType _258_typ;
              RAST._IType _out213;
              _out213 = (this).GenType(_250_fieldType, Defs.GenTypeContext.@default());
              _258_typ = _out213;
              RAST._IExpr _out214;
              Defs._IOwnership _out215;
              (this).FromOwnership(r, _257_originalMutability, expectedOwnership, out _out214, out _out215);
              r = _out214;
              resultingOwnership = _out215;
              readIdents = _256_recIdents;
            } else if ((_249_selectContext).is_SelectContextGeneralTrait) {
              Defs._IOwnership _259_onOwned = Defs.Ownership.Default();
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _260_recIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Empty;
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
              if ((_246_on).IsThisUpcast()) {
                r = RAST.__default.self;
                _260_recIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self"));
              } else {
                RAST._IExpr _out216;
                Defs._IOwnership _out217;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out218;
                (this).GenExpr(_246_on, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out216, out _out217, out _out218);
                r = _out216;
                _259_onOwned = _out217;
                _260_recIdents = _out218;
                if (!object.Equals(r, RAST.__default.self)) {
                  r = (((((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("convert"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("AsRef"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_ref"))).Apply1(r);
                }
              }
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _260_recIdents);
              r = ((r).Sel(Defs.__default.escapeVar(_247_field))).Apply0();
              RAST._IExpr _out219;
              Defs._IOwnership _out220;
              (this).FromOwned(r, expectedOwnership, out _out219, out _out220);
              r = _out219;
              resultingOwnership = _out220;
              readIdents = _260_recIdents;
            } else {
              RAST._IExpr _261_onExpr;
              Defs._IOwnership _262_onOwned;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _263_recIdents;
              RAST._IExpr _out221;
              Defs._IOwnership _out222;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out223;
              (this).GenExpr(_246_on, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out221, out _out222, out _out223);
              _261_onExpr = _out221;
              _262_onOwned = _out222;
              _263_recIdents = _out223;
              r = _261_onExpr;
              if (!object.Equals(_261_onExpr, RAST.__default.self)) {
                RAST._IExpr _source3 = _261_onExpr;
                {
                  if (_source3.is_UnaryOp) {
                    Dafny.ISequence<Dafny.Rune> op10 = _source3.dtor_op1;
                    if (object.Equals(op10, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("&"))) {
                      RAST._IExpr underlying0 = _source3.dtor_underlying;
                      if (underlying0.is_Identifier) {
                        Dafny.ISequence<Dafny.Rune> name0 = underlying0.dtor_name;
                        if (object.Equals(name0, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this"))) {
                          r = RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this"));
                          goto after_match3;
                        }
                      }
                    }
                  }
                }
                {
                }
              after_match3: ;
                if (((this).pointerType).is_RcMut) {
                  r = (r).Clone();
                }
                r = ((this).read__macro).Apply1(r);
              }
              r = (r).Sel(Defs.__default.escapeVar(_247_field));
              DAST._IFieldMutability _source4 = _248_fieldMutability;
              {
                if (_source4.is_ConstantField) {
                  r = (r).Apply0();
                  r = (r).Clone();
                  goto after_match4;
                }
              }
              {
                if (_source4.is_InternalClassConstantFieldOrDatatypeDestructor) {
                  r = (r).Clone();
                  goto after_match4;
                }
              }
              {
                r = ((this).read__mutable__field__macro).Apply1(r);
              }
            after_match4: ;
              RAST._IExpr _out224;
              Defs._IOwnership _out225;
              (this).FromOwned(r, expectedOwnership, out _out224, out _out225);
              r = _out224;
              resultingOwnership = _out225;
              readIdents = _263_recIdents;
            }
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Index) {
          DAST._IExpression _264_on = _source0.dtor_expr;
          DAST._ICollKind _265_collKind = _source0.dtor_collKind;
          Dafny.ISequence<DAST._IExpression> _266_indices = _source0.dtor_indices;
          {
            RAST._IExpr _267_onExpr;
            Defs._IOwnership _268_onOwned;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _269_recIdents;
            RAST._IExpr _out226;
            Defs._IOwnership _out227;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out228;
            (this).GenExpr(_264_on, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out226, out _out227, out _out228);
            _267_onExpr = _out226;
            _268_onOwned = _out227;
            _269_recIdents = _out228;
            readIdents = _269_recIdents;
            r = _267_onExpr;
            bool _270_hadArray;
            _270_hadArray = false;
            if (object.Equals(_265_collKind, DAST.CollKind.create_Array())) {
              r = ((this).read__macro).Apply1(r);
              _270_hadArray = true;
              if ((new BigInteger((_266_indices).Count)) > (BigInteger.One)) {
                r = (r).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("data"));
              }
            }
            BigInteger _hi11 = new BigInteger((_266_indices).Count);
            for (BigInteger _271_i = BigInteger.Zero; _271_i < _hi11; _271_i++) {
              if (object.Equals(_265_collKind, DAST.CollKind.create_Array())) {
                RAST._IExpr _272_idx;
                Defs._IOwnership _273_idxOwned;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _274_recIdentsIdx;
                RAST._IExpr _out229;
                Defs._IOwnership _out230;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out231;
                (this).GenExpr((_266_indices).Select(_271_i), selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out229, out _out230, out _out231);
                _272_idx = _out229;
                _273_idxOwned = _out230;
                _274_recIdentsIdx = _out231;
                _272_idx = RAST.__default.IntoUsize(_272_idx);
                r = RAST.Expr.create_SelectIndex(r, _272_idx);
                readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _274_recIdentsIdx);
              } else {
                RAST._IExpr _275_idx;
                Defs._IOwnership _276_idxOwned;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _277_recIdentsIdx;
                RAST._IExpr _out232;
                Defs._IOwnership _out233;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out234;
                (this).GenExpr((_266_indices).Select(_271_i), selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out232, out _out233, out _out234);
                _275_idx = _out232;
                _276_idxOwned = _out233;
                _277_recIdentsIdx = _out234;
                r = ((r).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("get"))).Apply1(_275_idx);
                readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _277_recIdentsIdx);
              }
            }
            if (_270_hadArray) {
              r = (r).Clone();
            }
            RAST._IExpr _out235;
            Defs._IOwnership _out236;
            (this).FromOwned(r, expectedOwnership, out _out235, out _out236);
            r = _out235;
            resultingOwnership = _out236;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_IndexRange) {
          DAST._IExpression _278_on = _source0.dtor_expr;
          bool _279_isArray = _source0.dtor_isArray;
          Std.Wrappers._IOption<DAST._IExpression> _280_low = _source0.dtor_low;
          Std.Wrappers._IOption<DAST._IExpression> _281_high = _source0.dtor_high;
          {
            Defs._IOwnership _282_onExpectedOwnership;
            if (_279_isArray) {
              if (((this).pointerType).is_Raw) {
                _282_onExpectedOwnership = Defs.Ownership.create_OwnershipOwned();
              } else {
                _282_onExpectedOwnership = Defs.Ownership.create_OwnershipBorrowed();
              }
            } else {
              _282_onExpectedOwnership = Defs.Ownership.create_OwnershipAutoBorrowed();
            }
            RAST._IExpr _283_onExpr;
            Defs._IOwnership _284_onOwned;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _285_recIdents;
            RAST._IExpr _out237;
            Defs._IOwnership _out238;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out239;
            (this).GenExpr(_278_on, selfIdent, env, _282_onExpectedOwnership, out _out237, out _out238, out _out239);
            _283_onExpr = _out237;
            _284_onOwned = _out238;
            _285_recIdents = _out239;
            readIdents = _285_recIdents;
            Dafny.ISequence<Dafny.Rune> _286_methodName;
            if ((_280_low).is_Some) {
              if ((_281_high).is_Some) {
                _286_methodName = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("slice");
              } else {
                _286_methodName = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("drop");
              }
            } else if ((_281_high).is_Some) {
              _286_methodName = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("take");
            } else {
              _286_methodName = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("");
            }
            Dafny.ISequence<RAST._IExpr> _287_arguments;
            _287_arguments = Dafny.Sequence<RAST._IExpr>.FromElements();
            Std.Wrappers._IOption<DAST._IExpression> _source5 = _280_low;
            {
              if (_source5.is_Some) {
                DAST._IExpression _288_l = _source5.dtor_value;
                {
                  RAST._IExpr _289_lExpr;
                  Defs._IOwnership _290___v121;
                  Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _291_recIdentsL;
                  RAST._IExpr _out240;
                  Defs._IOwnership _out241;
                  Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out242;
                  (this).GenExpr(_288_l, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out240, out _out241, out _out242);
                  _289_lExpr = _out240;
                  _290___v121 = _out241;
                  _291_recIdentsL = _out242;
                  _287_arguments = Dafny.Sequence<RAST._IExpr>.Concat(_287_arguments, Dafny.Sequence<RAST._IExpr>.FromElements(_289_lExpr));
                  readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _291_recIdentsL);
                }
                goto after_match5;
              }
            }
            {
            }
          after_match5: ;
            Std.Wrappers._IOption<DAST._IExpression> _source6 = _281_high;
            {
              if (_source6.is_Some) {
                DAST._IExpression _292_h = _source6.dtor_value;
                {
                  RAST._IExpr _293_hExpr;
                  Defs._IOwnership _294___v122;
                  Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _295_recIdentsH;
                  RAST._IExpr _out243;
                  Defs._IOwnership _out244;
                  Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out245;
                  (this).GenExpr(_292_h, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out243, out _out244, out _out245);
                  _293_hExpr = _out243;
                  _294___v122 = _out244;
                  _295_recIdentsH = _out245;
                  _287_arguments = Dafny.Sequence<RAST._IExpr>.Concat(_287_arguments, Dafny.Sequence<RAST._IExpr>.FromElements(_293_hExpr));
                  readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _295_recIdentsH);
                }
                goto after_match6;
              }
            }
            {
            }
          after_match6: ;
            r = _283_onExpr;
            if (_279_isArray) {
              if (!(_286_methodName).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))) {
                _286_methodName = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_"), _286_methodName);
              }
              Dafny.ISequence<Dafny.Rune> _296_object__suffix;
              if (((this).pointerType).is_Raw) {
                _296_object__suffix = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("");
              } else {
                _296_object__suffix = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_object");
              }
              r = ((RAST.__default.dafny__runtime__Sequence).FSel(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("from_array"), _286_methodName), _296_object__suffix))).Apply(Dafny.Sequence<RAST._IExpr>.Concat(Dafny.Sequence<RAST._IExpr>.FromElements(_283_onExpr), _287_arguments));
            } else {
              if (!(_286_methodName).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))) {
                r = ((r).Sel(_286_methodName)).Apply(_287_arguments);
              } else {
                r = (r).Clone();
              }
            }
            RAST._IExpr _out246;
            Defs._IOwnership _out247;
            (this).FromOwned(r, expectedOwnership, out _out246, out _out247);
            r = _out246;
            resultingOwnership = _out247;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_TupleSelect) {
          DAST._IExpression _297_on = _source0.dtor_expr;
          BigInteger _298_idx = _source0.dtor_index;
          DAST._IType _299_fieldType = _source0.dtor_fieldType;
          {
            RAST._IExpr _300_onExpr;
            Defs._IOwnership _301_onOwnership;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _302_recIdents;
            RAST._IExpr _out248;
            Defs._IOwnership _out249;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out250;
            (this).GenExpr(_297_on, selfIdent, env, Defs.Ownership.create_OwnershipAutoBorrowed(), out _out248, out _out249, out _out250);
            _300_onExpr = _out248;
            _301_onOwnership = _out249;
            _302_recIdents = _out250;
            Dafny.ISequence<Dafny.Rune> _303_selName;
            _303_selName = Std.Strings.__default.OfNat(_298_idx);
            DAST._IType _source7 = _299_fieldType;
            {
              if (_source7.is_Tuple) {
                Dafny.ISequence<DAST._IType> _304_tps = _source7.dtor_Tuple_a0;
                if (((_299_fieldType).is_Tuple) && ((new BigInteger((_304_tps).Count)) > (RAST.__default.MAX__TUPLE__SIZE))) {
                  _303_selName = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_"), _303_selName);
                }
                goto after_match7;
              }
            }
            {
            }
          after_match7: ;
            r = ((_300_onExpr).Sel(_303_selName)).Clone();
            RAST._IExpr _out251;
            Defs._IOwnership _out252;
            (this).FromOwnership(r, Defs.Ownership.create_OwnershipOwned(), expectedOwnership, out _out251, out _out252);
            r = _out251;
            resultingOwnership = _out252;
            readIdents = _302_recIdents;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Call) {
          DAST._IExpression _305_on = _source0.dtor_on;
          DAST._ICallName _306_name = _source0.dtor_callName;
          Dafny.ISequence<DAST._IType> _307_typeArgs = _source0.dtor_typeArgs;
          Dafny.ISequence<DAST._IExpression> _308_args = _source0.dtor_args;
          {
            RAST._IExpr _out253;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out254;
            (this).GenCall(_305_on, selfIdent, _306_name, _307_typeArgs, _308_args, env, out _out253, out _out254);
            r = _out253;
            readIdents = _out254;
            RAST._IExpr _out255;
            Defs._IOwnership _out256;
            (this).FromOwned(r, expectedOwnership, out _out255, out _out256);
            r = _out255;
            resultingOwnership = _out256;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Lambda) {
          Dafny.ISequence<DAST._IFormal> _309_paramsDafny = _source0.dtor_params;
          DAST._IType _310_retType = _source0.dtor_retType;
          Dafny.ISequence<DAST._IStatement> _311_body = _source0.dtor_body;
          {
            Dafny.ISequence<RAST._IFormal> _312_params;
            Dafny.ISequence<RAST._IFormal> _out257;
            _out257 = (this).GenParams(_309_paramsDafny, _309_paramsDafny, true);
            _312_params = _out257;
            Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _313_paramNames;
            _313_paramNames = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements();
            Dafny.IMap<Dafny.ISequence<Dafny.Rune>,RAST._IType> _314_paramTypesMap;
            _314_paramTypesMap = Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.FromElements();
            BigInteger _hi12 = new BigInteger((_312_params).Count);
            for (BigInteger _315_i = BigInteger.Zero; _315_i < _hi12; _315_i++) {
              Dafny.ISequence<Dafny.Rune> _316_name;
              _316_name = ((_312_params).Select(_315_i)).dtor_name;
              _313_paramNames = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(_313_paramNames, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(_316_name));
              _314_paramTypesMap = Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.Update(_314_paramTypesMap, _316_name, ((_312_params).Select(_315_i)).dtor_tpe);
            }
            Defs._IEnvironment _317_subEnv;
            _317_subEnv = ((env).ToOwned()).Merge(Defs.Environment.create(_313_paramNames, _314_paramTypesMap, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements()));
            RAST._IExpr _318_recursiveGen;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _319_recIdents;
            Defs._IEnvironment _320___v124;
            RAST._IExpr _out258;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out259;
            Defs._IEnvironment _out260;
            (this).GenStmts(_311_body, ((!object.Equals(selfIdent, Defs.SelfInfo.create_NoSelf())) ? (Defs.SelfInfo.create_ThisTyped(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_this"), (selfIdent).dtor_dafnyType)) : (Defs.SelfInfo.create_NoSelf())), _317_subEnv, true, Std.Wrappers.Option<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>>.create_None(), out _out258, out _out259, out _out260);
            _318_recursiveGen = _out258;
            _319_recIdents = _out259;
            _320___v124 = _out260;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            _319_recIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Difference(_319_recIdents, Dafny.Helpers.Id<Func<Dafny.ISequence<Dafny.ISequence<Dafny.Rune>>, Dafny.ISet<Dafny.ISequence<Dafny.Rune>>>>((_321_paramNames) => ((System.Func<Dafny.ISet<Dafny.ISequence<Dafny.Rune>>>)(() => {
              var _coll0 = new System.Collections.Generic.List<Dafny.ISequence<Dafny.Rune>>();
              foreach (Dafny.ISequence<Dafny.Rune> _compr_0 in (_321_paramNames).CloneAsArray()) {
                Dafny.ISequence<Dafny.Rune> _322_name = (Dafny.ISequence<Dafny.Rune>)_compr_0;
                if ((_321_paramNames).Contains(_322_name)) {
                  _coll0.Add(_322_name);
                }
              }
              return Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromCollection(_coll0);
            }))())(_313_paramNames));
            RAST._IExpr _323_allReadCloned;
            _323_allReadCloned = (this).InitEmptyExpr();
            while (!(_319_recIdents).Equals(Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements())) {
              Dafny.ISequence<Dafny.Rune> _324_next;
              foreach (Dafny.ISequence<Dafny.Rune> _assign_such_that_1 in (_319_recIdents).Elements) {
                _324_next = (Dafny.ISequence<Dafny.Rune>)_assign_such_that_1;
                if ((_319_recIdents).Contains(_324_next)) {
                  goto after__ASSIGN_SUCH_THAT_1;
                }
              }
              throw new System.Exception("assign-such-that search produced no value");
            after__ASSIGN_SUCH_THAT_1: ;
              if ((!object.Equals(selfIdent, Defs.SelfInfo.create_NoSelf())) && ((_324_next).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_this")))) {
                RAST._IExpr _325_selfCloned;
                Defs._IOwnership _326___v125;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _327___v126;
                RAST._IExpr _out261;
                Defs._IOwnership _out262;
                Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out263;
                (this).GenIdent(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("self"), selfIdent, Defs.Environment.Empty(), Defs.Ownership.create_OwnershipOwned(), out _out261, out _out262, out _out263);
                _325_selfCloned = _out261;
                _326___v125 = _out262;
                _327___v126 = _out263;
                _323_allReadCloned = (_323_allReadCloned).Then(RAST.Expr.create_DeclareVar(RAST.DeclareType.create_MUT(), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_this"), Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some(_325_selfCloned)));
              } else if (!((_313_paramNames).Contains(_324_next))) {
                RAST._IExpr _328_copy;
                _328_copy = (RAST.Expr.create_Identifier(_324_next)).Clone();
                _323_allReadCloned = (_323_allReadCloned).Then(RAST.Expr.create_DeclareVar(RAST.DeclareType.create_MUT(), _324_next, Std.Wrappers.Option<RAST._IType>.create_None(), Std.Wrappers.Option<RAST._IExpr>.create_Some(_328_copy)));
                readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(_324_next));
              }
              _319_recIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Difference(_319_recIdents, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(_324_next));
            }
            RAST._IType _329_retTypeGen;
            RAST._IType _out264;
            _out264 = (this).GenType(_310_retType, Defs.GenTypeContext.@default());
            _329_retTypeGen = _out264;
            RAST._IExpr _out265;
            _out265 = (this).LambdaWrapRc(RAST.Expr.create_Lambda(_312_params, Std.Wrappers.Option<RAST._IType>.create_Some(_329_retTypeGen), RAST.Expr.create_Block(_318_recursiveGen)));
            r = _out265;
            r = RAST.Expr.create_Block((_323_allReadCloned).Then(r));
            RAST._IExpr _out266;
            Defs._IOwnership _out267;
            (this).FromOwned(r, expectedOwnership, out _out266, out _out267);
            r = _out266;
            resultingOwnership = _out267;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_BetaRedex) {
          Dafny.ISequence<_System._ITuple2<DAST._IFormal, DAST._IExpression>> _330_values = _source0.dtor_values;
          DAST._IType _331_retType = _source0.dtor_retType;
          DAST._IExpression _332_expr = _source0.dtor_expr;
          {
            Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _333_paramNames;
            _333_paramNames = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements();
            Dafny.ISequence<RAST._IFormal> _334_paramFormals;
            Dafny.ISequence<RAST._IFormal> _out268;
            _out268 = (this).GenParams(Std.Collections.Seq.__default.Map<_System._ITuple2<DAST._IFormal, DAST._IExpression>, DAST._IFormal>(((System.Func<_System._ITuple2<DAST._IFormal, DAST._IExpression>, DAST._IFormal>)((_335_value) => {
              return (_335_value).dtor__0;
            })), _330_values), Std.Collections.Seq.__default.Map<_System._ITuple2<DAST._IFormal, DAST._IExpression>, DAST._IFormal>(((System.Func<_System._ITuple2<DAST._IFormal, DAST._IExpression>, DAST._IFormal>)((_335_value) => {
              return (_335_value).dtor__0;
            })), _330_values), false);
            _334_paramFormals = _out268;
            Dafny.IMap<Dafny.ISequence<Dafny.Rune>,RAST._IType> _336_paramTypes;
            _336_paramTypes = Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.FromElements();
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _337_paramNamesSet;
            _337_paramNamesSet = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            BigInteger _hi13 = new BigInteger((_330_values).Count);
            for (BigInteger _338_i = BigInteger.Zero; _338_i < _hi13; _338_i++) {
              Dafny.ISequence<Dafny.Rune> _339_name;
              _339_name = (((_330_values).Select(_338_i)).dtor__0).dtor_name;
              Dafny.ISequence<Dafny.Rune> _340_rName;
              _340_rName = Defs.__default.escapeVar(_339_name);
              _333_paramNames = Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(_333_paramNames, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(_340_rName));
              _336_paramTypes = Dafny.Map<Dafny.ISequence<Dafny.Rune>, RAST._IType>.Update(_336_paramTypes, _340_rName, ((_334_paramFormals).Select(_338_i)).dtor_tpe);
              _337_paramNamesSet = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_337_paramNamesSet, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(_340_rName));
            }
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            r = (this).InitEmptyExpr();
            BigInteger _hi14 = new BigInteger((_330_values).Count);
            for (BigInteger _341_i = BigInteger.Zero; _341_i < _hi14; _341_i++) {
              RAST._IType _342_typeGen;
              RAST._IType _out269;
              _out269 = (this).GenType((((_330_values).Select(_341_i)).dtor__0).dtor_typ, Defs.GenTypeContext.@default());
              _342_typeGen = _out269;
              RAST._IExpr _343_valueGen;
              Defs._IOwnership _344___v127;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _345_recIdents;
              RAST._IExpr _out270;
              Defs._IOwnership _out271;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out272;
              (this).GenExpr(((_330_values).Select(_341_i)).dtor__1, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out270, out _out271, out _out272);
              _343_valueGen = _out270;
              _344___v127 = _out271;
              _345_recIdents = _out272;
              r = (r).Then(RAST.Expr.create_DeclareVar(RAST.DeclareType.create_CONST(), Defs.__default.escapeVar((((_330_values).Select(_341_i)).dtor__0).dtor_name), Std.Wrappers.Option<RAST._IType>.create_Some(_342_typeGen), Std.Wrappers.Option<RAST._IExpr>.create_Some(_343_valueGen)));
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _345_recIdents);
            }
            Defs._IEnvironment _346_newEnv;
            _346_newEnv = Defs.Environment.create(_333_paramNames, _336_paramTypes, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements());
            RAST._IExpr _347_recGen;
            Defs._IOwnership _348_recOwned;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _349_recIdents;
            RAST._IExpr _out273;
            Defs._IOwnership _out274;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out275;
            (this).GenExpr(_332_expr, selfIdent, _346_newEnv, expectedOwnership, out _out273, out _out274, out _out275);
            _347_recGen = _out273;
            _348_recOwned = _out274;
            _349_recIdents = _out275;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Difference(_349_recIdents, _337_paramNamesSet);
            r = RAST.Expr.create_Block((r).Then(_347_recGen));
            RAST._IExpr _out276;
            Defs._IOwnership _out277;
            (this).FromOwnership(r, _348_recOwned, expectedOwnership, out _out276, out _out277);
            r = _out276;
            resultingOwnership = _out277;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_IIFE) {
          Dafny.ISequence<Dafny.Rune> _350_name = _source0.dtor_ident;
          DAST._IType _351_tpe = _source0.dtor_typ;
          DAST._IExpression _352_value = _source0.dtor_value;
          DAST._IExpression _353_iifeBody = _source0.dtor_iifeBody;
          {
            RAST._IExpr _354_valueGen;
            Defs._IOwnership _355___v128;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _356_recIdents;
            RAST._IExpr _out278;
            Defs._IOwnership _out279;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out280;
            (this).GenExpr(_352_value, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out278, out _out279, out _out280);
            _354_valueGen = _out278;
            _355___v128 = _out279;
            _356_recIdents = _out280;
            readIdents = _356_recIdents;
            RAST._IType _357_valueTypeGen;
            RAST._IType _out281;
            _out281 = (this).GenType(_351_tpe, Defs.GenTypeContext.@default());
            _357_valueTypeGen = _out281;
            Dafny.ISequence<Dafny.Rune> _358_iifeVar;
            _358_iifeVar = Defs.__default.escapeVar(_350_name);
            RAST._IExpr _359_bodyGen;
            Defs._IOwnership _360___v129;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _361_bodyIdents;
            RAST._IExpr _out282;
            Defs._IOwnership _out283;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out284;
            (this).GenExpr(_353_iifeBody, selfIdent, (env).AddAssigned(_358_iifeVar, _357_valueTypeGen), Defs.Ownership.create_OwnershipOwned(), out _out282, out _out283, out _out284);
            _359_bodyGen = _out282;
            _360___v129 = _out283;
            _361_bodyIdents = _out284;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Difference(_361_bodyIdents, Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements(_358_iifeVar)));
            r = RAST.Expr.create_Block((RAST.Expr.create_DeclareVar(RAST.DeclareType.create_CONST(), _358_iifeVar, Std.Wrappers.Option<RAST._IType>.create_Some(_357_valueTypeGen), Std.Wrappers.Option<RAST._IExpr>.create_Some(_354_valueGen))).Then(_359_bodyGen));
            RAST._IExpr _out285;
            Defs._IOwnership _out286;
            (this).FromOwned(r, expectedOwnership, out _out285, out _out286);
            r = _out285;
            resultingOwnership = _out286;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Apply) {
          DAST._IExpression _362_func = _source0.dtor_expr;
          Dafny.ISequence<DAST._IExpression> _363_args = _source0.dtor_args;
          {
            RAST._IExpr _364_funcExpr;
            Defs._IOwnership _365___v130;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _366_recIdents;
            RAST._IExpr _out287;
            Defs._IOwnership _out288;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out289;
            (this).GenExpr(_362_func, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out287, out _out288, out _out289);
            _364_funcExpr = _out287;
            _365___v130 = _out288;
            _366_recIdents = _out289;
            readIdents = _366_recIdents;
            Dafny.ISequence<RAST._IExpr> _367_rArgs;
            _367_rArgs = Dafny.Sequence<RAST._IExpr>.FromElements();
            BigInteger _hi15 = new BigInteger((_363_args).Count);
            for (BigInteger _368_i = BigInteger.Zero; _368_i < _hi15; _368_i++) {
              RAST._IExpr _369_argExpr;
              Defs._IOwnership _370_argOwned;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _371_argIdents;
              RAST._IExpr _out290;
              Defs._IOwnership _out291;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out292;
              (this).GenExpr((_363_args).Select(_368_i), selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out290, out _out291, out _out292);
              _369_argExpr = _out290;
              _370_argOwned = _out291;
              _371_argIdents = _out292;
              _367_rArgs = Dafny.Sequence<RAST._IExpr>.Concat(_367_rArgs, Dafny.Sequence<RAST._IExpr>.FromElements(_369_argExpr));
              readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(readIdents, _371_argIdents);
            }
            r = (_364_funcExpr).Apply(_367_rArgs);
            RAST._IExpr _out293;
            Defs._IOwnership _out294;
            (this).FromOwned(r, expectedOwnership, out _out293, out _out294);
            r = _out293;
            resultingOwnership = _out294;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_TypeTest) {
          DAST._IExpression _372_on = _source0.dtor_on;
          Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> _373_dType = _source0.dtor_dType;
          Dafny.ISequence<Dafny.Rune> _374_variant = _source0.dtor_variant;
          {
            RAST._IExpr _375_exprGen;
            Defs._IOwnership _376___v131;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _377_recIdents;
            RAST._IExpr _out295;
            Defs._IOwnership _out296;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out297;
            (this).GenExpr(_372_on, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out295, out _out296, out _out297);
            _375_exprGen = _out295;
            _376___v131 = _out296;
            _377_recIdents = _out297;
            RAST._IExpr _378_variantExprPath;
            RAST._IExpr _out298;
            _out298 = (this).GenPathExpr(Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.Concat(_373_dType, Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements(_374_variant)), true);
            _378_variantExprPath = _out298;
            r = (RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("matches!"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(((_375_exprGen).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_ref"))).Apply0(), RAST.Expr.create_UnaryOp(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("{ .. }"), _378_variantExprPath, DAST.Format.UnaryOpFormat.create_NoFormat())));
            RAST._IExpr _out299;
            Defs._IOwnership _out300;
            (this).FromOwned(r, expectedOwnership, out _out299, out _out300);
            r = _out299;
            resultingOwnership = _out300;
            readIdents = _377_recIdents;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_Is) {
          DAST._IExpression _379_expr = _source0.dtor_expr;
          DAST._IType _380_fromTyp = _source0.dtor_fromType;
          DAST._IType _381_toTyp = _source0.dtor_toType;
          {
            RAST._IType _382_fromTpe;
            RAST._IType _out301;
            _out301 = (this).GenType(_380_fromTyp, Defs.GenTypeContext.@default());
            _382_fromTpe = _out301;
            RAST._IType _383_toTpe;
            RAST._IType _out302;
            _out302 = (this).GenType(_381_toTyp, Defs.GenTypeContext.@default());
            _383_toTpe = _out302;
            if (((_382_fromTpe).IsObjectOrPointer()) && ((_383_toTpe).IsObjectOrPointer())) {
              RAST._IExpr _384_expr;
              Defs._IOwnership _385_recOwned;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _386_recIdents;
              RAST._IExpr _out303;
              Defs._IOwnership _out304;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out305;
              (this).GenExpr(_379_expr, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out303, out _out304, out _out305);
              _384_expr = _out303;
              _385_recOwned = _out304;
              _386_recIdents = _out305;
              r = (((_384_expr).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("is_instance_of"))).ApplyType(Dafny.Sequence<RAST._IType>.FromElements((_383_toTpe).ObjectOrPointerUnderlying()))).Apply0();
              RAST._IExpr _out306;
              Defs._IOwnership _out307;
              (this).FromOwnership(r, _385_recOwned, expectedOwnership, out _out306, out _out307);
              r = _out306;
              resultingOwnership = _out307;
              readIdents = _386_recIdents;
            } else {
              RAST._IExpr _387_expr;
              Defs._IOwnership _388_recOwned;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _389_recIdents;
              RAST._IExpr _out308;
              Defs._IOwnership _out309;
              Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out310;
              (this).GenExpr(_379_expr, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out308, out _out309, out _out310);
              _387_expr = _out308;
              _388_recOwned = _out309;
              _389_recIdents = _out310;
              bool _390_isDatatype;
              _390_isDatatype = (_381_toTyp).IsDatatype();
              bool _391_isGeneralTrait;
              _391_isGeneralTrait = (!(_390_isDatatype)) && ((_381_toTyp).IsGeneralTrait());
              if ((_390_isDatatype) || (_391_isGeneralTrait)) {
                bool _392_isDowncast;
                _392_isDowncast = (_381_toTyp).Extends(_380_fromTyp);
                if (_392_isDowncast) {
                  DAST._IType _393_underlyingType;
                  if (_390_isDatatype) {
                    _393_underlyingType = (_381_toTyp).GetDatatypeType();
                  } else {
                    _393_underlyingType = (_381_toTyp).GetGeneralTraitType();
                  }
                  RAST._IType _394_toTpeRaw;
                  RAST._IType _out311;
                  _out311 = (this).GenType(_393_underlyingType, Defs.GenTypeContext.@default());
                  _394_toTpeRaw = _out311;
                  Std.Wrappers._IOption<RAST._IExpr> _395_toTpeRawDowncastOpt;
                  _395_toTpeRawDowncastOpt = (_394_toTpeRaw).ToDowncastExpr();
                  if ((_395_toTpeRawDowncastOpt).is_Some) {
                    _387_expr = (this).FromGeneralBorrowToSelfBorrow(_387_expr, Defs.Ownership.create_OwnershipBorrowed(), env);
                    if (_390_isDatatype) {
                      _387_expr = ((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("AnyRef"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_any_ref"))).Apply1(_387_expr);
                    }
                    r = (((_395_toTpeRawDowncastOpt).dtor_value).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_is"))).Apply1(_387_expr);
                    _388_recOwned = Defs.Ownership.create_OwnershipOwned();
                  } else {
                    RAST._IExpr _out312;
                    _out312 = (this).Error(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Could not convert "), (_394_toTpeRaw)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(" to a Downcast trait")), (this).InitEmptyExpr());
                    r = _out312;
                  }
                } else {
                  RAST._IExpr _out313;
                  _out313 = (this).Error(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Needs support for upcasting general traits"), (this).InitEmptyExpr());
                  r = _out313;
                }
              } else {
                RAST._IExpr _out314;
                _out314 = (this).Error(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Source and/or target types of type test is/are not Object, Ptr, General trait or Datatype"), (this).InitEmptyExpr());
                r = _out314;
              }
              RAST._IExpr _out315;
              Defs._IOwnership _out316;
              (this).FromOwnership(r, _388_recOwned, expectedOwnership, out _out315, out _out316);
              r = _out315;
              resultingOwnership = _out316;
              readIdents = _389_recIdents;
            }
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_BoolBoundedPool) {
          {
            r = RAST.Expr.create_RawExpr(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("[false, true]"));
            RAST._IExpr _out317;
            Defs._IOwnership _out318;
            (this).FromOwned(r, expectedOwnership, out _out317, out _out318);
            r = _out317;
            resultingOwnership = _out318;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SetBoundedPool) {
          DAST._IExpression _396_of = _source0.dtor_of;
          {
            RAST._IExpr _397_exprGen;
            Defs._IOwnership _398___v132;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _399_recIdents;
            RAST._IExpr _out319;
            Defs._IOwnership _out320;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out321;
            (this).GenExpr(_396_of, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out319, out _out320, out _out321);
            _397_exprGen = _out319;
            _398___v132 = _out320;
            _399_recIdents = _out321;
            r = ((_397_exprGen).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("iter"))).Apply0();
            RAST._IExpr _out322;
            Defs._IOwnership _out323;
            (this).FromOwned(r, expectedOwnership, out _out322, out _out323);
            r = _out322;
            resultingOwnership = _out323;
            readIdents = _399_recIdents;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SeqBoundedPool) {
          DAST._IExpression _400_of = _source0.dtor_of;
          bool _401_includeDuplicates = _source0.dtor_includeDuplicates;
          {
            RAST._IExpr _402_exprGen;
            Defs._IOwnership _403___v133;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _404_recIdents;
            RAST._IExpr _out324;
            Defs._IOwnership _out325;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out326;
            (this).GenExpr(_400_of, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out324, out _out325, out _out326);
            _402_exprGen = _out324;
            _403___v133 = _out325;
            _404_recIdents = _out326;
            r = ((_402_exprGen).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("iter"))).Apply0();
            if (!(_401_includeDuplicates)) {
              r = (((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("itertools"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Itertools"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unique"))).Apply1(r);
            }
            RAST._IExpr _out327;
            Defs._IOwnership _out328;
            (this).FromOwned(r, expectedOwnership, out _out327, out _out328);
            r = _out327;
            resultingOwnership = _out328;
            readIdents = _404_recIdents;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MultisetBoundedPool) {
          DAST._IExpression _405_of = _source0.dtor_of;
          bool _406_includeDuplicates = _source0.dtor_includeDuplicates;
          {
            RAST._IExpr _407_exprGen;
            Defs._IOwnership _408___v134;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _409_recIdents;
            RAST._IExpr _out329;
            Defs._IOwnership _out330;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out331;
            (this).GenExpr(_405_of, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out329, out _out330, out _out331);
            _407_exprGen = _out329;
            _408___v134 = _out330;
            _409_recIdents = _out331;
            r = ((_407_exprGen).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("iter"))).Apply0();
            if (!(_406_includeDuplicates)) {
              r = (((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("itertools"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Itertools"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unique"))).Apply1(r);
            }
            RAST._IExpr _out332;
            Defs._IOwnership _out333;
            (this).FromOwned(r, expectedOwnership, out _out332, out _out333);
            r = _out332;
            resultingOwnership = _out333;
            readIdents = _409_recIdents;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MapBoundedPool) {
          DAST._IExpression _410_of = _source0.dtor_of;
          {
            RAST._IExpr _411_exprGen;
            Defs._IOwnership _412___v135;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _413_recIdents;
            RAST._IExpr _out334;
            Defs._IOwnership _out335;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out336;
            (this).GenExpr(_410_of, selfIdent, env, Defs.Ownership.create_OwnershipBorrowed(), out _out334, out _out335, out _out336);
            _411_exprGen = _out334;
            _412___v135 = _out335;
            _413_recIdents = _out336;
            r = ((((_411_exprGen).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("keys"))).Apply0()).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("iter"))).Apply0();
            readIdents = _413_recIdents;
            RAST._IExpr _out337;
            Defs._IOwnership _out338;
            (this).FromOwned(r, expectedOwnership, out _out337, out _out338);
            r = _out337;
            resultingOwnership = _out338;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_ExactBoundedPool) {
          DAST._IExpression _414_of = _source0.dtor_of;
          {
            RAST._IExpr _415_exprGen;
            Defs._IOwnership _416___v136;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _417_recIdents;
            RAST._IExpr _out339;
            Defs._IOwnership _out340;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out341;
            (this).GenExpr(_414_of, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out339, out _out340, out _out341);
            _415_exprGen = _out339;
            _416___v136 = _out340;
            _417_recIdents = _out341;
            r = ((((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("iter"))).AsExpr()).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("once"))).Apply1(_415_exprGen);
            readIdents = _417_recIdents;
            RAST._IExpr _out342;
            Defs._IOwnership _out343;
            (this).FromOwned(r, expectedOwnership, out _out342, out _out343);
            r = _out342;
            resultingOwnership = _out343;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_IntRange) {
          DAST._IType _418_typ = _source0.dtor_elemType;
          DAST._IExpression _419_lo = _source0.dtor_lo;
          DAST._IExpression _420_hi = _source0.dtor_hi;
          bool _421_up = _source0.dtor_up;
          {
            RAST._IExpr _422_lo;
            Defs._IOwnership _423___v137;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _424_recIdentsLo;
            RAST._IExpr _out344;
            Defs._IOwnership _out345;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out346;
            (this).GenExpr(_419_lo, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out344, out _out345, out _out346);
            _422_lo = _out344;
            _423___v137 = _out345;
            _424_recIdentsLo = _out346;
            RAST._IExpr _425_hi;
            Defs._IOwnership _426___v138;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _427_recIdentsHi;
            RAST._IExpr _out347;
            Defs._IOwnership _out348;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out349;
            (this).GenExpr(_420_hi, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out347, out _out348, out _out349);
            _425_hi = _out347;
            _426___v138 = _out348;
            _427_recIdentsHi = _out349;
            if (_421_up) {
              r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("integer_range"))).AsExpr()).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(_422_lo, _425_hi));
            } else {
              r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("integer_range_down"))).AsExpr()).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(_425_hi, _422_lo));
            }
            if (!((_418_typ).is_Primitive)) {
              RAST._IType _428_tpe;
              RAST._IType _out350;
              _out350 = (this).GenType(_418_typ, Defs.GenTypeContext.@default());
              _428_tpe = _out350;
              r = ((r).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("map"))).Apply1((((((RAST.__default.std).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("convert"))).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Into"))).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(_428_tpe))).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("into")));
            }
            RAST._IExpr _out351;
            Defs._IOwnership _out352;
            (this).FromOwned(r, expectedOwnership, out _out351, out _out352);
            r = _out351;
            resultingOwnership = _out352;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_424_recIdentsLo, _427_recIdentsHi);
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_UnboundedIntRange) {
          DAST._IExpression _429_start = _source0.dtor_start;
          bool _430_up = _source0.dtor_up;
          {
            RAST._IExpr _431_start;
            Defs._IOwnership _432___v139;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _433_recIdentStart;
            RAST._IExpr _out353;
            Defs._IOwnership _out354;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out355;
            (this).GenExpr(_429_start, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out353, out _out354, out _out355);
            _431_start = _out353;
            _432___v139 = _out354;
            _433_recIdentStart = _out355;
            if (_430_up) {
              r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("integer_range_unbounded"))).AsExpr()).Apply1(_431_start);
            } else {
              r = (((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("integer_range_down_unbounded"))).AsExpr()).Apply1(_431_start);
            }
            RAST._IExpr _out356;
            Defs._IOwnership _out357;
            (this).FromOwned(r, expectedOwnership, out _out356, out _out357);
            r = _out356;
            resultingOwnership = _out357;
            readIdents = _433_recIdentStart;
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_MapBuilder) {
          DAST._IType _434_keyType = _source0.dtor_keyType;
          DAST._IType _435_valueType = _source0.dtor_valueType;
          {
            RAST._IType _436_kType;
            RAST._IType _out358;
            _out358 = (this).GenType(_434_keyType, Defs.GenTypeContext.@default());
            _436_kType = _out358;
            RAST._IType _437_vType;
            RAST._IType _out359;
            _out359 = (this).GenType(_435_valueType, Defs.GenTypeContext.@default());
            _437_vType = _out359;
            r = (((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("MapBuilder"))).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(_436_kType, _437_vType))).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("new"))).Apply0();
            RAST._IExpr _out360;
            Defs._IOwnership _out361;
            (this).FromOwned(r, expectedOwnership, out _out360, out _out361);
            r = _out360;
            resultingOwnership = _out361;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            return ;
          }
          goto after_match0;
        }
      }
      {
        if (_source0.is_SetBuilder) {
          DAST._IType _438_elemType = _source0.dtor_elemType;
          {
            RAST._IType _439_eType;
            RAST._IType _out362;
            _out362 = (this).GenType(_438_elemType, Defs.GenTypeContext.@default());
            _439_eType = _out362;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
            r = (((((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("SetBuilder"))).AsExpr()).ApplyType(Dafny.Sequence<RAST._IType>.FromElements(_439_eType))).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("new"))).Apply0();
            RAST._IExpr _out363;
            Defs._IOwnership _out364;
            (this).FromOwned(r, expectedOwnership, out _out363, out _out364);
            r = _out363;
            resultingOwnership = _out364;
            return ;
          }
          goto after_match0;
        }
      }
      {
        DAST._IType _440_elemType = _source0.dtor_elemType;
        DAST._IExpression _441_collection = _source0.dtor_collection;
        bool _442_is__forall = _source0.dtor_is__forall;
        DAST._IExpression _443_lambda = _source0.dtor_lambda;
        {
          RAST._IType _444_tpe;
          RAST._IType _out365;
          _out365 = (this).GenType(_440_elemType, Defs.GenTypeContext.@default());
          _444_tpe = _out365;
          RAST._IExpr _445_collectionGen;
          Defs._IOwnership _446___v140;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _447_recIdents;
          RAST._IExpr _out366;
          Defs._IOwnership _out367;
          Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out368;
          (this).GenExpr(_441_collection, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out366, out _out367, out _out368);
          _445_collectionGen = _out366;
          _446___v140 = _out367;
          _447_recIdents = _out368;
          Dafny.ISequence<DAST._IAttribute> _448_extraAttributes;
          _448_extraAttributes = Dafny.Sequence<DAST._IAttribute>.FromElements();
          if ((((((_441_collection).is_IntRange) || ((_441_collection).is_UnboundedIntRange)) || ((_441_collection).is_SeqBoundedPool)) || ((_441_collection).is_ExactBoundedPool)) || ((_441_collection).is_MultisetBoundedPool)) {
            _448_extraAttributes = Dafny.Sequence<DAST._IAttribute>.FromElements(Defs.__default.AttributeOwned);
          }
          if ((_443_lambda).is_Lambda) {
            Dafny.ISequence<DAST._IFormal> _449_formals;
            _449_formals = (_443_lambda).dtor_params;
            Dafny.ISequence<DAST._IFormal> _450_newFormals;
            _450_newFormals = Dafny.Sequence<DAST._IFormal>.FromElements();
            BigInteger _hi16 = new BigInteger((_449_formals).Count);
            for (BigInteger _451_i = BigInteger.Zero; _451_i < _hi16; _451_i++) {
              var _pat_let_tv0 = _448_extraAttributes;
              var _pat_let_tv1 = _449_formals;
              _450_newFormals = Dafny.Sequence<DAST._IFormal>.Concat(_450_newFormals, Dafny.Sequence<DAST._IFormal>.FromElements(Dafny.Helpers.Let<DAST._IFormal, DAST._IFormal>((_449_formals).Select(_451_i), _pat_let75_0 => Dafny.Helpers.Let<DAST._IFormal, DAST._IFormal>(_pat_let75_0, _452_dt__update__tmp_hMyj563y__0 => Dafny.Helpers.Let<Dafny.ISequence<DAST._IAttribute>, DAST._IFormal>(Dafny.Sequence<DAST._IAttribute>.Concat(_pat_let_tv0, ((_pat_let_tv1).Select(_451_i)).dtor_attributes), _pat_let76_0 => Dafny.Helpers.Let<Dafny.ISequence<DAST._IAttribute>, DAST._IFormal>(_pat_let76_0, _453_dt__update_hattributes_hMyj563y__0 => DAST.Formal.create((_452_dt__update__tmp_hMyj563y__0).dtor_name, (_452_dt__update__tmp_hMyj563y__0).dtor_typ, _453_dt__update_hattributes_hMyj563y__0)))))));
            }
            DAST._IExpression _454_newLambda;
            DAST._IExpression _455_dt__update__tmp_hMyj563y__1 = _443_lambda;
            Dafny.ISequence<DAST._IFormal> _456_dt__update_hparams_hMyj563y__0 = _450_newFormals;
            _454_newLambda = DAST.Expression.create_Lambda(_456_dt__update_hparams_hMyj563y__0, (_455_dt__update__tmp_hMyj563y__1).dtor_retType, (_455_dt__update__tmp_hMyj563y__1).dtor_body);
            RAST._IExpr _457_lambdaGen;
            Defs._IOwnership _458___v141;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _459_recLambdaIdents;
            RAST._IExpr _out369;
            Defs._IOwnership _out370;
            Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out371;
            (this).GenExpr(_454_newLambda, selfIdent, env, Defs.Ownership.create_OwnershipOwned(), out _out369, out _out370, out _out371);
            _457_lambdaGen = _out369;
            _458___v141 = _out370;
            _459_recLambdaIdents = _out371;
            Dafny.ISequence<Dafny.Rune> _460_fn;
            if (_442_is__forall) {
              _460_fn = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("all");
            } else {
              _460_fn = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("any");
            }
            r = ((_445_collectionGen).Sel(_460_fn)).Apply1(((_457_lambdaGen).Sel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("as_ref"))).Apply0());
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.Union(_447_recIdents, _459_recLambdaIdents);
          } else {
            RAST._IExpr _out372;
            _out372 = (this).Error(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Quantifier without an inline lambda"), (this).InitEmptyExpr());
            r = _out372;
            readIdents = Dafny.Set<Dafny.ISequence<Dafny.Rune>>.FromElements();
          }
          RAST._IExpr _out373;
          Defs._IOwnership _out374;
          (this).FromOwned(r, expectedOwnership, out _out373, out _out374);
          r = _out373;
          resultingOwnership = _out374;
        }
      }
    after_match0: ;
    }
    public RAST._IExpr InitEmptyExpr() {
      return RAST.Expr.create_RawExpr(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""));
    }
    public RAST._IExpr Error(Dafny.ISequence<Dafny.Rune> message, RAST._IExpr defaultExpr)
    {
      RAST._IExpr r = RAST.Expr.Default();
      if ((this.error).is_None) {
        (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(message);
      }
      r = RAST.Expr.create_UnaryOp(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("/*"), message), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("*/")), defaultExpr, DAST.Format.UnaryOpFormat.create_NoFormat());
      return r;
    }
    public Dafny.ISequence<Dafny.Rune> Compile(Dafny.ISequence<DAST._IModule> p, Dafny.ISequence<Dafny.ISequence<Dafny.Rune>> externalFiles)
    {
      Dafny.ISequence<Dafny.Rune> s = Dafny.Sequence<Dafny.Rune>.Empty;
      s = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("#![allow(warnings, unconditional_panic)]\n");
      s = Dafny.Sequence<Dafny.Rune>.Concat(s, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("#![allow(nonstandard_style)]\n"));
      s = Dafny.Sequence<Dafny.Rune>.Concat(s, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("#![cfg_attr(any(), rustfmt::skip)]\n"));
      Dafny.ISequence<RAST._IModDecl> _0_externUseDecls;
      _0_externUseDecls = Dafny.Sequence<RAST._IModDecl>.FromElements();
      BigInteger _hi0 = new BigInteger((externalFiles).Count);
      for (BigInteger _1_i = BigInteger.Zero; _1_i < _hi0; _1_i++) {
        Dafny.ISequence<Dafny.Rune> _2_externalFile;
        _2_externalFile = (externalFiles).Select(_1_i);
        Dafny.ISequence<Dafny.Rune> _3_externalMod;
        _3_externalMod = _2_externalFile;
        if (((new BigInteger((_2_externalFile).Count)) > (new BigInteger(3))) && (((_2_externalFile).Drop((new BigInteger((_2_externalFile).Count)) - (new BigInteger(3)))).Equals(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(".rs")))) {
          _3_externalMod = (_2_externalFile).Subsequence(BigInteger.Zero, (new BigInteger((_2_externalFile).Count)) - (new BigInteger(3)));
        } else {
          (this).error = Std.Wrappers.Option<Dafny.ISequence<Dafny.Rune>>.create_Some(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Unrecognized external file "), _2_externalFile), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(". External file must be *.rs files")));
        }
        if (((this).rootType).is_RootCrate) {
          RAST._IMod _4_externMod;
          _4_externMod = RAST.Mod.create_ExternMod(_3_externalMod);
          s = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(s, (_4_externMod)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("\n"));
        }
        _0_externUseDecls = Dafny.Sequence<RAST._IModDecl>.Concat(_0_externUseDecls, Dafny.Sequence<RAST._IModDecl>.FromElements(RAST.ModDecl.create_UseDecl(RAST.Use.create(RAST.Visibility.create_PUB(), ((RAST.__default.crate).MSel(_3_externalMod)).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("*"))))));
      }
      if (!(_0_externUseDecls).Equals(Dafny.Sequence<RAST._IModDecl>.FromElements())) {
        s = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(s, (RAST.Mod.create_Mod(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Flattens all imported externs so that they can be accessed from this module"), Dafny.Sequence<RAST._IAttribute>.FromElements(), Defs.__default.DAFNY__EXTERN__MODULE, _0_externUseDecls))._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString("\n"));
      }
      DafnyCompilerRustUtils._ISeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule> _5_allModules;
      _5_allModules = DafnyCompilerRustUtils.SeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule>.Empty();
      BigInteger _hi1 = new BigInteger((p).Count);
      for (BigInteger _6_i = BigInteger.Zero; _6_i < _hi1; _6_i++) {
        DafnyCompilerRustUtils._ISeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule> _7_m;
        DafnyCompilerRustUtils._ISeqMap<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule> _out0;
        _out0 = (this).GenModule((p).Select(_6_i), Dafny.Sequence<Dafny.ISequence<Dafny.Rune>>.FromElements());
        _7_m = _out0;
        _5_allModules = DafnyCompilerRustUtils.GatheringModule.MergeSeqMap(_5_allModules, _7_m);
      }
      BigInteger _hi2 = new BigInteger(((_5_allModules).dtor_keys).Count);
      for (BigInteger _8_i = BigInteger.Zero; _8_i < _hi2; _8_i++) {
        if (!((_5_allModules).dtor_values).Contains(((_5_allModules).dtor_keys).Select(_8_i))) {
          goto continue_11;
        }
        RAST._IMod _9_m;
        _9_m = (Dafny.Map<Dafny.ISequence<Dafny.Rune>, DafnyCompilerRustUtils._IGatheringModule>.Select((_5_allModules).dtor_values,((_5_allModules).dtor_keys).Select(_8_i))).ToRust();
        BigInteger _hi3 = new BigInteger((this.optimizations).Count);
        for (BigInteger _10_j = BigInteger.Zero; _10_j < _hi3; _10_j++) {
          _9_m = Dafny.Helpers.Id<Func<RAST._IMod, RAST._IMod>>((this.optimizations).Select(_10_j))(_9_m);
        }
        s = Dafny.Sequence<Dafny.Rune>.Concat(s, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("\n"));
        s = Dafny.Sequence<Dafny.Rune>.Concat(s, (_9_m)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("")));
      continue_11: ;
      }
    after_11: ;
      return s;
    }
    public Dafny.ISequence<Dafny.Rune> EmitCallToMain(DAST._IExpression companion, Dafny.ISequence<Dafny.Rune> mainMethodName, bool hasArgs)
    {
      Dafny.ISequence<Dafny.Rune> s = Dafny.Sequence<Dafny.Rune>.Empty;
      s = Dafny.Sequence<Dafny.Rune>.UnicodeFromString("\nfn main() {");
      if (hasArgs) {
        s = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(s, Dafny.Sequence<Dafny.Rune>.UnicodeFromString(@"
  let args: Vec<String> = ::std::env::args().collect();
  let dafny_args =
    ::dafny_runtime::dafny_runtime_conversions::vec_to_dafny_sequence(
    &args, |s| 
  ::dafny_runtime::dafny_runtime_conversions::")), (this).conversions), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(@"::string_to_dafny_string(s));
  "));
      }
      RAST._IExpr _0_call;
      Defs._IOwnership _1___v142;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _2___v143;
      RAST._IExpr _out0;
      Defs._IOwnership _out1;
      Dafny.ISet<Dafny.ISequence<Dafny.Rune>> _out2;
      (this).GenExpr(companion, Defs.SelfInfo.create_NoSelf(), Defs.Environment.Empty(), Defs.Ownership.create_OwnershipOwned(), out _out0, out _out1, out _out2);
      _0_call = _out0;
      _1___v142 = _out1;
      _2___v143 = _out2;
      _0_call = (_0_call).FSel(mainMethodName);
      if (hasArgs) {
        _0_call = (_0_call).Apply1(RAST.__default.Borrow(RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("dafny_args"))));
      } else {
        _0_call = (_0_call).Apply(Dafny.Sequence<RAST._IExpr>.FromElements());
      }
      s = Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.Concat(s, (_0_call)._ToString(Dafny.Sequence<Dafny.Rune>.UnicodeFromString(""))), Dafny.Sequence<Dafny.Rune>.UnicodeFromString(";\n}"));
      return s;
    }
    public Defs._IRootType _rootType {get; set;}
    public Defs._IRootType rootType { get {
      return this._rootType;
    } }
    public RAST._IPath thisFile { get {
      if (((this).rootType).is_RootCrate) {
        return RAST.__default.crate;
      } else {
        return (RAST.__default.crate).MSel(((this).rootType).dtor_moduleName);
      }
    } }
    public Defs._ICharType _charType {get; set;}
    public Defs._ICharType charType { get {
      return this._charType;
    } }
    public Dafny.ISequence<Dafny.Rune> DafnyChar { get {
      if (((this).charType).is_UTF32) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("DafnyChar");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("DafnyCharUTF16");
      }
    } }
    public Dafny.ISequence<Dafny.Rune> conversions { get {
      if (((this).charType).is_UTF32) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unicode_chars_true");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unicode_chars_false");
      }
    } }
    public RAST._IType DafnyCharUnderlying { get {
      if (((this).charType).is_UTF32) {
        return RAST.__default.RawType(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("char"));
      } else {
        return RAST.__default.RawType(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("u16"));
      }
    } }
    public Dafny.ISequence<Dafny.Rune> string__of { get {
      if (((this).charType).is_UTF32) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("string_of");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("string_utf16_of");
      }
    } }
    public Defs._IPointerType _pointerType {get; set;}
    public Defs._IPointerType pointerType { get {
      return this._pointerType;
    } }
    public Dafny.ISequence<Dafny.Rune> allocate { get {
      if (((this).pointerType).is_Raw) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("allocate");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("allocate_object");
      }
    } }
    public Dafny.ISequence<Dafny.Rune> allocate__fn { get {
      return Dafny.Sequence<Dafny.Rune>.Concat(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("_"), (this).allocate);
    } }
    public Dafny.ISequence<Dafny.Rune> update__field__uninit__macro { get {
      if (((this).pointerType).is_Raw) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("update_field_uninit!");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("update_field_uninit_object!");
      }
    } }
    public Dafny.ISequence<Dafny.Rune> update__field__mut__uninit__macro { get {
      if (((this).pointerType).is_Raw) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("update_field_mut_uninit!");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("update_field_mut_uninit_object!");
      }
    } }
    public RAST._IExpr thisInConstructor { get {
      if (((this).pointerType).is_Raw) {
        return RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this"));
      } else {
        return (RAST.Expr.create_Identifier(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("this"))).Clone();
      }
    } }
    public Dafny.ISequence<Dafny.Rune> array__construct { get {
      if (((this).pointerType).is_Raw) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("construct");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("construct_object");
      }
    } }
    public RAST._IExpr modify__macro { get {
      return ((RAST.__default.dafny__runtime).MSel(((((this).pointerType).is_Raw) ? (Dafny.Sequence<Dafny.Rune>.UnicodeFromString("modify!")) : (Dafny.Sequence<Dafny.Rune>.UnicodeFromString("md!"))))).AsExpr();
    } }
    public RAST._IExpr read__macro { get {
      return ((RAST.__default.dafny__runtime).MSel(((((this).pointerType).is_Raw) ? (Dafny.Sequence<Dafny.Rune>.UnicodeFromString("read!")) : (Dafny.Sequence<Dafny.Rune>.UnicodeFromString("rd!"))))).AsExpr();
    } }
    public Dafny.ISequence<Dafny.Rune> placebos__usize { get {
      if (((this).pointerType).is_Raw) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("placebos_usize");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("placebos_usize_object");
      }
    } }
    public Dafny.ISequence<Dafny.Rune> update__field__if__uninit__macro { get {
      if (((this).pointerType).is_Raw) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("update_field_if_uninit!");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("update_field_if_uninit_object!");
      }
    } }
    public Dafny.ISequence<Dafny.Rune> update__field__mut__if__uninit__macro { get {
      if (((this).pointerType).is_Raw) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("update_field_mut_if_uninit!");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("update_field_mut_if_uninit_object!");
      }
    } }
    public Dafny.ISequence<Dafny.Rune> Upcast { get {
      if (((this).pointerType).is_Raw) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Upcast");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("UpcastObject");
      }
    } }
    public Dafny.ISequence<Dafny.Rune> UpcastFnMacro { get {
      return Dafny.Sequence<Dafny.Rune>.Concat((this).Upcast, Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Fn!"));
    } }
    public Dafny.ISequence<Dafny.Rune> upcast { get {
      if (((this).pointerType).is_Raw) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("upcast");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("upcast_object");
      }
    } }
    public Dafny.ISequence<Dafny.Rune> downcast { get {
      if (((this).pointerType).is_Raw) {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("cast!");
      } else {
        return Dafny.Sequence<Dafny.Rune>.UnicodeFromString("cast_object!");
      }
    } }
    public Defs._ISyncType _syncType {get; set;}
    public Defs._ISyncType syncType { get {
      return this._syncType;
    } }
    public RAST._IPath rcPath { get {
      if (((this).syncType).is_NoSync) {
        return RAST.__default.RcPath;
      } else {
        return RAST.__default.ArcPath;
      }
    } }
    public RAST._IType rcType { get {
      return ((this).rcPath).AsType();
    } }
    public RAST._IExpr rcExpr { get {
      return ((this).rcPath).AsExpr();
    } }
    public Func<RAST._IType, RAST._IType> rc { get {
      return ((System.Func<RAST._IType, RAST._IType>)((_0_underlying) => {
        return ((this).rcType).Apply(Dafny.Sequence<RAST._IType>.FromElements(_0_underlying));
      }));
    } }
    public Func<RAST._IExpr, RAST._IExpr> rcNew { get {
      return ((System.Func<RAST._IExpr, RAST._IExpr>)((_0_underlying) => {
        return (((this).rcExpr).FSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("new"))).Apply(Dafny.Sequence<RAST._IExpr>.FromElements(_0_underlying));
      }));
    } }
    public RAST._IType SyncSendType { get {
      return RAST.Type.create_IntersectionType(RAST.__default.SyncType, RAST.__default.SendType);
    } }
    public RAST._IType AnyTrait { get {
      if (((this).syncType).is_NoSync) {
        return ((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Any"))).AsType();
      } else {
        return RAST.Type.create_IntersectionType(((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("Any"))).AsType(), (this).SyncSendType);
      }
    } }
    public RAST._IExpr _rcDatatypeThis {get; set;}
    public RAST._IExpr rcDatatypeThis { get {
      return this._rcDatatypeThis;
    } }
    public RAST._IExpr _borrowedRcDatatypeThis {get; set;}
    public RAST._IExpr borrowedRcDatatypeThis { get {
      return this._borrowedRcDatatypeThis;
    } }
    public RAST._IExpr read__mutable__field__macro { get {
      return ((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("read_field!"))).AsExpr();
    } }
    public RAST._IExpr modify__mutable__field__macro { get {
      return ((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("modify_field!"))).AsExpr();
    } }
    public RAST._IType DynAny { get {
      return ((RAST.__default.dafny__runtime).MSel(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("DynAny"))).AsType();
    } }
  }
} // end of namespace DCOMP