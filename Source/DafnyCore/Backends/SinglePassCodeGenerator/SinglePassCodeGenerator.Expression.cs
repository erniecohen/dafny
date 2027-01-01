//-----------------------------------------------------------------------------
//
// Copyright (C) Microsoft Corporation.  All Rights Reserved.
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
using DafnyCore;
using JetBrains.Annotations;
using Microsoft.BaseTypes;
using static Microsoft.Dafny.GeneratorErrors;

namespace Microsoft.Dafny.Compilers {
  public abstract partial class SinglePassCodeGenerator {

    protected virtual void EmitIntegerBitwise(ConversionExpr expression, bool inLetExprBody,
      ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      Error(ErrorId.c_unsupported_feature, expression.Origin, wr,
        "this target cannot compile integer bitwise operators");
    }

    public virtual Type GetRuntimeType(Type tpe) {
      return tpe.GetRuntimeType();
    }

    public virtual void EmitExpr(Expression expr, bool inLetExprBody, ConcreteSyntaxTree wr,
      ConcreteSyntaxTree wStmts) {
      switch (expr) {
        case LiteralExpr literalExpr: {
            LiteralExpr e = literalExpr;
            EmitLiteralExpr(wr, e);
            break;
          }
        case ThisExpr: {
            if (thisContext != null) {
              var instantiatedType = expr.Type.Subst(thisContext.ParentFormalTypeParametersToActuals);
              var contextType = UserDefinedType.FromTopLevelDecl(expr.Origin, thisContext);
              if (contextType.ResolvedClass is ClassLikeDecl { NonNullTypeDecl: { } } cls) {
                contextType = UserDefinedType.FromTopLevelDecl(expr.Origin, cls.NonNullTypeDecl);
              }

              wr = EmitCoercionIfNecessary(contextType, instantiatedType, expr.Origin, wr);
            }

            EmitThis(wr);
            break;
          }
        case IdentifierExpr identifierExpr: {
            var e = identifierExpr;
            if (inLetExprBody && !(e.Var is BoundVar)) {
              // copy variable to a temp since
              //   - C# doesn't allow out param in letExpr body, and
              //   - Java doesn't allow any non-final variable in letExpr body.
              var name = ProtectedFreshId("_pat_let_tv");
              EmitIdentifier(name, wr);
              DeclareLocalVar(name, null, null, false, IdName(e.Var), copyInstrWriters.Peek(), e.Type);
            } else {
              EmitIdentifier(IdName(e.Var), wr);
            }

            break;
          }
        case SetDisplayExpr displayExpr: {
            var e = displayExpr;
            var setType = e.Type.NormalizeToAncestorType().AsSetType;
            EmitCollectionDisplay(setType, e.Origin, WithIntegerRepresentation(e.Elements, setType.Arg), inLetExprBody, wr, wStmts);
            break;
          }
        case MultiSetDisplayExpr displayExpr: {
            var e = displayExpr;
            var multiSetType = e.Type.NormalizeToAncestorType().AsMultiSetType;
            EmitCollectionDisplay(multiSetType, e.Origin, WithIntegerRepresentation(e.Elements, multiSetType.Arg), inLetExprBody, wr,
              wStmts);
            break;
          }
        case SeqDisplayExpr displayExpr: {
            var e = displayExpr;
            var seqType = e.Type.NormalizeToAncestorType().AsSeqType;
            EmitCollectionDisplay(seqType, e.Origin, WithIntegerRepresentation(e.Elements, seqType.Arg), inLetExprBody, wr, wStmts);
            break;
          }
        case MapDisplayExpr displayExpr: {
            var e = displayExpr;
            var mapType = e.Type.NormalizeToAncestorType().AsMapType;
            var entries = e.Elements.Select(entry => {
              var key = WithIntegerRepresentation(entry.A, mapType.Domain);
              var value = WithIntegerRepresentation(entry.B, mapType.Range);
              return key == entry.A && value == entry.B ? entry : new MapDisplayEntry(key, value);
            }).ToList();
            EmitMapDisplay(mapType, e.Origin, entries, inLetExprBody, wr, wStmts);
            break;
          }
        case MemberSelectExpr selectExpr: {
            MemberSelectExpr e = selectExpr;
            if (e.Member is SpecialField { SpecialId: SpecialField.ID.BoundedErase }) {
              // A bounded callable compiles to its function value (issue 266).
              TrParenExpr(e.Obj, wr, inLetExprBody, wStmts);
            } else if (e.Member is Field field and (ConstantField or SpecialField)) {
              string preStr;
              string postStr;
              if (field is SpecialField specialField) {
                GetSpecialFieldInfo(specialField.SpecialId, specialField.IdParam, e.Obj.Type, out var compiledName, out preStr,
                  out postStr);
              } else {
                preStr = "";
                postStr = "";
              }
              wr.Write(preStr);

              if (field.IsStatic && !SupportsStaticsInGenericClasses && field.EnclosingClass.TypeArgs.Count != 0) {
                var typeArgs = e.TypeApplicationAtEnclosingClass;
                Contract.Assert(typeArgs.Count == field.EnclosingClass.TypeArgs.Count);
                var w = EmitCoercionIfNecessary(field.Type, e.Type, e.Origin, wr);
                w.Write("{0}.", TypeName_Companion(e.Obj.Type, wr, e.Origin, field));
                EmitNameAndActualTypeArgs(IdName(e.Member), typeArgs, e.Origin, null, false, w);
                var tas = TypeArgumentInstantiation.ListFromClass(field.EnclosingClass, typeArgs);
                EmitTypeDescriptorsActuals(tas, e.Origin, w.ForkInParens());
              } else {
                var receiver = WithTypeOfInheritedMember(e.Obj, field);
                void WriteObj(ConcreteSyntaxTree w) {
                  //Contract.Assert(!sf.IsStatic);
                  w = EmitCoercionIfNecessary(receiver.Type, UserDefinedType.UpcastToMemberEnclosingType(receiver.Type, e.Member),
                    e.Origin, w);
                  TrParenExpr(receiver, w, inLetExprBody, wStmts);
                }

                var typeArgs = CombineAllTypeArguments(e.Member, e.TypeApplicationAtEnclosingClass,
                  e.TypeApplicationJustMember);
                EmitMemberSelect(WriteObj, receiver.Type, e.Member, typeArgs, e.TypeArgumentSubstitutionsWithParents(),
                  selectExpr.Type).EmitRead(wr);
              }

              wr.Write(postStr);
            } else {
              var typeArgs =
                CombineAllTypeArguments(e.Member, e.TypeApplicationAtEnclosingClass, e.TypeApplicationJustMember);
              var typeMap = e.TypeArgumentSubstitutionsWithParents();
              var customReceiver = NeedsCustomReceiverNotTrait(e.Member);
              if (!customReceiver && !e.Member.IsStatic) {
                Action<ConcreteSyntaxTree> obj;
                var receiver = WithTypeOfInheritedMember(e.Obj, e.Member);
                if (receiver.Type.HasFatPointer && e.Member.EnclosingClass is TraitDecl) {
                  // the target function is a member of the boxed value
                  var traitType = UserDefinedType.UpcastToMemberEnclosingType(receiver.Type, e.Member);
                  receiver = new ConversionExpr(e.Obj.Origin, receiver, traitType) { Type = traitType };
                }
                // The eta conversion here is to avoid capture of the receiver, because the call to EmitMemberSelect below may generate
                // a lambda expression in the target language.
                if (e.Member is Function && typeArgs.Count != 0) {
                  // need to eta-expand wrap the receiver
                  var etaReceiver = ProtectedFreshId("_eta_this");
                  wr = CreateIIFE_ExprBody(etaReceiver, receiver.Type, receiver.Origin, receiver, inLetExprBody, e.Type.Subst(typeMap),
                    e.Origin, wr, ref wStmts);
                  obj = w => EmitIdentifier(etaReceiver, w);
                } else {
                  obj = w => EmitExpr(receiver, inLetExprBody, w, wStmts);
                }

                EmitMemberSelect(obj, receiver.Type, e.Member, typeArgs, typeMap, selectExpr.Type).EmitRead(wr);
              } else {
                string customReceiverName = null;
                if (customReceiver && e.Member is Function) {
                  // need to eta-expand wrap the receiver
                  customReceiverName = ProtectedFreshId("_eta_this");
                  var receiver = WithTypeOfInheritedMember(e.Obj, e.Member);
                  wr = CreateIIFE_ExprBody(customReceiverName, receiver.Type, receiver.Origin, receiver, inLetExprBody,
                    e.Type.Subst(typeMap), e.Origin, wr, ref wStmts);
                }

                Action<ConcreteSyntaxTree> obj = w => EmitTypeName_Companion(e.Obj.Type, w, wr, e.Origin, e.Member);
                EmitMemberSelect(obj, e.Obj.Type, e.Member, typeArgs, typeMap, selectExpr.Type, customReceiverName).EmitRead(wr);
              }
            }

            break;
          }
        case SeqSelectExpr selectExpr: {
            SeqSelectExpr e = selectExpr;
            Contract.Assert(e.Seq.Type != null);
            if (e.Seq.Type.IsArrayType) {
              if (e.SelectOne) {
                Contract.Assert(e.E0 != null && e.E1 == null);
                var w = EmitArraySelect([e.E0], e.Type, inLetExprBody, wr, wStmts);
                w = EmitCoercionIfNecessary(
                  e.Seq.Type,
                  e.Seq.Type.IsNonNullRefType || !e.Seq.Type.IsRefType
                    ? null
                    : UserDefinedType.CreateNonNullType((UserDefinedType)e.Seq.Type.NormalizeExpand()),
                  e.Origin,
                  w
                );
                TrParenExpr(e.Seq, w, inLetExprBody, wStmts);
              } else {
                EmitSeqSelectRange(e.Seq, e.E0, e.E1, true, inLetExprBody, wr, wStmts);
              }
            } else if (e.SelectOne) {
              Contract.Assert(e.E0 != null && e.E1 == null);
              var source = e.Seq.Type.NormalizeToAncestorType();
              if (source is MultiSetType multiset && HasDifferentIntegerRepresentation(e.E0.Type, multiset.Arg)) {
                EmitMultisetSelect(e, multiset, inLetExprBody, wr, wStmts);
              } else {
                var index = source is MapType map ? WithIntegerRepresentation(e.E0, map.Domain) : e.E0;
                EmitIndexCollectionSelect(e.Seq, index, inLetExprBody, wr, wStmts);
              }
            } else {
              EmitSeqSelectRange(e.Seq, e.E0, e.E1, false, inLetExprBody, wr, wStmts);
            }

            break;
          }
        case SeqConstructionExpr constructionExpr: {
            var e = constructionExpr;
            EmitSeqConstructionExpr(e, inLetExprBody, wr, wStmts);
            break;
          }
        case MultiSetFormingExpr formingExpr: {
            EmitMultiSetFormingExpr(AdaptMultisetSource(formingExpr, formingExpr.Type), inLetExprBody, wr, wStmts);
            break;
          }
        case MultiSelectExpr selectExpr: {
            MultiSelectExpr e = selectExpr;
            WriteCast(TypeName(e.Type.NormalizeExpand(), wr, e.Origin), wr);
            var w = EmitArraySelect(e.Indices, e.Type, inLetExprBody, wr, wStmts);
            TrParenExpr(e.Array, w, inLetExprBody, wStmts);
            break;
          }
        case SeqUpdateExpr updateExpr: {
            SeqUpdateExpr e = updateExpr;
            var collectionType = e.Type.NormalizeToAncestorType().AsCollectionType;
            Contract.Assert(collectionType != null);
            var sourceType = e.Seq.Type.NormalizeToAncestorType().AsCollectionType;
            if (HasDifferentIntegerRepresentation(sourceType, collectionType)) {
              // Perform the update with the receiver's representation, where the
              // verifier checks the index and value. Then adapt the result.
              var update = new SeqUpdateExpr(e.Origin, e.Seq, e.Index, e.Value) { Type = sourceType };
              EmitExpr(WithStructuredIntegerRepresentation(update, collectionType), inLetExprBody, wr, wStmts);
              break;
            }
            var index = collectionType is SeqType ? e.Index : WithIntegerRepresentation(e.Index, collectionType.Arg);
            var valueType = collectionType is MultiSetType ? Type.Int : collectionType.ValueArg;
            var value = WithIntegerRepresentation(e.Value, valueType);
            EmitIndexCollectionUpdate(e.Seq, index, value, collectionType, inLetExprBody, wr, wStmts);
            break;
          }
        case DatatypeUpdateExpr updateExpr: {
            var e = updateExpr;
            if (e.Members.All(member => member.IsGhost)) {
              // all fields to be updated are ghost, which doesn't change the value
              EmitExpr(e.Root, inLetExprBody, wr, wStmts);
              return;
            }

            if (DatatypeWrapperEraser.IsErasableDatatypeWrapper(Options, e.Root.Type.AsDatatype, out var dtor)) {
              var i = e.Members.IndexOf(dtor);
              if (0 <= i) {
                // the datatype is an erasable wrapper and its core destructor is part of the update (which implies everything else must be a ghost),
                // so proceed as with the rhs
                Contract.Assert(Enumerable.Range(0, e.Members.Count).All(j => j == i || e.Members[j].IsGhost));
                Contract.Assert(e.Members.Count == e.Updates.Count);
                var rhs = e.Updates[i].Item3;
                var dtorType = dtor.Type.Subst(TypeParameter.SubstitutionMap(e.Root.Type.AsDatatype.TypeArgs, e.Type.NormalizeExpand().TypeArgs));
                EmitExpr(WithIntegerRepresentation(rhs, dtorType), inLetExprBody, wr, wStmts);
                return;
              }
            }

            // the optimized cases don't apply, so proceed according to the desugaring
            EmitExpr(e.ResolvedExpression, inLetExprBody, wr, wStmts);
            break;
          }
        case FunctionCallExpr callExpr: {
            FunctionCallExpr e = callExpr;

            void EmitExpr(Expression e2, ConcreteSyntaxTree wr2, bool inLetExpr, ConcreteSyntaxTree wStmts2) {
              this.EmitExpr(e2, inLetExpr, wr2, wStmts2);
            }

            if (e.Function is SpecialFunction) {
              CompileSpecialFunctionCallExpr(e, wr, inLetExprBody, wStmts, EmitExpr);
            } else {
              CompileFunctionCallExpr(e, wr, inLetExprBody, wStmts, EmitExpr);
            }

            break;
          }
        case ApplyExpr applyExpr: {
            var e = applyExpr;
            var formalTypes = e.Function.Type.AsArrowType.Args;
            var arguments = e.Args.Select((arg, i) => WithIntegerRepresentation(arg, formalTypes[i])).ToList();
            EmitApplyExpr(e.Function.Type, e.Origin, e.Function, arguments, inLetExprBody, wr, wStmts);
            break;
          }
        case DatatypeValue value: {
            var dtv = value;
            Contract.Assert(dtv.Ctor != null); // since dtv has been successfully resolved

            if (DatatypeWrapperEraser.IsErasableDatatypeWrapper(Options, dtv.Ctor.EnclosingDatatype, out var dtor)) {
              var i = dtv.Ctor.Destructors.IndexOf(dtor);
              Contract.Assert(0 <= i);
              var argument = dtv.Arguments[i];
              var dtorType = dtor.Type.Subst(TypeParameter.SubstitutionMap(dtv.Ctor.EnclosingDatatype.TypeArgs, dtv.InferredTypeArgs));
              var wArgument = EmitTypeArgumentCast(argument.Type, dtorType, argument.Origin, wr);
              EmitExpr(WithIntegerRepresentation(argument, dtorType), inLetExprBody, wArgument, wStmts);
              return;
            }

            var wrArgumentList = new ConcreteSyntaxTree();
            var wTypeDescriptorArguments = new ConcreteSyntaxTree();
            var typeSubst = TypeParameter.SubstitutionMap(dtv.Ctor.EnclosingDatatype.TypeArgs, dtv.InferredTypeArgs);
            string sep = "";
            Contract.Assert(dtv.Ctor.EnclosingDatatype.TypeArgs.Count == dtv.InferredTypeArgs.Count);
            WriteTypeDescriptors(dtv.Ctor.EnclosingDatatype, dtv.InferredTypeArgs, wTypeDescriptorArguments, ref sep);
            sep = "";
            for (var i = 0; i < dtv.Arguments.Count; i++) {
              var formal = dtv.Ctor.Formals[i];
              if (!formal.IsGhost) {
                wrArgumentList.Write(sep);
                var formalType = dtv.Ctor.Formals[i].Type.Subst(typeSubst);
                var argument = WithIntegerRepresentation(dtv.Arguments[i], formalType);
                var w = EmitCoercionIfNecessary(from: argument.Type, to: formalType,
                  toOrig: dtv.Ctor.Formals[i].Type, tok: dtv.Origin, wr: wrArgumentList);
                w = EmitDowncastIfNecessary(argument.Type, formalType, dtv.Origin, w);
                EmitExpr(argument, inLetExprBody, w, wStmts);
                sep = ", ";
              }
            }

            EmitDatatypeValue(dtv, wTypeDescriptorArguments.ToString(), wrArgumentList.ToString(), wr);
            break;
          }
        case OldExpr:
          Contract.Assert(false);
          throw new Cce.UnreachableException(); // 'old' is always a ghost
        case UnaryOpExpr opExpr: {
            var e = opExpr;
            if (e.ResolvedOp == UnaryOpExpr.ResolvedOpcode.BVNot) {
              wr = EmitBitvectorTruncation(e.Type.NormalizeToAncestorType().AsBitVectorType, e.Type.AsNativeType(), true,
                wr);
            }

            if (e.Op == UnaryOpExpr.Opcode.Cardinality && AsNativeType(e.Type) != null && !CardinalityHasNativeType) {
              // The type of |s| is the type that the context expects (issue 872). The verifier has checked that the value
              // fits that type.
              var cardinality = new UnaryOpExpr(e.Origin, e.Op, e.E) { Type = Type.Int };
              EmitConversionExpr(cardinality, Type.Int, GetRuntimeType(e.Type), inLetExprBody, wr, wStmts);
              break;
            }

            EmitUnaryExpr(UnaryOpCodeMap[e.ResolvedOp], e.E, inLetExprBody, wr, wStmts);
            break;
          }
        case ConversionExpr { IntegerBitwiseWidth: not null } bitwise: {
            EmitIntegerBitwise(bitwise, inLetExprBody, wr, wStmts);
            break;
          }
        case ConversionExpr { E.Type.AsMultiSetType: { } source, ToType.AsMultiSetType: { } target } multisetConversion
          when HasDifferentIntegerRepresentation(source.Arg, target.Arg):
          EmitMultisetRepresentation(multisetConversion.E, source, target, inLetExprBody, wr, wStmts);
          break;
        case ConversionExpr conversionExpr: {
            var e = conversionExpr;
            var fromType = GetRuntimeType(e.E.Type);
            var toType = GetRuntimeType(e.ToType);
            if (Options.Get(CommonOptionBag.ExtendedNewtypeBases)) {
              // Ordinal newtypes use the ordinal runtime carrier. Preserve native
              // numeric representations for all other conversion families.
              var fromView = NewtypeOperationView.Get(fromType).BaseType;
              var toView = NewtypeOperationView.Get(toType).BaseType;
              if (fromView?.IsBigOrdinalType == true) { fromType = fromView; }
              if (toView?.IsBigOrdinalType == true) { toType = toView; }
            }
            Contract.Assert(Options.Get(CommonOptionBag.GeneralTraits) != CommonOptionBag.GeneralTraitsOptions.Legacy ||
                            toType.IsRefType == fromType.IsRefType ||
                            (fromType.IsTypeParameter && toType.IsTraitType));
            if (toType.IsRefType || toType.IsTraitType || fromType.IsTraitType || ConvertsTraitValue(e.E.Type, e.ToType)) {
              var w = EmitCoercionIfNecessary(e.E.Type, e.ToType, e.Origin, wr);
              w = EmitDowncastIfNecessary(e.E.Type, e.ToType, e.Origin, w);
              EmitExpr(e.E, inLetExprBody, w, wStmts);
            } else if (e.E.Type.IsSubtypeOf(e.ToType, false, false)) {
              // conversion is a no-op -- almost, because it may need a cast to deal with bounded type parameters
              var w = EmitDowncastIfNecessary(e.E.Type, e.ToType, e.Origin, wr);
              EmitExpr(e.E, inLetExprBody, w, wStmts);
            } else if (Options.Get(CommonOptionBag.ExtendedNewtypeBases) &&
                       (Type.Equals(fromType, toType) || IsExactDatatypeNewtypeRuntimeIdentity(e))) {
              // Exact-base identity casts preserve the value and allocate no wrapper.
              EmitExpr(e.E, inLetExprBody, wr, wStmts);
            } else {
              EmitConversionExpr(e.E, fromType, toType, inLetExprBody, wr, wStmts);
            }

            break;
          }
        case TypeTestExpr typeTestExpr:
          CompileTypeTest(typeTestExpr, inLetExprBody, wr, ref wStmts);
          break;
        case BinaryExpr binary:
          EmitBinaryExpr(inLetExprBody, wr, wStmts, binary);
          break;
        case TernaryExpr:
          Contract.Assume(false); // currently, none of the ternary expressions is compilable
          break;
        case LetExpr letExpr: {
            var e = letExpr;
            if (e.Exact) {
              // The Dafny "let" expression
              //    var Pattern(x,y) := G; E
              // is translated into C# as:
              //    LamLet(G, tmp =>
              //      LamLet(dtorX(tmp), x =>
              //      LamLet(dtorY(tmp), y => E)))
              Contract.Assert(e.LHSs.Count == e.RHSs.Count); // checked by resolution
              var w = wr;
              for (int i = 0; i < e.LHSs.Count; i++) {
                var lhs = e.LHSs[i];
                if (Contract.Exists(lhs.Vars, bv => !bv.IsGhost)) {
                  var rhsName = $"_pat_let{GetUniqueAstNumber(e)}_{i}";
                  var rhs = lhs.Var == null ? e.RHSs[i] : WithIntegerRepresentation(e.RHSs[i], lhs.Var.Type);
                  w = CreateIIFE_ExprBody(rhsName, rhs.Type, rhs.Origin, rhs, inLetExprBody, e.Body.Type,
                    e.Body.Origin, w, ref wStmts);
                  w = TrCasePattern(lhs, wr => EmitIdentifier(rhsName, wr), rhs.Type, e.Body.Type, w, ref wStmts);
                }
              }

              EmitExpr(e.Body, true, w, wStmts);
            } else if (e.BoundVars.All(bv => bv.IsGhost)) {
              // The Dafny "let" expression
              //    ghost var x,y :| Constraint; E
              // is compiled just like E is, because the resolver has already checked that x,y (or other ghost variables, for that matter) don't
              // occur in E (moreover, the verifier has checked that values for x,y satisfying Constraint exist).
              EmitExpr(e.Body, inLetExprBody, wr, wStmts);
            } else {
              // The Dafny "let" expression
              //    var x,y :| Constraint; E
              // is translated into C# as:
              //    LamLet(0, dummy => {  // the only purpose of this construction here is to allow us to add some code inside an expression in C#
              //        var x,y;
              //        // Embark on computation that fills in x,y according to Constraint; the computation stops when the first
              //        // such value is found, but since the verifier checks that x,y follows uniquely from Constraint, this is
              //        // not a source of nondeterminancy.
              //        return E;
              //      })
              Contract.Assert(e.RHSs.Count == 1); // checked by resolution
              var missingBounds = BoolBoundedPool.MissingBounds(e.BoundVars.ToList<BoundVar>(), e.Constraint_Bounds,
                BoundedPool.PoolVirtues.Enumerable);
              if (missingBounds.Count != 0) {
                foreach (var bv in missingBounds) {
                  Error(ErrorId.c_let_such_that_is_too_complex, e.Origin, wr,
                    "this let-such-that expression is too advanced for the current compiler; Dafny's heuristics cannot find any bound for variable '{0}'",
                    bv.Name);
                }
              } else {
                wr = CaptureFreeVariablesOfAppliedLambda(e, out var su, inLetExprBody, wr, ref wStmts);
                var constraint = su.Substitute(e.RHSs[0]);
                var bounds = su.SubstituteBoundedPoolList(e.Constraint_Bounds);
                var body = su.Substitute(e.Body);

                if (BoxesResultOfAppliedLambda(e.Body.Type)) {
                  wr = EmitCoercionIfNecessary(TypeForCoercion(e.Body.Type), e.Body.Type, e.Origin, wr);
                }
                var w = CreateIIFE1(0, e.Body.Type, e.Body.Origin, "_let_dummy_" + GetUniqueAstNumber(e), wr, wStmts);
                var variables = e.BoundVars.ToList<IVariable>();
                var assignedVariables = variables.ConvertAll<IVariable>(bv =>
                  new LocalVariable(bv.Origin, bv.Name, bv.Type, bv.IsGhost) { type = bv.Type });
                // The search assigns to the variables. If a lambda expression cannot use such variables, treat them like
                // the variables of an assign-such-that statement, which are copied where a lambda expression needs them.
                var copyVariables = !assignedVariables.All(AppliedLambdaCanUse);
                if (copyVariables) {
                  var substMap = new Dictionary<IVariable, Expression>();
                  foreach (var (bv, local) in variables.Zip(assignedVariables)) {
                    substMap[bv] = new IdentifierExpr(bv.Origin, local);
                  }
                  var localsSubstituter = new Substituter(null, substMap, new Dictionary<TypeParameter, Type>());
                  constraint = localsSubstituter.Substitute(constraint);
                  bounds = localsSubstituter.SubstituteBoundedPoolList(bounds);
                  body = localsSubstituter.Substitute(body);
                  variables = assignedVariables;
                }
                foreach (var v in variables) {
                  DeclareLocalVar(IdName(v), v.Type, v.Origin, false, ForcePlaceboValue(v.Type, wr, v.Origin, true), w);
                }

                TrAssignSuchThat(variables, constraint, bounds, w, inLetExprBody && !copyVariables);
                if (copyVariables) {
                  copyInstrWriters.Push(w.Fork());
                }
                EmitReturnExprOfAppliedLambda(body, e.Body.Type, !copyVariables, w);
                if (copyVariables) {
                  copyInstrWriters.Pop();
                }
              }
            }

            break;
          }
        case NestedMatchExpr nestedMatchExpr:
          EmitNestedMatchExpr(nestedMatchExpr, inLetExprBody, wr, wStmts);
          break;
        case MatchExpr matchExpr:
          EmitMatchExpr(matchExpr, inLetExprBody, wr, wStmts);
          break;
        case QuantifierExpr quantifierExpr: {
            var e = quantifierExpr;

            // Compilation does not check whether a quantifier was split.

            wr = CaptureFreeVariables(quantifierExpr, true, out var su, inLetExprBody, wr, ref wStmts);
            var logicalBody = su.Substitute(e.LogicalBody(true));

            Contract.Assert(e.Bounds !=
                            null); // for non-ghost quantifiers, the resolver would have insisted on finding bounds
            var n = e.BoundVars.Count;
            Contract.Assert(e.Bounds.Count == n);
            var wBody = wr;
            for (int i = 0; i < n; i++) {
              var bound = e.Bounds[i];
              var bv = e.BoundVars[i];

              var collectionElementType = CompileCollection(bound, bv, inLetExprBody, false, su, out var collection,
            out var newtypeConversionsWereExplicit, wStmts,
                BoundDefinedness.Guard(bound, e.BoundVars, i, false), e.Bounds, e.BoundVars, i);
              wBody = EmitQuantifierExpr(collection, quantifierExpr is ForallExpr, collectionElementType, bv, wBody);
              var native = AsNativeType(e.BoundVars[i].Type);
              var tmpVarName = ProtectedFreshId(e is ForallExpr ? "_forall_var_" : "_exists_var_");
              ConcreteSyntaxTree newWBody = CreateLambda([collectionElementType], e.Origin,
                [tmpVarName], Type.Bool, wBody, wStmts, untyped: true);
              wStmts = newWBody.Fork();
              newWBody = MaybeInjectSubtypeConstraintWrtTraits(
                tmpVarName, collectionElementType, bv.Type,
                inLetExprBody, e.Origin, newWBody, true, e is ForallExpr);
              EmitDowncastVariableAssignment(
                IdName(bv), bv.Type, tmpVarName, collectionElementType, true, e.Origin, newWBody);
              newWBody = MaybeInjectSubsetConstraint(
                bv, bv.Type, collectionElementType, inLetExprBody, e.Origin, newWBody, newtypeConversionsWereExplicit, isReturning: true, elseReturnValue: e is ForallExpr);
              wBody = newWBody;
            }

            EmitExpr(logicalBody, inLetExprBody, wBody, wStmts);
            break;
          }
        case SetComprehension comprehension: {
            var e = comprehension;
            // For "set i,j,k,l | R(i,j,k,l) :: Term(i,j,k,l)" where the term has type "G", emit something like:
            // ((System.Func<Set<G>>)(() => {
            //   var _coll = new List<G>();
            //   foreach (var tmp_l in sq.Elements) { L l = (L)tmp_l;
            //     foreach (var tmp_k in st.Elements) { K k = (K)tmp_k;
            //       for (BigInteger j = Lo; j < Hi; j++) {
            //         for (bool i in Helper.AllBooleans) {
            //           if (R(i,j,k,l)) {
            //             _coll.Add(Term(i,j,k,l));
            //           }
            //         }
            //       }
            //     }
            //   }
            //   return Dafny.Set<G>.FromCollection(_coll);
            // }))()
            // We also split R(i,j,k,l) to evaluate it as early as possible.
            wr = CaptureFreeVariables(e, true, out var su, inLetExprBody, wr, ref wStmts);
            e = (SetComprehension)su.Substitute(e);

            Contract.Assert(e.Bounds != null); // the resolver would have insisted on finding bounds
            var collectionName = ProtectedFreshId("_coll");
            var setType = e.Type.NormalizeToAncestorType().AsSetType;
            var bwr = CreateIIFE0(setType, e.Origin, wr, wStmts);
            wStmts = bwr.Fork();
            wr = bwr;
            EmitSetBuilder_New(wr, e, collectionName);
            var n = e.BoundVars.Count;
            Contract.Assert(e.Bounds.Count == n);
            var processedBounds = new HashSet<IVariable>();
            List<(Expression conj, ISet<IVariable> frees)> unusedConjuncts = Expression.Conjuncts(e.Range)
              .Select(conj => (conj, ModuleResolver.FreeVariables(conj))).ToList();
            unusedConjuncts.ForEach(entry => entry.frees.IntersectWith(e.BoundVars));
            wr = EmitGuardFragment(unusedConjuncts, e.BoundVars, processedBounds, wr);
            for (var i = 0; i < n; i++) {
              var bound = e.Bounds[i];
              var bv = e.BoundVars[i];
              var guard = BoundDefinedness.Guard(bound, e.BoundVars, i, !unusedConjuncts.Exists(entry => entry.frees.IsSubsetOf(processedBounds)));
              processedBounds.Add(bv);
              var tmpVar = ProtectedFreshId("_compr_");
              var wStmtsLoop = wr.Fork();
              var elementType = CompileCollection(bound, bv, inLetExprBody, true, null, out var collection, out var newtypeConversionsWereExplicit, wStmtsLoop, guard);
              wr = CreateGuardedForeachLoop(tmpVar, elementType, bv, newtypeConversionsWereExplicit, true, inLetExprBody, e.Origin, collection, wr);
              wr = EmitGuardFragment(unusedConjuncts, e.BoundVars, processedBounds, wr);
            }

            EmitSetBuilder_Add(setType, collectionName, e.Term, inLetExprBody, wr);
            var returned = EmitReturnExpr(bwr);
            GetCollectionBuilder_Build(setType, e.Origin, collectionName, returned, wStmts);
            break;
          }
        case MapComprehension comprehension: {
            var e = comprehension;
            // For "map i | R(i) :: Term(i)" where the term has type "V" and i has type "U", emit something like:
            // ((System.Func<Map<U, V>>)(() => {
            //   var _coll = new List<Pair<U,V>>();
            //   foreach (L l in sq.Elements) {
            //     foreach (K k in st.Elements) {
            //       for (BigInteger j = Lo; j < Hi; j++) {
            //         for (bool i in Helper.AllBooleans) {
            //           if (R(i,j,k,l)) {
            //             _coll.Add(new Pair(i, Term(i));
            //           }
            //         }
            //       }
            //     }
            //   }
            //   return Dafny.Map<U, V>.FromCollection(_coll);
            // }))()
            // We also split R(i,j,k,l) to evaluate it as early as possible.
            wr = CaptureFreeVariables(e, true, out var su, inLetExprBody, wr, ref wStmts);
            e = (MapComprehension)su.Substitute(e);

            Contract.Assert(e.Bounds != null); // the resolver would have insisted on finding bounds
            var mapType = e.Type.NormalizeToAncestorType().AsMapType;
            var domtypeName = TypeName(mapType.Domain, wr, e.Origin);
            var rantypeName = TypeName(mapType.Range, wr, e.Origin);
            var collection_name = ProtectedFreshId("_coll");
            var bwr = CreateIIFE0(mapType, e.Origin, wr, wStmts);
            wStmts = bwr.Fork();
            wr = bwr;
            EmitMapBuilder_New(wr, e, collection_name);
            var n = e.BoundVars.Count;
            Contract.Assert(e.Bounds.Count == n);
            var processedBounds = new HashSet<IVariable>();
            List<(Expression conj, ISet<IVariable> frees)> unusedConjuncts = Expression.Conjuncts(e.Range)
              .Select(conj => (conj, ModuleResolver.FreeVariables(conj))).ToList();
            unusedConjuncts.ForEach(entry => entry.frees.IntersectWith(e.BoundVars));
            wr = EmitGuardFragment(unusedConjuncts, e.BoundVars, processedBounds, wr);
            for (var i = 0; i < n; i++) {
              var bound = e.Bounds[i];
              var bv = e.BoundVars[i];
              var guard = BoundDefinedness.Guard(bound, e.BoundVars, i, !unusedConjuncts.Exists(entry => entry.frees.IsSubsetOf(processedBounds)));
              processedBounds.Add(bv);
              var tmpVar = ProtectedFreshId("_compr_");
              var wStmtsLoop = wr.Fork();
              var elementType = CompileCollection(bound, bv, inLetExprBody, true, null, out var collection, out var newtypeConversionsWereExplicit, wStmtsLoop, guard);
              wr = CreateGuardedForeachLoop(tmpVar, elementType, bv, newtypeConversionsWereExplicit, true, false, bv.Origin, collection, wr);
              wr = EmitGuardFragment(unusedConjuncts, e.BoundVars, processedBounds, wr);
            }

            var termLeftWriter = EmitMapBuilder_Add(mapType, e.Origin, collection_name, e.Term, inLetExprBody, wr);
            if (e.TermLeft == null) {
              Contract.Assert(e.BoundVars.Count == 1);
              EmitIdentifier(IdName(e.BoundVars[0]), termLeftWriter);
            } else {
              EmitExpr(e.TermLeft, inLetExprBody, termLeftWriter, wStmts);
            }

            var returned = EmitReturnExpr(bwr);
            GetCollectionBuilder_Build(mapType, e.Origin, collection_name, returned, wStmts);
            break;
          }
        case LambdaExpr lambdaExpr: {
            var e = lambdaExpr;

            IVariable receiver = null;
            if (thisContext != null && (enclosingMethod is { IsTailRecursive: true } || enclosingFunction is { IsTailRecursive: true })) {
              var name = ProtectedFreshId("_this");
              var ty = ModuleResolver.GetThisType(e.Origin, thisContext);
              receiver = new LocalVariable(SourceOrigin.NoToken, name, ty, false) {
                type = ty
              };
              var _this = new ThisExpr(thisContext);
              wr = EmitBetaRedex([IdName(receiver)], [_this],
                [_this.Type], lambdaExpr.Type, lambdaExpr.Origin, inLetExprBody, wr, ref wStmts);
            }

            wr = CaptureFreeVariables(e, false, out var su, inLetExprBody, wr, ref wStmts);
            if (receiver != null) {
              su = new Substituter(new IdentifierExpr(e.Origin, receiver), su.substMap, su.typeMap);
            }

            var body = WithIntegerRepresentation(e.Body, e.Type.AsArrowType.Result);
            wr = CreateLambda(e.BoundVars.ConvertAll(bv => bv.Type), Token.NoToken, e.BoundVars.ConvertAll(IdName),
              body.Type, wr, wStmts);
            wStmts = wr.Fork();
            wr = EmitReturnExpr(wr);
            // May need an upcast or boxing conversion to coerce to the generic arrow result type
            wr = EmitCoercionIfNecessary(body.Type, TypeForCoercion(e.Type.AsArrowType.Result), body.Origin, wr);
            EmitExpr(su.Substitute(body), inLetExprBody, wr, wStmts);
            break;
          }
        case StmtExpr stmtExpr: {
            var e = stmtExpr;
            EmitExpr(WithIntegerRepresentation(e.E, e.Type), inLetExprBody, wr, wStmts);
            break;
          }
        case ITEExpr iteExpr: {
            var e = iteExpr;
            // The ghost-ITE optimization applies only to at "the top" of the expression structure of a function
            // body. Those cases are handled in TrExprOpt, so we expect the be compiling both branches here.
            Contract.Assert(e.HowToCompile == ITEExpr.ITECompilation.CompileBothBranches);
            EmitITE(e.Test, WithIntegerRepresentation(e.Thn, e.Type), WithIntegerRepresentation(e.Els, e.Type), e.Type,
              inLetExprBody, wr, wStmts);
            break;
          }
        case ConcreteSyntaxExpression expression: {
            var e = expression;
            // The type of the default value of a parameter is the type of that parameter
            var resolved = WithIntegerRepresentation(e.ResolvedExpression, e.Type);
            EmitExpr(resolved, inLetExprBody, EmitTypeArgumentCast(resolved.Type, e.Type, e.Origin, wr), wStmts);
            break;
          }
        default:
          Contract.Assert(false);
          throw new Cce.UnreachableException(); // unexpected expression
      }

      // Tests the conjuncts that mention only variables that already have values. A conjunct may be defined only where the ones
      // to its left hold. If these mention other variables, then there must be values for those that satisfy them. If that
      // cannot be tested, then the conjunct has to wait until those variables have values.
      ConcreteSyntaxTree EmitGuardFragment(List<(Expression conj, ISet<IVariable> frees)> unusedConjuncts,
        List<BoundVar> boundVars, HashSet<IVariable> processedBounds, ConcreteSyntaxTree wr) {
        Expression localGuard = Expression.CreateBoolLiteral(expr.Origin, true);
        var pending = boundVars.Where(bv => !processedBounds.Contains(bv)).ToList<IVariable>();
        var testedCount = 0;

        foreach (var entry in unusedConjuncts.ToList().Where(entry => entry.frees.IsSubsetOf(processedBounds))) {
          var index = unusedConjuncts.IndexOf(entry);
          if (testedCount < index && !CompiledIntegerRange.CannotFail(entry.conj)) {
            var others = unusedConjuncts.Skip(index + 1).Select(other => other.conj).Where(CompiledIntegerRange.CannotFail).ToList();
            var condition = BoundDefinedness.SomeValuesSatisfy(unusedConjuncts.Take(index).Select(other => other.conj).ToList(), others,
              pending, Options.Get(CommonOptionBag.LegacyUncheckedTypeArguments), out var isExact);
            if (!isExact) {
              continue;
            }
            localGuard = Expression.CreateAnd(localGuard, condition);
            testedCount = index;
          }
          localGuard = Expression.CreateAnd(localGuard, entry.conj);
          unusedConjuncts.Remove(entry);
        }

        if (!LiteralExpr.IsTrue(localGuard)) {
          wr = EmitIf(out var guardWriter, false, wr);
          EmitExpr(localGuard, inLetExprBody, guardWriter, wStmts);
        }

        return wr;
      }
    }

    /// <summary>
    /// The type of a multiplicity m[x] is nat, also where the context expects a newtype (issue 872). So the operands of an
    /// arithmetic operation or a comparison can have different representations: a big integer and a native integer. The
    /// multiplicity need not fit the native type (for example, in m[x] < u or m[x] / u), so in that case the operation is
    /// done on big integers. Returns "false" if "binary" is not such an operation.
    /// </summary>
    private bool OperatesOnBigAndNativeIntegers(BinaryExpr binary, out BinaryExpr bigOperation) {
      bigOperation = null;
      var isComparison = binary.ResolvedOp is BinaryExpr.ResolvedOpcode.EqCommon or BinaryExpr.ResolvedOpcode.NeqCommon
        or BinaryExpr.ResolvedOpcode.Lt or BinaryExpr.ResolvedOpcode.Le
        or BinaryExpr.ResolvedOpcode.Ge or BinaryExpr.ResolvedOpcode.Gt;
      var isArithmetic = binary.ResolvedOp is BinaryExpr.ResolvedOpcode.Add or BinaryExpr.ResolvedOpcode.Sub
        or BinaryExpr.ResolvedOpcode.Mul or BinaryExpr.ResolvedOpcode.Div or BinaryExpr.ResolvedOpcode.Mod;
      if (!isComparison && !isArithmetic) {
        return false;
      }

      var e0 = binary.E0;
      var e1 = binary.E1;
      if (!NeedsNativeInteger(e0.Type, e1.Type) && !NeedsNativeInteger(e1.Type, e0.Type) &&
          !(isArithmetic && (NeedsNativeInteger(e0.Type, binary.Type) || NeedsNativeInteger(e1.Type, binary.Type)))) {
        return false;
      }

      bigOperation = new BinaryExpr(binary.Origin, binary.Op, AsBigInteger(e0), AsBigInteger(e1)) {
        ResolvedOp = binary.ResolvedOp,
        Type = isComparison ? binary.Type : Type.Int
      };
      return true;

      Expression AsBigInteger(Expression e) {
        return AsNativeType(e.Type) == null ? e : new ConversionExpr(e.Origin, e, Type.Int) { Type = Type.Int };
      }
    }

    /// <summary>
    /// Adapt the representation of a checked expression to its use. In the refresh resolver a multiplicity
    /// retains type nat, even when it contributes to a collection or arrow whose consumer expects a native
    /// newtype. Adapt the producers before constructing the collection or lambda.
    /// The other difference is that between a newtype and a trait that it extends (see ConvertsTraitValue). This is to
    /// be used wherever the value of an expression becomes part of a value of another type, or the value of an expression
    /// of another type, such as a branch of an if-then-else expression.
    /// </summary>
    protected Expression WithIntegerRepresentation(Expression e, Type type) {
      if (ConvertsTraitValue(e.Type, type)) {
        // Which conversion is needed depends on the instantiations of the type parameters of a parent trait
        var target = thisContext == null ? type : type.Subst(thisContext.ParentFormalTypeParametersToActuals);
        return new ConversionExpr(e.Origin, e, target) { Type = target };
      }
      if (NeedsNativeInteger(e.Type, type) || NeedsNativeInteger(type, e.Type)) {
        return new ConversionExpr(e.Origin, e, type) { Type = type };
      }
      return WithStructuredIntegerRepresentation(e, type);
    }

    /// <summary>
    /// A newtype inherits the members of its base newtype, but the two may have different native types. The target member has a
    /// parameter for the receiver, which has the type of the newtype that declares the member.
    /// If the base newtype inherits the member from a trait that the type of the receiver doesn't extend, then it is the value
    /// of the base newtype that can be boxed (see Type.HasFatPointer).
    /// </summary>
    private Expression WithTypeOfInheritedMember(Expression receiver, MemberDecl member) {
      if (!member.IsStatic && member.EnclosingClass is TraitDecl trait) {
        return BaseNewtypeThatExtends(receiver.Type, trait) is { } baseType
          ? new ConversionExpr(receiver.Origin, receiver, baseType) { Type = baseType }
          : receiver;
      }
      if (member.IsStatic || member.EnclosingClass is not NewtypeDecl || receiver.Type.AsNewtype == null ||
          UserDefinedType.UpcastToMemberEnclosingType(receiver.Type, member) is not { } declaringType ||
          AsNativeType(receiver.Type)?.Sel == AsNativeType(declaringType)?.Sel) {
        return receiver;
      }
      return new ConversionExpr(receiver.Origin, receiver, declaringType) { Type = declaringType };
    }

    /// <summary>
    /// If "type" is a newtype that doesn't extend "trait", returns the nearest base newtype that does.
    /// </summary>
    private static Type/*?*/ BaseNewtypeThatExtends(Type type, TraitDecl trait) {
      var candidate = type.NormalizeExpand();
      while (candidate is UserDefinedType { ResolvedClass: NewtypeDecl newtypeDecl }) {
        if (newtypeDecl.TraitAncestors().Contains(trait)) {
          return candidate.Equals(type.NormalizeExpand()) ? null : candidate;
        }
        candidate = newtypeDecl.ConcreteBaseType(candidate.TypeArgs).NormalizeExpand();
      }
      return null;
    }

    private Expression WithStructuredIntegerRepresentation(Expression e, Type type) {
      var target = type?.NormalizeExpand();
      if (target is not (CollectionType or ArrowType) && target?.AsDatatype is not IndDatatypeDecl) {
        return e;
      }
      if (!HasDifferentIntegerRepresentation(e.Type, type)) {
        return e;
      }

      var origin = e.Origin;
      return (e.Resolved, target) switch {
        (SeqDisplayExpr display, SeqType seq) =>
          new SeqDisplayExpr(origin, WithIntegerRepresentation(display.Elements, seq.Arg)) { Type = type },
        (SetDisplayExpr display, SetType set) =>
          new SetDisplayExpr(origin, set.Finite, WithIntegerRepresentation(display.Elements, set.Arg)) { Type = type },
        (MultiSetDisplayExpr display, MultiSetType multiset) =>
          new MultiSetDisplayExpr(origin, WithIntegerRepresentation(display.Elements, multiset.Arg)) { Type = type },
        (MultiSetFormingExpr forming, MultiSetType) => AdaptMultisetSource(forming, type),
        (SeqConstructionExpr construction, SeqType seq) =>
          new SeqConstructionExpr(origin, construction.ExplicitElementType, construction.N,
            WithIntegerRepresentation(construction.Initializer, WithArrowResult(construction.Initializer.Type, seq.Arg))) { Type = type },
        (LambdaExpr lambda, ArrowType arrow) =>
          new LambdaExpr(origin, lambda.BoundVars, lambda.Range, lambda.Reads, WithIntegerRepresentation(lambda.Body, arrow.Result),
            lambda.Attributes) { Type = type, LegacyReadsSubstitution = lambda.LegacyReadsSubstitution },
        (SeqUpdateExpr update, CollectionType collection) when IsTargetSupertype(collection, update.Seq.Type, true) =>
          new SeqUpdateExpr(origin, update.Seq, update.Index, update.Value) { Type = type },
        (DatatypeValue value, UserDefinedType datatype) when datatype.AsDatatype is IndDatatypeDecl declaration &&
                                                               declaration == value.Ctor.EnclosingDatatype =>
          new DatatypeValue(value.Origin, value.DatatypeName, value.MemberName, value.Arguments) {
            Type = datatype, Ctor = value.Ctor, InferredTypeArgs = datatype.TypeArgs, IsCoCall = value.IsCoCall
          },
        (ITEExpr conditional, _) when conditional.HowToCompile == ITEExpr.ITECompilation.CompileBothBranches =>
          new ITEExpr(origin, conditional.IsBindingGuard, conditional.Test,
            WithIntegerRepresentation(conditional.Thn, type), WithIntegerRepresentation(conditional.Els, type)) { Type = type },
        (_, SeqType seq) when e.Type.AsSeqType is { } source => ConvertSequenceElements(e, source, seq),
        (_, SetType { Finite: true } set) when e.Type.AsSetType is { Finite: true } source => ConvertSetElements(e, source, set),
        (_, MapType { Finite: true } map) when e.Type.AsMapType is { Finite: true } source => ConvertMapEntries(e, source, map),
        (_, ArrowType arrow) when e.Type.AsArrowType is { } source => ConvertArrowResult(e, source, arrow),
        (_, MultiSetType) => new ConversionExpr(origin, e, type) { Type = type },
        _ => e
      };
    }

    private static Expression BindConvertedValue(BoundVar variable, Expression value, Expression body) {
      var pattern = new CasePattern<BoundVar>(variable.Origin, variable);
      pattern.AssembleExpr(null);
      return new LetExpr(variable.Origin, [pattern], [value], body, true) { Type = body.Type };
    }

    private MultiSetFormingExpr AdaptMultisetSource(MultiSetFormingExpr expr, Type type) {
      // Every element survives conversion from a set or sequence. Adapt the
      // source before forming the multiset, preserving the multiplicities.
      var source = expr.E.Type.NormalizeToAncestorType().AsCollectionType;
      var element = type.NormalizeToAncestorType().AsMultiSetType.Arg;
      var input = WithIntegerRepresentation(expr.E, CollectionWithElementType(source, element));
      return input == expr.E && !HasDifferentIntegerRepresentation(expr.Type, type) ? expr :
        new MultiSetFormingExpr(expr.Origin, input) { Type = type };
    }

    private void EmitMultisetSelect(SeqSelectExpr select, MultiSetType multiset,
      bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var origin = select.Origin;
      if (!NeedsNativeInteger(select.E0.Type, multiset.Arg)) {
        var element = WideIntegerRepresentation(multiset.Arg, select.E0.Type);
        EmitIndexCollectionSelect(WithIntegerRepresentation(select.Seq, new MultiSetType(element)),
          WithIntegerRepresentation(select.E0, element), inLetExprBody, wr, wStmts);
        return;
      }

      // A key outside the native carrier has multiplicity zero. Evaluate the
      // receiver and key once, and convert the key only when it fits.
      var receiver = new BoundVar(origin, "_multiset", select.Seq.Type);
      var key = new BoundVar(origin, "_key", select.E0.Type);
      var id = new IdentifierExpr(origin, key);
      var lookup = new SeqSelectExpr(origin, true, new IdentifierExpr(origin, receiver),
        WithIntegerRepresentation(id, multiset.Arg), null) { Type = select.Type };
      var result = Expression.CreateITE(NativeIntegerInRange(id, AsNativeType(multiset.Arg)), lookup,
        Expression.CreateIntLiteral(origin, 0, select.Type));
      EmitExpr(BindConvertedValue(receiver, select.Seq, BindConvertedValue(key, select.E0, result)), inLetExprBody, wr, wStmts);
    }

    private static Expression NativeIntegerInRange(Expression expr, NativeType native) {
      var origin = expr.Origin;
      Expression lower = new LiteralExpr(origin, BigInteger.Abs(native.LowerBound)) { Type = Type.Int };
      if (native.LowerBound.Sign < 0) {
        lower = Expression.CreateSubtract(Expression.CreateIntLiteral(origin, 0), lower);
      }
      var upper = new LiteralExpr(origin, native.UpperBound) { Type = Type.Int };
      return Expression.CreateAnd(Expression.CreateAtMost(lower, expr), Expression.CreateLess(expr, upper));
    }

    private Expression ConvertSequenceElements(Expression expr, SeqType source, SeqType target) {
      var origin = expr.Origin;
      var sequence = new BoundVar(origin, "_source", expr.Type);
      var id = new IdentifierExpr(origin, sequence);
      var index = new BoundVar(origin, "_index", Type.Int);
      var element = new SeqSelectExpr(origin, true, id, new IdentifierExpr(origin, index), null) { Type = source.Arg };
      var size = new UnaryOpExpr(origin, UnaryOpExpr.Opcode.Cardinality, id) { Type = Type.Int };
      var initializer = new LambdaExpr(origin, [index], null, new Specification<FrameExpression>([], null),
        WithIntegerRepresentation(element, target.Arg)) {
        Type = new ArrowType(origin, systemModuleManager.ArrowTypeDecls[1], [Type.Int], target.Arg)
      };
      return BindConvertedValue(sequence, expr, new SeqConstructionExpr(origin, null, size, initializer) { Type = target });
    }

    private Expression ConvertSetElements(Expression expr, SetType source, SetType target) {
      var origin = expr.Origin;
      var set = new BoundVar(origin, "_source", expr.Type);
      var id = new IdentifierExpr(origin, set);
      var element = new BoundVar(origin, "_element", source.Arg);
      var elementExpr = new IdentifierExpr(origin, element);
      var result = new SetComprehension(origin, true, [element], Expression.CreateBoolLiteral(origin, true),
        WithIntegerRepresentation(elementExpr, target.Arg)) {
        Type = target,
        Bounds = [new SetBoundedPool(id, source.Arg, source.Arg, true)]
      };
      return BindConvertedValue(set, expr, result);
    }

    private Expression ConvertMapEntries(Expression expr, MapType source, MapType target) {
      // Convert the surviving entries. An overwritten value need not fit the target type.
      var origin = expr.Origin;
      var map = new BoundVar(origin, "_source", expr.Type);
      var id = new IdentifierExpr(origin, map);
      var key = new BoundVar(origin, "_key", source.Domain);
      var keyExpr = new IdentifierExpr(origin, key);
      var value = new SeqSelectExpr(origin, true, id, keyExpr, null) { Type = source.Range };
      var result = new MapComprehension(origin, true, [key], Expression.CreateBoolLiteral(origin, true),
        WithIntegerRepresentation(keyExpr, target.Domain), WithIntegerRepresentation(value, target.Range)) {
        Type = target,
        Bounds = [new MapBoundedPool(id, source.Domain, source.Domain, true)]
      };
      return BindConvertedValue(map, expr, result);
    }

    private Expression ConvertArrowResult(Expression expr, ArrowType source, ArrowType target) {
      var origin = expr.Origin;
      var function = new BoundVar(origin, "_source", expr.Type);
      var parameters = target.Args.Select((type, index) => new BoundVar(origin, $"_arg{index}", type)).ToList();
      var call = new ApplyExpr(origin, new IdentifierExpr(origin, function),
        parameters.ConvertAll(parameter => (Expression)new IdentifierExpr(origin, parameter)), Token.NoToken) { Type = source.Result };
      var body = WithIntegerRepresentation(call, target.Result);
      var lambda = new LambdaExpr(origin, parameters, null, new Specification<FrameExpression>([], null), body) { Type = target };
      return BindConvertedValue(function, expr, lambda);
    }

    private void EmitMultisetRepresentation(Expression expr, MultiSetType sourceType, MultiSetType targetType,
      bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      var origin = expr.Origin;
      var source = new BoundVar(origin, "_source", expr.Type);
      var result = new BoundVar(origin, "_converted", targetType);
      var body = CreateIIFE0(targetType, origin, wr, wStmts);
      DeclareLocalVar(IdName(source), source.Type, origin, expr, inLetExprBody, body);
      DeclareLocalVar(IdName(result), targetType, origin, new MultiSetDisplayExpr(origin, []) { Type = targetType }, inLetExprBody, body);

      // Visit each distinct element once, even when its multiplicity is large.
      var sourceExpr = new IdentifierExpr(origin, source);
      var key = new BoundVar(origin, "_key", sourceType.Arg);
      var keyExpr = new IdentifierExpr(origin, key);
      var loop = CreateGuardedForeachLoop(ProtectedFreshId("_element"), sourceType.Arg, key,
        true, true, inLetExprBody, origin,
        pool => EmitMultiSetBoundedPool(sourceExpr, false, SupportsProperties ? "" : "()", inLetExprBody, pool, body), body);
      var resultExpr = new IdentifierExpr(origin, result);
      var count = new SeqSelectExpr(origin, true, sourceExpr, keyExpr, null) { Type = Type.Int };
      var update = new SeqUpdateExpr(origin, resultExpr, keyExpr, count) { Type = targetType };
      var beforeUpdate = loop.Fork();
      var rhs = EmitAssignment(IdentLvalue(IdName(result)), targetType, targetType, loop, origin);
      EmitExpr(update, inLetExprBody, rhs, beforeUpdate);
      EmitReturnExpr(resultExpr, targetType, inLetExprBody, body);
    }

    private static ArrowType WithArrowResult(Type type, Type result) {
      var arrow = type.AsArrowType;
      return new ArrowType(arrow.Origin, (ArrowTypeDecl)arrow.ResolvedClass, arrow.Args, result);
    }

    private bool HasDifferentIntegerRepresentation(Type from, Type to) {
      if (from == null || to == null || ReferenceEquals(from, to)) {
        return false;
      }
      if (NeedsNativeInteger(from, to) || NeedsNativeInteger(to, from)) {
        return true;
      }
      from = from.NormalizeExpand();
      to = to.NormalizeExpand();
      if (from is ArrowType fromArrow && to is ArrowType toArrow && fromArrow.Arity == toArrow.Arity &&
          fromArrow.Args.Zip(toArrow.Args).All(pair => pair.First.Equals(pair.Second))) {
        return HasDifferentIntegerRepresentation(fromArrow.Result, toArrow.Result);
      }
      return (from is CollectionType && to is CollectionType || from.AsDatatype is IndDatatypeDecl && to.AsDatatype is IndDatatypeDecl) &&
             Type.SameHead(from, to) &&
             from.TypeArgs.Zip(to.TypeArgs).Any(pair => HasDifferentIntegerRepresentation(pair.First, pair.Second));
    }

    private List<Expression> WithIntegerRepresentation(List<Expression> elements, Type elementType) {
      return elements.ConvertAll(e => WithIntegerRepresentation(e, elementType));
    }

    /// <summary>
    /// The type to which the value of the case "body" of a match expression of type "matchType" is converted.
    /// </summary>
    private Type CaseResultType(Expression body, Type matchType) {
      // The type arguments of a datatype can differ, which matters in the target languages where they cannot vary
      return HasDifferentIntegerRepresentation(body.Type, matchType) || ConvertsTraitValue(body.Type, matchType) ||
             body.Type.IsDatatype && Type.SameHead(body.Type, matchType) && !IsTargetSupertype(matchType, body.Type)
        ? matchType : body.Type;
    }

    // Comparisons, subtraction, intersection, and map merge may discard values
    // that do not fit the result's native type. Use a representation that can
    // hold either operand and adapt only the result to its expected type.
    private Type WideIntegerRepresentation(Type left, Type right) {
      if (!HasDifferentIntegerRepresentation(left, right)) {
        return left;
      }
      if (NeedsNativeInteger(left, right) || NeedsNativeInteger(right, left)) {
        return Type.Int;
      }

      return left.NormalizeExpand() switch {
        SeqType seq => new SeqType(WideIntegerRepresentation(seq.Arg, right.AsSeqType.Arg)),
        SetType set => new SetType(set.Finite, WideIntegerRepresentation(set.Arg, right.AsSetType.Arg)),
        MultiSetType multiset => new MultiSetType(WideIntegerRepresentation(multiset.Arg, right.AsMultiSetType.Arg)),
        MapType map => new MapType(map.Finite, WideIntegerRepresentation(map.Domain, right.AsMapType.Domain),
          WideIntegerRepresentation(map.Range, right.AsMapType.Range)),
        ArrowType arrow => WithArrowResult(arrow, WideIntegerRepresentation(arrow.Result, right.AsArrowType.Result)),
        UserDefinedType datatype when datatype.AsDatatype is IndDatatypeDecl =>
          new UserDefinedType(datatype.Origin, datatype.Name, datatype.ResolvedClass,
            datatype.TypeArgs.Zip(right.NormalizeExpand().TypeArgs, WideIntegerRepresentation).ToList()),
        _ => left
      };
    }

    private BinaryExpr AlignCollectionOperands(BinaryExpr binary) {
      var left = binary.E0;
      var right = binary.E1;
      var leftType = left.Type.NormalizeToAncestorType();
      var rightType = right.Type.NormalizeToAncestorType();
      var resultType = binary.Type;

      switch (binary.ResolvedOp) {
        case BinaryExpr.ResolvedOpcode.InSet or BinaryExpr.ResolvedOpcode.NotInSet
          or BinaryExpr.ResolvedOpcode.InMultiSet or BinaryExpr.ResolvedOpcode.NotInMultiSet
          or BinaryExpr.ResolvedOpcode.InSeq or BinaryExpr.ResolvedOpcode.NotInSeq
          or BinaryExpr.ResolvedOpcode.InMap or BinaryExpr.ResolvedOpcode.NotInMap:
          var collection = (CollectionType)rightType;
          if (HasDifferentIntegerRepresentation(left.Type, collection.Arg)) {
            var element = WideIntegerRepresentation(collection.Arg, left.Type);
            left = WithIntegerRepresentation(left, element);
            right = WithIntegerRepresentation(right, CollectionWithElementType(collection, element));
          }
          break;
        case BinaryExpr.ResolvedOpcode.MapSubtraction:
          var map = (MapType)leftType;
          var keys = (SetType)rightType;
          if (HasDifferentIntegerRepresentation(map.Domain, keys.Arg)) {
            var key = WideIntegerRepresentation(map.Domain, keys.Arg);
            left = WithIntegerRepresentation(left, new MapType(map.Finite, key, map.Range));
            right = WithIntegerRepresentation(right, new SetType(keys.Finite, key));
          }
          break;
        default:
          if (leftType is CollectionType && rightType is CollectionType &&
              HasDifferentIntegerRepresentation(leftType, rightType)) {
            var common = WideIntegerRepresentation(leftType, rightType);
            left = WithIntegerRepresentation(left, common);
            right = WithIntegerRepresentation(right, common);
          }
          break;
      }

      if (binary.Type.NormalizeToAncestorType() is CollectionType &&
          HasDifferentIntegerRepresentation(left.Type, binary.Type)) {
        resultType = left.Type;
      }
      return left == binary.E0 && right == binary.E1 && resultType == binary.Type ? binary :
        new BinaryExpr(binary.Origin, binary.Op, left, right) { ResolvedOp = binary.ResolvedOp, Type = resultType };
    }

    private static CollectionType CollectionWithElementType(CollectionType collection, Type element) {
      return collection switch {
        SeqType => new SeqType(element),
        SetType set => new SetType(set.Finite, element),
        MultiSetType => new MultiSetType(element),
        MapType map => new MapType(map.Finite, element, map.Range),
        _ => throw new Cce.UnreachableException()
      };
    }

    private void EmitBinaryExpr(bool inLetExprBody, ConcreteSyntaxTree wr,
      ConcreteSyntaxTree wStmts, BinaryExpr binary) {
      if (OperatesOnBigAndNativeIntegers(binary, out var bigOperation)) {
        if (AsNativeType(binary.Type) == null) {
          EmitExpr(bigOperation, inLetExprBody, wr, wStmts);
        } else {
          EmitConversionExpr(bigOperation, Type.Int, GetRuntimeType(binary.Type), inLetExprBody, wr, wStmts);
        }
        return;
      }

      var aligned = AlignCollectionOperands(binary);
      if (aligned != binary) {
        var converted = WithStructuredIntegerRepresentation(aligned, binary.Type);
        if (converted != aligned) {
          EmitExpr(converted, inLetExprBody, wr, wStmts);
          return;
        }
        binary = aligned;
      }

      if (IsComparisonToZero(binary, out var arg, out var sign, out var negated) &&
          CompareZeroUsingSign(arg.Type)) {
        // Transform e.g. x < BigInteger.Zero into x.Sign == -1
        var w = EmitSign(arg.Type, wr);
        TrParenExpr(arg, w, inLetExprBody, wStmts);
        wr.Write(negated ? " != " : " == ");
        wr.Write(sign.ToString());
      } else {
        var (operand0, operand1) = (binary.E0, binary.E1);
        if (binary.ResolvedOp is BinaryExpr.ResolvedOpcode.Concat or BinaryExpr.ResolvedOpcode.MapMerge) {
          // The elements of the operands become elements of the result
          operand0 = WithIntegerRepresentation(operand0, binary.Type);
          operand1 = WithIntegerRepresentation(operand1, binary.Type);
        }

        CompileBinOp(binary.ResolvedOp, operand0.Type, operand1.Type, binary.Origin, GetRuntimeType(binary.Type),
          out var opString,
          out var preOpString,
          out var postOpString,
          out var callString,
          out var staticCallString,
          out var reverseArguments,
          out var truncateResult,
          out var convertE1_to_int,
          out var coerceE1,
          wr);

        if (truncateResult && binary.Type.NormalizeToAncestorType().AsBitVectorType is { } bitvectorType) {
          wr = EmitBitvectorTruncation(bitvectorType, binary.Type.AsNativeType(), true, wr);
        }

        var e0 = reverseArguments ? operand1 : operand0;
        var e1 = reverseArguments ? operand0 : operand1;

        var left = OperandInTargetType(binary, e0, Expr(e0, inLetExprBody, wStmts));
        if (truncateResult) {
          left = PreventConstantFolding(e0, e1, left);
        }
        ConcreteSyntaxTree right;
        if (convertE1_to_int) {
          right = ExprAsNativeInt(e1, inLetExprBody, wStmts);
        } else {
          right = OperandInTargetType(binary, e1, Expr(e1, inLetExprBody, wStmts));
          if (coerceE1) {
            right = CoercionIfNecessary(e1.Type, TypeForCoercion(e1.Type), e1.Origin, right);
          }
        }

        EmitBinaryExprUsingConcreteSyntax(wr, binary.Type, preOpString, opString, left, right, callString, staticCallString, postOpString);
      }
    }

    /// <summary>
    /// "code" is the target code of "operand", which is an operand of "binary". Override this method if the target code of
    /// "binary" accepts fewer types for its operands than Dafny does.
    /// </summary>
    protected virtual ConcreteSyntaxTree OperandInTargetType(BinaryExpr binary, Expression operand, ConcreteSyntaxTree code) {
      return code;
    }

    /// <summary>
    /// "left" is the target code of the first operand of a bit-vector operation whose result may have to be truncated.
    /// Override this method if the target language rejects such an operation on constants "e0" and "e1".
    /// </summary>
    protected virtual ConcreteSyntaxTree PreventConstantFolding(Expression e0, Expression e1, ConcreteSyntaxTree left) {
      return left;
    }

    protected void EmitBinaryExprUsingConcreteSyntax(ConcreteSyntaxTree wr, Type resultType, string preOpString,
      string opString, ICanRender left, ICanRender right, string callString, string staticCallString,
      string postOpString) {
      wr.Write(preOpString);
      if (opString != null) {
        var nativeType = AsNativeType(resultType);
        string nativeName = null;
        bool needsCast = false;
        if (nativeType != null) {
          GetNativeInfo(nativeType.Sel, out nativeName, out _, out needsCast);
        }

        var opResult = ConcreteSyntaxTree.Create($"{left.InParens()} {opString} {right.InParens()}");
        if (needsCast) {
          opResult = Cast(new LineSegment(nativeName), opResult);
        }

        wr.Append(opResult);
      } else if (callString != null) {
        wr.Format($"{left.InParens()}.{callString}({right})");
      } else if (staticCallString != null) {
        wr.Format($"{staticCallString}({left}, {right})");
      }

      wr.Write(postOpString);
    }

    private void EmitMatchExpr(MatchExpr e, bool inLetExprBody, ConcreteSyntaxTree wr, ConcreteSyntaxTree wStmts) {
      // ((System.Func<SourceType, TargetType>)((SourceType _source) => {
      //   if (source.is_Ctor0) {
      //     FormalType f0 = ((Dt_Ctor0)source._D).a0;
      //     ...
      //     return Body0;
      //   } else if (...) {
      //     ...
      //   } else if (true) {
      //     ...
      //   }
      // }))(src)

      if (BoxesResultOfAppliedLambda(e.Type)) {
        wr = EmitCoercionIfNecessary(TypeForCoercion(e.Type), e.Type, e.Origin, wr);
      }
      EmitLambdaApply(wr, out var wLambda, out var wArg);

      string source = ProtectedFreshId("_source");
      ConcreteSyntaxTree w;
      w = CreateLambda([e.Source.Type], e.Origin, [source], e.Type, wLambda,
        wStmts);

      if (e.Cases.Count == 0) {
        // the verifier would have proved we never get here; still, we need some code that will compile
        EmitAbsurd(null, w);
      } else {
        int i = 0;
        var sourceType = (UserDefinedType)e.Source.Type.NormalizeExpand();
        foreach (MatchCaseExpr mc in e.Cases) {
          var wCase = MatchCasePrelude(source, sourceType, mc.Ctor, mc.Arguments, i, e.Cases.Count, w);
          var continuation = new OptimizedExpressionContinuation(EmitReturnExprOfAppliedLambda, false);
          TrExprOpt(mc.Body, CaseResultType(mc.Body, e.Type), wCase, wStmts, inLetExprBody: true, accumulatorVar: null, continuation);
          i++;
        }
      }

      // We end with applying the source expression to the delegate we just built
      EmitExpr(e.Source, inLetExprBody, wArg, wStmts);
    }

    /// <summary>
    /// Says whether a lambda expression that the compiler generates and applies at once returns a value of type "resultType" in
    /// another representation, so that the call needs a coercion back to "resultType".
    /// </summary>
    protected virtual bool BoxesResultOfAppliedLambda(Type resultType) => false;

    private void EmitReturnExprOfAppliedLambda(Expression expr, Type resultType, bool inLetExprBody, ConcreteSyntaxTree wr) {
      if (BoxesResultOfAppliedLambda(resultType)) {
        var wStmts = wr.Fork();
        wr = EmitCoercionIfNecessary(resultType, TypeForCoercion(resultType), expr.Origin, EmitReturnExpr(wr));
        EmitExpr(expr, inLetExprBody, wr, wStmts);
      } else {
        EmitReturnExpr(expr, resultType, inLetExprBody, wr);
      }
    }

    protected virtual void EmitNestedMatchExpr(NestedMatchExpr match, bool inLetExprBody, ConcreteSyntaxTree output, ConcreteSyntaxTree wStmts) {
      output = CaptureFreeVariablesOfAppliedLambda(match, out var su, inLetExprBody, output, ref wStmts);
      match = (NestedMatchExpr)su.Substitute(match);
      var lambdaBody = EmitAppliedLambda(output, wStmts, match.Origin, match.Type);
      var continuation = new OptimizedExpressionContinuation(EmitReturnExpr, false);
      TrOptNestedMatchExpr(match, match.Type, lambdaBody, wStmts, inLetExprBody, null, continuation);
    }

    protected virtual void TrOptNestedMatchExpr(NestedMatchExpr match, Type resultType, ConcreteSyntaxTree wr,
      ConcreteSyntaxTree wStmts, bool inLetExprBody, IVariable accumulatorVar, OptimizedExpressionContinuation continuation) {

      wStmts = wr.Fork();

      EmitNestedMatchGeneric(match, continuation.PreventCaseFallThrough, (caseIndex, caseBody) => {
        var myCase = match.Cases[caseIndex];
        TrExprOpt(myCase.Body, CaseResultType(myCase.Body, resultType), caseBody, wStmts, inLetExprBody, accumulatorVar: null, continuation);
      }, inLetExprBody, wr);
    }

    private ConcreteSyntaxTree EmitAppliedLambda(ConcreteSyntaxTree output, ConcreteSyntaxTree wStmts,
      IOrigin token, Type resultType) {
      EmitLambdaApply(output, out var lambdaApplyTarget, out _);
      return CreateLambda([], token, [], resultType, lambdaApplyTarget, wStmts);
    }
  }
}
