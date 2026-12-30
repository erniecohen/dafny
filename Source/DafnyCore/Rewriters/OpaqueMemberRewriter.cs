using System.Collections.Generic;
using System.Diagnostics.Contracts;
using System.Linq;

namespace Microsoft.Dafny;

/// <summary>
/// For any function foo() with the :opaque attribute,
/// hide the body, so that it can only be seen within its
/// recursive clique (if any), or if the programmer
/// specifically asks to see it via the reveal_foo() lemma
/// </summary>
public class OpaqueMemberRewriter : IRewriter {
  // The reveal lemmas this rewriter generated are marked by Method.GeneratedRevealOf: --modular-termination
  // recognises them by this provenance rather than by their attributes, which a user can also write.
  public static bool IsGeneratedRevealLemma(INode node) => node is Method { GeneratedRevealOf: not null };

  // A function reveal only changes fuel/visibility. A constant reveal also evaluates
  // its defining expression in a postcondition, so it does not have this property.
  public static bool IsGeneratedFunctionRevealLemma(INode node) => node is Method { GeneratedRevealOf: Function };

  /// <summary>
  /// A copy of a generated reveal lemma, such as the one a refinement makes of each member of the
  /// module it refines, is generated too (https://github.com/erniecohen/dafny/issues/357).  A lemma
  /// that a refinement merges with a declaration of the refining module is built anew, not copied,
  /// so it is not marked.
  /// </summary>
  public static void RecordCopy(MemberDecl original, MemberDecl copy) {
    if (original is Method { GeneratedRevealOf: { } revealed } method && copy is Method copiedMethod &&
        !ReferenceEquals(method, copiedMethod)) {
      copiedMethod.GeneratedRevealOf = revealed;
    }
  }

  protected Dictionary<MethodOrConstructor, Function> revealOriginal; // Map reveal_* lemmas (or two-state lemmas) back to their original functions

  public OpaqueMemberRewriter(ErrorReporter reporter)
    : base(reporter) {
    Contract.Requires(reporter != null);

    revealOriginal = new Dictionary<MethodOrConstructor, Function>();
  }

  internal override void PreResolve(ModuleDefinition m) {
    foreach (var d in m.TopLevelDecls) {
      if (d is TopLevelDeclWithMembers) {
        ProcessOpaqueClassMembers((TopLevelDeclWithMembers)d);
      }
    }
  }

  internal override void PostResolveIntermediate(ModuleDefinition m) {
    foreach (var decl in ModuleDefinition.AllCallables(m.TopLevelDecls)) {
      if (decl is Lemma or TwoStateLemma) {
        var lem = (Method)decl;
        if (revealOriginal.TryGetValue(lem, out var fn)) {
          AnnotateRevealFunction(lem, fn);
        }
      }
    }
  }

  /// <summary>
  /// Type arguments for the function that the "revealedFunction" attribute of a reveal lemma names.
  /// It doesn't matter what they are, just so we have them to make the resolver happy when resolving
  /// that attribute. This might not be needed after fixing codeplex issue #172.
  /// </summary>
  public static List<Type> PlaceholderTypeArguments(List<TypeParameter> parameters) {
    return parameters.ConvertAll<Type>(_ => new IntType());
  }

  protected void AnnotateRevealFunction(Method lemma, Function f) {
    Contract.Requires(lemma is Lemma || lemma is TwoStateLemma);
    Expression receiver;
    if (f.IsStatic) {
      receiver = new StaticReceiverExpr(f.Origin, (TopLevelDeclWithMembers)f.EnclosingClass, true);
    } else {
      receiver = new ImplicitThisExpr(f.Origin);
      //receiver.Type = GetThisType(expr.Tok, (TopLevelDeclWithMembers)member.EnclosingClass);  // resolve here
    }
    var nameSegment = new NameSegment(f.Origin, f.Name, f.TypeArgs.Count == 0 ? null : PlaceholderTypeArguments(f.TypeArgs));
    var rr = new MemberSelectExpr(f.Origin, receiver, f.NameNode);
    rr.Member = f;
    rr.TypeApplicationAtEnclosingClass = PlaceholderTypeArguments(f.EnclosingClass.TypeArgs);
    rr.TypeApplicationJustMember = PlaceholderTypeArguments(f.TypeArgs);
    List<Type> args = [];
    for (int i = 0; i < f.Ins.Count; i++) {
      args.Add(new IntType());
    }
    rr.Type = new ArrowType(f.Origin, args, new IntType());
    nameSegment.ResolvedExpression = rr;
    nameSegment.Type = rr.Type;
    lemma.Attributes = new Attributes("revealedFunction", [nameSegment], lemma.Attributes);
  }


  // Tells the function to use 0 fuel by default
  protected void ProcessOpaqueClassMembers(TopLevelDeclWithMembers c) {
    Contract.Requires(c != null);
    var newDecls = new List<MemberDecl>();
    var replacedReveals = new HashSet<string>();
    foreach (var member in c.Members.Where(member => member is Function or ConstantField)) {
      if (!ShouldBeRevealed(member)) {
        // Nothing to do
      } else if (member is Function { Body: null }) {
        // Nothing to do
      } else if (!member.Origin.IsInherited(c.EnclosingModuleDefinition)) {
        GenerateRevealLemma(member, newDecls);
        replacedReveals.Add(HideRevealStmt.RevealLemmaPrefix + member.Name);
      }
    }
    // A member that refines an opaque one gets a reveal lemma of its own, which replaces the copy of the lemma that
    // was generated for the refined member (https://github.com/erniecohen/dafny/issues/916).
    c.Members.RemoveAll(member => IsGeneratedRevealLemma(member) && replacedReveals.Contains(member.Name));
    c.Members.AddRange(newDecls);
  }

  private bool ShouldBeRevealed(MemberDecl member) {
    if (member is MemberInvariant) {
      // A member invariant (issue 105) is never opaque; the parser rejects {:opaque} on one.
      return false;
    }
    return
      Attributes.Contains(member.Attributes, "opaque")
        || member.IsOpaque
        || (member is Function func && func.IsMadeImplicitlyOpaque(Options));
  }
  private void GenerateRevealLemma(MemberDecl m, List<MemberDecl> newDecls) {
    if (m is Function f) {

      // TODO: The following comment will need to be updated.
      // That is, given:
      //   function {:opaque} foo(x:int, y:int) : int
      //     requires 0 <= x < 5;
      //     requires 0 <= y < 5;
      //     ensures foo(x, y) < 10;
      //   { x + y }
      // We produce:
      //   lemma {:axiom} {:auto_generated} {:fuel foo, 1, 2 } reveal_foo()
      //
      // If "foo" is a two-state function, then "reveal_foo" will be declared as a two-state lemma.
      //
      // The translator, in AddMethod, then adds ensures clauses to bump up the fuel parameters appropriately

      var cloner = new Cloner();

      List<TypeParameter> typeVars = [];
      List<Type> optTypeArgs = [];
      foreach (var tp in f.TypeArgs) {
        typeVars.Add(cloner.CloneTypeParam(tp));
        // doesn't matter what type, just so we have it to make the resolver happy when resolving function member of
        // the fuel attribute. This might not be needed after fixing codeplex issue #172.
        optTypeArgs.Add(new IntType());
      }
    }

    // Given:
    //   const {:opaque} foo := x
    // We produce:
    //   lemma {:auto_generated} {:opaque_reveal} {:verify false} reveal_foo()
    //     ensures foo == x

    // Add an axiom attribute so that the compiler won't complain about the lemma's lack of a body
    Attributes lemma_attrs = null;
    if (m is Function) {
      lemma_attrs = new Attributes("axiom", [], lemma_attrs);
    }
    lemma_attrs = new Attributes("auto_generated", [], lemma_attrs);
    lemma_attrs = new Attributes("opaque_reveal", [], lemma_attrs);
    lemma_attrs = new Attributes("verify", [new LiteralExpr(m.Origin, false)], lemma_attrs);
    var ens = new List<AttributedExpression>();

    var isStatic = true;
    if (m is ConstantField { Rhs: not null } c) {
      ens.Add(new AttributedExpression(new BinaryExpr(c.Origin, BinaryExpr.Opcode.Eq, new NameSegment(c.Origin, c.Name, null), c.Rhs)));
      isStatic = m.HasStaticKeyword;
    }
    Method reveal;
    if (m is TwoStateFunction) {
      reveal = new TwoStateLemma(m.Origin.MakeAutoGenerated(), m.NameNode.Prepend(HideRevealStmt.RevealLemmaPrefix), isStatic,
        [], [], [], [],
        new Specification<FrameExpression>(), new Specification<FrameExpression>(), ens,
        new Specification<Expression>([], null), null, lemma_attrs, null);
    } else {
      reveal = new Lemma(m.Origin.MakeAutoGenerated(), m.NameNode.Prepend(HideRevealStmt.RevealLemmaPrefix), isStatic,
        [],
        [], [], [],
        new Specification<FrameExpression>(), new Specification<FrameExpression>(), ens,
        new Specification<Expression>([], null), null, lemma_attrs, null);
    }
    newDecls.Add(reveal);
    reveal.GeneratedRevealOf = m;
    reveal.InheritVisibility(m, true);
    if (m is Function fn) {
      revealOriginal[reveal] = fn;
    }
  }
}
