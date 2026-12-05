using System.Collections.Generic;
using System.Linq;
using Bpl = Microsoft.Boogie;

namespace Microsoft.Dafny;

public partial class BoogieGenerator {
  /// <summary>
  /// Boogie's maximum-hole lambda lifter handles function applications, but not its
  /// dedicated bitvector extraction and concatenation nodes. Inside lambdas, use
  /// applications of the identical SMT builtins instead. No axiom or body is added:
  /// extract [end:start] is ((_ extract end-1 start) value), and concatenation is
  /// (concat high low). In particular, this preserves dependence on lambda-bound
  /// variables; neither operand becomes a free constant during lifting.
  /// </summary>
  private sealed class BitvectorLambdaNormalizer : Bpl.StandardVisitor {
    private readonly Dictionary<string, Bpl.Function> functions = [];
    private int lambdaDepth;

    public static void Normalize(Bpl.Program program) {
      var normalizer = new BitvectorLambdaNormalizer();
      normalizer.VisitProgram(program);
      program.AddTopLevelDeclarations(normalizer.functions.Values);
    }

    // The translation has not been resolved by Boogie: types may be unexpanded,
    // and implementation procedures are visited as separate declarations.
    public override Bpl.Absy Visit(Bpl.Absy node) => node is Bpl.Type ? node : base.Visit(node);

    public override Bpl.Type VisitType(Bpl.Type node) => node;

    public override Bpl.Expr VisitIdentifierExpr(Bpl.IdentifierExpr node) => node;

    public override Bpl.Implementation VisitImplementation(Bpl.Implementation node) {
      VisitVariableSeq(node.InParams);
      VisitVariableSeq(node.OutParams);
      VisitVariableSeq(node.LocVars);
      VisitBlockList(node.Blocks);
      return node;
    }

    public override Bpl.Expr VisitLambdaExpr(Bpl.LambdaExpr node) {
      lambdaDepth++;
      try {
        return base.VisitLambdaExpr(node);
      } finally {
        lambdaDepth--;
      }
    }

    public override Bpl.Expr VisitBvExtractExpr(Bpl.BvExtractExpr node) {
      if (lambdaDepth == 0) {
        return base.VisitBvExtractExpr(node);
      }
      var operand = VisitExpr(node.Bitvector);
      return Call(node.tok, $"$BvExtract${operand.ShallowType.BvBits}${node.End}${node.Start}",
        $"(_ extract {node.End - 1} {node.Start})", node.ShallowType, operand);
    }

    public override Bpl.Expr VisitBvConcatExpr(Bpl.BvConcatExpr node) {
      if (lambdaDepth == 0) {
        return base.VisitBvConcatExpr(node);
      }
      var high = VisitExpr(node.E0);
      var low = VisitExpr(node.E1);
      return Call(node.tok, $"$BvConcat${high.ShallowType.BvBits}${low.ShallowType.BvBits}",
        "concat", node.ShallowType, high, low);
    }

    private Bpl.Expr Call(Bpl.IToken tok, string name, string builtin, Bpl.Type resultType,
      params Bpl.Expr[] operands) {
      if (!functions.TryGetValue(name, out var function)) {
        var parameters = operands.Select(operand => (Bpl.Variable)new Bpl.Formal(Bpl.Token.NoToken,
          new Bpl.TypedIdent(Bpl.Token.NoToken, "", operand.ShallowType), true)).ToList();
        var result = new Bpl.Formal(Bpl.Token.NoToken,
          new Bpl.TypedIdent(Bpl.Token.NoToken, "", resultType), false);
        var attribute = new Bpl.QKeyValue(Bpl.Token.NoToken, "bvbuiltin", [builtin], null);
        function = new Bpl.Function(Bpl.Token.NoToken, name, [], parameters, result, null, attribute);
        functions.Add(name, function);
      }
      return new Bpl.NAryExpr(tok, new Bpl.FunctionCall(function), operands.ToList()) {
        Type = resultType
      };
    }
  }
}
