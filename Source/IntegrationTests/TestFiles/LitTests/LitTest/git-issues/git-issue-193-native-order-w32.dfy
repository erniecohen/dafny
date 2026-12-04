// RUN: %verify --standard-libraries:false --integer-bitwise --additional-axioms:false "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-order-w32.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-order.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.dir" --widths 32 > "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeOrder.dfy"
import N32 = Std.Arithmetic.IntegerBitwiseNativeOrder32
lemma {:induction false} UnsignedComparison32(x:bv32,y:bv32)
 ensures (x==y)==(x as int==y as int)
 ensures (x<y)==(x as int<y as int)
 ensures (x<=y)==(x as int<=y as int)
{ N32.Equal(x,y); N32.Less(x,y); N32.LessEqual(x,y); }
