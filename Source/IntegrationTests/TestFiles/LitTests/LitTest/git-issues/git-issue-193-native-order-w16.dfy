// RUN: %verify --standard-libraries:false --integer-bitwise --additional-axioms:false "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-order-w16.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-order.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.dir" --widths 16 > "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeOrder.dfy"
import N16 = Std.Arithmetic.IntegerBitwiseNativeOrder16
lemma {:induction false} UnsignedComparison16(x:bv16,y:bv16)
 ensures (x==y)==(x as int==y as int)
 ensures (x<y)==(x as int<y as int)
 ensures (x<=y)==(x as int<=y as int)
{ N16.Equal(x,y); N16.Less(x,y); N16.LessEqual(x,y); }
