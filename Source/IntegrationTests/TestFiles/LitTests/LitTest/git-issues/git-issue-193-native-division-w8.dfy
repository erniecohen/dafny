// RUN: %verify --standard-libraries:false --integer-bitwise --additional-axioms:false "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-division-w8.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-division.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.dir" --widths 8 > "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeDivision.dfy"
import D8 = Std.Arithmetic.IntegerBitwiseNativeDivision8
lemma {:induction false} UnsignedDivision8(x:bv8,y:bv8)
  requires y!=0
  ensures (x/y) as int==(x as int)/(y as int)
  ensures (x%y) as int==(x as int)%(y as int)
{ D8.Divide(x,y); D8.Remainder(x,y); }
