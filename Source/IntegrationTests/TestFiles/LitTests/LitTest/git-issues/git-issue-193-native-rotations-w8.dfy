// RUN: %verify --cores 2 --standard-libraries:false --integer-bitwise --additional-axioms:false "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-rotations-w8.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-rotations.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.dir" --widths 8 --runtime > "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeRotations.dfy"
import H8 = Std.Arithmetic.IntegerBitwiseNativeRotations8
lemma {:induction false} Left8(x:bv8,k:nat)
  requires k<=8
  ensures x.RotateLeft(k) as int==IntegerBitwiseModel.rolNat(8,x as int,k)
{ H8.LeftRotate(x,k); }
lemma {:induction false} Right8(x:bv8,k:nat)
  requires k<=8
  ensures x.RotateRight(k) as int==IntegerBitwiseModel.rorNat(8,x as int,k)
{ H8.RightRotate(x,k); }
