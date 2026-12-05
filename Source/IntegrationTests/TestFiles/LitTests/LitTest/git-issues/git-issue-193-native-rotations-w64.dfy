// RUN: %verify --cores 2 --standard-libraries:false --integer-bitwise --additional-axioms:false "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-rotations-w64.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-rotations.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.dir" --widths 64 --runtime > "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeRotations.dfy"
import H64 = Std.Arithmetic.IntegerBitwiseNativeRotations64
lemma {:induction false} Left64(x:bv64,k:nat)
  requires k<=64
  ensures x.RotateLeft(k) as int==IntegerBitwiseModel.rolNat(64,x as int,k)
{ H64.LeftRotate(x,k); }
lemma {:induction false} Right64(x:bv64,k:nat)
  requires k<=64
  ensures x.RotateRight(k) as int==IntegerBitwiseModel.rorNat(64,x as int,k)
{ H64.RightRotate(x,k); }
