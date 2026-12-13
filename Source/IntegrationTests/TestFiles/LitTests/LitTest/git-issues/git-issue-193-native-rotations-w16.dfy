// RUN: %verify --cores 2 --standard-libraries:false --integer-bitwise --additional-axioms:false "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-rotations-w16.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-rotations.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.dir" --widths 16 --runtime > "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeRotations.dfy"
import H16 = Std.Arithmetic.IntegerBitwiseNativeRotations16
lemma {:induction false} Left16(x:bv16,k:nat)
  requires k<=16
  ensures x.RotateLeft(k) as int==IntegerBitwiseModel.rolNat(16,x as int,k)
{ H16.LeftRotate(x,k); }
lemma {:induction false} Right16(x:bv16,k:nat)
  requires k<=16
  ensures x.RotateRight(k) as int==IntegerBitwiseModel.rorNat(16,x as int,k)
{ H16.RightRotate(x,k); }
