// RUN: %verify --cores 2 --standard-libraries:false --integer-bitwise --additional-axioms:false "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-rotations-w32.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-rotations.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.dir" --widths 32 --runtime > "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeRotations.dfy"
import H32 = Std.Arithmetic.IntegerBitwiseNativeRotations32
lemma {:induction false} Left32(x:bv32,k:nat)
  requires k<=32
  ensures x.RotateLeft(k) as int==IntegerBitwiseModel.rolNat(32,x as int,k)
{ H32.LeftRotate(x,k); }
lemma {:induction false} Right32(x:bv32,k:nat)
  requires k<=32
  ensures x.RotateRight(k) as int==IntegerBitwiseModel.rorNat(32,x as int,k)
{ H32.RightRotate(x,k); }
