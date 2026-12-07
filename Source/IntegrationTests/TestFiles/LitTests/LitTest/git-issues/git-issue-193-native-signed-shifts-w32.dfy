// RUN: %verify --integer-bitwise --standard-libraries:false --resource-limit 2000000 --verification-time-limit 60 "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-signed-shifts-w32.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-signed-shifts.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.off.dir" --widths 32 --runtime > "%t.controls"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-signed-shifts.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.on.dir" --widths 32 --additional-axioms >> "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeSignedShifts.dfy"

import R=Std.Arithmetic.IntegerBitwise

import N32=Std.Arithmetic.IntegerBitwiseNativeSignedShifts32
import S32=Std.Arithmetic.IntegerBitwiseNativeSigned32
method Client32(x:bv32,k:nat) returns(r:bv32)
  requires k<=32
  ensures S32.Decode(r)==S32.Decode(x)/R.P(k)
{ r:=N32.Right(x,k); }
