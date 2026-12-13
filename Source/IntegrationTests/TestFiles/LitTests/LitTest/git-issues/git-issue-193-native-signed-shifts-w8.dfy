// RUN: %verify --integer-bitwise --standard-libraries:false --resource-limit 2000000 --verification-time-limit 60 "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-signed-shifts-w8.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-signed-shifts.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.off.dir" --widths 8 --runtime > "%t.controls"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-signed-shifts.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.on.dir" --widths 8 --additional-axioms >> "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeSignedShifts.dfy"

import R=Std.Arithmetic.IntegerBitwise

import N8=Std.Arithmetic.IntegerBitwiseNativeSignedShifts8
import S8=Std.Arithmetic.IntegerBitwiseNativeSigned8
method Client8(x:bv8,k:nat) returns(r:bv8)
  requires k<=8
  ensures S8.Decode(r)==S8.Decode(x)/R.P(k)
{ r:=N8.Right(x,k); }
