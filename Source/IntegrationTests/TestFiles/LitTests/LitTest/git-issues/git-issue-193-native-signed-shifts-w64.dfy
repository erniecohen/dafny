// RUN: %verify --integer-bitwise --standard-libraries:false --resource-limit 2000000 --verification-time-limit 60 "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-signed-shifts-w64.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-signed-shifts.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.off.dir" --widths 64 --runtime > "%t.controls"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-signed-shifts.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.on.dir" --widths 64 --additional-axioms >> "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeSignedShifts.dfy"

import R=Std.Arithmetic.IntegerBitwise

import N64=Std.Arithmetic.IntegerBitwiseNativeSignedShifts64
import S64=Std.Arithmetic.IntegerBitwiseNativeSigned64
method Client64(x:bv64,k:nat) returns(r:bv64)
  requires k<=64
  ensures S64.Decode(r)==S64.Decode(x)/R.P(k)
{ r:=N64.Right(x,k); }
