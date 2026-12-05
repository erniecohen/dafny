// RUN: %verify --integer-bitwise --standard-libraries:false --resource-limit 2000000 --verification-time-limit 60 "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-signed-shifts-w16.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-signed-shifts.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.off.dir" --widths 16 --runtime > "%t.controls"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-signed-shifts.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.on.dir" --widths 16 --additional-axioms >> "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeSignedShifts.dfy"

import R=Std.Arithmetic.IntegerBitwise

import N16=Std.Arithmetic.IntegerBitwiseNativeSignedShifts16
import S16=Std.Arithmetic.IntegerBitwiseNativeSigned16
method Client16(x:bv16,k:nat) returns(r:bv16)
  requires k<=16
  ensures S16.Decode(r)==S16.Decode(x)/R.P(k)
{ r:=N16.Right(x,k); }
