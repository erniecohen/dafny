// RUN: %verify --integer-bitwise --standard-libraries:false --resource-limit 2000000 --verification-time-limit 60 "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-views-w64.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-views.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.off.dir" --widths 64 > "%t.controls"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-views.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.on.dir" --widths 64 --additional-axioms >> "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeViews.dfy"

import V64=Std.Arithmetic.IntegerBitwiseNativeViews64
lemma Client64(x:bv64) {
  V64.WordRoundTrip(x);
  assert V64.Word(V64.Bits(x))==x;
}
