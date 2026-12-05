// RUN: %verify --standard-libraries:false --integer-bitwise --additional-axioms:false "%repositoryRoot/Source/IntegrationTests/TestFiles/LitTests/LitTest/git-issues/git-issue-193-native-bits-w64.dfy" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: python3 "%repositoryRoot/.github/review/issue193-native-bits.py" --dafny "%repositoryRoot/Binaries/net10.0/DafnyDriver.dll" --z3 "%review-z3" --output "%t.dir" --widths 64 > "%t.controls"
// RUN: %diff "%s.controls.expect" "%t.controls"
// https://github.com/erniecohen/dafny/issues/193
include "../../../../../DafnyStandardLibraries/optional/IntegerBitwiseNativeBits.dfy"
import C = Std.Arithmetic.IntegerBitwiseCompiler
import N64 = Std.Arithmetic.IntegerBitwiseNativeBits64
lemma {:induction false} SingleBit64(x:bv64,i:nat)
 requires i<64
 ensures (((x>>i)&1)==1)==C.bit(64,x as int,i)
{ N64.BitTest(x,i); }
