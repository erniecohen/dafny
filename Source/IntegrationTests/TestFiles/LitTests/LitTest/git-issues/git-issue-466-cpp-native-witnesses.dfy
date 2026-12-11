// RUN: %verify --solver-path "%review-z3" --cores 2 --type-system-refresh --member-invariants --recursive-modules --verify-included-files "%s" > "%t.verify"
// RUN: python3 "%repositoryRoot/.github/review/recursive-module-cpp-native-witnesses.py" "%binaryDir/Dafny.dll" "%review-z3" "%s" "%t.dir" > "%t"
// RUN: %diff "%s.expect" "%t"

include "Inputs/git-issue-466-stage7-library.dfy"

module NativeA {
  import NativeB
  function Count(n: nat): nat { if n == 0 then 0 else 1 + NativeB.Count(n-1) }
  newtype {:nativeType "ushort"} Generic<T> = x: int | 0 < x < 65536 witness NativeB.GenericSeed<T>()
  newtype {:nativeType "long"} GenericSigned<T,U> = x: int | -9223372036854775808 <= x < 0 witness -17
  class GenericStore<T> {
    var value: Generic<T>
    constructor () { }
  }
  newtype {:nativeType "byte"} Nonzero = x: int | 0 < x < 256 witness NativeB.Seed()
  newtype {:nativeType "sbyte"} Negative = x: int | -128 <= x < 0 witness NativeB.NegativeSeed()
  newtype {:nativeType "sbyte"} Small = x: int | -128 <= x < 128 witness -128
  newtype {:nativeType "ushort"} Short = x: int | 0 <= x < 65536 witness 65535
  newtype {:nativeType "short"} SignedShort = x: int | -32768 <= x < 32768 witness -32768
  newtype {:nativeType "uint"} Word = x: int | 0 <= x < 4294967296 witness 4294967295
  newtype {:nativeType "int"} SignedWord = x: int | -2147483648 <= x < 2147483648 witness -2147483648
  newtype {:nativeType "ulong"} Wide = x: int | 0 <= x < 18446744073709551616 witness 18446744073709551615
  newtype {:nativeType "long"} SignedWide = x: int | -9223372036854775808 <= x < 9223372036854775808 witness -9223372036854775808
  newtype {:nativeType "ulong"} Nested = x: Wide | x > 0 witness (NativeB.NativeSeed() as Wide)
  datatype Stamp = Stamp(value: Nonzero)
  datatype Box<T(0)> = Box(value: T)
  class Store {
    var value: Nonzero
    constructor () { }
  }
}
module NativeB {
  import NativeC
  import NativeA
  function Count(n: nat): nat { if n == 0 then 0 else 1 + NativeC.Count(n-1) }
  function Seed(): int { 17 }
  function GenericSeed<T>(): int { 23 }
  function NegativeSeed(): int { -5 }
  function NativeSeed(): NativeA.Wide { 65535 }
}
module NativeC {
  import NativeA
  function Count(n: nat): nat { if n == 0 then 0 else 1 + NativeA.Count(n-1) }
}
module NativeRefined refines NativeA { }
abstract module NativeAbstract refines NativeA { }
module NativeFinal refines NativeAbstract { }
// CLIENT
module Checks {
  import GenericChecks
  import NativeA import NativeB import NativeC import NativeRefined import NativeFinal
  import A import B import C import Refined
  method {:main} Main() {
    print A.Count(6), " ", B.Count(7), " ", C.Count(8), "\n";
    print A.Start, " ", B.Middle, " ", C.Last, " ", A.End, "\n";
    var tree := A.Node(B.Branch(A.Leaf(42)));
    print tree.child.tree.value, "\n";
    var boxes := new B.Box[1];
    print boxes[0].p.n, "\n";
    var counter: A.Counter := new B.Implementation();
    print counter.Eval(4), " ", Refined.Count(3), "\n";
    var nonzero := new NativeA.Nonzero[2];
    assert nonzero[0] >= 1;
    var negative := new NativeA.Negative[1];
    var small := new NativeA.Small[1];
    var short := new NativeA.Short[1];
    var signedShort := new NativeA.SignedShort[1];
    var word := new NativeA.Word[1];
    var signedWord := new NativeA.SignedWord[1];
    var wide := new NativeA.Wide[1];
    var signedWide := new NativeA.SignedWide[1];
    var nested := new NativeA.Nested[1];
    print negative[0] == -5, " ", nonzero[0] == 17, " ", nonzero[1] == 17, " ", small[0] == -128, " ", short[0] == 65535, "\n";
    print signedShort[0] == -32768, " ", word[0] == 4294967295, " ", signedWord[0] == -2147483648, "\n";
    print wide[0], " ", signedWide[0], " ", nested[0], "\n";
    var stamp := new NativeA.Stamp[1];
    var refined := new NativeRefined.Nonzero[1];
    var final := new NativeFinal.Nonzero[1];
    var store := new NativeA.Store();
    print stamp[0].value == 17, " ", refined[0] == 17, " ", final[0] == 17, " ", store.value == 17, "\n";
    print NativeA.Count(9), "\n";
    GenericChecks.Run();
  }
}
module GenericChecks {
  import NativeA import NativeFinal import A
  method Run() {
    var ga := new NativeA.Generic<int>[2];
    var gb := new NativeA.Generic<bool>[1];
    var gc := new NativeFinal.Generic<A.Tree<int>>[1];
    var gs := new NativeA.GenericSigned<bool,int>[1];
    var genericStore := new NativeFinal.GenericStore<bool>();
    print ga[0] == 23, " ", ga[1] == 23, " ", gb[0] == 23, " ", gc[0] == 23, "\n";
    print gs[0], " ", genericStore.value == 23, "\n";
  }
}
