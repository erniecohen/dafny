// RUN: %testDafnyForEachCompiler --compilers cs,go "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// https://github.com/erniecohen/dafny/issues/1113: the C# code of a datatype with several constructors and one of these names referred to the classes of
// its constructors by a wrong name.

datatype Default = A(x: int) | B
datatype ToString = A(x: int) | B
datatype System = A(x: int) | B
datatype Dafny = A(x: int) | B
datatype BigInteger = A(x: int) | B
datatype Func = A(x: int) | B
codatatype GetHashCode = A(x: int, tail: GetHashCode) | B
function Up(n: int): GetHashCode { GetHashCode.A(n, Up(n + 1)) }
module M {
  datatype Default<X> = A(x: X) | B
  datatype ToString<X> = A(x: X) | B
  datatype GetHashCode<X> = A(x: X) | B
  datatype System<X> = A(x: X) | B
  datatype Dafny<X> = A(x: X) | B
  datatype BigInteger<X> = A(x: X) | B
  datatype Func<X> = A(x: X) | B
  datatype Main<X> = A(x: X) | B
}
method Main() {
  var a0 := Default.A(0);
  print a0.x, a0 == Default.B, "\n";
  var a1 := ToString.A(1);
  print a1.x, a1 == ToString.B, "\n";
  var a2 := System.A(2);
  print a2.x, a2 == System.B, "\n";
  var a3 := Dafny.A(3);
  print a3.x, a3 == Dafny.B, "\n";
  var a4 := BigInteger.A(4);
  print a4.x, a4 == BigInteger.B, "\n";
  var a5 := Func.A(5);
  print a5.x, a5 == Func.B, "\n";
  var b0 := M.Default.A(0);
  print b0.x, b0 == M.Default.B, "\n";
  var b1 := M.ToString.A(1);
  print b1.x, b1 == M.ToString.B, "\n";
  var b2 := M.GetHashCode.A(2);
  print b2.x, b2 == M.GetHashCode.B, "\n";
  var b3 := M.System.A(3);
  print b3.x, b3 == M.System.B, "\n";
  var b4 := M.Dafny.A(4);
  print b4.x, b4 == M.Dafny.B, "\n";
  var b5 := M.BigInteger.A(5);
  print b5.x, b5 == M.BigInteger.B, "\n";
  var b6 := M.Func.A(6);
  print b6.x, b6 == M.Func.B, "\n";
  var b7 := M.Main.A(7);
  print b7.x, b7 == M.Main.B, "\n";
  assert Up(4).A?;
  print Up(3).tail.x, "\n";
}
