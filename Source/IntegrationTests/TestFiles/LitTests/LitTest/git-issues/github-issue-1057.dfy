// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-traits=datatype

// Go capitalizes the names of types. References to a type must do so too.

module Types {
  codatatype stream<X> = Cons(h: X, t: stream<X>)
  codatatype Stream = More(n: int, rest: Stream)

  function Up(n: int): stream<int> { Cons(n, Up(n + 2)) }
  function Down(n: int): Stream { More(n, Down(n - 2)) }

  datatype {:extern "color"} Color = Red | Green(shade: int) {
    function Shade(): int { if Red? then 1 else shade }
  }
  type {:extern "large"} Large = x: int | 5 <= x witness 5
  newtype {:extern "small"} Small = x: int | 6 <= x < 10 witness 6
}

// Dafny changes this name in Go if it is not extern
module Special {
  datatype {:extern "equals"} E = E(x: int)
}

datatype {:extern "local"} Local = Local(x: int)

method Default<X(0)>() returns (x: X) {
  var a := new X[1];
  x := a[0];
}

method Main() {
  print Types.Up(1).t.h, " ", Types.Down(1).rest.n, "\n";
  var color := Types.Green(4);
  print color, " ", color.Shade(), " ", Types.Color.Red.Shade(), "\n";
  var large := Default<Types.Large>();
  var small := Default<Types.Small>();
  var red := Default<Types.Color>();
  var local := Default<Local>();
  print large, " ", small, " ", red, " ", local, " ", Special.E(8), "\n";
}
