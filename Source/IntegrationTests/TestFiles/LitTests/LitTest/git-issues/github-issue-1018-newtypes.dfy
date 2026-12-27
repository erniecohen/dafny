// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// Regression (https://github.com/erniecohen/dafny/issues/1018): a newtype inherits the members of its base newtype, but can have
// another native type. The receiver was not converted. The Go code did not compile. Java (issue 1020) printed 65480 for `d.Me()`
// below, because it took the byte 200 for a negative number. JavaScript (issue 1017) crashed for a base that is not native.

newtype Base = x: int | 0 <= x < 1000 {
  const k: Base := if this < 500 then this + 500 else 0
  function Me(): Base { this }
  function Add(y: Base): Base requires this as int + y as int < 1000 { this + y }
  function Down(n: nat): Base { if n == 0 then this else Down(n - 1) }
  method M() returns (r: Base) { r := this; }
  static function S(): Base { 7 }
}

newtype Derived = b: Base | b < 250 {
  function Up(): Base { this.Me() }
}

method Native() {
  var d: Derived := 200;
  var r := d.M();
  var f := d.Me;
  print d.Me(), " ", d.k, " ", d.Add(300), " ", d.Down(3), " ", r, " ", f(), " ", d.Up(), " ", Derived.S(), "\n";
}

newtype Big = x: int | 0 <= x {
  const k: Big := this * 1000
  function Me(): Big { this * 1000 }
  method M() returns (r: Big) { r := this * 1000; }
}

newtype Small = b: Big | b < 250

method NotNative() {
  var d: Small := 200;
  var r := d.M();
  var f := d.Me;
  print d.Me(), " ", d.k, " ", r, " ", f(), "\n";
}

method Main() {
  Native();
  NotNative();
}
