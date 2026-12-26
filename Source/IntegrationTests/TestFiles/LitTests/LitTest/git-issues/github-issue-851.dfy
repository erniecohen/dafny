// RUN: %verify --unicode-char=false --allow-deprecation "%s" > "%t"
// RUN: %run --no-verify --target cpp --unicode-char=false --allow-deprecation "%s" >> "%t"
// RUN: %run --no-verify --target cs --unicode-char=false --allow-deprecation "%s" >> "%t"
// RUN: %run --no-verify --target py --unicode-char=false --allow-deprecation "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The C++ backend printed 8-bit integers as characters and sets, maps and tuples in a format of its own, and rejected the
// printing of datatypes. The output is now the same as that of the other backends.

newtype u8 = x: int | 0 <= x < 256
newtype i8 = x: int | -128 <= x < 128
newtype u32 = x: int | 0 <= x < 0x1_0000_0000

datatype Color = Red | Blue(x: u8, ok: bool)
datatype Record = Record(a: u8, b: bool, ghost c: int)
datatype Chain = End | Link(head: i8, tail: Chain)
datatype Option<T> = None | Some(value: T)
datatype First = First(o: Option<Color>, s: seq<Later>)
datatype Later = Later(x: u8) | Other

// The C++ runtime cannot print an array, but such a type can still be used
datatype WithArray = WithArray(a: array<u8>, x: u8)

module Shapes {
  newtype u8 = x: int | 0 <= x < 256
  datatype Shape = Dot | Circle(radius: u8)
  module Inner {
    datatype Tree = Leaf | Node(b: bool)
  }
}

method Generic<T>(t: T) {
  print t, " ", [t], " ", (t, t), " ", Some(t), "\n";
}

method Main() {
  var a: u8, b: u8, c: i8, d: i8, e: bv8 := 65, 255, 65, -1, 66;
  print a, " ", b, " ", c, " ", d, " ", e, "\n";

  var s: seq<u8> := [];
  var set8: set<u8>, set32: set<u32> := {a}, {};
  print [a, b], " ", s, " ", set8, " ", set32, " ", {true}, "\n";
  print map[a := c], " ", map[true := [a]], " ", (a, true, d), " ", ((a, b), [d]), " ", (), "\n";
  print "text", " ", ("text", a), " ", 'c', " ", [true, false], "\n";

  print Red, " ", Blue(a, true), " ", Record(a, false, 3), " ", Link(c, Link(d, End)), "\n";
  print Some(a), " ", Some([a]), " ", First(Some(Red), [Later(b), Other]), "\n";
  print Shapes.Dot, " ", Shapes.Circle(65), " ", Shapes.Inner.Leaf, " ", Shapes.Inner.Node(false), "\n";
  Generic(a);
  Generic(true);
  Generic(Blue(1, false));

  var arr := new u8[3];
  arr[0] := a;
  var w := WithArray(arr, b);
  print w.a[0], " ", w.x, "\n";
}
