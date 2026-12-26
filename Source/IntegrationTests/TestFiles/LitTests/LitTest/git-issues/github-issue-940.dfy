// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/940): in Go, a slice of an array of bytes or of characters halted
// if it did not begin at 0.

method Slice<T>(a: array<T>, lo: nat, hi: nat) returns (s: seq<T>)
  requires lo <= hi <= a.Length
  ensures s == a[lo..hi]
{
  s := a[lo..hi];
}

method Main() {
  var chars := new char[4];
  chars[0], chars[1], chars[2], chars[3] := 'a', 'b', 'c', 'd';
  assert chars[1..] == "bcd" && chars[1..3] == "bc" && chars[4..] == "" && chars[..2] == "ab";
  print chars[1..], " ", chars[1..3], " ", chars[4..], " ", chars[..2], "\n";

  var bytes := new bv8[4](i requires 0 <= i < 4 => i as bv8 * 10);
  assert bytes[2..] == [20 as bv8, 30] && bytes[1..3] == [10 as bv8, 20] && bytes[4..] == [] && bytes[..2] == [0 as bv8, 10];
  print bytes[2..], " ", bytes[1..3], " ", bytes[4..], " ", bytes[..2], "\n";

  // The same in generic code
  var charSlice := Slice(chars, 2, 4);
  var byteSlice := Slice(bytes, 3, 4);
  assert charSlice == "cd" && byteSlice == [30];
  print charSlice, " ", byteSlice, "\n";

  // Control: an array without a special representation
  var ints := new int[3](i => i);
  assert ints[1..] == [1, 2];
  print ints[1..], "\n";
}
