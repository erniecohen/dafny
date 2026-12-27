// RUN: %testDafnyForEachCompiler --compilers cs,java,js,go,py "%s" -- --type-system-refresh=true --general-newtypes=true --general-traits=datatype

// Regression (https://github.com/erniecohen/dafny/issues/945): in Java, a value of an unsigned native type was printed as a signed
// number when it was in a collection, tuple or datatype or had the type of a type parameter: [200] was printed as [-56].

newtype u8 = x: int | 0 <= x < 0x100
newtype u16 = x: int | 0 <= x < 0x1_0000
newtype u32 = x: int | 0 <= x < 0x1_0000_0000
newtype u64 = x: int | 0 <= x < 0x1_0000_0000_0000_0000
newtype i8 = x: int | -0x80 <= x < 0x80
newtype Derived = u8
newtype Bits = b: bv16 | b != 1
newtype Bytes = s: seq<u8> | true
newtype Sequence<T> = s: seq<T> | true
type Large = x: u8 | 100 < x witness 101
type Short<T> = s: seq<T> | |s| < 5

datatype Option<+T> = None | Some(value: T)
datatype Record<T> = Record(x: T, s: seq<T>, o: Option<T>, m: map<T, (T, int)>, q: Sequence<T>, h: Short<T>)
datatype Fixed = Fixed(a: u8, s: seq<u16>, o: Option<bv32>, t: (u64, bv64))
datatype Wrapper<T> = Wrapper(w: T)
datatype List<T> = Nil | Cons(head: T, tail: List<T>)

class Cell<T> {
  var x: T
  constructor (x: T) { this.x := x; }
  method Print() { print x, [x], (x, 1), "\n"; }
}

trait Holder<T> extends object {
  const y: T
  method Print() { print y, [y], Some(y), "\n"; }
}

class ByteHolder extends Holder<u8> {
  constructor () { y := 200; }
}

method Print<T>(x: T) {
  print x, " ", [x], " ", (x, x), " ", Some(x), " ", Wrapper(x), " ", Cons(x, Nil), "\n";
}

method PrintCollections<T(==)>(x: T) {
  print {x}, " ", multiset{x, x}, " ", map[x := x], " ", iset{x}, " ", imap[x := [x]], " ",
    Record(x, [x], Some(x), map[x := (x, 1)], [x], [x]), "\n";
}

method PrintSequence<T>(s: seq<T>, q: Sequence<T>, h: Short<T>) {
  print s, q, h, (s, 1), Some(s), "\n";
}

method Main() {
  var a: u8, b: u16, c: u32, d: u64 := 200, 50000, 3000000000, 0xFFFF_FFFF_FFFF_FFFF;
  var e: bv8, f: bv16, g: bv32, h: bv64 := 200, 50000, 3000000000, 0xFFFF_FFFF_FFFF_FFFF;
  var i: i8, j: Derived, k: Bits, l: Bytes, m: Large := -56, 201, 50000, [a], 202;
  print [a], [b], [c], [d], [e], [f], [g], [h], [i], [j], [k], [l], [m], "\n";
  print (a, b, c, d), (e, f, g, h), (i, j, k, l, m), (a, ghost 1, b), "\n";
  print Fixed(a, [b], Some(g), (d, h)), Some((a, [e])), [Some(a)], [Wrapper(a)], "\n";
  print [[a]], {[a]}, map[(a, b) := {c}], multiset{(d, [e])}, "\n";
  Print(a); Print(b); Print(c); Print(d); Print(e); Print(f); Print(g); Print(h);
  Print(i); Print(j); Print(k); Print(l); Print(m); Print([a]); Print((a, [b])); Print(Some(a));
  Print('c'); Print("ab"); Print(true); Print(1.5); Print(-7);
  PrintCollections(a); PrintCollections(b); PrintCollections(c); PrintCollections(d);
  PrintCollections(e); PrintCollections(f); PrintCollections(g); PrintCollections(h);
  PrintCollections(i); PrintCollections([a]); PrintCollections('c');
  PrintSequence([a], [a], [a]); PrintSequence([h], [h], [h]); PrintSequence([i], [i], [i]); PrintSequence("ab", ['c'], "d");
  var cell := new Cell(a); cell.Print();
  var cells := new Cell([f]); cells.Print();
  var holder := new ByteHolder(); holder.Print();
  var bytes := new u8[2](_ => 200); print bytes[..], seq(2, _ => a) + [a], "\n";
}
