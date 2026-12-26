// RUN: %testDafnyForEachCompiler --refresh-exit-code=0 "%s"

// Regression (https://github.com/erniecohen/dafny/issues/967): each access to a static constant without an initializer
// evaluated the default of its type again. If that default allocates an array, then two accesses returned two different
// arrays, although the verifier proves them equal.

const single: array<int>
const pair: (int, array<int>)
const wrapped: Wrapped
const arrow: int -> array<int>
const small: Small
const synonym: Synonym
const number: int
const maybe: array?<int>

// These constants use other constants, some of which are declared later.
const first: array<int> := second
const second: array<int> := third.1
const third: (int, array<int>)
const both: (array<int>, array<int>) := (first, single)
const several: seq<array<int>> := [single, second]

datatype Wrapped = Wrapped(a: array<int>, b: bool)
type Small = a: array<int> | true witness single
type Synonym = (array<int>, bool)

module Inner {
  const c: array<bool>
  module Innermost {
    const c: array<bool>
  }
}

trait Trait {
  static const s: array<int>
  const i: array<int>
}

class Class extends Trait {
  static const s2: array<int>
  const own: array<int>
  const given: array<int>
  constructor (a: array<int>)
    ensures given == a
  {
    given := a;
  }
}

datatype Data = Data(x: int) | More(y: int, z: bool) {
  static const s: (array<int>, array<int>)
  const i: array<int>
  const copy: array<int> := i
}

newtype Number = x: int | 0 <= x < 100 {
  static const s: array<int>
  const i: array<int>
}

class Generic<T(0)> {
  static const array1: array<T>
  static const element: T
  static const other: array<int>
  static const copy: array<T> := array1
  static const tuple: (array<T>, T, int)
  static method Same<U(0)>() returns (b: bool) {
    b := (Generic<T>.array1 as object) == (Generic<U>.array1 as object);
  }
  static method Get() returns (a: array<T>)
    ensures a == array1
  {
    a := array1;
  }
}

datatype GenericData<T(0), U(0)> = Left(x: T) | Right(y: U) {
  static const s: array<U>
  const i: array<T>
  method Get() returns (a: array<T>)
    ensures a == i
  {
    a := this.i;
  }
  static method Nested() returns (a: array<seq<U>>)
    ensures a == Generic<seq<U>>.array1
  {
    var g := Generic<seq<U>>.Get();
    a := g;
  }
}

trait GenericTrait<T(0)> {
  static const s: array<T>
}

type Positive = x: int | 0 < x witness 5
newtype Byte1 = x: int | 0 <= x < 256
newtype Byte2 = x: int | 0 <= x < 256
datatype Option<T> = None | Some(value: T)

method Check(name: string, b: bool)
{
  print name, ": ", b, "\n";
}

method Main() {
  Modules();
  Types();
  Generics();
  Instantiations();
  Distinct();
  ErasedTypes();
  ErasedTypesDiffer();
  ConcreteUnit.Test();
  Client.Test();
  ReplaceableClient.Test();
}

method Modules() {
  assert single == single && pair == pair && wrapped == wrapped && small == small && synonym == synonym && maybe == maybe;
  assert arrow(3) == arrow(3) && first == second == third.1 && both == (second, single);
  Check("single", single == single);
  Check("pair", pair == pair && pair.1 == pair.1);
  Check("wrapped", wrapped == wrapped);
  Check("arrow", arrow(3) == arrow(3));
  Check("subset type", small == small);
  Check("synonym", synonym == synonym);
  Check("values", number == 0 && maybe == null && maybe == maybe);
  Check("order", first == second && second == third.1 && both.0 == first && both.1 == single);
  Check("sequence", several[0] == single && several[1] == third.1);
  Check("modules", Inner.c == Inner.c && Inner.Innermost.c == Inner.Innermost.c);
  Check("length", single.Length == 0 && pair.1.Length == 0 && Inner.c.Length == 0);
}

method Types() {
  var a := new int[3];
  var c := new Class(a);
  var d := new Class(a);
  Check("trait", Trait.s == Trait.s && c.i == c.i);
  Check("class", Class.s2 == Class.s2 && c.own == c.own && c.given == a && d.given == a);
  var x := Data(5);
  assert Data.s == Data.s && x.i == x.i && x.copy == x.i;
  Check("datatype", Data.s == Data.s && x.i == x.i && x.copy == x.i);
  // equal values have equal members
  assert x == Data(5) && Data(5).i == x.i;
  Check("equal values", Data(5).i == x.i);
  var n: Number := 7;
  Check("newtype", Number.s == Number.s && n.i == n.i && (7 as Number).i == n.i);
}

method Generics() {
  assert Generic<int>.array1 == Generic<int>.array1;
  assert Generic<array<int>>.element == Generic<array<int>>.element;
  Check("generic class", Generic<int>.array1 == Generic<int>.array1);
  Check("element", Generic<array<int>>.element == Generic<array<int>>.element);
  Check("copy", Generic<int>.copy == Generic<int>.array1);
  Check("tuple", Generic<int>.tuple == Generic<int>.tuple);
  Check("other", Generic<int>.other == Generic<int>.other);
  Check("generic trait", GenericTrait<bool>.s == GenericTrait<bool>.s);
  var g: GenericData<int, bool> := Left(3);
  assert g.i == g.i;
  Check("generic datatype", GenericData<int, bool>.s == GenericData<int, bool>.s && g.i == g.i);
  var a := g.Get();
  Check("method", a == g.i);
  var n := GenericData<bool, int>.Nested();
  Check("nested", n == Generic<seq<int>>.array1);
}

// The type arguments reach the constant in different ways, as types and as type parameters.
method Instantiations() {
  Check("seq", Generic<seq<int>>.array1 == Generic<seq<int>>.array1);
  Check("tuple", Generic<(int, bool)>.array1 == Generic<(int, bool)>.array1);
  Check("datatype", Generic<Option<int>>.array1 == Generic<Option<int>>.array1);
  var b := Generic<int>.Same<int>();
  Check("same int", b);
  b := Generic<Positive>.Same<Positive>();
  Check("same subset type", b);
  b := Generic<Byte1>.Same<Byte1>();
  Check("same newtype", b);
  b := Generic<Option<seq<int>>>.Same<Option<seq<int>>>();
  Check("same datatype", b);
  b := Generic<map<int, set<bool>>>.Same<map<int, set<bool>>>();
  Check("same map", b);
  b := Generic<int -> bool>.Same<int -> bool>();
  Check("same arrow", b);
  b := Generic<array<int>>.Same<array<int>>();
  Check("same array", b);
}

// Controls: these arrays are different, as they were before.
method Distinct() {
  var a := new int[3];
  var c := new Class(a);
  var d := new Class(a);
  Check("different constants", single != pair.1 && Data.s.0 != Data.s.1 && Inner.c != Inner.Innermost.c);
  Check("different objects", c.own != d.own && c.i != d.i);
  Check("different types", (Generic<int>.array1 as object) != (Generic<bool>.array1 as object));
  var b := Generic<int>.Same<bool>();
  Check("different arguments", !b);
  b := Generic<Byte1>.Same<Byte2>();
  Check("different newtypes", !b);
  b := Generic<seq<int>>.Same<seq<bool>>();
  Check("different sequences", !b);
}

// The target programs erase the wrappers around one value and the ghost components of tuples, but these are types of their own.
datatype IntWrapper = IntWrapper(x: int)
datatype IntWrapper2 = IntWrapper2(x: int)
datatype Wrapper<X> = Wrapper(x: X)
datatype Phantom<X> = Phantom(x: int)
type WrapperSynonym<X> = Wrapper<X>
type GhostBool = (int, ghost bool)
type GhostInt = (int, ghost int)
class Item {}

class Cell<T(0)> {
  static const k: array<T>
  static const ghostPart: array<(int, ghost T)>
  static const phantomPart: array<Phantom<T>>
  static method Same<U(0)>() returns (one: bool, sequence: bool, ghosts: bool, phantoms: bool) {
    one := (Cell<T>.k as object) == (Cell<U>.k as object);
    sequence := (Cell<seq<T>>.k as object) == (Cell<seq<U>>.k as object);
    ghosts := (Cell<T>.ghostPart as object) == (Cell<U>.ghostPart as object);
    phantoms := (Cell<T>.phantomPart as object) == (Cell<U>.phantomPart as object);
  }
  static method Get() returns (a: array<T>, b: array<seq<T>>)
    ensures a == Cell<T>.k && b == Cell<seq<T>>.k
  {
    a, b := Cell<T>.k, Cell<seq<T>>.k;
  }
}

method Pass<U(0)>() returns (a: array<U>, b: array<seq<U>>)
  ensures a == Cell<U>.k && b == Cell<seq<U>>.k
{
  a, b := Cell<U>.k, Cell<seq<U>>.k;
}

method SameThroughGenerics<U(0)>(name: string) {
  var a, b := Pass<U>();
  var c, d := Cell<U>.Get();
  var one, sequence, ghosts, phantoms := Cell<U>.Same<U>();
  Check(name, a == c == Cell<U>.k && b == d == Cell<seq<U>>.k && one && sequence && ghosts && phantoms);
}

method DifferentThroughGenerics<T(0), U(0)>(name: string) {
  var one, sequence, ghosts, phantoms := Cell<T>.Same<U>();
  Check(name, !one && !sequence && !ghosts && !phantoms);
}

method ErasedTypes() {
  SameThroughGenerics<IntWrapper>("same wrapper");
  SameThroughGenerics<WrapperSynonym<IntWrapper>>("same nested wrapper");
  SameThroughGenerics<Phantom<bool>>("same phantom");
  SameThroughGenerics<GhostBool>("same ghost tuple");
  SameThroughGenerics<nat>("same nat");
  SameThroughGenerics<map<IntWrapper, seq<Item?>>>("same map of wrappers");
  var a, b := Pass<IntWrapper>();
  Check("wrapper", a == Cell<IntWrapper>.k && b == Cell<seq<IntWrapper>>.k);
  var c, d := Pass<GhostBool>();
  Check("ghost tuple", c == Cell<(int, ghost bool)>.k && d == Cell<seq<(int, ghost bool)>>.k);
  var e, f := Pass<Wrapper<int>>();
  Check("wrapper synonym", e == Cell<WrapperSynonym<int>>.k && f == Cell<seq<WrapperSynonym<int>>>.k);
}

method ErasedTypesDiffer() {
  assert (Cell<IntWrapper>.k as object) != (Cell<int>.k as object);
  assert (Cell<IntWrapper>.k as object) != (Cell<IntWrapper2>.k as object);
  assert (Cell<seq<IntWrapper>>.k as object) != (Cell<seq<int>>.k as object);
  assert (Cell<GhostBool>.k as object) != (Cell<GhostInt>.k as object);
  assert (Cell<int>.ghostPart as object) != (Cell<bool>.ghostPart as object);
  Check("wrapper and its content", (Cell<IntWrapper>.k as object) != (Cell<int>.k as object));
  Check("two wrappers", (Cell<IntWrapper>.k as object) != (Cell<IntWrapper2>.k as object));
  Check("sequences of wrappers", (Cell<seq<IntWrapper>>.k as object) != (Cell<seq<int>>.k as object));
  Check("ghost components", (Cell<GhostBool>.k as object) != (Cell<GhostInt>.k as object));
  Check("ghost part", (Cell<int>.ghostPart as object) != (Cell<bool>.ghostPart as object));
  DifferentThroughGenerics<IntWrapper, int>("different wrapper");
  DifferentThroughGenerics<IntWrapper, IntWrapper2>("different wrappers");
  DifferentThroughGenerics<Wrapper<int>, Wrapper<nat>>("different contents");
  DifferentThroughGenerics<Phantom<int>, Phantom<bool>>("different phantoms");
  DifferentThroughGenerics<GhostBool, GhostInt>("different ghost components");
  DifferentThroughGenerics<GhostBool, int>("different ghost tuple");
  DifferentThroughGenerics<nat, int>("different subset type");
  DifferentThroughGenerics<seq<Item>, seq<Item?>>("different nullness");
  // a local variable whose type has the type argument
  var x := Cell<int>.k;
  var y := Cell<seq<int>>.k;
  Check("local variables", x.Length == 0 && y.Length == 0 && x == Cell<int>.k && y == Cell<seq<int>>.k);
}

module Library {
  class Lib<T(0)> {
    static const k: array<T>
  }
}

abstract module AbstractUnit {
  import opened Library
  type T(0)
  method Get() returns (a: array<T>, b: array<seq<T>>)
    ensures a == Lib<T>.k && b == Lib<seq<T>>.k
  {
    a, b := Lib<T>.k, Lib<seq<T>>.k;
  }
}

module ConcreteUnit refines AbstractUnit {
  datatype R = R(x: int)
  type T = R
  method Test() {
    var a, b := Get();
    print "refined type: ", a == Lib<R>.k && b == Lib<seq<R>>.k, "\n";
  }
}

module Provider {
  import opened Library
  export provides T, Get, Library
  datatype D = D(x: int)
  type T(0) = D
  method Get() returns (a: array<T>)
    ensures a == Lib<T>.k
  {
    a := Lib<D>.k;
  }
}

module Client {
  import opened Library
  import Provider
  method Test() {
    var a := Provider.Get();
    print "opaque type: ", a == Lib<Provider.T>.k, "\n";
  }
}

replaceable module Replaceable {
  import opened Library
  datatype E = E1 | E2(x: int)
  method Get() returns (a: array<E>, b: array<seq<E>>)
    ensures a == Lib<E>.k && b == Lib<seq<E>>.k
}

module Replacement replaces Replaceable {
  method Get() returns (a: array<E>, b: array<seq<E>>) {
    a, b := Lib<E>.k, Lib<seq<E>>.k;
  }
}

module ReplaceableClient {
  import opened Library
  import Replaceable
  method Test() {
    var a, b := Replaceable.Get();
    print "type of a replaced module: ", a == Lib<Replaceable.E>.k && b == Lib<seq<Replaceable.E>>.k, "\n";
  }
}
