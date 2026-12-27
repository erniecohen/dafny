// RUN: %exits-with 4 %verify --type-system-refresh --general-traits=full --general-newtypes --extended-newtype-bases "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Newtypes that are based on a datatype and extend a trait, https://github.com/erniecohen/dafny/issues/825

trait Tr { function f(): int }
datatype List = Nil | Cons(head: int, tail: List)
newtype Chain extends Tr = List { function f(): int { 3 } }
newtype Rope extends Tr = List { function f(): int { 4 } }

lemma Different(l: List) {
  var c := l as Chain;
  var r := l as Rope;
  var t: Tr := c;
  var u: Tr := r;
  assert t.f() == 3 && u.f() == 4 && t != u;
  assert t is Chain && !(t is Rope) && t as Chain as List == l;
  assert false; // error
}

// Termination: the rank of a datatype value is that of its box, with or without a tag
function Size(l: List): nat {
  match l
  case Nil => 0
  case Cons(_, tail) => 1 + Size(tail)
}

datatype Cell<T> = Cell(value: T)

function InSequence(s: seq<Rope>): nat
  decreases s
{
  if s == [] then 0 else OfList(s[0] as List)
}

function InCell(c: Cell<Rope>): nat
  decreases c
{
  OfList(c.value as List)
}

// The calls that the conditions rule out make the functions mutually recursive
function OfList(l: List): nat
  decreases l
{
  if l.Cons? then OfList(l.tail) else if !l.Nil? then InSequence([]) + InCell(Cell(l as Rope)) else 0
}

function BadInCell(c: Cell<Rope>): nat
  decreases c
{
  BadOfList(c.value as List)
}

function BadOfList(l: List): nat
  decreases l
{
  if l.Cons? then BadInCell(Cell(l as Rope)) else 0 // error: decreases
}

function BadSize(l: List): nat {
  match l
  case Nil => 0
  case Cons(_, tail) => 1 + BadSize(l) // error: decreases
}
