// RUN: %exits-with 4 %verify --error-limit:0 --type-system-refresh=false --general-traits=legacy --general-newtypes=false "%s" > "%t"
// RUN: %exits-with 4 %verify --error-limit:0 --type-system-refresh --general-traits=datatype --general-newtypes "%s" >> "%t"
// RUN: %verify "%S/Inputs/github-issue-895-positive.dfy" >> "%t"
// RUN: %verify --legacy-unchecked-multiset-index "%S/Inputs/github-issue-895-legacy.dfy" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/github-issue-895-legacy.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/895): the index of a multiset selection m[e] was not checked
// for well-formedness, so a recursive call in it had no termination check, which proved false.
// Inputs/github-issue-895-positive.dfy has the accepted uses.

class Cell { var data: int }

function Positive(x: int): int
  requires 0 < x
{
  x
}

// Every kind of check, in a function

function Recursion(x: int): (r: nat)
  ensures false
{
  multiset{1}[Recursion(x)] // error: termination
}

function Division(m: multiset<int>, z: int): nat {
  m[1 / z] // error: division by zero
}

function Precondition(m: multiset<int>, z: int): nat {
  m[Positive(z)] // error: precondition
}

function Reads(m: multiset<int>, c: Cell): nat {
  m[c.data] // error: reads
}

function Null(m: multiset<int>, c: Cell?): nat
  reads c
{
  m[c.data] // error: null
}

function Assertion(m: multiset<int>, z: int): nat {
  m[assert z == 0; z] // error: assertion
}

function Destructor(m: multiset<int>, s: seq<int>): nat {
  m[s[0]] // error: index out of range
}

// Nested selections: the outer and the inner index, and the selection in the multiset

function InnerIndex(m: multiset<int>, z: int): nat {
  m[m[1 / z]] // error: division by zero
}

function SequenceIndex(m: multiset<int>, s: seq<int>, z: int): int
  requires forall x :: m[x] < |s|
{
  s[m[1 / z]] // error: division by zero
}

function MapIndex(m: multiset<int>, f: map<int, int>, z: int): nat {
  m[f[z]] // error: domain
}

function MultisetOfSelection(m: multiset<int>, n: multiset<int>, z: int): nat {
  (if n[1 / z] == 0 then m else n)[3] // error: division by zero
}

function InnerRecursion(m: multiset<int>, x: int): (r: nat)
  ensures false
{
  m[m[InnerRecursion(m, x)]] // error: termination
}

// The index and the value of an update were checked before

function UpdateIndex(m: multiset<int>, z: int): multiset<int> {
  m[1 / z := 1] // error: division by zero
}

function UpdateValue(m: multiset<int>, z: int): multiset<int> {
  m[1 := 1 / z] // error: division by zero, and the value can be negative
}

function UpdateRecursion(x: int): (r: multiset<int>)
  ensures false
{
  multiset{1}[|UpdateRecursion(x)| := 1] // error: termination
}

function UpdateAtSelection(m: multiset<int>, z: int): multiset<int> {
  m[m[1 / z] := m[2 / z]] // error: division by zero
}

// Specifications

method Requires(m: multiset<int>, z: int)
  requires m[1 / z] == 0 // error: division by zero

method Ensures(m: multiset<int>, z: int) returns (r: int)
  ensures m[1 / r] == 0 // error: division by zero

function FunctionRequires(m: multiset<int>, z: int): int
  requires m[1 / z] == 0 // error: division by zero

function FunctionEnsures(m: multiset<int>, z: int): (r: int)
  ensures m[1 / r] == 0 // error: division by zero

method Decreases(m: multiset<int>, z: int)
  decreases m[1 / z] // error: division by zero

function Frame(m: multiset<int>, z: int, c: Cell): int
  reads if m[1 / z] == 0 then {} else {c} // error: division by zero

// Statements

method Statements(m: multiset<int>, z: int, a: array<int>, k: int)
  requires forall x :: m[x] < a.Length
  modifies a
{
  if
  case k == 0 =>
    print m[1 / z]; // error: division by zero
  case k == 1 =>
    var x := m[1 / z]; // error: division by zero
  case k == 2 =>
    a[m[1 / z]] := 0; // error: division by zero
  case k == 3 =>
    if m[1 / z] == 0 { // error: division by zero
    }
  case k == 4 =>
    while m[1 / z] < 0 // error: division by zero
    {
    }
  case k == 5 =>
    var n := 0;
    while n < 3
      invariant m[1 / z] == m[1 / z] // error: division by zero
    {
      n := n + 1;
    }
  case k == 6 =>
    assert m[Positive(z)] == m[z]; // error: precondition
  case k == 7 =>
    forall i | 0 <= i < m[1 / z] { // error: division by zero
      a[i] := 0;
    }
  case k == 8 =>
    var x :| x == m[1 / x]; // error: division by zero
  case true =>
}

twostate lemma Old(c: Cell, m: multiset<int>)
  ensures old(m[1 / c.data]) == 0 // error: division by zero

method CallsLemma(m: multiset<int>, z: int) returns (r: nat)
  ensures false
{
  r := m[(LemmaRecursion(m, z); 0)];
}

lemma LemmaRecursion(m: multiset<int>, z: int)
  ensures false
{
  ghost var r := m[(LemmaRecursion(m, z); 0)]; // error: termination
}

method Comprehensions(m: multiset<int>, z: int) {
  ghost var a := forall i: int :: m[1 / i] == 0; // error: division by zero
  ghost var b := set i: int | 0 <= i < 3 :: m[1 / i]; // error: division by zero
  var f := (i: int) => m[1 / i]; // error: division by zero
  var g := seq(3, i => m[1 / i]); // error: division by zero
}

// Constants and types

const Constant := multiset{1}[1 / (|{0}| - 1)] // error: division by zero

type Subset = x: int | multiset{1}[1 / x] == 0 witness 5 // error: division by zero

// Iterators

iterator Iterator(m: multiset<int>, z: int) yields (y: int)
  requires m[1 / z] == 0 // error: division by zero
  yield ensures m[2 / y] >= 0 // error: division by zero
{
  y := 3;
  yield;
}

iterator IteratorBody(m: multiset<int>, z: int) yields (y: int)
{
  y := m[1 / z]; // error: division by zero
  yield m[Positive(z)]; // error: precondition
}
