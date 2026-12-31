// RUN: %exits-with 4 %verify "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %run --no-verify --target cs "%s" >> "%t"
// RUN: %run --no-verify --target py "%s" >> "%t"
// RUN: %exits-with 2 %resolve "%S/Inputs/github-issue-875-failure.dfy" >> "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%S/Inputs/github-issue-875-failure.dfy" >> "%t"
// RUN: %audit "%S/Inputs/github-issue-875-assumptions.dfy" >> "%t"
// RUN: %exits-with 3 %run --allow-warnings --target cs "%S/Inputs/github-issue-875-assumptions.dfy" >> "%t"
// RUN: %exits-with 3 %run --allow-warnings --target py "%S/Inputs/github-issue-875-assumptions.dfy" >> "%t"
// RUN: %run --allow-warnings --target py --legacy-iterator-body-checks "%S/Inputs/github-issue-875-assumptions.dfy" >> "%t"
// RUN: %audit "%S/Inputs/github-issue-875-include.dfy" >> "%t"
// RUN: %run --allow-warnings --target cs --legacy-iterator-body-checks --test-assumptions Externs --allow-external-contracts "%S/Inputs/github-issue-875-extern.dfy" --input "%S/Inputs/github-issue-875-extern-impl.cs" >> "%t"
// RUN: %exits-with 3 %run --allow-warnings --target cs --test-assumptions Externs --allow-external-contracts "%S/Inputs/github-issue-875-extern.dfy" --input "%S/Inputs/github-issue-875-extern-impl.cs" >> "%t"
// RUN: %exits-with 4 %verify --modular-termination "%S/Inputs/github-issue-875-refinement.dfy" >> "%t"
// RUN: %exits-with 4 %verify --modular-termination --legacy-iterator-body-checks "%S/Inputs/github-issue-875-refinement.dfy" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/github-issue-875-bounded.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"

// https://github.com/erniecohen/dafny/issues/875: several passes did not look inside the body of an iterator. A match
// or a :- statement there crashed Dafny.

datatype Tree = Leaf | Node(left: Tree, value: int, right: Tree)

datatype Outcome<T> = Success(value: T) | Failure(error: string) {
  predicate IsFailure() { Failure? }
  function PropagateFailure(): Outcome<T> requires Failure? { this }
  function Extract(): T requires Success? { value }
}

datatype Status = Fine | Bad {
  predicate IsFailure() { Bad? }
  function PropagateFailure(): Status requires Bad? { this }
}

function Check(n: nat): Status { if n < 100 then Fine else Bad }

function Half(n: int): Outcome<int> {
  if n % 2 == 0 then Success(n / 2) else Failure("odd")
}

method HalfMethod(n: int) returns (r: Outcome<int>)
  ensures r == Half(n)
{
  r := Half(n);
}

lemma Positive(t: Tree)
  ensures Size(t) >= 0
{
}

function Size(t: Tree): int {
  match t case Leaf => 0 case Node(l, _, r) => Size(l) + 1 + Size(r)
}

// Match statements and expressions, nested in each other and in other statements

iterator Matches(t: Tree, n: nat) yields (x: int, s: string)
  requires match t case Leaf => n == 0 case Node(_, _, _) => true
  yield ensures match s case "leaf" => x == 0 case _ => true
{
  match t {
    case Leaf =>
      x, s := 0, "leaf";
      yield;
      assert t.Leaf?;
    case Node(Node(_, a, _), b, Leaf) =>
      x, s := a + b, "left";
      yield;
      assert t.left.Node?;
    case Node(_, v, _) =>
      x := match t.left case Node(_, w, _) => w case Leaf => match t.right { case Leaf => v case Node(_, w, _) => v + w };
      s := "other";
      yield;
      assert v == t.value;
  }
  var i := 0;
  while i < n
    invariant match t case Leaf => n == 0 case Node(_, _, _) => i <= n
  {
    if match t { case Leaf => false case Node(_, v, _) => v == i } {
      match Half(i) {
        case Success(h) => x, s := h, "even"; yield;
        case Failure(e) => x, s := i, e; yield;
      }
    }
    i := i + 1;
  }
  forall u: Tree | u.Node?
    ensures match u case Node(l, _, _) => Size(u) > Size(l) case Leaf => false
  {
    match u {
      case Node(l, _, r) => Positive(l); Positive(r);
    }
  }
  assert Size(t) >= 0 by {
    match t {
      case Leaf =>
      case Node(l, _, r) => Positive(l); Positive(r);
    }
  }
  var y;
  opaque
    ensures y >= 0
  {
    match t {
      case Leaf => y := 0;
      case Node(_, v, _) => y := if v < 0 then -v else v;
    }
  }
  var f := (u: Tree) => match u case Leaf => 0 case Node(_, v, _) => v;
  x, s := y + f(t), "end";
  yield;
}

// :- statements with a keyword, in the same places

iterator Failures(n: nat) yields (x: int) {
  var a := new int[1];
  var h :- expect Half(4);
  assert h == 2;
  x := h;
  yield;
  x :- expect HalfMethod(6);
  assert x == 3;
  yield;
  :- expect Check(n);
  var g :- assert Half(8);
  assert g == 4;
  var i := 0;
  while i < 2 {
    if i == 1 {
      a[0] :- expect Half(10);
      assert a[0] == 5;
      x := a[0];
      yield;
    }
    i := i + 1;
  }
  opaque
    ensures x == 6
  {
    x :- expect Half(12);
  }
  assert Half(14) == Success(7) by {
    var k :- assert Half(14);
    var m :- assume {:axiom} Half(14);
    assert k == m == 7;
  }
  match Half(16) {
    case Success(_) => x :- expect Half(16); yield;
    case Failure(_) =>
  }
}

// Negative controls: what a match or a :- statement establishes is checked, and no more is known

iterator WrongMatch(t: Tree) yields (x: int)
  yield ensures match t case Leaf => x == 0 case Node(_, v, _) => x == v
{
  match t {
    case Leaf =>
      assert t.Node?; // error
      x := 0;
      yield;
    case Node(_, v, _) =>
      x := v + 1;
      yield; // error: yield ensures
  }
}

iterator WrongMatchExpression(t: Tree) yields (x: int) {
  x := match t case Node(_, v, _) => v; // error: missing case
  yield;
}

iterator WrongFailure(n: nat) yields (x: int) {
  x :- assert Half(n); // error
  yield;
  x :- expect Half(n);
  assert x == n; // error
}

// Vacuity: the ends of the bodies above can be reached

iterator Reachable(t: Tree, n: nat) yields (x: int) {
  match t {
    case Leaf => x :- expect Half(n); yield;
    case Node(_, v, _) => x := v; yield;
  }
  assert false; // error
}

method Main() decreases * {
  var t := Node(Node(Leaf, 3, Leaf), 2, Leaf);
  var i := new Matches(t, 4);
  var more := true;
  while more
    invariant (more ==> i.Valid()) && fresh(i._new)
    decreases *
  {
    more := i.MoveNext();
    if more { print i.x, " ", i.s, "\n"; }
  }
  var j := new Failures(3);
  more := true;
  while more
    invariant (more ==> j.Valid()) && fresh(j._new)
    decreases *
  {
    more := j.MoveNext();
    if more { print j.x, "\n"; }
  }
}
