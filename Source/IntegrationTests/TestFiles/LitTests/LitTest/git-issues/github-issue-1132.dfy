// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// Regression (https://github.com/erniecohen/dafny/issues/1132): {:autoReq} crashed when it copied a precondition
// with a "match" statement, or a "match" expression with a constant as a pattern.

datatype Option<T> = None | Some(value: T)
const Three := 3

function ConstantPattern(x: int): int requires match x case Three => true case _ => false { 0 }
function {:autoReq} CopyConstantPattern(x: int): int { ConstantPattern(x) }

function Statement(x: nat): int
  requires (assert true by { match Some(x) { case Some(z) => assert z == x; case None => } } x > 0)
{ 0 }
function {:autoReq} CopyStatement(x: nat): int { Statement(x) + Statement(x + 1) }

function NestedPatterns<T>(x: Option<Option<T>>, n: int): int
  requires (assert n == n by {
      match (x, n) {
        case (Some(Some(t)), Three) => var u := t; assert Some(u) == x.value;
        case (Some(None), 4) =>
        case (_, k: int) => assert k == n;
      }
    } n > 0)
{ 0 }
function {:autoReq} CopyNestedPatterns(x: Option<Option<int>>, n: int): int {
  NestedPatterns(x, n) + NestedPatterns<bool>(None, 3)
}

method Good() {
  var a := CopyConstantPattern(3);
  var b := CopyStatement(1);
  var c := CopyNestedPatterns(Some(None), 4);
}

// Each precondition is copied, and copied with the right value.

method WrongConstantPattern() {
  var a := CopyConstantPattern(4); // error
}

method WrongStatement() {
  var b := CopyStatement(0); // error
}

method WrongNestedPatterns() {
  var c := CopyNestedPatterns(None, 0); // error
}
