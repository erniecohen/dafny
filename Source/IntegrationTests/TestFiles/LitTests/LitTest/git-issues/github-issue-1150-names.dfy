// RUN: %translate go --no-verify --allow-warnings "%s" --output "%t.d/out" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %OutputCheck --file-to-check "%t.d/out-go/src/out.go" "%S/Inputs/github-issue-1150.check"

// https://github.com/erniecohen/dafny/issues/1150: in Go, only a parameter that would hide something that the function can use gets
// another name.

module Other {
  datatype Elsewhere = Elsewhere(x: int, y: int)
}
datatype List = Nil | Cons(List: int)
newtype Small = x: int | 0 <= x < 10
type Even = x: int | x % 2 == 0
class Cell { constructor () { } }

method Kept(list: int, Elsewhere: Other.Elsewhere, Small: Small, Even: Even, Nil: int, os: int) returns (Cons: int) { Cons := 0; }
method Renamed(List: int, Cell: int, nil: int) returns (r: int) { r := List + Cell + nil; }

method Main() {
  var kept := Kept(1, Other.Elsewhere.Elsewhere(2, 2), 3, 4, 5, 6);
  var renamed := Renamed(1, 2, 3);
}
