// Used by github-issue-1045.dfy. The value that a refining module gives an inherited local variable is checked.
module Base {
  method Value() returns (r: int) ensures r == 1 { var x: int :| x == 1; r := x; }
}
module Refining refines Base {
  method Value() returns (r: int) {
    var x := 2; // error: the inherited condition
    ...;
  }
}
