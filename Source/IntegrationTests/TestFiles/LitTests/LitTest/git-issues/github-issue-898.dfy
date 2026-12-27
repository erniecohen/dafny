// RUN: %verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target cs --output "%t.cs/out" "%s" >> "%t"
// RUN: %run --no-verify --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target py --output "%t.py/out" "%s" >> "%t"
// RUN: %run --no-verify --enforce-determinism --type-system-refresh --general-newtypes --general-traits=datatype --standard-libraries:false --target rs --output "%t.rs/out" "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %baredafny translate js --no-verify --type-system-refresh --general-newtypes --standard-libraries:false --output "%t.inspect/out" "%s"
// RUN: %OutputCheck --file-to-check "%t.inspect/out.js" "%S/Inputs/github-issue-898-js.check"
// RUN: %baredafny translate java --no-verify --type-system-refresh --general-newtypes --standard-libraries:false --output "%t.inspect/out" "%s"
// RUN: %OutputCheck --file-to-check "%t.inspect/out-java/_System/__default.java" "%S/Inputs/github-issue-898-java.check"
// goimports can fail after the Go source has been written.
// RUN: %exits-with -any %baredafny translate go --no-verify --type-system-refresh --general-newtypes --standard-libraries:false --output "%t.inspect/out" "%s"
// RUN: %OutputCheck --file-to-check "%t.inspect/out-go/src/out.go" "%S/Inputs/github-issue-898-go.check"

newtype U8 = x: int | 0 <= x < 256

datatype Packet = Packet(items: seq<seq<U8>>, lookup: map<U8, U8>)
datatype Box<T> = Box(item: T)

method Main() {
  var counts := multiset{1, 1, 2};
  var seven: U8 := 7;

  var display: seq<U8> := [counts[1], seven];
  assert display[0] + seven == 9;
  print display[0] + seven, "\n";

  var built: seq<U8> := seq(3, i => counts[1]);
  var f: int -> U8 := i => counts[1];
  assert built[2] + f(0) == 4;
  print built[2] + f(0), "\n";

  var lookup: map<U8, U8> := map[counts[1] := counts[2], seven := seven];
  var packet := Packet([[counts[1], seven]], map[counts[1] := counts[2]]);
  var box: Box<seq<U8>> := Box([counts[1], seven]);
  assert lookup[2] == 1 && packet.lookup[2] == 1 && packet.items[0][0] == 2 && box.item[0] == 2;
  print lookup[2], " ", packet.lookup[2], " ", packet.items[0][0], " ", box.item[0], "\n";

  var usesCardinality: seq<seq<U8>> := [[|counts|, counts[1]]];
  assert usesCardinality[0][0] == 3 && usesCardinality[0][1] == 2;
  print usesCardinality[0][0], " ", usesCardinality[0][1], "\n";

  var items: set<U8>, bag: multiset<U8> := {counts[1], seven}, multiset{counts[1], seven};
  assert 2 in items && bag[2] == 1;
  print 2 in items, " ", bag[2], "\n";

  var inferred := [counts[1], seven];
  var copied: seq<U8> := inferred;
  assert copied[0] + seven == 9;
  print copied[0] + seven, "\n";
}
