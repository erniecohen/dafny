// RUN: %verify --type-system-refresh --general-newtypes "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %rm -rf "%t.d"
// RUN: %baredafny translate js --no-verify --type-system-refresh --general-newtypes --output "%t.d/out" "%s"
// RUN: %OutputCheck --file-to-check "%t.d/out.js" "%S/Inputs/github-issue-872-js.check"
// RUN: %baredafny translate java --no-verify --type-system-refresh --general-newtypes --output "%t.d/out" "%s"
// RUN: %OutputCheck --file-to-check "%t.d/out-java/_System/__default.java" "%S/Inputs/github-issue-872-java.check"
// The exit code of the next command depends on whether goimports is installed. The Go files are written in either case.
// RUN: %exits-with -any %baredafny translate go --no-verify --type-system-refresh --general-newtypes --output "%t.d/out" "%s"
// RUN: %OutputCheck --file-to-check "%t.d/out-go/src/out.go" "%S/Inputs/github-issue-872-go.check"

// The code generated for cardinalities and multiplicities that are used as a native integer newtype, for the targets that
// github-issue-872.dfy does not run

newtype u8 = x: int | 0 <= x < 256
newtype Natural = x: int | 0 <= x

function SetCardinality(s: set<int>): u8 requires |s| < 256 { |s| }
function MultisetCardinality(s: multiset<int>): u8 requires |s| < 256 { |s| }
function MultisetConversion(s: multiset<int>): u8 requires |s| < 256 { |s| as u8 }
function Multiplicity(s: multiset<int>): u8 requires s[7] < 256 { s[7] }
function Branches(s: multiset<int>, b: bool, u: u8): u8 requires s[7] < 256 {
  Id(if b then s[7] else u)
}
function Cases(s: multiset<int>, b: bool, u: u8): u8 requires s[7] < 256 {
  Id(match b case true => s[7] case false => u)
}
function Let(s: multiset<int>): u8 requires s[7] < 256 {
  Id(var z: u8 := s[7]; z)
}
function Sum(s: multiset<int>, u: u8): u8 requires s[7] + u as int < 256 { s[7] + u }
predicate Less(s: multiset<int>, u: u8) { s[7] < u }
function Update(s: multiset<u8>): multiset<u8> { s[7 := 3] }
function Display(s: multiset<int>, u: u8): nat { |{s[7], u}| }
function DisplaySeq(s: multiset<int>, u: u8): nat { |[s[7], u]| }
function DisplayMap(s: multiset<int>, u: u8): nat { |map[s[7] := u, u := s[7]]| }
function UpdateSeq(s: multiset<int>, q: seq<Natural>): seq<Natural> requires |q| == 1 { q[0 := s[7]] }
function Id(u: u8): u8 { u }

method Loop(s: multiset<int>) requires s[7] < 256 {
  for i: u8 := 0 to s[7] {
    print i;
  }
}

method Assignments(s: multiset<int>) returns (r: Natural) requires s[7] < 256 {
  var n: Natural := s[7];
  var u: u8 := s[7];
  print n, u;
  r := s[7];
}
