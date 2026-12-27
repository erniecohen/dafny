// RUN: %exits-with 4 %verify --type-system-refresh=true --general-newtypes=true "%s" > "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=true --general-newtypes=true --legacy-unchecked-newtype-results "%s" >> "%t"
// RUN: %verify --type-system-refresh=true --general-newtypes=true --legacy-unchecked-newtype-results "%S/Inputs/git-issue-839-false.dfy" >> "%t"
// RUN: %exits-with 4 %verify --type-system-refresh=true --general-newtypes=true "%S/Inputs/git-issue-839-false.dfy" >> "%t"
// RUN: %verify --type-system-refresh=true --general-newtypes=true "%S/Inputs/git-issue-839-positive.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/839): the results of some expressions were not checked
// against the constraint of their newtype.  Each Bad declaration below must be rejected.  The hidden
// --legacy-unchecked-newtype-results restores the old rule, under which only the controls fail, and
// Inputs/git-issue-839-false.dfy proves false.  Results that do satisfy the constraint are still accepted
// (Inputs/git-issue-839-positive.dfy).  See also git-issue-6368.dfy.

newtype Pair = s: seq<int> | |s| == 2 witness [0, 0]
newtype SortedPair = p: Pair | forall i, j :: 0 <= i < j < |p| ==> p[i] <= p[j] witness [0, 0]

function BadBaseConstraint(n: nat): SortedPair { seq(n, i => i) }  // error: n may not be 2, as the base type requires

function BadNestedUpdate(p: SortedPair): SortedPair { p[1 := 0][0 := 1] }  // error: twice, for each update

newtype Partial = m: imap<int, int> | 0 !in m witness imap[]

ghost function BadImapUpdate(m: Partial): Partial { m[0 := 1] }  // error: 0 is a key

newtype AllNat = s: seq<int> | forall x <- s :: 0 <= x witness []

function BadElements(n: nat): AllNat { seq(n, i => i - 1) }  // error: the first element is -1

newtype TrueBool = b: bool | b witness true

ghost function BadNonincreases(): TrueBool { 1 nonincreases to 2 }  // error: the value is false

class Cell { var data: int }

method BadInMethod(c: Cell) modifies c {
  label L:
  c.data := c.data + 1;
  ghost var t: TrueBool := unchanged@L(c);  // error
}

// The controls must fail under every option
newtype Zero = x: int | x == 0

function ControlMultiplicity(m: multiset<int>): Zero { m[0] }  // error: a multiplicity is a nat, checked where it is used

function ControlDisplay(): AllNat { [-1] }  // error

method ControlReachable(s: AllNat, p: Partial)
  requires |s| > 0
  ensures false  // error
{
  var s': AllNat := s[0 := 3];
  var s'': AllNat := seq(3, i => i);
  ghost var p': Partial := p[1 := 1];
  ghost var t: TrueBool := 2 decreases to 1;
  ghost var u: TrueBool := unchanged(set c: Cell | false);
}
