// Results that satisfy the constraint of their newtype
newtype Evens = s: seq<int> | forall x <- s :: x % 2 == 0 witness []

function Construction(n: nat): Evens { seq(n, i => 2 * i) }

function SeqUpdate(s: Evens, i: nat): Evens
  requires i < |s|
{ s[i := 4] }

newtype Partial = m: map<int, int> | 0 !in m witness map[]

function MapUpdate(m: Partial, k: int): Partial
  requires k != 0
{ m[k := 1] }

newtype PartialImap = m: imap<int, int> | 0 !in m witness imap[]

ghost function ImapUpdate(m: PartialImap, k: int): PartialImap
  requires k != 0
{ m[k := 1] }

newtype AtMostOne = m: multiset<int> | m[0] <= 1 witness multiset{}

function MultisetUpdate(m: AtMostOne): AtMostOne { m[0 := 1] }

newtype TrueBool = b: bool | b witness true

ghost function DecreasesTo(): TrueBool { 2 decreases to 1 }

ghost function Nonincreases(n: nat): TrueBool { n nonincreases to n }

class Cell { var data: int }

twostate function Unchanged(c: Cell): TrueBool
  requires unchanged(c)
  reads c
{ unchanged(c) }

// The type of the result of an update of a subset type is the base type, so the constraint is not required of it
type SmallMap = m: map<int, int> | |m| <= 1

function UpdateOfSubsetType(m: SmallMap, k: int): map<int, int> { m[k := 0] }
