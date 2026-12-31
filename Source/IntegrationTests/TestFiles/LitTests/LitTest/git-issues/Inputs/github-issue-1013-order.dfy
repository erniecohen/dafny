// A component "this by O" of a decreases clause keeps its order at a call: X decreases by it, and Y does not.
module OrderOfThis {
  import opened Std.Termination.Orders

  ghost predicate {:termination_closed} Down(x: nat, y: nat) { x > y }

  lemma DownWellFounded() ensures wellFounded<nat>(Down) {
    forall c: Chain<nat> ensures stops<nat>(Down, c) {
      if forall n: nat :: Down(c(n), c(n + 1)) {
        DownBound(c(0) + 1);
      }
    }
  }

  lemma DownBound(n: nat)
    ensures forall c: Chain<nat> :: (forall k: nat :: Down(c(k), c(k + 1))) ==> c(n) + n <= c(0)
  {
    if n > 0 {
      DownBound(n - 1);
      forall c: Chain<nat> | forall k: nat :: Down(c(k), c(k + 1)) ensures c(n) + n <= c(0) {
        assert Down(c(n - 1), c(n));
      }
    }
  }

  datatype {:termination_closed} D = D(n: nat) {
    lemma X() requires n <= 9 decreases this by O() { if n < 9 { D(n + 1).X(); } }
    lemma Y() requires n <= 9 decreases this by O() { if n > 0 { D(n - 1).Y(); } } // error: n decreases, but O is reversed
  }
  function {:termination_closed} Rank(d: D): nat { if d.n <= 9 then 9 - d.n else 0 }
  ghost function {:termination_closed} O(): Wfo<D> { DownWellFounded(); InverseImageOf<D, nat>(Down, Rank) }
}
