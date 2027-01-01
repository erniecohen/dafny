// RUN: %exits-with 4 %verify --type-system-refresh=true --general-newtypes=true --member-invariants "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

// Matches in the clauses of a newtype that has member invariants, which another declaration takes over
// (https://github.com/erniecohen/dafny/issues/1130).

datatype Option<T> = None | Some(value: T)

newtype N = x: int | match x { case 0 => true case _ => x > 0 } witness match Some(1) { case Some(z) => z case None => 0 } {
  invariant match this as int { case 3 => false case _ => true }
}

method Use(n: N) {
  assert n as int >= 0;
  assert n as int != 3;
}

method WrongUse(n: N) {
  assert n as int > 0; // error
}

newtype WrongWitness = x: int | match x { case 0 => false case _ => true }
  witness match Some(0) { case Some(z) => z case None => 1 } { // error
  invariant true
}
