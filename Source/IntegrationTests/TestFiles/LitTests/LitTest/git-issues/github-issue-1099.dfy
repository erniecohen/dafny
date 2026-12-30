// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s"

// A "hide" or "reveal" statement in these places used to crash the resolver.

opaque predicate O(x: int) { x > 5 }
predicate P(x: int) { x > 5 }

newtype GhostWitness = x: int | O(x) ghost witness (reveal O(); 6)
newtype CompiledWitness = x: int | O(x) witness (reveal O(); 6)
newtype InConstraint = x: int | (reveal O(); O(x)) ghost witness (reveal O(); 6)
newtype Hidden = x: int | P(x) ghost witness (hide P; 6)

newtype NoReveal = x: int | O(x) ghost witness 6 // error
newtype WrongWitness = x: int | O(x) ghost witness (reveal O(); 5) // error

type S = x: int | O(x) witness *
datatype D = D(x: S := (reveal O(); 6), y: int := (hide *; 7))
codatatype E = E(x: S := (reveal O(); 6))
datatype WrongDefault = WrongDefault(x: S := (reveal O(); 5)) // error

lemma {:test (reveal O(); 6)} InAttribute() { }
