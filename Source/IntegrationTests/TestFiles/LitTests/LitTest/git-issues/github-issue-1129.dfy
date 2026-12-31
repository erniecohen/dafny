// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// Regression (https://github.com/erniecohen/dafny/issues/1129): a "match" statement in the constraint or the
// witness of a subset type crashed the resolver.

datatype Option<T> = None | Some(value: T)

type InConstraint = x: int | (assert true by { match Some(x) { case Some(z) => case None => } } true) witness *

type InWitness = x: int | x > 0
  witness (assert true by { match Some(1) { case Some(z) => assert z == 1; case None => } } 1)

type InGhostWitness = x: int | x > 0
  ghost witness (assert true by { match Some(1) { case Some(z) => assert z == 1; case None => } } 1)

type InGenericType<T> = x: Option<T>
  | (assert true by { match x { case Some(z) => assert x == Some(z); case None => } } x == None || x.Some?) witness None

type NestedPatterns = x: (Option<Option<int>>, int) |
  (assert x.1 == 3 || x.1 != 3 by { match x { case (Some(Some(3)), _) => case (_, 3) => case (_, k) => assert k != 3; } } x.1 > 0)
  witness (None, 1)

// The statements are still checked.
type WrongConstraint = x: int |
  (assert true by { match Some(x) { case Some(z) => assert z == 0; case None => } } true) witness * // error: assertion

type WrongWitness = x: int | x > 0
  witness (assert true by { match Some(1) { case Some(z) => assert z == 2; case None => } } 1) // error: assertion

type WrongGhostWitness = x: int | x > 0
  ghost witness (assert true by { match Some(1) { case Some(z) => case None => } } 0) // error: witness
