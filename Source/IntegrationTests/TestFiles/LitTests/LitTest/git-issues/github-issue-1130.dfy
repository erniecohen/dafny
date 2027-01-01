// RUN: %testDafnyForEachResolver --expect-exit-code=4 "%s" -- --allow-warnings

// Regression (https://github.com/erniecohen/dafny/issues/1130): a "match" in the constraint or the witness of a
// newtype crashed the verifier.

datatype Option<T> = None | Some(value: T)

newtype ExpressionInConstraint = x: int | match x { case 0 => true case _ => x > 0 }

newtype ExpressionInWitness = x: int | x > 0 witness match Some(1) { case Some(z) => z case None => 1 }

newtype ExpressionInGhostWitness = x: int | x > 0 ghost witness match Some(1) { case Some(z) => z case None => 1 }

newtype StatementInConstraint = x: int | (assert true by { match Some(x) { case Some(z) => case None => } } true)

newtype StatementInWitness = x: int | x > 0
  witness (assert true by { match Some(1) { case Some(z) => assert z == 1; case None => } } 1)

newtype NestedPatterns = x: int | match (Some(x), x) { case (None, _) => false case (Some(0), _) => true case (_, y) => y > 0 }

// The value of the match is used.
method Use(n: ExpressionInConstraint, m: NestedPatterns) {
  assert n >= 0;
  assert m >= 0;
}

method WrongUse(n: ExpressionInConstraint) {
  assert n > 0; // error
}

method WrongConversion(x: int) {
  var n := x as NestedPatterns; // error
}

newtype WrongDefault = x: int | match x { case 0 => false case _ => true } // error: 0 is not in the type

newtype WrongWitness = x: int | x > 1 witness match Some(1) { case Some(z) => z case None => 2 } // error

newtype WrongStatement = x: int |
  (assert true by { match Some(x) { case Some(z) => assert z == 0; case None => } } true) // error: assertion
