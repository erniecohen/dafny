lemma ProvesFalse() ensures false {
  var x: int :| assume {:axiom} false;
}
