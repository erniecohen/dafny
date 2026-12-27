// RUN: %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 "%s" > "%t"
// RUN: %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option 'C:-nw -memory:4000' "%s" >> "%t"
// RUN: %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option C:smt.bv.solver=0 "%s" >> "%t"
// RUN: %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option 'C:smt.arith.solver=2 smt.random_seed=3' "%s" >> "%t"
// RUN: %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option LOGIC=ALL "%s" >> "%t"
// RUN: %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --boogie /proverOpt:C:smt.bv.solver=1 "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Command-line arguments for Z3 that don't select its int-blasting bit-vector solver are still accepted
// (https://github.com/erniecohen/dafny/issues/970).

lemma Wraps() {
  var x: bv8 := 1;
  var y: bv8 := 2;
  assert x - y == 255;
}

lemma SubtractThenAdd(x: bv16, y: bv16)
  ensures x - y + y == x
{
}
