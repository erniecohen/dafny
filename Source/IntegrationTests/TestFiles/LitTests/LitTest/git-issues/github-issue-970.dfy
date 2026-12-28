// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option C:smt.bv.solver=2 "%s" > "%t"
// RUN: echo "several arguments, upper case name and padded value" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option 'C:-nw :SMT.BV.SOLVER=02' "%s" >> "%t"
// RUN: echo "value that Z3 reads modulo 2^32" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option O:smt.bv.solver=4294967298 "%s" >> "%t"
// RUN: echo "value that is not a number" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option C:smt.bv.solver=two "%s" >> "%t"
// RUN: echo "file of commands" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option 'C:commands.smt2 --' "%s" >> "%t"
// RUN: echo "file of commands, as a flag" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option C:-file:commands.smt2 "%s" >> "%t"
// RUN: echo "commands in the value of an option" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option 'O:smt.arith.solver=2) (set-option :smt.bv.solver 2' "%s" >> "%t"
// RUN: echo "commands in the logic" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option 'LOGIC=ALL) (set-option :smt.bv.solver 2' "%s" >> "%t"
// RUN: echo "boogie /proverOpt:" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --boogie /proverOpt:C:smt.bv.solver=2 "%s" >> "%t"
// RUN: echo "boogie /proverPreamble:" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --boogie /proverPreamble:commands.smt2 "%s" >> "%t"
// RUN: echo "project file, solver-option" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 "%S/Inputs/github-issue-970-solver-option/dfyconfig.toml" >> "%t"
// RUN: echo "project file, boogie" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 "%S/Inputs/github-issue-970-boogie/dfyconfig.toml" >> "%t"
// RUN: echo "legacy command line, /proverOpt:" >> "%t"
// RUN: %exits-with 4 %baredafny /compile:0 /useBaseNameForFileName /proverOpt:PROVER_PATH=%review-z3 /proverOpt:C:smt.bv.solver=2 "%s" >> "%t"
// RUN: echo "legacy command line, /proverPreamble:" >> "%t"
// RUN: %exits-with 4 %baredafny /compile:0 /useBaseNameForFileName /proverOpt:PROVER_PATH=%review-z3 /proverPreamble:commands.smt2 "%s" >> "%t"
// RUN: echo "legacy-allow-unsound-bv-solver: the false assertion verifies, with a warning" >> "%t"
// RUN: %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option C:smt.bv.solver=2 --legacy-allow-unsound-bv-solver --allow-warnings "%s" >> "%t"
// RUN: echo "legacy-allow-unsound-bv-solver, commands in the value of an option" >> "%t"
// RUN: %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option 'O:smt.arith.solver=2) (set-option :smt.bv.solver 2' --legacy-allow-unsound-bv-solver --allow-warnings "%s" >> "%t"
// RUN: echo "legacy-allow-unsound-bv-solver, project file" >> "%t"
// RUN: %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --legacy-allow-unsound-bv-solver --allow-warnings "%S/Inputs/github-issue-970-solver-option/dfyconfig.toml" >> "%t"
// RUN: echo "other command-line arguments: the false assertion fails" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option 'C:-nw smt.bv.solver=0 smt.random_seed=3' "%s" >> "%t"
// RUN: echo "smt.bv.solver=1" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option C:smt.bv.solver=1 "%s" >> "%t"
// RUN: echo "LOGIC=ALL" >> "%t"
// RUN: %exits-with 4 %verify --solver-path "%review-z3" --cores 1 --resource-limit 200000 --solver-option LOGIC=ALL "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Besides "O:" options, a prover option can add arguments to Z3's command line ("C:"), and the text of an
// option can hold more than one argument or command. Each of these ways to select Z3's int-blasting
// bit-vector solver, which proves the false assertion below, is rejected before verification, and so is a
// form that Dafny does not read, like a file of commands (https://github.com/erniecohen/dafny/issues/970).

lemma Witness() {
  var x: bv8 := 1;
  var y: bv8 := 2;
  var z := x - y;
  assert false;
}
