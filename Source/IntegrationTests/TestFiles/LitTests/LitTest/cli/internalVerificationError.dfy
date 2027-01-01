// `verify` and `measure-complexity` report an error during verification and exit with the code of a verification error.
// A prelude that also declares the type constructor of C? makes the Boogie program fail to resolve, and a solver log in
// a missing directory makes the verification of each of M's two isolated assertions fail.
// RUN: %sed 's/^type Ty;/type Ty; function Tclass._module.C?(): Ty;/' "%binaryDir/DafnyPrelude.bpl" > "%t.bpl"
// RUN: %exits-with 4 %verify --prelude "%t.bpl" "%s" > "%t"
// RUN: %exits-with 4 %verify --verification-module-window 2 --prelude "%t.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %baredafny measure-complexity --prelude "%t.bpl" "%s" >> "%t"
// RUN: %exits-with 4 %verify --isolate-assertions --solver-log "%t.missing/log.smt2" "%s" >> "%t"
// RUN: %verify --prelude "%binaryDir/DafnyPrelude.bpl" "%s" >> "%t"
// RUN: %OutputCheck --file-to-check "%t" "%s"
// CHECK: internalVerificationError\.dfy\(20,9\): Error: Internal error occurred during verification:
// CHECK: Dafny program verifier finished with 0 verified, 0 errors
// CHECK: internalVerificationError\.dfy\(20,9\): Error: Internal error occurred during verification:
// CHECK: Dafny program verifier finished with 0 verified, 0 errors
// CHECK: internalVerificationError\.dfy\(20,9\): Error: Internal error occurred during verification:
// CHECK: internalVerificationError\.dfy\(20,9\): Error: System\.IO\.DirectoryNotFoundException:
// CHECK: Dafny program verifier finished with 1 verified, 0 errors

class C {
  method M() {
    assert 1 + 1 == 2;
    assert 2 + 2 == 4;
  }
}
