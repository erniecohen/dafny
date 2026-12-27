// Module A is in github-issue-991-refinement.dfy, which is passed with --library and is not verified here.  The module
// that refines it is verified, so it must check the inherited member against the contract that it changes.
module ChangedContractOfLibrary refines A {
  trait Tr ... { // error: Q.L does not meet the new postcondition for QQ
    lemma L() ensures this is Q
  }
}
