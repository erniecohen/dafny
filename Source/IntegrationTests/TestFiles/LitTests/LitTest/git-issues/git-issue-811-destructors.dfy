// RUN: %exits-with 2 %resolve "%s" > "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh=false --general-newtypes=false --general-traits=legacy "%s" >> "%t"
// RUN: %exits-with 2 %resolve --legacy-type-argument-checks "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/811): shared destructors had to have the same type,
// but function types were compared by arity only.

datatype Fn =
  | Fn0(f: int ~> nat)
  | Fn1(f: int ~> int)  // error: duplicated destructors must agree on the type (accepted by the legacy rule)

datatype Same =
  | Same0(f: int ~> nat)
  | Same1(f: int ~> nat)

datatype Control =
  | Control0(f: int ~> nat)
  | Control1(f: nat)  // error: duplicated destructors must agree on the type
