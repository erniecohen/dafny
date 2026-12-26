// RUN: %exits-with 2 %verify --refinement-extends "%s" > "%t"
// RUN: %exits-with 2 %verify --refinement-extends --type-system-refresh=false --general-newtypes=false "%s" >> "%t"
// RUN: %verify --refinement-extends --legacy-unchecked-replacement-contracts "%s" >> "%t"
// RUN: %verify --refinement-extends "%S/Inputs/github-issue-979-accepted.dfy" >> "%t"
// RUN: %run --refinement-extends "%S/Inputs/github-issue-979-accepted.dfy" >> "%t"
// RUN: %exits-with 2 %verify --copy-imports "%S/Inputs/github-issue-979-copy.dfy" >> "%t"
// RUN: %exits-with 4 %verify "%S/Inputs/github-issue-979-control.dfy" >> "%t"
// RUN: %diff "%s.expect" "%t"
// Regression (https://github.com/erniecohen/dafny/issues/979): a client of a replaceable module is verified against
// that module, but in the compiled program it uses the module that replaces it, which may promise more in the name of
// the client: that the types of the client that extend a trait of the module keep a stronger contract.  Nothing
// checked that, so each "assert" below was proved of an object for which it is false.  Each replacement here is now an
// error.  Under the hidden --legacy-unchecked-replacement-contracts they all verify, as before.

// The issue's program: a postcondition.
replaceable module Post {
  trait T extends object { method m() returns (r: int) }
  method Use(t: T) { }
}
module PostImpl replaces Post {
  trait T ... { method m() returns (r: int) ensures r > 0 } // error
  method Use(t: T) { var r := t.m(); assert r > 0; print 10 / r, "\n"; }
}
module PostClient { import Post
  class K extends Post.T { constructor() {} method m() returns (r: int) { r := 0; } }
}

// The postcondition of a function, for a class that extends the trait through one of the client's own.
replaceable module FunPost {
  trait T extends object { function f(): int }
  method Use(t: T) { }
}
module FunPostImpl replaces FunPost {
  trait T ... { function f(): int ensures f() > 0 } // error
  method Use(t: T) { assert t.f() > 0; }
}
module FunPostClient { import FunPost
  trait S extends FunPost.T { }
  class K extends S { constructor() {} function f(): int { 0 } }
}

// The body of a function.
replaceable module Body {
  trait T extends object { function f(): int }
  method Use(t: T) { }
}
module BodyImpl replaces Body {
  trait T ... { function f(): int { 5 } } // error
  method Use(t: T) { assert t.f() == 5; }
}
module BodyClient { import Body
  class K extends Body.T { constructor() {} function f(): int { 0 } }
}

// The value of a constant.
replaceable module Const {
  trait T extends object { const c: int }
  method Use(t: T) { }
}
module ConstImpl replaces Const {
  trait T ... { const c: int := 5 } // error
  method Use(t: T) { assert t.c == 5; }
}
module ConstClient { import Const
  class K extends Const.T { constructor() { c := 0; } }
}

// Termination.
replaceable module Star {
  trait T extends object { method m() decreases * }
}
module StarImpl replaces Star {
  trait T ... { method m() decreases 0 } // error
  method Use(t: T) { t.m(); }
}
module StarClient { import Star
  class K extends Star.T { constructor() {} method m() decreases * { while true decreases * { } } }
}

// Members that the client does not implement, or does not initialize.
replaceable module Added {
  trait T extends object { }
  method Use(t: T) { }
}
module AddedImpl replaces Added {
  type Empty = x: int | false witness *
  trait T ... {
    lemma No() ensures false // error
    ghost var e: Empty       // error
    var x: int               // error
  }
  method Use(t: T) { t.No(); assert false; }
}
module AddedClient { import Added
  class K extends Added.T { constructor() {} }
}

// An added member that a member of the client overrides by accident.
replaceable module Clash {
  trait T extends object { }
  method Use(t: T) { }
}
module ClashImpl replaces Clash {
  trait T ... { function p(): int { 5 } } // error
  method Use(t: T) { assert t.p() == 5; }
}
module ClashClient { import Clash
  class K extends Clash.T { constructor() {} function p(): int { 0 } }
}

// Members of an added parent.
replaceable module Parent {
  trait T extends object { }
  method Use(t: T) { }
}
module ParentImpl replaces Parent {
  trait U extends object { lemma No() ensures false } // error
  trait T ... extends U { }
  method Use(t: T) { t.No(); assert false; }
}
module ParentClient { import Parent
  class K extends Parent.T { constructor() {} }
}

// A replacement of a replacement.
replaceable module Chain1 {
  trait T extends object { method m() returns (r: int) }
}
replaceable module Chain2 replaces Chain1 { }
module Chain3 replaces Chain2 {
  trait T ... { method m() returns (r: int) ensures r > 0 } // error
}
module ChainClient { import Chain1
  class K extends Chain1.T { constructor() {} method m() returns (r: int) { r := 0; } }
}

// A precondition that {:autoReq} infers from the body.
replaceable module Pre {
  function Div(x: int): int requires x != 0 { 10 / x }
  function {:autoReq} f(x: int): int
}
module PreImpl replaces Pre {
  function {:autoReq} f(x: int): int { Div(x) } // error
}
module PreClient { import Pre
  method M() { print Pre.f(0), "\n"; }
}
