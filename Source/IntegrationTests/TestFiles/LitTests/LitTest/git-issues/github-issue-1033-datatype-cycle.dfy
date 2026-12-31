// RUN: %exits-with 2 %resolve --type-system-refresh=false --general-newtypes=false "%s" > "%t"
// RUN: %exits-with 2 %resolve --type-system-refresh=true --general-newtypes=true "%s" >> "%t"
// RUN: %diff "%s.expect" "%t"

// The type of i.I? is needed for the type of x, before the type of the field n is known. This used to crash the resolver.
datatype I = I(n: IN)
newtype IN = x | x < 5 && forall i: I :: i.I? // error: recursive constraint dependency
