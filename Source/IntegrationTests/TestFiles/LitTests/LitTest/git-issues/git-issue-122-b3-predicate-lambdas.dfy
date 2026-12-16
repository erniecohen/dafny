// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"
// RUN: %exits-with 4 %verify --cores 2 --standard-libraries:false --solver-path "%review-z3" --verification-backend b3 --b3-worker "%binaryDir/DafnyB3.Worker.dll" "%s" > "%t"
// RUN: %diff "%s.expect" "%t"

class Container<T> {
  ghost var Contents: set<T>
  var elems: seq<T>

  method Add(t: T)
    requires Contents == set x | x in elems
    modifies this
    ensures Contents == set x | x in elems
  {
    elems := elems + [t];
    Contents := Contents + {t};
  }

  method ForgetContents(t: T)
    requires Contents == (set x | x in elems) && t !in elems
    modifies this
    ensures Contents == set x | x in elems
  {
    elems := elems + [t];
  }

  method CheckReachable(t: T)
    requires Contents == set x | x in elems
    modifies this
  {
    Add(t);
    assert false;
  }
}

ghost function Count(xs: seq<object>): nat
  reads xs
{
  if |xs| == 0 then 0 else 1 + Count(xs[1..])
}

ghost function NoProgress(xs: seq<object>): nat
  reads xs
{
  if |xs| == 0 then 0 else 1 + NoProgress(xs)
}
