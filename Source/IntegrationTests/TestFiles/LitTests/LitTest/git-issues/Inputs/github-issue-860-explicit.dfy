// A trigger that the user writes is still reported

method Explicit(q: seq<int>)
  requires forall a: seq<int> {:trigger a[..]} :: a[..] != q // error
{}
