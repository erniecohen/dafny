// Conversions whose type arguments are the same, or are known to satisfy the constraints

datatype Holder<T> = H(f: T)
datatype CoHolder<+T> = CoH(f: T)

type Natural = nat

method Same(h: Holder<int ~> nat>) returns (r: Holder<int ~> Natural>) {
  r := h;
}

method Covariant(h: CoHolder<int ~> nat>) returns (r: CoHolder<int ~> int>) {
  r := h;
}

method Checked(s: seq<int>) returns (t: seq<nat>)
  requires forall i | 0 <= i < |s| :: 0 <= s[i]
{
  t := s;
}

type Singleton = s: seq<nat> | |s| == 1 witness [1]

method Use(s: Singleton) {
  assert 0 <= s[0];
}
