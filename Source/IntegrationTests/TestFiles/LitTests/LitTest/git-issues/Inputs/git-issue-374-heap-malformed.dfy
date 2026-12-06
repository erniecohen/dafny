module Malformed {
  ghost predicate {:functionDomain "heapEqual"} WrongBody<A, B>(f: A ~> B, g: A ~> B) { false }
  ghost predicate {:functionDomain "heapPointwise"} WithBody<A, B>(f: A ~> B, g: A ~> B) { true }
  ghost predicate {:functionDomain "heapExactDom"} Older<A, B>(older f: A ~> B)
  ghost predicate {:functionDomain "heapEqual"} Total<A, B>(f: A -> B, g: A -> B) { f == g }
  ghost predicate {:functionDomain "heapEqual"} Partial<A, B>(f: A --> B, g: A --> B) { f == g }
  ghost predicate {:functionDomain "heapEqual"} WrongOrder<A, B, R>(f: (B, A) ~> R, g: (B, A) ~> R) { f == g }
  ghost predicate {:functionDomain "heapPointwise"} Specification<A, B>(f: A ~> B, g: A ~> B) requires f == g
}
