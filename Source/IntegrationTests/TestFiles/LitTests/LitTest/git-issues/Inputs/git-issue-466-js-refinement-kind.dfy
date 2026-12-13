module {:extern} A {
  import B
  datatype {:extern} T = T
  function F(): int { 1 }
}
module B { import A function G(): int { A.F() } }
module {:extern} Refined refines A { }
