module Library {
  trait T {
    function K(): int
  }

  // Because of this class, the member of the trait is renamed when the library is translated
  class K extends T {
    constructor () {}
    function K(): int { 1 }
  }

  trait Free {
    function F(): int
    function Heir(): int { 10 }
  }
}
