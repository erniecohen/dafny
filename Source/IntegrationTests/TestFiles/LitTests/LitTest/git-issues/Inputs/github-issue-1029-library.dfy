module Library {
  trait Constant {
    const c: int
  }

  trait Func {
    function C(): int
  }

  // Because of this class, the constant is renamed in Go when the library is translated
  class Both extends Constant, Func {
    constructor () {
      c := 1;
    }
    function C(): int { 2 }
  }

  trait Method {
    method run()
  }

  // Nothing in the library clashes with this
  trait OtherMethod {
    method Run()
  }
}
