module Client {
  import Lib

  method M() {
    Lib.TwiceIsEven(3);
    assert Lib.Twice(3) % 2 == 0;
  }
}
