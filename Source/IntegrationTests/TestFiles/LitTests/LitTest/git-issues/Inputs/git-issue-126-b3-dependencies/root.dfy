module Root {
  import Lib
  method M() {
    Lib.L();
    assert Lib.F() == 1;
  }
}
