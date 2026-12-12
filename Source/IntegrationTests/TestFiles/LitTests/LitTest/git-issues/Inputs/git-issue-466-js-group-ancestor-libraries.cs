using System.Numerics;
namespace ForeignChild {
  public class NativeViewer : NativeView, ForeignParent.NativeGeneric<BigInteger> {
    public static NativeViewer Make() { return new NativeViewer(); }
    public BigInteger Twice() { return ForeignParent._Companion_NativeRoot.Twice(this); }
    public BigInteger Seed() { return ForeignParent._Companion_NativeRoot.Seed(this); }
    public BigInteger Value() { return _Companion_NativeView.Value(this); }
    public BigInteger Echo(BigInteger value) { return ForeignParent._Companion_NativeGeneric<BigInteger>.Echo(this, value); }
    public BigInteger Token { get { return ForeignParent._Companion_NativeRoot.Token(this); } }
  }
}
namespace ForeignRefined {
  public class NativeViewer : NativeView, ForeignParent.NativeGeneric<BigInteger> {
    public static NativeViewer Make() { return new NativeViewer(); }
    public BigInteger Twice() { return ForeignParent._Companion_NativeRoot.Twice(this); }
    public BigInteger Seed() { return ForeignParent._Companion_NativeRoot.Seed(this); }
    public BigInteger Value() { return _Companion_NativeView.Value(this); }
    public BigInteger Echo(BigInteger value) { return ForeignParent._Companion_NativeGeneric<BigInteger>.Echo(this, value); }
    public BigInteger Token { get { return ForeignParent._Companion_NativeRoot.Token(this); } }
  }
}
namespace Owner { public static class Tools { public static bool Check() { return true; } } }
