using System.Numerics;
namespace Foreign {
  public static class Tools {
    public static A._ITree<BigInteger> Echo(A._ITree<BigInteger> x) { return x; }
    public static BigInteger Identity(BigInteger x) { return x; }
  }
}
namespace A {
  public partial class Actual { public BigInteger Value() { return 13; } }
}
namespace Refined {
  public partial class Actual { public BigInteger Value() { return 13; } }
}

namespace Foreign {
  public partial class __default {
    public static BigInteger Ping(BigInteger x) { return x; }
    public static BigInteger Plain(BigInteger x) { return x; }
    public static T Same<T>(Dafny.TypeDescriptor<T> descriptor, T x) { return x; }
  }
  public partial class Owned { public BigInteger Value() { return 19; } }
}
