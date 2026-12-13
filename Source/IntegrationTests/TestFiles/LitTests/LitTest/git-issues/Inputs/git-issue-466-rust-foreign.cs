using System.Numerics;

// C# keeps interface slots and renamed extern hooks as separate native entries.
namespace NativeBase {
  public partial class Storage<T> {
    public T NativeEcho(T x) => x;
    public T Foreign(T x) => NativeEcho(x);
    public void NativePair(T x, out T a, out BigInteger b) { a = x; b = 29; }
    public void Pair(T x, out T a, out BigInteger b) { NativePair(x, out a, out b); }
  }
}
namespace Refined {
  public partial class Storage<T> {
    public T NativeEcho(T x) => x;
    public T Foreign(T x) => NativeEcho(x);
    public void NativePair(T x, out T a, out BigInteger b) { a = x; b = 29; }
    public void Pair(T x, out T a, out BigInteger b) { NativePair(x, out a, out b); }
  }
}
namespace Again {
  public partial class Storage<T> {
    public T NativeEcho(T x) => x;
    public T Foreign(T x) => NativeEcho(x);
    public void NativePair(T x, out T a, out BigInteger b) { a = x; b = 29; }
    public void Pair(T x, out T a, out BigInteger b) { NativePair(x, out a, out b); }
  }
}
namespace Foreign.Space { public partial class Actual { } }
namespace Foreign.Extra {
  public partial class OtherActual { }
  public class Opaque { public BigInteger Read() => 7; }
}
// The ordinary C# backend publishes fully imported classes in the Dafny namespace.
namespace QualifiedPeer { public class Opaque : Foreign.Extra.Opaque { } }
