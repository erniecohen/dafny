using System.Numerics;
namespace Qualified.Owner {
  public class Box {
    public BigInteger number;
    public Box(BigInteger value) { number = value; }
    public void Put(BigInteger value) { number = value; }
    public BigInteger Read() { return number; }
    public static Box Make(BigInteger value) { return new Box(value); }
  }
}
namespace ForeignB {
  public class NativeViewer : NativeView, NativeGeneric<BigInteger>, Marker {
    private BigInteger value;
    public NativeViewer(BigInteger value) { this.value = value; }
    public static NativeViewer Make(BigInteger value) { return new NativeViewer(value); }
    public BigInteger Read() { return value; }
    public BigInteger Twice() { return ForeignOutside._Companion_NativeRoot.Twice(this); }
    public BigInteger Three() { return _Companion_Generated.Three(this); }
    public BigInteger Next(BigInteger n) { return _Companion_NativeView.Next(this, n); }
    public BigInteger Value() { return _Companion_NativeView.Value(this); }
    public BigInteger OutsideOne() { return ForeignOutside._Companion_OuterMarker.OutsideOne(this); }
    public BigInteger One() { return _Companion_Marker.One(this); }
    public BigInteger Echo(BigInteger value) { return _Companion_NativeGeneric<BigInteger>.Echo(this, value); }
    public BigInteger Token { get { return ForeignOutside._Companion_NativeRoot.Token(this); } }
    public BigInteger Stamp { get { return _Companion_NativeView.Stamp(this); } }
  }
}
namespace ForeignRefined {
  public class NativeViewer : NativeView, NativeGeneric<BigInteger>, Marker {
    private BigInteger value;
    public NativeViewer(BigInteger value) { this.value = value; }
    public static NativeViewer Make(BigInteger value) { return new NativeViewer(value); }
    public BigInteger Read() { return value; }
    public BigInteger Twice() { return ForeignOutside._Companion_NativeRoot.Twice(this); }
    public BigInteger Three() { return _Companion_Generated.Three(this); }
    public BigInteger Next(BigInteger n) { return _Companion_NativeView.Next(this, n); }
    public BigInteger Value() { return _Companion_NativeView.Value(this); }
    public BigInteger OutsideOne() { return ForeignOutside._Companion_OuterMarker.OutsideOne(this); }
    public BigInteger One() { return _Companion_Marker.One(this); }
    public BigInteger Echo(BigInteger value) { return _Companion_NativeGeneric<BigInteger>.Echo(this, value); }
    public BigInteger Token { get { return ForeignOutside._Companion_NativeRoot.Token(this); } }
    public BigInteger Stamp { get { return _Companion_NativeView.Stamp(this); } }
  }
}
namespace ForeignFinal {
  public class NativeViewer : NativeView, NativeGeneric<BigInteger>, Marker {
    private BigInteger value;
    public NativeViewer(BigInteger value) { this.value = value; }
    public static NativeViewer Make(BigInteger value) { return new NativeViewer(value); }
    public BigInteger Read() { return value; }
    public BigInteger Twice() { return ForeignOutside._Companion_NativeRoot.Twice(this); }
    public BigInteger Three() { return _Companion_Generated.Three(this); }
    public BigInteger Next(BigInteger n) { return _Companion_NativeView.Next(this, n); }
    public BigInteger Value() { return _Companion_NativeView.Value(this); }
    public BigInteger OutsideOne() { return ForeignOutside._Companion_OuterMarker.OutsideOne(this); }
    public BigInteger One() { return _Companion_Marker.One(this); }
    public BigInteger Echo(BigInteger value) { return _Companion_NativeGeneric<BigInteger>.Echo(this, value); }
    public BigInteger Token { get { return ForeignOutside._Companion_NativeRoot.Token(this); } }
    public BigInteger Stamp { get { return _Companion_NativeView.Stamp(this); } }
  }
}
namespace ForeignB {
  // C# uses the enclosing module's extern name; JavaScript uses the type owner.
  public class Box : Qualified.Owner.Box {
    public Box(BigInteger value) : base(value) { }
    public new static Box Make(BigInteger value) { return new Box(value); }
  }
}
namespace ForeignRefined {
  // C# uses the enclosing module's extern name; JavaScript uses the type owner.
  public class Box : Qualified.Owner.Box {
    public Box(BigInteger value) : base(value) { }
    public new static Box Make(BigInteger value) { return new Box(value); }
  }
}
namespace ForeignFinal {
  // C# uses the enclosing module's extern name; JavaScript uses the type owner.
  public class Box : Qualified.Owner.Box {
    public Box(BigInteger value) : base(value) { }
    public new static Box Make(BigInteger value) { return new Box(value); }
  }
}
namespace ForeignOutside {
  public partial class __default {
    public static object NativeObject(BigInteger value) { return ForeignB.NativeViewer.Make(value); }
  }
}
