using System.Numerics;
namespace NativeOwner {
 public static class Values {
  public static BigInteger first => new BigInteger(37);
  public static BigInteger second => new BigInteger(53);
 }
 public static class Generic<T> {
  public static T zero(Dafny.TypeDescriptor<T> descriptor) => descriptor.Default();
 }
}
namespace NativeOwner.Types { public class Imported { public static BigInteger second => -1; } }
namespace OtherOwner { public static class Values { public static BigInteger second => 67; } }
