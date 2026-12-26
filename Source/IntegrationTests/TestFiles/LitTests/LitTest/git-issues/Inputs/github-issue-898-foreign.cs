namespace Foreign {
  public partial class C {
    public C(Dafny.ISequence<byte> xs, byte n) {
      System.Console.WriteLine($"{xs.Select(0)} {n}");
    }
  }
}
