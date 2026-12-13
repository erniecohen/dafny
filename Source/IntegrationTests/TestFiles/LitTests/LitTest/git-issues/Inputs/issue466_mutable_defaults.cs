namespace defaults {
  public partial class Cell {
    public bool SawDefaults;
    private static readonly System.Collections.Generic.HashSet<object> Seen = new();
    public Cell() : this(false) { }
    public Cell(bool recurse) {
      var written = new System.Numerics.BigInteger[] {17};
      Written = written;
      var mine = Items;
      if (mine.Length != 0 || !object.ReferenceEquals(mine, Items) || !Seen.Add(mine) ||
          object.ReferenceEquals(mine, Other) || object.ReferenceEquals(mine, Inherited) ||
          object.ReferenceEquals(mine, Fixed) || object.ReferenceEquals(mine, Alias)) throw new System.Exception("shared default array");
      foreach (var value in new object[] {Other, Matrix, Cube, Alias, Fixed, Inherited}) {
        if (!Seen.Add(value)) throw new System.Exception("shared field default");
      }
      if (recurse) {
        var nested = new Cell(false);
        if (object.ReferenceEquals(nested.Items, mine) || !object.ReferenceEquals(Items, mine))
          throw new System.Exception("reentrant receiver lost its array");
      }
      if (!object.ReferenceEquals(Written, written) || Matrix.GetLength(0) != 0 || Matrix.GetLength(1) != 0 || Cube.GetLength(2) != 0)
        throw new System.Exception("native write or multidimensional default lost");
      Other = new System.Numerics.BigInteger[] {29};
      Inherited = new System.Numerics.BigInteger[] {31};
      _Fixed = new System.Numerics.BigInteger[0];
      SawDefaults = true;
    }
  }
  public partial class Generic<T> {
    private static readonly System.Collections.Generic.HashSet<object> Seen = new();
    public Generic(Dafny.TypeDescriptor<T> rtd) {
      if (Data.Length != 0 || !Seen.Add(Data)) throw new System.Exception("shared generic default");
    }
  }
}

namespace RefinedFresh {
  public partial class Cell {
    public bool SawDefaults;
    private static readonly System.Collections.Generic.HashSet<object> Seen = new();
    public Cell() : this(false) { }
    public Cell(bool recurse) {
      var written = new System.Numerics.BigInteger[] {17};
      Written = written;
      var mine = Items;
      if (mine.Length != 0 || !object.ReferenceEquals(mine, Items) || !Seen.Add(mine) ||
          object.ReferenceEquals(mine, Other) || object.ReferenceEquals(mine, Inherited) ||
          object.ReferenceEquals(mine, Fixed) || object.ReferenceEquals(mine, Alias)) throw new System.Exception("shared default array");
      foreach (var value in new object[] {Other, Matrix, Cube, Alias, Fixed, Inherited}) {
        if (!Seen.Add(value)) throw new System.Exception("shared field default");
      }
      if (recurse) {
        var nested = new Cell(false);
        if (object.ReferenceEquals(nested.Items, mine) || !object.ReferenceEquals(Items, mine))
          throw new System.Exception("reentrant receiver lost its array");
      }
      if (!object.ReferenceEquals(Written, written) || Matrix.GetLength(0) != 0 || Matrix.GetLength(1) != 0 || Cube.GetLength(2) != 0)
        throw new System.Exception("native write or multidimensional default lost");
      Other = new System.Numerics.BigInteger[] {29};
      Inherited = new System.Numerics.BigInteger[] {31};
      _Fixed = new System.Numerics.BigInteger[0];
      SawDefaults = true;
    }
  }
  public partial class Generic<T> {
    private static readonly System.Collections.Generic.HashSet<object> Seen = new();
    public Generic(Dafny.TypeDescriptor<T> rtd) {
      if (Data.Length != 0 || !Seen.Add(Data)) throw new System.Exception("shared generic default");
    }
  }
}
