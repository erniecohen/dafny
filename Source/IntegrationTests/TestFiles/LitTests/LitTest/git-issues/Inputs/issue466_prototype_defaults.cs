namespace NativeDefaults {
  public partial class Cell {
    public bool SawDefaults;
    public Cell() : this(true) { }
    public Cell(bool value) {
      SawDefaults = !ReadDefault && !Written && !Inherited && !Fixed && Number.IsZero &&
        Items.Count == 0 && Members.Count == 0 && Mapping.Count == 0 &&
        Token.Equals(B.Token.Default()) && Witness == 7 && Array == null && Reference == null;
      if (!SawDefaults) throw new System.Exception("native constructor read incorrect defaults");
      _Fixed = value;
      Written = value;
      Inherited = value;
    }
  }
  public partial class Generic<T> {
    public Generic(Dafny.TypeDescriptor<T> rtd) {
      if (Flag || Empty.Count != 0 || !Number.IsZero) throw new System.Exception("generic defaults missing");
    }
  }
}
namespace RefinedDefaults {
  public partial class Cell {
    public bool SawDefaults;
    public Cell() : this(true) { }
    public Cell(bool value) {
      SawDefaults = !ReadDefault && !Written && !Inherited && !Fixed && Number.IsZero &&
        Items.Count == 0 && Members.Count == 0 && Mapping.Count == 0 &&
        Token.Equals(B.Token.Default()) && Witness == 7 && Array == null && Reference == null;
      if (!SawDefaults) throw new System.Exception("native constructor read incorrect defaults");
      _Fixed = value;
      Written = value;
      Inherited = value;
    }
  }
  public partial class Generic<T> {
    public Generic(Dafny.TypeDescriptor<T> rtd) {
      if (Flag || Empty.Count != 0 || !Number.IsZero) throw new System.Exception("generic defaults missing");
    }
  }
}
