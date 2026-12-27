package dafny;

@FunctionalInterface
public interface Function1<T0, T1> {
  public T1 apply(T0 t0);
  @java.lang.SuppressWarnings({"unchecked", "deprecation"})
  public static <T0, T1> dafny.TypeDescriptor<Function1<T0, T1>> _typeDescriptor(dafny.TypeDescriptor<T0> t0, dafny.TypeDescriptor<T1> t1) {
    return dafny.TypeDescriptor.<Function1<T0, T1>>referenceWithInitializer(Function1.class, () -> { T1 result = t1.defaultValue(); return (x0) -> result; });}
}
