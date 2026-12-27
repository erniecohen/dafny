package dafny;

@FunctionalInterface
public interface Function0<T0> {
  public T0 apply();
  @java.lang.SuppressWarnings({"unchecked", "deprecation"})
  public static <T0> dafny.TypeDescriptor<Function0<T0>> _typeDescriptor(dafny.TypeDescriptor<T0> t0) {
    return dafny.TypeDescriptor.<Function0<T0>>referenceWithInitializer(Function0.class, () -> { T0 result = t0.defaultValue(); return () -> result; });}
}
