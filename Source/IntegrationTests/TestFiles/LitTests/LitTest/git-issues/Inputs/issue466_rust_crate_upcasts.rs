// The defining crate owns the runtime conversion; the generated crate owns
// only the local Dafny trait implementations. No wrapper changes object identity.
impl<T: dafny_runtime::DafnyType> dafny_runtime::UpcastObject<dafny_runtime::DynAny>
    for NativeOwners::NativeStore<T>
{
    dafny_runtime::UpcastObjectFn!(dafny_runtime::DynAny);
}
impl dafny_runtime::UpcastObject<dafny_runtime::DynAny> for NativeOwners::NativeFlags {
    dafny_runtime::UpcastObjectFn!(dafny_runtime::DynAny);
}
