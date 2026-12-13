#![allow(non_snake_case)]
pub mod NativeOwners {
    pub struct NativeStore<T: dafny_runtime::DafnyType> {
        value: dafny_runtime::Field<T>,
        saved: T,
        enabled: dafny_runtime::Field<bool>,
    }
    impl<T: dafny_runtime::DafnyType> NativeStore<T> {
        pub fn _allocate_object(v: T) -> dafny_runtime::Object<Self> {
            // SAFETY: this freshly allocated reference has not been shared.
            unsafe { dafny_runtime::Object::from_rc(std::rc::Rc::new(Self {
                value: dafny_runtime::Field::new(v.clone()), saved: v.clone(), enabled: dafny_runtime::Field::new(false),
            })) }
        }
        pub fn __dafny_trait_get_enabled(&self) -> bool { dafny_runtime::read_field!(self.enabled) }
        pub fn __dafny_trait_set_enabled(&self, value: bool) { dafny_runtime::modify_field!(self.enabled, value); }
        pub fn __dafny_trait_get_value(&self) -> T { dafny_runtime::read_field!(self.value) }
        pub fn __dafny_trait_set_value(&self, value: &T) { dafny_runtime::modify_field!(self.value, value.clone()); }
        pub fn __dafny_trait_get_saved(&self) -> T { self.saved.clone() }
    }
    pub struct NativeFlags {
        value: dafny_runtime::Field<bool>,
        saved: bool,
        enabled: dafny_runtime::Field<bool>,
    }
    impl NativeFlags {
        pub fn _allocate_object(v: bool) -> dafny_runtime::Object<Self> {
            // SAFETY: this freshly allocated reference has not been shared.
            unsafe { dafny_runtime::Object::from_rc(std::rc::Rc::new(Self {
                value: dafny_runtime::Field::new(v), saved: v, enabled: dafny_runtime::Field::new(false),
            })) }
        }
        pub fn __dafny_trait_get_enabled(&self) -> bool { dafny_runtime::read_field!(self.enabled) }
        pub fn __dafny_trait_set_enabled(&self, value: bool) { dafny_runtime::modify_field!(self.enabled, value); }
        pub fn __dafny_trait_get_value(&self) -> bool { dafny_runtime::read_field!(self.value) }
        pub fn __dafny_trait_set_value(&self, value: &bool) { dafny_runtime::modify_field!(self.value, *value); }
        pub fn __dafny_trait_get_saved(&self) -> bool { self.saved }
    }
}
