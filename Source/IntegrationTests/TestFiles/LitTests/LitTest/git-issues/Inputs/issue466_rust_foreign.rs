#![allow(nonstandard_style)]
macro_rules! storage {
    () => {
        pub struct Storage<T: dafny_runtime::DafnyType> {
            pub added: dafny_runtime::Field<dafny_runtime::DafnyInt>,
            pub value: dafny_runtime::Field<dafny_runtime::DafnyInt>,
            marker: std::marker::PhantomData<T>,
        }
        impl<T: dafny_runtime::DafnyType> Storage<T> {
            pub fn _allocate_object() -> dafny_runtime::Object<Self> {
                unsafe {
                    dafny_runtime::Object::from_rc(std::rc::Rc::new(Self {
                        added: dafny_runtime::new_field(dafny_runtime::int!(0)),
                        value: dafny_runtime::new_field(dafny_runtime::int!(0)),
                        marker: std::marker::PhantomData,
                    }))
                }
            }
            pub fn NativePair(&self, x: &T) -> (T, dafny_runtime::DafnyInt) {
                (x.clone(), dafny_runtime::int!(29))
            }
            pub fn NativeEcho(&self, x: &T) -> T { x.clone() }
        }
    };
}
pub mod NativeBase { storage!(); }
pub mod Refined { storage!(); }
pub mod Again { storage!(); }
pub mod Foreign {
    pub mod Extra {
        pub struct OtherActual {}
        impl OtherActual {
            pub fn _allocate_object() -> dafny_runtime::Object<Self> {
                unsafe { dafny_runtime::Object::from_rc(std::rc::Rc::new(Self {})) }
            }
        }
        pub struct Opaque {}
        impl Opaque {
            pub fn _allocate_object() -> dafny_runtime::Object<Self> {
                unsafe { dafny_runtime::Object::from_rc(std::rc::Rc::new(Self {})) }
            }
            pub fn Read(&self) -> dafny_runtime::DafnyInt { dafny_runtime::int!(7) }
        }
    }
    pub mod Space {
        pub struct Actual {}
        impl Actual {
            pub fn _allocate_object() -> dafny_runtime::Object<Self> {
                unsafe { dafny_runtime::Object::from_rc(std::rc::Rc::new(Self {})) }
            }
        }
    }
}
