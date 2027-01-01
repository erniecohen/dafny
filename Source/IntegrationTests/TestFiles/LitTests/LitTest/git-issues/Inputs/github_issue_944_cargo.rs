pub mod Native {
    pub struct _default {}

    impl _default {
        // Not a bool: cargo must report it
        pub fn Answer() -> bool {
            42
        }
    }
}
