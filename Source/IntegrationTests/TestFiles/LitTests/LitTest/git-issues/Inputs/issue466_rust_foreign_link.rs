#[path = "producer-rust/src/producer.rs"]
pub mod producer;
#[path = "consumer-rust/src/consumer.rs"]
mod consumer_generated;
pub mod consumer {
    pub use crate::producer::*;
    pub use crate::consumer_generated::Client;
}
#[path = "producer-rust/src/issue466_rust_foreign.rs"]
pub mod issue466_rust_foreign;
pub use producer::*;
fn main() {
    consumer::Client::_default::Main(&dafny_runtime::Sequence::from_array_owned(vec![]));
}
