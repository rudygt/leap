//! Literal support cannot come from flagged constructors: reserved names must be safe.
use crate::parse::Input;
use std::num::NonZeroUsize;

#[test]
fn literal_support_from_flagged_constructors_is_rejected() {
    let source = include_bytes!("../../verification/counterexamples/flagged-literal-dependency.ndjson");
    let error = Input::new(NonZeroUsize::MIN).read(&source[..], None).unwrap_err();
    assert!(error.to_string().contains("reserved declaration kind mismatch: Nat"), "{error}");
}
