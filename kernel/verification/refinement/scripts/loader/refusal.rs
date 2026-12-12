pub(crate) fn compare_refusals() {
    for (caller, error) in [
        ("freeze_within", refused("freezing an input inside a module")),
        ("held", held()),
    ] {
        assert_eq!(error.kind(), io::ErrorKind::Other);
        println!("refused\t{caller}\t{:?}\t{error}", error.kind());
    }
}
