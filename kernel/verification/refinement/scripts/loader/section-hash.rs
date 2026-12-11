pub(crate) fn check_section_hash() {
    let block = [0xadu8; 1025];
    for bytes in [&[][..], b"abc", &block, &block[1..1024]] {
        let digest: [u8; 32] = io::section_hash(bytes);
        assert_eq!(digest, *blake3::hash(bytes).as_bytes());
    }
}
