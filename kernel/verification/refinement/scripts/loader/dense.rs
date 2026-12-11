pub(crate) fn compare_dense_ranges() {
    use std::panic::{catch_unwind, AssertUnwindSafe};

    #[repr(align(8))]
    struct Words([u32; 4]);
    impl AsRef<[u8]> for Words {
        fn as_ref(&self) -> &[u8] { bytemuck::cast_slice(&self.0) }
    }
    let raw = Arc::new(Words([0x0102_0304, 0x8000_00fe, 0, u32::MAX]));
    let all = raw.as_ref().as_ref();
    assert_eq!(all.as_ptr() as usize % 8, 0);
    for range in [0..0, 0..16, 4..12, 0..3, 1..5, 2..6, 3..7, 1..1] {
        let bytes = &all[range.clone()];
        let data = crate::flat::loaded_probe_section(raw.clone(), range.clone());
        let image = Image { count: 0, sections: vec![data] };
        let idx = DenseIndex::new(&image, 1);
        let got = catch_unwind(AssertUnwindSafe(|| idx.as_slice()));
        let independent = bytemuck::try_cast_slice::<_, u32>(bytes);
        let (relation, value) = match got {
            Ok(words) => {
                assert_eq!(words, independent.unwrap());
                ("aligned", format!("{words:?}"))
            }
            Err(_) if range.start % 4 == 0 => {
                assert_eq!(independent.unwrap_err(), bytemuck::PodCastError::OutputSliceWouldHaveSlop);
                ("aligned", "null".to_owned())
            }
            Err(_) => {
                assert_eq!(independent.unwrap_err(), bytemuck::PodCastError::TargetAlignmentGreaterAndInputNotAligned);
                ("misaligned", "null".to_owned())
            }
        };
        println!("dense-range\t{}\t{}\t{all:?}\t{relation}\t{value}", range.start, range.end);
    }
}
