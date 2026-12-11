use std::ops::Range;

fn slice_array<const N: usize>(left: &[u8], right: [u8; N]) {
    let equal = <[u8] as PartialEq<[u8; N]>>::eq(left, &right);
    let unequal = <[u8] as PartialEq<[u8; N]>>::ne(left, &right);
    println!("slice-array\t{left:?}\t{right:?}\t{equal}\t{unequal}");
}

pub fn compare() {
    slice_array(&[], []);
    slice_array(&[], [1]);
    slice_array(&[1, 2], [1, 2]);
    slice_array(&[1, 2], [1, 3]);
    slice_array(&[1, 2, 3], [1, 2]);

    for range in [0..0, 5..2, 2..u32::MAX] {
        let copy = <Range<u32> as Clone>::clone(&range);
        println!("range-clone\t{}\t{}\t{}\t{}", range.start, range.end, copy.start, copy.end);
    }
}
