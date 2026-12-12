#![feature(variant_count)]
#![allow(dead_code)]
include!("modules.rs");
mod library;
mod decoder;
mod writer;

use std::fmt::Debug;
use std::panic::{catch_unwind, RefUnwindSafe};

fn probe<A, B>(src: &str, dst: &str, input: &[A])
where
    A: bytemuck::NoUninit + RefUnwindSafe + Debug,
    B: bytemuck::AnyBitPattern + Debug,
{
    assert_eq!(input.as_ptr() as usize % align_of::<B>(), 0);
    let output = catch_unwind(|| bytemuck::cast_slice::<A, B>(input));
    match output {
        Ok(words) => println!("{src}\t{dst}\t{input:?}\t{words:?}"),
        Err(_) => {
            assert_eq!(bytemuck::try_cast_slice::<A, B>(input).unwrap_err(),
                       bytemuck::PodCastError::OutputSliceWouldHaveSlop);
            println!("{src}\t{dst}\t{input:?}\tnull")
        }
    }
}

fn main() {
    assert!(!cfg!(debug_assertions));
    assert_eq!(std::hint::black_box(usize::MAX) + std::hint::black_box(1), 0);
    assert!(cfg!(target_endian = "little") && usize::BITS == 64);
    println!("KERNEL_BASE_ABI\t{}", env!("KERNEL_BASE_ABI"));
    flat::check_rejection_values();
    flat::check_stable_backing();
    parse::artifact::check_section_hash();
    snapshot::compare_refusals();
    library::compare();
    decoder::compare();
    writer::observations();
    storage::packed::compare_dense_ranges();
    let words = [0x8070_6050_4030_2010u64, 0xff00_3000_2200_0011];
    let bytes = bytemuck::cast_slice::<u64, u8>(&words);
    probe::<u32, u8>("U32", "U8", &[0x8765_4321, 0xff00_1100]);
    probe::<u64, u8>("U64", "U8", &words);
    probe::<u8, u32>("U8", "U32", bytes);
    probe::<u8, u64>("U8", "U64", bytes);
    probe::<u8, u32>("U8", "U32", &bytes[..7]);
    probe::<u8, u64>("U8", "U64", &bytes[..15]);
}
