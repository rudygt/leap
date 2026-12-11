use std::fmt::Display;
use std::panic::catch_unwind;

const INTEGER: &str = "num_bigint.biguint.BigUint.from_bytes_le";
const STRING: &str = "alloc.string.String.from_utf8";
const FOLD: &str = "core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.fold";

fn values<T: Display>(xs: &[T], suffix: &str) -> String {
    format!("[{}]", xs.iter().map(|x| format!("{x}{suffix}")).collect::<Vec<_>>().join(", "))
}

fn equation(name: &str, expression: String) {
    println!("decoder\t{name}\t#guard {expression}");
}

fn from_bytes() {
    for input in [&[][..], &[0], &[42, 0, 0], &[0, 255, 1, 128, 64, 32, 8, 7, 6, 5]] {
        let n = num_bigint::BigUint::from_bytes_le(input);
        let xs = values(input, "#u8");
        equation(INTEGER, format!("match ({INTEGER} (Slice.from {xs} (by scalar_tac))).match with | .ok n => n.val == {n} | _ => false"));
    }
}

fn from_utf8() {
    let inputs: &[&[u8]] = &[
        b"", b"plain", b"\x7f", b"\xc2\x80", b"\xdf\xbf", b"\xe0\xa0\x80",
        b"\xed\x9f\xbf", b"\xef\xbf\xbf", b"\xf0\x90\x80\x80", b"\xf4\x8f\xbf\xbf",
        b"a\x80", b"a\xc0\xbf", b"a\xc2", b"a\xc2b", b"a\xe0\x9f\xbf", b"a\xed\xa0\x80",
        b"a\xe1\x80", b"a\xe1\x80z", b"a\xf4\x90\x80\x80", b"a\xf0\x8f\x80\x80",
        b"a\xf0\x90\x80", b"a\xf0\x90\x80z", b"a\xf5\x80\x80\x80", b"a\xff",
    ];
    for &input in inputs {
        let check = match String::from_utf8(input.to_vec()) {
            Ok(text) => format!("| .ok (.Ok s) => s.toByteArray.toList.map UInt8.toNat == {}", values(text.as_bytes(), "")),
            Err(error) => {
                let info = error.utf8_error();
                let length = info.error_len().map_or_else(|| "none".into(), |n| format!("some {n}"));
                format!("| .ok (.Err e) => e.bytes.val.map (·.val) == {} && e.error.valid_up_to == {} && e.error.error_len == ({length})",
                        values(error.as_bytes(), ""), info.valid_up_to())
            }
        };
        let xs = values(input, "#u8");
        equation(STRING, format!("match ({STRING} (alloc.vec.Vec.from {xs} (by scalar_tac))).match with {check} | _ => false"));
    }
}

fn fold() {
    let words = [1u32, 2, u32::MAX, 0x9000_0000];
    let xs = values(&words, "#u32");
    for skip in [0, 1, 2, 4] {
        let mut it = words.iter();
        for _ in 0..skip { it.next(); }
        let offset = words.len() - it.as_slice().len();
        let acc = it.fold(0u128, |acc, &item| (acc << 32) | u128::from(item));
        equation(FOLD, format!("match ({FOLD} loaderWordFold ⟨Slice.from {xs} (by scalar_tac), {offset}⟩ 0#u128 ()).match with | .ok n => n.val == {acc} | _ => false"));
    }
    for stop in [0, 1, 2, 5] {
        let observed = catch_unwind(|| {
            let mut calls = 0u32;
            words.iter().fold(0u128, |acc, &item| {
                calls += 1;
                if calls == stop { panic!("reducer stopped at call {calls}"); }
                acc * 3 + u128::from(item) + u128::from(calls)
            })
        });
        let result = match observed {
            Ok(n) => format!("| .ok n => n.val == {n}"),
            Err(_) => "| .vis (.fail .panic) _ => true".into(),
        };
        equation(FOLD, format!("match ({FOLD} (loaderCountFold {stop}) ⟨Slice.from {xs} (by scalar_tac), 0⟩ 0#u128 0).match with {result} | _ => false"));
    }
}

pub fn compare() {
    from_bytes();
    from_utf8();
    fold();
}
