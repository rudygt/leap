//! Digit-based right shift.
use num_bigint::BigUint;
use num_traits::{ToPrimitive, Zero};

pub fn shift_one(digits: &mut [u32]) {
    let mut index = 0usize;
    while index < digits.len() {
        let low = digits[index] / 2;
        let carry = if index + 1 < digits.len() && digits[index + 1] % 2 == 1 {
            2147483648u32
        } else {
            0u32
        };
        digits[index] = low + carry;
        index += 1;
    }
}

pub fn shift_bits(digits: &mut [u32], bits: u32) {
    let mut count = 0u32;
    while count < bits {
        shift_one(digits);
        count += 1;
    }
}

pub fn as_usize(value: &BigUint) -> Option<usize> {
    let raw = value.to_u64()?;
    if raw > usize::MAX as u64 {
        None
    } else {
        Some(raw as usize)
    }
}

pub fn shift_right(value: BigUint, count: &BigUint) -> BigUint {
    if count.to_u64() == Some(0) {
        return value;
    }
    let mut quotient = count.to_u32_digits();
    let bits = if quotient.is_empty() { 0 } else { quotient[0] % 32 };
    shift_bits(&mut quotient, 5);
    let quotient = BigUint::new(quotient);
    let mut digits = value.to_u32_digits();
    let words = match as_usize(&quotient) {
        Some(words) => words,
        None => return BigUint::zero(),
    };
    if words >= digits.len() {
        return BigUint::zero();
    }
    let mut suffix = digits.split_off(words);
    shift_bits(&mut suffix, bits);
    BigUint::new(suffix)
}
