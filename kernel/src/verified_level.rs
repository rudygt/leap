//! Monomial and polynomial universe-level comparison.

pub fn monomial_le(a_key: Option<u32>, a: u32, b_key: Option<u32>, b: u32) -> bool {
    a <= b && (a_key.is_none() || a_key == b_key)
}

pub fn has_dominator(key: Option<u32>, offset: u32, rhs: &Vec<(Option<u32>, u32)>, start: usize) -> bool {
    if start == rhs.len() {
        false
    } else {
        let (other, value) = rhs[start];
        if monomial_le(key, offset, other, value) {
            true
        } else {
            has_dominator(key, offset, rhs, start + 1)
        }
    }
}

pub fn polynomial_le(lhs: &Vec<(Option<u32>, u32)>, rhs: &Vec<(Option<u32>, u32)>, start: usize) -> bool {
    if start == lhs.len() {
        true
    } else {
        let (key, value) = lhs[start];
        let head = has_dominator(key, value, rhs, 0);
        if !head {
            false
        } else {
            polynomial_le(lhs, rhs, start + 1)
        }
    }
}
