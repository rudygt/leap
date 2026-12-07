//! Scope index operations.
// A replacement index addresses the oldest-to-newest argument vector; a kept
// index addresses the context after removing that vector's binders.

pub fn variable_bound(index: u32) -> u64 {
    index as u64 + 1
}

pub fn scope_join(a: u64, b: u64) -> u64 {
    if a >= b { a } else { b }
}

pub fn binder_bound(domain: u64, body: u64) -> u64 {
    let outer_body = if body == 0 { 0 } else { body - 1 };
    scope_join(domain, outer_body)
}

pub fn let_bound(domain: u64, value: u64, body: u64) -> u64 {
    scope_join(domain, binder_bound(value, body))
}

pub fn substitution_index(index: u32, depth: u32, count: u32) -> (bool, u32) {
    if index < depth {
        (false, index)
    } else {
        let relative = index - depth;
        if relative < count {
            (true, count - 1 - relative)
        } else {
            (false, index - count)
        }
    }
}

pub fn shifted_index(index: u32, cutoff: u32, amount: u32) -> Option<u32> {
    if index < cutoff {
        Some(index)
    } else {
        index.checked_add(amount)
    }
}
