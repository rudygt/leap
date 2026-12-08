//! Universe normalization and case splitting.
use crate::arena::Arena;
use crate::level_ast::Univ;
use crate::verified_level as comparison;

pub type Mono = (Option<u32>, u32);
pub type Choice = (u32, bool);

#[derive(Clone, Copy)]
pub enum Classification {
    Positive,
    Zero,
    Variable(u32),
}

pub fn find_key(poly: &[Mono], key: Option<u32>) -> Option<usize> {
    let mut index = 0usize;
    while index < poly.len() {
        if poly[index].0 == key {
            return Some(index);
        }
        index += 1;
    }
    None
}

pub fn insert(poly: &mut Vec<Mono>, entry: Mono) -> Option<()> {
    if let Some(index) = find_key(poly, entry.0) {
        let current = poly[index];
        if current.1 < entry.1 {
            poly[index] = entry;
        }
        Some(())
    } else {
        if poly.len() == usize::MAX {
            return None;
        }
        poly.push(entry);
        Some(())
    }
}

pub fn lookup(choices: &[Choice], name: u32, start: usize) -> Option<bool> {
    if start == choices.len() {
        None
    } else {
        let (key, bit) = choices[start];
        if key == name {
            Some(bit)
        } else {
            lookup(choices, name, start + 1)
        }
    }
}

pub fn merge(lhs: &mut Vec<Mono>, rhs: &[Mono]) -> Option<()> {
    let mut index = 0usize;
    while index < rhs.len() {
        insert(lhs, rhs[index])?;
        index += 1;
    }
    Some(())
}

pub fn increment(poly: &mut [Mono]) -> Option<()> {
    let mut index = 0usize;
    while index < poly.len() {
        let (key, offset) = poly[index];
        let next = offset.checked_add(1)?;
        poly[index] = (key, next);
        index += 1;
    }
    Some(())
}

pub fn classify(poly: &[Mono]) -> Classification {
    let mut variable = None;
    let mut index = 0usize;
    while index < poly.len() {
        let (key, offset) = poly[index];
        if offset > 0 {
            return Classification::Positive;
        }
        if key.is_some() {
            variable = key;
        }
        index += 1;
    }
    match variable {
        Some(name) => Classification::Variable(name),
        None => Classification::Zero,
    }
}

pub fn normalize(source: &Arena<Univ>, id: u32, choices: &[Choice]) -> Option<Result<Vec<Mono>, u32>> {
    let node = *source.try_get(id as usize)?;
    match node {
        Univ::Zero => {
            let poly = vec![(None, 0)];
            Some(Ok(poly))
        }
        Univ::Param(name) => {
            let selected = lookup(choices, name, 0);
            let mut poly = Vec::new();
            match selected {
                None => poly.push((Some(name), 0)),
                Some(false) => poly.push((None, 0)),
                Some(true) => poly.push((Some(name), 1)),
            }
            Some(Ok(poly))
        }
        Univ::Succ(child) => {
            if child >= id {
                return None;
            }
            let mut poly = match normalize(source, child, choices)? {
                Ok(poly) => poly,
                Err(name) => return Some(Err(name)),
            };
            increment(&mut poly)?;
            Some(Ok(poly))
        }
        Univ::Max(a, b) => {
            if a >= id || b >= id {
                return None;
            }
            let mut lhs = match normalize(source, a, choices)? {
                Ok(poly) => poly,
                Err(name) => return Some(Err(name)),
            };
            let rhs = match normalize(source, b, choices)? {
                Ok(poly) => poly,
                Err(name) => return Some(Err(name)),
            };
            merge(&mut lhs, &rhs)?;
            Some(Ok(lhs))
        }
        Univ::IMax(a, b) => {
            if a >= id || b >= id {
                return None;
            }
            let rhs = match normalize(source, b, choices)? {
                Ok(poly) => poly,
                Err(name) => return Some(Err(name)),
            };
            match classify(&rhs) {
                Classification::Zero => {
                    let poly = vec![(None, 0)];
                    Some(Ok(poly))
                }
                Classification::Variable(name) => Some(Err(name)),
                Classification::Positive => {
                    let mut lhs = match normalize(source, a, choices)? {
                        Ok(poly) => poly,
                        Err(name) => return Some(Err(name)),
                    };
                    merge(&mut lhs, &rhs)?;
                    Some(Ok(lhs))
                }
            }
        }
    }
}

pub fn extend(choices: &[Choice], name: u32, bit: bool) -> Option<Vec<Choice>> {
    if choices.len() == usize::MAX {
        return None;
    }
    let mut out = Vec::new();
    let mut index = 0usize;
    while index < choices.len() {
        out.push(choices[index]);
        index += 1;
    }
    out.push((name, bit));
    Some(out)
}

pub fn compare(source: &Arena<Univ>, a: u32, b: u32, choices: &[Choice]) -> bool {
    if a == b {
        return true;
    }
    let lhs = match normalize(source, a, choices) {
        None => return false,
        Some(p) => p,
    };
    let rhs = match normalize(source, b, choices) {
        None => return false,
        Some(p) => p,
    };
    let name = match (lhs, rhs) {
        (Ok(left), Ok(right)) => {
            let result = comparison::polynomial_le(&left, &right, 0);
            return result;
        }
        (Err(name), _) | (_, Err(name)) => name,
    };
    let zero = match extend(choices, name, false) {
        Some(c) => c,
        None => return false,
    };
    if !compare(source, a, b, &zero) {
        return false;
    }
    let positive = match extend(choices, name, true) {
        Some(c) => c,
        None => return false,
    };
    compare(source, a, b, &positive)
}

pub fn definitely_positive(source: &Arena<Univ>, id: u32) -> bool {
    let node = match source.try_get(id as usize) {
        Some(node) => *node,
        None => return false,
    };
    match node {
        Univ::Succ(child) => {
            if child >= id {
                return false;
            }
            true
        }
        Univ::Max(a, b) => {
            if a >= id || b >= id {
                return false;
            }
            let left = definitely_positive(source, a);
            let right = if left { false } else { definitely_positive(source, b) };
            left || right
        }
        Univ::IMax(a, b) => {
            if a >= id || b >= id {
                return false;
            }
            definitely_positive(source, b)
        }
        _ => false,
    }
}

pub fn less_or_equal(source: &Arena<Univ>, a: u32, b: u32) -> bool {
    let choices = Vec::new();
    compare(source, a, b, &choices)
}

pub fn equivalent(source: &Arena<Univ>, a: u32, b: u32) -> bool {
    less_or_equal(source, a, b) && less_or_equal(source, b, a)
}
