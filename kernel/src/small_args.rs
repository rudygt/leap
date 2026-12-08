//! Application arguments with a small inline prefix and an exact slice view.

const INLINE: usize = 8;

enum Repr {
    Inline([u32; INLINE], usize),
    Heap(Vec<u32>),
}

pub struct Arguments {
    repr: Repr,
}

fn spilled(data: &[u32; INLINE], value: u32) -> Vec<u32> {
    let mut values = Vec::with_capacity(INLINE * 2);
    let mut i = 0usize;
    while i < INLINE {
        values.push(data[i]);
        i += 1;
    }
    values.push(value);
    values
}

impl Arguments {
    pub fn new() -> Self {
        Self { repr: Repr::Inline([0; INLINE], 0) }
    }

    pub fn as_slice(&self) -> &[u32] {
        match &self.repr {
            Repr::Inline(data, length) => {
                let length = if *length < INLINE { *length } else { INLINE };
                &data[..length]
            }
            Repr::Heap(data) => data.as_slice(),
        }
    }

    fn as_mut_slice(&mut self) -> &mut [u32] {
        match &mut self.repr {
            Repr::Inline(data, length) => {
                let length = if *length < INLINE { *length } else { INLINE };
                &mut data[..length]
            }
            Repr::Heap(data) => data.as_mut_slice(),
        }
    }

    pub fn push(&mut self, value: u32) {
        match &mut self.repr {
            Repr::Inline(data, length) => {
                if *length < INLINE {
                    data[*length] = value;
                    *length += 1;
                } else {
                    let values = spilled(data, value);
                    self.repr = Repr::Heap(values);
                }
            }
            Repr::Heap(data) => data.push(value),
        }
    }

    pub fn reverse(&mut self) {
        self.as_mut_slice().reverse();
    }
}

impl std::ops::Deref for Arguments {
    type Target = [u32];

    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}
