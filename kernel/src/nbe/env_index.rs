//! Open addressing over environments whose immutable interning keys live in the arena.

use super::{EnvId, Probe, V};

#[derive(Clone, Default)]
pub(super) struct EnvIndex {
    slots: Vec<u32>,
    len: usize,
    limit: usize,
    /// Low bits hold the non-root environment ID. High bits hold a fingerprint.
    id_mask: u32,
}

impl EnvIndex {
    #[inline]
    pub(super) fn probe(
        &mut self,
        hash: u32,
        matches: impl Fn(EnvId) -> bool,
        hash_of: impl Fn(EnvId) -> u32,
    ) -> Probe<EnvId> {
        if self.len >= self.limit {
            self.grow(hash_of);
        }
        let mask = self.slots.len() - 1;
        let tag = hash & !self.id_mask;
        let mut i = hash as usize & mask;
        loop {
            let word = self.slots[i];
            if word == 0 {
                return Probe::Vacant(i);
            }
            let id = EnvId(word & self.id_mask);
            if word & !self.id_mask == tag && matches(id) {
                return Probe::Found(id);
            }
            i = (i + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn insert_at(&mut self, i: usize, hash: u32, id: EnvId) {
        debug_assert!(id.0 != 0 && self.slots[i] == 0);
        if id.0 > self.id_mask {
            self.widen(id);
        }
        self.slots[i] = id.0 | (hash & !self.id_mask);
        self.len += 1;
    }

    /// Arena IDs need not be dense in either index. Give the ID as many
    /// bits as it needs, removing those bits from every stored fingerprint.
    #[cold]
    fn widen(&mut self, id: EnvId) {
        let mask = u32::MAX >> id.0.leading_zeros();
        let keep = !(mask ^ self.id_mask);
        for word in &mut self.slots {
            *word &= keep;
        }
        self.id_mask = mask;
    }

    #[cold]
    fn grow(&mut self, hash_of: impl Fn(EnvId) -> u32) {
        let size = (2 * self.slots.len()).max(1024);
        self.id_mask |= 0x00ff_ffff;
        let old = std::mem::replace(&mut self.slots, vec![0; size]);
        let mask = size - 1;
        self.limit = size / 64 * 49;
        for word in old {
            if word != 0 {
                let mut i = hash_of(EnvId(word & self.id_mask)) as usize & mask;
                while self.slots[i] != 0 {
                    i = (i + 1) & mask;
                }
                self.slots[i] = word;
            }
        }
    }

    pub(super) fn match_capacity(&mut self, working: &Self, hash_of: impl Fn(EnvId) -> u32) {
        while self.slots.len() < working.slots.len() {
            self.grow(&hash_of);
        }
    }

    #[cfg(any(debug_assertions, test))]
    pub(super) fn ids_below(&self, end: usize) -> bool {
        self.slots.iter().all(|word| *word == 0 || ((word & self.id_mask) as usize) < end)
    }

    pub(super) fn clear(&mut self) {
        if self.len > 0 {
            self.slots.fill(0);
            self.len = 0;
            self.id_mask = 0x00ff_ffff;
        }
    }

    pub(super) fn len(&self) -> usize {
        self.len
    }

    pub(super) fn size(&self) -> usize {
        self.len * std::mem::size_of::<u32>()
    }
}

/// Open addressing over interned neutral values (non-zero `V` IDs).
#[derive(Clone, Default)]
pub(super) struct NeuIndex {
    slots: Vec<u32>,
    len: usize,
    limit: usize,
    id_mask: u32,
}

impl NeuIndex {
    #[inline]
    pub(super) fn probe(
        &mut self,
        hash: u32,
        matches: impl Fn(V) -> bool,
        hash_of: impl Fn(V) -> u32,
    ) -> Probe<V> {
        if self.len >= self.limit {
            self.grow(hash_of);
        }
        let mask = self.slots.len() - 1;
        let tag = hash & !self.id_mask;
        let mut i = hash as usize & mask;
        loop {
            let word = self.slots[i];
            if word == 0 {
                return Probe::Vacant(i);
            }
            let id = V(word & self.id_mask);
            if word & !self.id_mask == tag && matches(id) {
                return Probe::Found(id);
            }
            i = (i + 1) & mask;
        }
    }

    #[inline]
    pub(super) fn insert_at(&mut self, i: usize, hash: u32, id: V) {
        debug_assert!(id.0 != 0 && self.slots[i] == 0);
        if id.0 > self.id_mask {
            self.widen(id);
        }
        self.slots[i] = id.0 | (hash & !self.id_mask);
        self.len += 1;
    }

    #[cold]
    fn widen(&mut self, id: V) {
        let mask = u32::MAX >> id.0.leading_zeros();
        let keep = !(mask ^ self.id_mask);
        for word in &mut self.slots {
            *word &= keep;
        }
        self.id_mask = mask;
    }

    #[cold]
    fn grow(&mut self, hash_of: impl Fn(V) -> u32) {
        let size = (2 * self.slots.len()).max(1024);
        self.id_mask |= 0x00ff_ffff;
        let old = std::mem::replace(&mut self.slots, vec![0; size]);
        let mask = size - 1;
        self.limit = size / 64 * 49;
        for word in old {
            if word != 0 {
                let mut i = hash_of(V(word & self.id_mask)) as usize & mask;
                while self.slots[i] != 0 {
                    i = (i + 1) & mask;
                }
                self.slots[i] = word;
            }
        }
    }

    pub(super) fn match_capacity(&mut self, working: &Self, hash_of: impl Fn(V) -> u32) {
        while self.slots.len() < working.slots.len() {
            self.grow(&hash_of);
        }
    }

    #[cfg(any(debug_assertions, test))]
    pub(super) fn ids_below(&self, end: usize) -> bool {
        self.slots.iter().all(|word| *word == 0 || ((word & self.id_mask) as usize) < end)
    }

    pub(super) fn clear(&mut self) {
        if self.len > 0 {
            self.slots.fill(0);
            self.len = 0;
            self.id_mask = 0x00ff_ffff;
        }
    }

    pub(super) fn len(&self) -> usize {
        self.len
    }

    pub(super) fn size(&self) -> usize {
        self.len * std::mem::size_of::<u32>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identical_hashes_remain_exact_through_growth_and_id_widening() {
        let mut index = EnvIndex::default();
        let ids = (1..=1024).chain([0x0134_5678, 0x8000_0001]);
        let hash = 0xff00_03ff;
        for id in ids.clone() {
            let Probe::Vacant(slot) = index.probe(hash, |e| e.0 == id, |_| hash) else {
                panic!("unexpected match");
            };
            index.insert_at(slot, hash, EnvId(id));
        }
        for id in ids {
            assert!(matches!(index.probe(hash, |e| e.0 == id, |_| hash),
                Probe::Found(found) if found.0 == id));
        }
        index.clear();
        assert!(matches!(
            index.probe(hash, |_| true, |_| hash),
            Probe::Vacant(_)
        ));
    }
}
