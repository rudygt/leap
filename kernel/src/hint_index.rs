//! The base's hint index: the image's hinted nodes keyed by their first child, so that the lookups a build makes read
//! the few buckets of the children its terms are built on rather than pages all over a hash table.
//!
//! A node's key ([`key`]) is its first child for an application, abstraction, `let` or projection (its structure), the
//! image's node count plus its name for a constant, and one more for every other leaf: the image's `HINT_TABLE`
//! section is a directory of `keys + 1` bucket offsets into `HINTS`, whose records are (the fingerprint's low word,
//! the node's id) pairs, each bucket sorted by the low word, then the whole fingerprint, then the newest node first.
//! A lookup yields the bucket's records of the probe's low word in that order: its caller keeps those of the probe's
//! whole fingerprint and returns the first that `matches_hint` accepts, the node a fingerprint-keyed table returns.
//! Malformed data yields fewer candidates, never an out-of-range read.
use crate::{
    expr_ast::Node,
    flat::{HINTS, HINT_TABLE, Image, NAMES, NODES},
};
use std::sync::Arc;

/// The key of `node` in an index over `nodes` nodes and `names` names; `None` when no node of the image can equal it
/// (a child or name beyond the image's) or the keys exceed `u32`.
pub(crate) fn key(node: &Node, nodes: u32, names: u32) -> Option<u32> {
    let child = |c: u32| (c < nodes).then_some(c);
    match node {
        Node::App(f, _) | Node::Lam(f, _) | Node::Pi(f, _) | Node::Let(f, _, _) | Node::Proj(_, _, f) => child(*f),
        Node::Const(c, _) => if *c < names { nodes.checked_add(*c) } else { None },
        _ => nodes.checked_add(names),
    }
}

/// The number of keys of an index over `nodes` nodes and `names` names.
pub(crate) fn keys(nodes: u32, names: u32) -> usize {
    nodes as usize + names as usize + 1
}

/// The `HINT_TABLE` and `HINTS` sections of the hinted nodes `entries` ((key, fingerprint, id); every key below
/// `keys`), in the order lookups try them.
pub(crate) fn build(mut entries: Vec<(u32, u64, u32)>, keys: usize) -> (Vec<u32>, Vec<u32>) {
    entries.sort_unstable_by_key(|&(key, hash, id)| (key, hash as u32, hash, std::cmp::Reverse(id)));
    let mut directory = Vec::with_capacity(keys + 1);
    let mut records = Vec::with_capacity(entries.len() * 2);
    let mut next = 0;
    for k in 0..keys as u32 {
        directory.push(u32::try_from(records.len() / 2).expect("hint index exhausted"));
        while next < entries.len() && entries[next].0 == k {
            let (_, hash, id) = entries[next];
            records.extend_from_slice(&[hash as u32, id]);
            next += 1;
        }
    }
    assert_eq!(next, entries.len(), "a hinted node's key beyond the index");
    directory.push(u32::try_from(records.len() / 2).expect("hint index exhausted"));
    (directory, records)
}

/// An image's hint index, read in place.
pub(crate) struct HintIndex {
    image: Arc<Image>,
    nodes: u32,
    names: u32,
}

impl HintIndex {
    /// The index of `image`, whose section sizes its load checked.
    pub(crate) fn new(image: Arc<Image>) -> Self {
        let nodes = u32::try_from(image.records(NODES)).expect("node count checked at load");
        let names = u32::try_from(image.records(NAMES)).expect("name count checked at load");
        Self { image, nodes, names }
    }

    /// The ids of the image's hinted nodes that may equal `node`, of fingerprint `hash`, in lookup order: those of
    /// its key's bucket with the fingerprint's low word.
    pub(crate) fn candidates(&self, node: &Node, hash: u64) -> impl Iterator<Item = u32> + '_ {
        let records = self.image.u32s(HINTS);
        let bucket = key(node, self.nodes, self.names)
            .and_then(|k| {
                let directory = self.image.u32s(HINT_TABLE);
                Some((*directory.get(k as usize)? as usize, *directory.get(k as usize + 1)? as usize))
            })
            .filter(|&(lo, hi)| lo <= hi && hi <= records.len() / 2)
            .map_or(&[][..], |(lo, hi)| &records[lo * 2..hi * 2]);
        let low = hash as u32;
        let start = bucket_start(bucket, low);
        bucket[start * 2..].chunks_exact(2).take_while(move |r| r[0] == low).map(|r| r[1])
    }

    /// Every hinted node's id, in index order.
    pub(crate) fn ids(&self) -> impl Iterator<Item = u32> + '_ {
        self.image.u32s(HINTS).chunks_exact(2).map(|r| r[1])
    }

    /// The immutable flat image backing this hint index.
    pub(crate) fn image(&self) -> &Arc<Image> {
        &self.image
    }
}

/// The first record of `bucket` ((low word, id) pairs) whose low word is not below `low`, by binary search.
fn bucket_start(bucket: &[u32], low: u32) -> usize {
    let (mut lo, mut hi) = (0, bucket.len() / 2);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if bucket[mid * 2] < low { lo = mid + 1 } else { hi = mid }
    }
    lo
}
