//! The token table: Lean's `TokenTable`, a trie of the declared tokens, matched by longest prefix; and [`TokenStr`], a token
//! as parser data holds it.
use crate::shared::{FrozenSet, Shared};

/// A token, interned for the thread: its text is held once and never freed, so that a token is copied without a write
/// (no reference count), and parser data a lanes build's zygote made stays in the pages its lanes share. Tokens compare
/// and hash by their text, as `str` does, so a table keyed by them is looked up by a `&str`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct TokenStr(&'static str);

thread_local! {
    static TOKENS: std::cell::RefCell<rustc_hash::FxHashSet<&'static str>> = Default::default();
    static TOKENS_PRIVATE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Whether layer 0 of `TOKEN_PUB_LAYERS` has been seeded from `TOKENS`.
    static TOKEN_SEEDED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Tokens interned on the publisher since the last `seal()` (in `priv_arena`).
    static TOKEN_DELTA: std::cell::RefCell<Vec<&'static str>> = const { std::cell::RefCell::new(Vec::new()) };
    /// Publisher's immutable size-doubling published token layers (largest first, O(log N) layers).
    static TOKEN_PUB_LAYERS: std::cell::RefCell<Vec<&'static rustc_hash::FxHashSet<&'static str>>> =
        const { std::cell::RefCell::new(Vec::new()) };
    static TOKEN_PUB_REV: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Publisher's last published layer slice, reused across dispatches while `TOKEN_PUB_REV` is unchanged.
    static SEALED_CACHE: std::cell::Cell<Option<(u64, &'static [&'static rustc_hash::FxHashSet<&'static str>])>> =
        const { std::cell::Cell::new(None) };
    /// Read-only sealed token layers inherited by a module thread (largest first, no per-module clone).
    static MODULE_SEALED: std::cell::Cell<Option<&'static [&'static rustc_hash::FxHashSet<&'static str>]>> =
        const { std::cell::Cell::new(None) };
}

impl TokenStr {
    pub fn new(s: &str) -> TokenStr {
        if let Some(layers) = MODULE_SEALED.get() {
            for layer in layers {
                if let Some(&t) = layer.get(s) {
                    return TokenStr(t);
                }
            }
        }
        TOKENS.with_borrow_mut(|set| match set.get(s) {
            Some(&t) => TokenStr(t),
            None => {
                let t: &'static str = {
                    let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                    Box::leak(s.into())
                };
                let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                set.insert(t);
                if leap_sys::allocator::threads_mode() && !leap_sys::allocator::in_module_thread() && TOKEN_SEEDED.get() {
                    TOKEN_DELTA.with_borrow_mut(|d| d.push(t));
                }
                TokenStr(t)
            }
        })
    }
    pub fn as_str(self) -> &'static str {
        self.0
    }
    pub fn touch_tls() {
        TOKENS.with(|set| { let _ = set.borrow().len(); });
    }
    pub fn layer_for_lane() {
        TOKENS.with(|set| {
            let fresh = if leap_sys::allocator::zygote_routing() {
                let _priv = leap_sys::allocator::enter_zygote_private();
                TOKENS_PRIVATE.with(|p| p.set(true));
                set.borrow().clone()
            } else if TOKENS_PRIVATE.with(|p| p.get()) {
                TOKENS_PRIVATE.with(|p| p.set(false));
                rustc_hash::FxHashSet::default()
            } else {
                set.borrow().clone()
            };
            let old = set.replace(fresh);
            std::mem::forget(old);
        });
    }

    /// The tokens interned on the publisher's thread at the seal, maintained as Bentley-Saxe size-doubling
    /// layers in `pub_arena` and reused across dispatches while unchanged.
    #[allow(dead_code)]
    pub(crate) fn seal() -> SealedTokens {
        if !TOKEN_SEEDED.get() {
            TOKENS.with_borrow(|set| {
                let base: &'static rustc_hash::FxHashSet<&'static str> = Box::leak(Box::new(set.clone()));
                let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                TOKEN_PUB_LAYERS.with_borrow_mut(|l| {
                    l.clear();
                    if !base.is_empty() {
                        l.push(base);
                    }
                });
                TOKEN_DELTA.with_borrow_mut(|d| d.clear());
            });
            TOKEN_SEEDED.set(true);
            TOKEN_PUB_REV.set(TOKEN_PUB_REV.get() + 1);
        } else {
            let delta = {
                let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                TOKEN_DELTA.with_borrow_mut(|d| (!d.is_empty()).then(|| std::mem::take(d)))
            };
            if let Some(delta) = delta {
                TOKEN_PUB_LAYERS.with_borrow_mut(|layers| {
                    let mut to_merge: Vec<&'static rustc_hash::FxHashSet<&'static str>> = {
                        let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                        Vec::new()
                    };
                    let mut total = delta.len();
                    while let Some(&top) = layers.last()
                        && top.len() <= total
                    {
                        layers.pop();
                        total += top.len();
                        let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                        to_merge.push(top);
                    }
                    let mut merged = rustc_hash::FxHashSet::with_capacity_and_hasher(total, Default::default());
                    for t in delta {
                        merged.insert(t);
                    }
                    for top in to_merge {
                        for &t in top {
                            merged.insert(t);
                        }
                    }
                    let layer: &'static rustc_hash::FxHashSet<&'static str> = Box::leak(Box::new(merged));
                    let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                    layers.push(layer);
                });
                TOKEN_PUB_REV.set(TOKEN_PUB_REV.get() + 1);
            }
        }
        let rev = TOKEN_PUB_REV.get();
        if let Some((cached_rev, cached)) = SEALED_CACHE.get()
            && cached_rev == rev
        {
            return SealedTokens(cached);
        }
        let published: &'static [&'static rustc_hash::FxHashSet<&'static str>] = TOKEN_PUB_LAYERS.with_borrow(|layers| {
            Box::leak(layers.as_slice().to_vec().into_boxed_slice())
        });
        SEALED_CACHE.set(Some((rev, published)));
        SealedTokens(published)
    }

    /// The module thread's tokens: borrows the publisher's sealed layers with a fresh local delta.
    #[allow(dead_code)]
    pub(crate) fn enter_module(sealed: &SealedTokens) {
        assert!(MODULE_SEALED.get().is_none(), "a module thread's tokens before it enters its module");
        MODULE_SEALED.set(Some(sealed.0));
    }
}

/// The read-only sealed token layers published for module threads.
#[derive(Clone, Copy)]
pub(crate) struct SealedTokens(&'static [&'static rustc_hash::FxHashSet<&'static str>]);

impl std::ops::Deref for TokenStr {
    type Target = str;
    fn deref(&self) -> &str {
        self.0
    }
}

impl std::borrow::Borrow<str> for TokenStr {
    fn borrow(&self) -> &str {
        self.0
    }
}

impl std::fmt::Display for TokenStr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}

impl From<&str> for TokenStr {
    fn from(s: &str) -> TokenStr {
        TokenStr::new(s)
    }
}

impl serde::Serialize for TokenStr {
    fn serialize<S: serde::Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.serialize_str(self.0)
    }
}

impl<'de> serde::Deserialize<'de> for TokenStr {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<TokenStr, D::Error> {
        let s: std::borrow::Cow<'de, str> = serde::Deserialize::deserialize(d)?;
        Ok(TokenStr::new(&s))
    }
}

#[derive(Default, Clone)]
#[derive(serde::Serialize, serde::Deserialize)]
struct TrieNode {
    /// Children by byte, sorted.
    next: Vec<(u8, Shared<TrieNode>)>,
    /// Whether a token ends here.
    end: bool,
}

impl TrieNode {
    fn freeze_rec(&mut self) {
        for (_, child) in &mut self.next {
            child.freeze_with(TrieNode::freeze_rec);
        }
    }
}

#[derive(Clone)]
#[derive(serde::Serialize, serde::Deserialize)]
pub struct TokenTable {
    set: FrozenSet<TokenStr>,
    root: Shared<TrieNode>,
}

impl Default for TokenTable {
    fn default() -> TokenTable {
        TokenTable { set: FrozenSet::default(), root: Shared::default() }
    }
}

impl TokenTable {
    pub fn freeze(&mut self) {
        self.set.freeze();
        self.root.freeze_with(TrieNode::freeze_rec);
    }

    #[allow(dead_code)]
    pub(crate) fn view(sealed: &'static Self) -> Self {
        Self { set: FrozenSet::view(&sealed.set), root: Shared::view(&sealed.root) }
    }

    pub fn iter(&self) -> impl Iterator<Item = &str> {
        self.set.iter().map(|t| t.as_str())
    }

    pub fn shares_root(&self, other: &Self) -> bool {
        Shared::ptr_eq(&self.root, &other.root)
    }

    pub fn insert(&mut self, tk: &str) {
        if tk.is_empty() || self.set.contains(tk) {
            return;
        }
        self.set.insert(TokenStr::new(tk));
        let mut node: &mut TrieNode = &mut self.root;
        for &b in tk.as_bytes() {
            let i = match node.next.binary_search_by_key(&b, |&(c, _)| c) {
                Ok(i) => i,
                Err(i) => {
                    node.next.insert(i, (b, Shared::default()));
                    i
                }
            };
            node = &mut node.next[i].1;
        }
        node.end = true;
    }

    /// Remove a token: the trie is rebuilt, as removals are rare (scoped and local syntax going out of scope).
    pub fn contains(&self, tk: &str) -> bool {
        self.set.contains(tk)
    }
    pub fn remove(&mut self, tk: &str) {
        if !self.set.contains(tk) {
            return;
        }
        if !self.set.remove(&TokenStr::new(tk)) {
            return;
        }
        let all: Vec<TokenStr> = self.set.iter().copied().collect();
        *self = TokenTable::default();
        for t in all {
            self.insert(&t);
        }
    }
    /// The byte length of the longest token that `src[i..]` starts with (Lean's `Trie.matchPrefix`).
    pub fn longest_match(&self, src: &[u8], i: usize) -> Option<usize> {
        let mut node = &*self.root;
        let mut best = None;
        let mut j = i;
        loop {
            if node.end {
                best = Some(j - i);
            }
            let Some(&b) = src.get(j) else { return best };
            match node.next.binary_search_by_key(&b, |&(c, _)| c) {
                Ok(k) => {
                    node = &node.next[k].1;
                    j += 1;
                }
                Err(_) => return best,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn token_layers_preserve_longest_match_and_scoped_removal() {
        let mut base = TokenTable::default();
        for token in ["-", "->", "→", "where"] { base.insert(token); }
        let mut layer = base.clone();
        layer.insert("-->");
        layer.insert("→+");
        layer.remove("->");
        assert_eq!(base.longest_match(b"->x", 0), Some(2));
        assert_eq!(layer.longest_match(b"->x", 0), Some(1));
        assert_eq!(base.longest_match(b"-->x", 0), Some(1));
        assert_eq!(layer.longest_match(b"-->x", 0), Some(3));
        assert_eq!(base.longest_match("→+".as_bytes(), 0), Some(3));
        assert_eq!(layer.longest_match("→+".as_bytes(), 0), Some(4));
        let restored: TokenTable = bincode::deserialize(&bincode::serialize(&layer).unwrap()).unwrap();
        assert_eq!(restored.longest_match(b"-->x", 0), Some(3));
        assert!(base.contains("->"));
        assert!(!restored.contains("->"));
    }
}
