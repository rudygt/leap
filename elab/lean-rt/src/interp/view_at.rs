//! A module's runtime over the publisher's runtime as sealed at a generation, in a build process that builds modules on
//! threads: it borrows the sealed tables, copies the tables filled at startup, and starts its own state empty, as a
//! forked lane's runtime is after its setup ([`Rt::layer_for_lane`]).
use super::*;

impl<T: Copy + 'static> ChunkedOverlay<T> {
    /// The overlay as sealed: every directory and chunk is frozen at a seal ([`ChunkedOverlay::seal_open`]).
    fn view(&self) -> Self {
        assert!(self.open_leaves.is_empty(), "an overlay with open chunks at the seal");
        let root = self.root.iter().map(|slot| slot.as_ref().map(|chunk| match chunk {
            OverlayChunk::Frozen(r) => OverlayChunk::Frozen(*r),
            OverlayChunk::Open(_) => panic!("an open overlay chunk at the seal"),
        })).collect();
        Self { root, root_epoch: 0, open_leaves: Vec::new(), dirty_ids: Vec::new(), non_empty: self.non_empty }
    }
}

impl<H: Host> Functions<H> {
    /// The functions as sealed, with no change of this runtime's yet. The publisher's open functions at the seal
    /// (`added`, frozen there and copied on the publisher's next epoch) become this runtime's inherited ones.
    fn view(sealed: &'static Self) -> Self {
        assert!(sealed.changed.is_empty(), "changed functions left unflushed at the seal");
        assert!(sealed.zygote_changed.is_empty() && sealed.zygote_added.is_empty(), "a module's runtime over another's");
        let words = sealed.len().div_ceil(64).max(sealed.changed_bits.len());
        let mut fresh_bits = vec![0u64; words].into_boxed_slice();
        fresh_bits[..sealed.changed_bits.len()].copy_from_slice(&sealed.changed_bits);
        if sealed.zygote_changed_bits.non_empty {
            sealed.zygote_changed_bits.for_each(|w, val| {
                if w < fresh_bits.len() {
                    fresh_bits[w] |= val;
                }
            });
        }
        Self {
            imported: sealed.imported.clone(),
            changed_bits: fresh_bits,
            zygote_changed_bits: ChunkedOverlay::empty(),
            zygote_code: sealed.zygote_code.view(),
            zygote_native: sealed.zygote_native.view(),
            zygote_const_failed: sealed.zygote_const_failed.view(),
            zygote_changed_ptr: sealed.zygote_changed_ptr.view(),
            zygote_changed: FxHashMap::default(),
            changed: FxHashMap::default(),
            pub_added: sealed.pub_added.clone(),
            pub_added_len: sealed.pub_added_len,
            zygote_added: &sealed.added,
            added: Vec::new(),
            added_epoch: 0,
            changed_epoch: 0,
            lane_frozen: true,
            has_cleared_native: sealed.has_cleared_native,
        }
    }
}

impl<H: Host> EntryTable<H> {
    /// The entries as sealed: every chunk in a sealed table is frozen (`EntryChunk::Frozen` or `Empty`),
    /// so copying the chunk directory borrows all sealed chunks without duplicating their contents.
    fn view(sealed: &'static Self) -> Self {
        assert!(sealed.open_indices.is_empty(), "an EntryTable with open chunks at the seal");
        let mut chunks = Vec::with_capacity(sealed.chunks.len());
        for slot in &sealed.chunks {
            match slot {
                EntryChunk::Empty => chunks.push(EntryChunk::Empty),
                EntryChunk::Frozen(r) => chunks.push(EntryChunk::Frozen(*r)),
                EntryChunk::Open(b) => chunks.push(EntryChunk::Open(b.clone())),
            }
        }
        Self {
            chunks,
            len: sealed.len,
            dir_epoch: 0,
            dir_writable: true,
            frozen: true,
            open_indices: Vec::new(),
            dirty_consts: Vec::new(),
        }
    }
}

impl<H: Host> Clone for ByText<H> {
    fn clone(&self) -> Self {
        ByText(self.0.clone())
    }
}

impl<H: Host> Rt<H> {
    /// A module's runtime over `sealed`, the publisher's runtime as sealed at a generation (reached through a snapshot
    /// the module's thread entered, which holds the lease), with host `host`.
    pub fn view_at(sealed: &'static Rt<H>, host: H) -> Self {
        assert!(sealed.inherited_by_name.is_empty(), "a module's runtime over another's");
        Rt {
            fns: Functions::view(&sealed.fns),
            signature_errors: Vec::new(),
            calls: sealed.calls.clone(),
            by_name: Default::default(),
            by_name_epoch: 0,
            pub_by_name: sealed.pub_by_name,
            base_by_name: Default::default(),
            sealed_base_by_name: (!sealed.base_by_name.is_empty()).then_some(&sealed.base_by_name),
            inherited_by_name: sealed.by_name.clone(),
            imported_names: crate::load::FunctionIndex::view(&sealed.imported_names),
            registered_suffixes: sealed.registered_suffixes.clone(),
            prims: sealed.prims.clone(),
            overrides: sealed.overrides.clone(),
            specialized: sealed.specialized.clone(),
            reduced_original: sealed.reduced_original.clone(),
            exported_original: sealed.exported_original.clone(),
            inits: sealed.inits.clone(),
            uninitialized: sealed.uninitialized.clone(),
            stack: Stack::new(),
            entry: EntryTable::view(&sealed.entry),
            host,
            externs_reached: Default::default(),
            trace: sealed.trace,
            check_ownership: sealed.check_ownership,
            trace_frames: sealed.trace_frames,
            profile: sealed.profile.as_ref().map(|p| Profile::new(p.every, p.clock)),
            meter: sealed.meter.as_ref().map(|m| RunMeter::new(m.clock)),
            categories: sealed.categories.as_ref().map(|c| CategoryProfile::new(c.clock)),
            inline_bodies: FxHashMap::default(),
            primitive_builtins: Default::default(),
            frames: Vec::new(),
            trapped_frames: Vec::new(),
            initializing: sealed.initializing,
            init_order: Vec::new(),
            init_origins: Vec::new(),
            io: { let mut io = crate::prims::io::Io::default(); io.app_path = sealed.io.app_path.clone(); io },
            tasks: crate::tasks::Tasks::new(),
            background_tasks: Vec::new(),
            native: sealed.native.as_deref().map(|st| Box::new(crate::native::State::view(st))),
            fallback_native: sealed.fallback_native.clone(),
            prepared: sealed.prepared.as_deref().map(|st| Box::new(crate::prepared::Store::view(st))),
            taken: Default::default(),
            learning: None,
            directory_key: sealed.directory_key,
        }
    }
}
