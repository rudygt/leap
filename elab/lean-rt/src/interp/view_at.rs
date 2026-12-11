//! A module's runtime over the publisher's runtime as sealed at a generation, in a build process that builds modules on
//! threads: it borrows the sealed tables, copies the tables filled at startup, and starts its own state empty, as a
//! forked lane's runtime is after its setup ([`Rt::layer_for_lane`]).
use super::*;

impl<T: Copy + 'static> ChunkedOverlay<T> {
    /// The overlay as sealed: every directory and chunk is frozen at a seal ([`ChunkedOverlay::seal_open`]).
    fn view(&self) -> Self {
        assert!(self.open_leaves.is_empty() && self.open_dirs.is_empty(), "an overlay with open chunks at the seal");
        let root = self.root.iter().map(|slot| slot.as_ref().map(|dir| match dir {
            OverlayDir::Frozen(r) => OverlayDir::Frozen(*r),
            OverlayDir::Open(_) => panic!("an open overlay directory at the seal"),
        })).collect();
        Self { root, root_epoch: 0, open_leaves: Vec::new(), open_dirs: Vec::new(), dirty_ids: Vec::new(), non_empty: self.non_empty }
    }
}

impl<H: Host> Functions<H> {
    /// The functions as sealed, with no change of this runtime's yet. The publisher's open functions at the seal
    /// (`added`, frozen there and copied on the publisher's next epoch) become this runtime's inherited ones.
    fn view(sealed: &'static Self) -> Self {
        assert!(sealed.changed.is_empty(), "changed functions left unflushed at the seal");
        assert!(sealed.zygote_changed.is_empty() && sealed.zygote_added.is_empty(), "a module's runtime over another's");
        Self {
            imported: sealed.imported.clone(),
            changed_bits: sealed.changed_bits.clone(),
            zygote_changed_bits: sealed.zygote_changed_bits.view(),
            zygote_code: sealed.zygote_code.view(),
            zygote_const_failed: sealed.zygote_const_failed.view(),
            zygote_changed_idx: sealed.zygote_changed_idx.view(),
            zygote_changed_blocks: sealed.zygote_changed_blocks.clone(),
            zygote_changed_tail: sealed.zygote_changed_tail.clone(),
            zygote_changed_tail_epoch: 0,
            zygote_changed: FxHashMap::default(),
            changed: FxHashMap::default(),
            pub_added: sealed.pub_added.clone(),
            pub_added_len: sealed.pub_added_len,
            zygote_added: &sealed.added,
            added: Vec::new(),
            added_epoch: 0,
            changed_epoch: 0,
            lane_frozen: true,
        }
    }
}

impl<H: Host> EntryTable<H> {
    /// The entries as sealed, with the publisher's open entries and overrides at the seal as this runtime's inherited
    /// ones.
    fn view(sealed: &'static Self) -> Self {
        assert!(sealed.zygote_own.is_empty() && sealed.zygote_overrides.is_empty(), "a module's runtime over another's");
        Self {
            base: sealed.base,
            pub_own: sealed.pub_own.clone(),
            pub_own_len: sealed.pub_own_len,
            frozen_pub_own: sealed.frozen_pub_own,
            zygote_own: &sealed.own,
            zygote_static: sealed.zygote_static.view(),
            pub_overrides: sealed.pub_overrides.clone(),
            zygote_overrides: &sealed.overrides,
            zygote_overridden_non_slow: sealed.overridden_non_slow,
            own: Vec::new(),
            own_epoch: 0,
            overrides: FxHashMap::default(),
            overrides_epoch: 0,
            overridden_non_slow: false,
        }
    }
}

impl<H: Host> Clone for ByText<H> {
    fn clone(&self) -> Self {
        ByText(self.0.clone())
    }
}

impl<H: Host> Rt<H> {
    /// A module's runtime over `sealed`, with host `host`.
    ///
    /// # Safety
    /// `sealed` is the publisher's runtime as sealed at a generation: nothing writes it or what it reaches after the
    /// seal (the publisher copies on its next epoch), and it outlives the runtime made, which the caller ensures by
    /// holding a lease on the generation for as long as the runtime lives.
    pub unsafe fn view_at(sealed: &Rt<H>, host: H) -> Self {
        // SAFETY: the caller keeps `sealed` alive and unchanged for the life of the result.
        let sealed: &'static Rt<H> = unsafe { &*(sealed as *const Rt<H>) };
        // The publisher's name tables, oldest first: their lookup order ([`Rt::find_name`]) is this runtime's layers'.
        let mut pub_by_name = Vec::with_capacity(sealed.pub_by_name.len() + 3);
        if !sealed.base_by_name.is_empty() { pub_by_name.push(&sealed.base_by_name); }
        pub_by_name.extend(sealed.pub_by_name.iter().copied());
        for own in [&sealed.inherited_by_name, &sealed.by_name] {
            if !own.is_empty() { pub_by_name.push(own); }
        }
        Rt {
            fns: Functions::view(&sealed.fns),
            signature_errors: Vec::new(),
            calls: sealed.calls.clone(),
            by_name: Default::default(),
            by_name_epoch: 0,
            pub_by_name,
            base_by_name: Default::default(),
            inherited_by_name: Default::default(),
            imported_names: sealed.imported_names.clone(),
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
            io: Default::default(),
            tasks: crate::tasks::Tasks::new(),
            background_tasks: Vec::new(),
            native: sealed.native.as_deref().map(|st| Box::new(crate::native::State::view(st))),
            fallback_native: sealed.fallback_native.clone(),
            prepared: sealed.prepared.as_deref().map(|st| Box::new(st.clone_for_lane())),
            taken: Default::default(),
            learning: None,
            directory_key: sealed.directory_key,
        }
    }
}
