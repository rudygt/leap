impl<K, V> Map<K, V> {
    pub(crate) fn local_for_capacity_probe(&mut self) -> &mut FxHashMap<K, V> {
        &mut self.local
    }
}
