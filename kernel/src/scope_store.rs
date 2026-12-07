//! Runtime scope-store interface.

#[derive(Clone, Copy)]
pub enum Shape {
    Bound(u32),
    Rigid(u32),
    App(u32, u32),
    Bind(bool, u32, u32),
    Let(u32, u32, u32),
    Proj(u32, u32, u32),
}

pub trait StoreView: Sized {}

pub trait Store: StoreView {
    fn shape(&self, e: u32) -> Shape;
    fn bound(&self, e: u32) -> u64;
    fn argument_count(&self) -> usize;
    fn argument(&self, index: usize) -> u32;
    fn cached_block(&self, e: u32, depth: u32) -> Option<u32>;
    fn save_block(&mut self, e: u32, depth: u32, result: u32);
    fn cached_subst(&self, e: u32, value: u32, depth: u32) -> Option<u32>;
    fn save_subst(&mut self, e: u32, value: u32, depth: u32, result: u32);
    fn may_contain_atom(&self, e: u32, target: u32) -> bool;
    fn cached_abstract(&self, e: u32, target: u32, depth: u32) -> Option<u32>;
    fn save_abstract(&mut self, e: u32, target: u32, depth: u32, result: u32);
    fn intern(&mut self, shape: Shape) -> Option<u32>;
}
