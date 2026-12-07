//! Universe level syntax.

#[derive(Clone, Copy, Debug, Hash, PartialEq, Eq)]
pub enum Univ {
    Zero,
    Param(u32),
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
}
