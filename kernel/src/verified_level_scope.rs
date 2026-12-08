//! Universe parameter validation with checked DAG references.
use crate::{arena::Arena, level_ast::Univ};

pub fn allowed(source: &Arena<Univ>, index: u32, params: &[u32]) -> bool {
    let Some(level) = source.try_get(index as usize) else {
        return false;
    };
    match level {
        Univ::Zero => true,
        Univ::Param(name) => params.contains(name),
        Univ::Succ(a) => *a < index && allowed(source, *a, params),
        Univ::Max(a, b) | Univ::IMax(a, b) => {
            *a < index && *b < index && allowed(source, *a, params) && allowed(source, *b, params)
        }
    }
}
