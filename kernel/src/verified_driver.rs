//! Shared worker-count and first-error aggregation at the verdict boundary.

pub fn workers(configured: usize, jobs: usize) -> usize {
    if configured < jobs { configured } else { jobs }
}

/// The first error of a batch in job order, from the errors the workers
/// report, each keyed by the first job of the run it occurred in.
pub struct Results<E> {
    result: Result<(), (usize, E)>,
}

impl<E> Default for Results<E> {
    fn default() -> Self {
        Self { result: Ok(()) }
    }
}

impl<E> Results<E> {
    pub fn add(&mut self, next: Result<(), (usize, E)>) {
        let replace = match (&self.result, &next) {
            (Ok(()), _) => true,
            (Err(_), Ok(())) => false,
            (Err((k, _)), Err((j, _))) => *j < *k,
        };
        if replace {
            self.result = next;
        }
    }

    pub fn finish(this: Self) -> Result<(), E> {
        match this.result {
            Ok(()) => Ok(()),
            Err((_, e)) => Err(e),
        }
    }
}

pub fn status<E>(error: Option<&crate::error_ast::Error<E>>) -> i32 {
    match error {
        None => 0,
        Some(error) => error.exit_code(),
    }
}
