include!("modules.rs");

/// Whether checking, builtins, literals, quotients or native operations look a declaration of display name `text` up
/// by its spelling (`synthetic::is_tracked_display`): installing or taking back such a declaration can change how the
/// kernel checks others that never mention it.
pub fn is_special_name(text: &str) -> bool {
    synthetic::is_tracked_display(text)
}

#[cfg(test)]
#[path = "../tests/internal/api.rs"]
mod api;
#[cfg(test)]
#[path = "../tests/internal/closed_submissions.rs"]
mod closed_submissions;
#[cfg(test)]
#[path = "../tests/internal/flagged_literal_dependency.rs"]
mod flagged_literal_dependency;
#[cfg(test)]
#[path = "../tests/internal/inductive_literal_recursion.rs"]
mod inductive_literal_recursion;
#[cfg(test)]
#[path = "../tests/internal/k_point_firing.rs"]
mod k_point_firing;
#[cfg(test)]
#[path = "../tests/internal/kernel_exception.rs"]
mod kernel_exception;
#[cfg(test)]
#[path = "../tests/internal/string_dependency_alias.rs"]
mod string_dependency_alias;
