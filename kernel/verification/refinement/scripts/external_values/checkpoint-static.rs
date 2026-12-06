pub(crate) fn check_checkpoint_static() {
    use std::sync::atomic::{AtomicU64, Ordering};

    let address = std::hint::black_box(&CHECKPOINTS);
    let ordinary = AtomicU64::new(0);
    assert!(!std::ptr::eq(address, &ordinary));
    assert_eq!(address.load(Ordering::Relaxed), 0);
    assert_eq!(next_checkpoint(address), Some(1));
    let again = std::hint::black_box(&CHECKPOINTS);
    assert!(std::ptr::eq(address, again));
    assert_eq!(next_checkpoint(again), Some(2));
    println!("atomic-static\tparse.transaction.CHECKPOINTS");
}
