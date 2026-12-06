pub(crate) fn check_never_static() {
    static CALLER: AtomicBool = AtomicBool::new(true);

    let never = CancelToken::never();
    assert!(std::ptr::eq(never.0, &NEVER));
    assert!(!std::ptr::eq(&NEVER, &CALLER));
    assert!(!NEVER.load(Ordering::Relaxed));
    with_limits(0, 0, &CALLER, || {
        let mut token = Limits::declaring().cancel;
        assert!(std::ptr::eq(token.0, &CALLER));
        assert!(token.poll());
        CALLER.store(false, Ordering::Relaxed);
        assert!(!token.poll());
        with_limits(0, 0, &NEVER, || {
            let mut token = Limits::declaring().cancel;
            assert!(std::ptr::eq(token.0, never.0));
            assert!(!token.poll());
        });
        assert!(std::ptr::eq(Limits::declaring().cancel.0, &CALLER));
    });
    println!("atomic-static\tlimits.NEVER");
}
