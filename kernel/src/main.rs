include!("modules.rs");
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    if std::env::args_os().nth(1).is_some() {
        eprintln!("usage: leap-kernel");
        std::process::exit(1);
    }
    let threads = match std::env::var("KERNEL_THREADS") {
        Ok(v) => match v.parse::<std::num::NonZeroUsize>() {
            Ok(n) => n,
            Err(_) => {
                eprintln!("KERNEL_THREADS must be a positive integer");
                std::process::exit(1)
            }
        },
        Err(_) => std::thread::available_parallelism().unwrap_or(std::num::NonZeroUsize::MIN),
    };
    let worker = std::thread::Builder::new()
        .name("commit".into())
        .stack_size(parse::STACK_BYTES)
        .spawn(move || {
            let input = parse::Input::new(threads);
            // The export's size, when standard input is a file.
            let size = std::fs::metadata("/dev/stdin")
                .ok()
                .filter(|m| m.is_file())
                .map(|m| m.len());
            let (r, count) = input.read_and_check(std::io::stdin(), size);
            let status = verified_driver::status(r.as_ref().err());
            match r {
                Ok(()) => {
                    eprintln!(
                        "checked {} declaration groups ({} threads configured)",
                        count, threads
                    );
                }
                Err(e) => {
                    eprintln!("{e}");
                }
            }
            status
        });
    let result = match worker {
        Ok(worker) => worker.join(),
        Err(error) => {
            eprintln!("cannot create checker thread: {error}");
            std::process::exit(1)
        }
    };
    std::process::exit(result.unwrap_or_else(|_| {
        eprintln!("checker internal panic");
        1
    }));
}
