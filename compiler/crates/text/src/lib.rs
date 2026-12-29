//! Text as every reader of this compiler sees it: files and places in them, messages about a place, and words.
pub mod cursor;
pub mod lex;
pub mod source;

/// How much stack a reader may take: how deep brackets go is the author's choice, not ours.
pub const STACK: usize = 4 << 30;

/// Runs what goes down a tree by calling itself, on a stack of `STACK` bytes.
pub fn with_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| match std::thread::Builder::new().stack_size(STACK).spawn_scoped(s, f) {
        Ok(h) => h.join().unwrap_or_else(|e| std::panic::resume_unwind(e)),
        Err(e) => panic!("no stack of {STACK} bytes for the compiler: {e}"),
    })
}
