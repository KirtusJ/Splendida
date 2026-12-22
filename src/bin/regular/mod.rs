//! Operand files live in caller-controlled, stable directories. Decline
//! named pipes and devices before opening, then check the opened handle.
//! Stream descriptors are a separate input contract. This does not impose
//! a deadline on remote filesystems, /proc, or hostile namespace changes.
use std::{
    fs::{self, File, OpenOptions},
    io,
    path::Path,
};

pub fn open(path: impl AsRef<Path>) -> io::Result<File> {
    let path = path.as_ref();
    if !fs::metadata(path)?.is_file() {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    let mut opts = OpenOptions::new();
    opts.read(true);
    // On Linux x86-64 also avoid waiting for a FIFO writer if the name
    // changed after the first check. Linux UAPI O_NONBLOCK on this ABI.
    #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        opts.custom_flags(1 << 11);
    }
    let f = opts.open(path)?;
    if !f.metadata()?.is_file() {
        return Err(io::ErrorKind::InvalidInput.into());
    }
    Ok(f)
}
