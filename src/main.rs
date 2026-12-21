//! One binary request, bounded to 20 bytes, then EOF. No command language.
#![forbid(unsafe_code)]
use splendida::sp01::{review, Failure};
use std::io::{self, IsTerminal, Read, Write};
use std::process::ExitCode;

fn serve(mut input: impl Read, mut out: impl Write) -> io::Result<u8> {
    let mut request = [0u8; 21];
    let mut used = 0;
    while used < request.len() {
        match input.read(&mut request[used..]) {
            Ok(0) => break,
            Ok(n) => used += n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    let data = &request[..used];
    let status = match review(data) {
        Err(Failure::Outside) => 2,
        Err(Failure::Mismatch {
            x,
            actual,
            expected,
        }) => {
            out.write_all(&x.to_le_bytes())?;
            out.write_all(&[actual as u8, expected as u8])?;
            1
        }
        Ok(_) => {
            out.write_all(data)?;
            0
        }
    };
    out.flush()?;
    Ok(status)
}

fn main() -> ExitCode {
    if std::env::args_os().nth(1).is_some()
        || io::stdin().is_terminal()
        || io::stdout().is_terminal()
    {
        return ExitCode::from(3);
    }
    ExitCode::from(serve(io::stdin().lock(), io::stdout().lock()).unwrap_or(3))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Cursor;
    const TEN: &[u8] = include_bytes!("../examples/ten.sp01");

    #[test]
    fn bounds_and_errors() {
        let mut data = Cursor::new([0; 100]);
        let mut output = Vec::new();
        assert_eq!(serve(&mut data, &mut output).unwrap(), 2);
        assert_eq!(data.position(), 21);
        assert!(output.is_empty());
        struct Broken;
        impl Read for Broken {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::other("read failed"))
            }
        }
        assert!(serve(TEN.chain(Broken), &mut output).is_err());
        assert!(output.is_empty());
        assert!(serve(TEN, &mut [0u8; 3][..]).is_err());
        for n in 0..TEN.len() {
            assert_eq!(serve((&TEN[..n]).chain(&TEN[n..]), &mut output).unwrap(), 0);
            assert_eq!(output, TEN);
            output.clear();
        }
    }
}
