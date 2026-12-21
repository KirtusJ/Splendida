//! Generate disposable test records for comparison with a separate implementation.
//! No proposal is loaded or executed. Output is for tests only.
use splendida::sp01::{alternatives, review, Failure};
use std::io::{self, BufWriter, Write};

fn main() -> io::Result<()> {
    let mut out = BufWriter::new(io::stdout().lock());
    let mut counts = [0; 3];
    let mut compare = |limit: u32, body: &[u8]| {
        let mut row = [0u8; 29];
        let n = 8 + body.len();
        row[0] = n as u8;
        row[1..5].copy_from_slice(b"SP01");
        row[5..9].copy_from_slice(&limit.to_le_bytes());
        row[9..=n].copy_from_slice(body);
        match review(&row[1..=n]) {
            Ok(proof) => {
                assert_eq!(proof.limit(), limit);
                assert_eq!(proof.source(), body);
            }
            Err(Failure::Outside) => row[22] = 2,
            Err(Failure::Mismatch {
                x,
                actual,
                expected,
            }) => {
                row[22] = 1;
                row[23..27].copy_from_slice(&x.to_le_bytes());
                row[27] = actual as u8;
                row[28] = expected as u8;
            }
        }
        counts[row[22] as usize] += 1;
        out.write_all(&row).expect("test stream");
    };
    for k in [
        0,
        1,
        10,
        126,
        127,
        128,
        255,
        256,
        0x7fff_ffff,
        0x8000_0000,
        0xff12_c300,
        0xffff_ff7e,
        0xffff_ff7f,
        0xffff_ff80,
        u32::MAX - 1,
        u32::MAX,
    ] {
        alternatives(k, |_, raw| {
            compare(k, raw);
            compare(k ^ 1, raw);
            let mut buf = raw.to_vec();
            for (i, &old) in raw.iter().enumerate() {
                compare(k, &raw[..i]);
                for b in 0..=255 {
                    if b == old {
                        continue;
                    }
                    buf[i] = b;
                    compare(k, &buf);
                }
                buf[i] = old;
            }
            for b in 0..=255 {
                buf.push(b);
                compare(k, &buf);
                buf.pop();
            }
        });
    }
    out.flush()?;
    eprintln!("accepted, mismatch, outside: {counts:?}");
    Ok(())
}
