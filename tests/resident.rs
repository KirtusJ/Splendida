//! Dense data, compressed policies and modeled results only.
use splendida::fold::{
    stream::{ChangeError, Failure, History, Resident},
    Abi, Profile, Retained,
};

const CRLF: &[u8] = include_bytes!("../examples/fold/crlf.ft01");
const ALWAYS_ONE: &[u8] = b"FT01\x01\xff\x01\0\xff\x01\0";

fn crlf() -> [u16; 512] {
    std::array::from_fn(|i| (u16::from(i as u8 == 13) << 8) | u16::from(i >= 256 && i as u8 == 10))
}

fn mask() -> Retained<'static> {
    Retained::check(
        Profile::Ef01,
        Abi::SystemV,
        include_bytes!("../examples/fold/mask-sysv.bin"),
        CRLF,
        include_bytes!("../examples/fold/mask-sysv.sf01"),
    )
    .unwrap()
}

fn progress(h: &History<'_>) -> (u64, u64, u8) {
    (h.offset(), h.events(), h.state())
}

#[test]
fn strict_shape_and_every_cell_including_an_unreachable_row() {
    // From reset, only row zero can be reached.
    let table = b"FT01\x01\xff\0\0\xff\x01\x01";
    let mut cells = [0; 512];
    cells[256..].fill(0x101);
    assert_eq!(Resident::check(table, &cells).unwrap().table(), table);
    assert_eq!(
        Resident::check(b"FT01\0\0\0\0\xff\0\0", &[0; 256]).unwrap_err(),
        Failure::InvalidModel
    );
    for n in [0, 1, 255, 256, 511, 513, 65537] {
        assert_eq!(
            Resident::check(table, &vec![0; n]).unwrap_err(),
            Failure::Length
        );
    }
    for i in 0..512 {
        for bit in [1, 0x100] {
            cells[i] ^= bit;
            assert_eq!(
                Resident::check(table, &cells).unwrap_err(),
                Failure::Disagreement
            );
            cells[i] ^= bit;
        }
    }
    for bit in 1..8 {
        cells[511] = 0x101 | (1 << bit);
        assert_eq!(
            Resident::check(table, &cells).unwrap_err(),
            Failure::ReservedBits
        );
    }
    cells[511] = 0x201;
    assert_eq!(
        Resident::check(table, &cells).unwrap_err(),
        Failure::UnknownState
    );
}

#[test]
fn dense_chunks_match_direct_pair_counts_and_equal_table_copies() {
    let cells = crlf();
    let table = CRLF.to_vec();
    let a = Resident::check(CRLF, &cells).unwrap();
    let b = Resident::check(&table, &cells).unwrap();
    let mut buf = [0; 5];
    for len in 0..=buf.len() {
        for mut n in 0..3usize.pow(len as u32) {
            for x in &mut buf[..len] {
                *x = b"\r\nA"[n % 3];
                n /= 3;
            }
            let data = &buf[..len];
            let count = data.windows(2).filter(|p| *p == b"\r\n").count() as u64;
            let state = u8::from(data.last() == Some(&13));
            for cut in 0..=len {
                let mut h = History::from_resident(&a).unwrap();
                h.check_resident(&a, 0, &data[..cut]).unwrap();
                h.check_resident(&b, cut as u64, &data[cut..]).unwrap();
                assert_eq!(progress(&h), (len as u64, count, state));
            }
        }
    }
}

#[test]
fn failed_calls_add_no_edges_and_a_new_policy_changes_the_suffix() {
    let cells = crlf();
    let new = Resident::check(CRLF, &cells).unwrap();
    let old = Resident::check(ALWAYS_ONE, &[0x100; 512]).unwrap();
    let mut h = History::from_resident(&old).unwrap();
    h.check_resident(&old, 0, b"\r").unwrap();
    assert_eq!(
        h.check_resident(&new, 1, b"\n"),
        Err(Failure::DifferentTable)
    );
    assert_eq!(h.check_resident(&old, 0, b"\n"), Err(Failure::Position));
    assert_eq!(progress(&h), (1, 0, 1));
    // Recording either rejected LF would make adoption impossible.
    let mut adopted = h.retarget_resident(&new).unwrap();
    assert_eq!(adopted.table(), CRLF);
    adopted.check_resident(&new, 1, b"\n\r\n").unwrap();
    assert_eq!(progress(&adopted), (4, 2, 0));
    h.check_resident(&old, 1, b"\n\r\n").unwrap();
    assert_eq!(progress(&h), (4, 0, 1));
}

#[test]
fn dense_and_program_destinations_refuse_the_same_changes() {
    let cells = crlf();
    let pair = Resident::check(CRLF, &cells).unwrap();
    let old = Resident::check(ALWAYS_ONE, &[0x100; 512]).unwrap();
    let program = mask();
    for (input, error) in [
        (
            &b"\r\n"[..],
            ChangeError::Event {
                state: 1,
                byte: 10,
                before: false,
                after: true,
            },
        ),
        (
            &b"\rA\r"[..],
            ChangeError::Split {
                state: 1,
                first: 1,
                second: 0,
            },
        ),
    ] {
        let mut h = History::from_resident(&old).unwrap();
        h.check_resident(&old, 0, input).unwrap();
        assert_eq!(h.retarget_resident(&pair).unwrap_err(), error);
        assert_eq!(h.retarget(&program).unwrap_err(), error);
        assert_eq!(progress(&h), (input.len() as u64, 0, 1));
    }
}

#[test]
fn repeated_changes_retain_merged_edges_and_logical_carry() {
    let cells = crlf();
    let pair = Resident::check(CRLF, &cells).unwrap();
    let zero = Resident::check(b"FT01\0\xff\0\0", &[0; 256]).unwrap();
    let mut a = [0; 256];
    a[65] = 1;
    let count_a = Resident::check(b"FT01\0@\0\0A\0\x01\xff\0\0", &a).unwrap();
    let program = mask();
    let code = program
        .bind(program.profile(), program.abi(), program.image())
        .unwrap();
    let mut h = History::from_retained(&program).unwrap();
    h.check(&code, 0, b"\r", |_| Some(255 << 32)).unwrap();
    let mut dense = h.retarget_resident(&pair).unwrap();
    assert_eq!(progress(&dense), (1, 0, 1));
    dense.check_resident(&pair, 1, b"A\r").unwrap();
    let mut again = dense.retarget(&program).unwrap();
    again
        .check(&code, 3, b"\n", |request| {
            assert_eq!(request.seed, 255);
            Some(1)
        })
        .unwrap();
    assert_eq!(progress(&again), (4, 1, 0));
    let merged = dense.retarget_resident(&zero).unwrap();
    assert_eq!(progress(&merged), (3, 0, 0));
    assert_eq!(
        merged.retarget_resident(&count_a).unwrap_err(),
        ChangeError::Event {
            state: 0,
            byte: 65,
            before: false,
            after: true
        }
    );
}

#[test]
fn all_65536_cells_and_largest_canonical_table() {
    // Next is q XOR x. Every byte is a separate maximal FT01 run.
    let mut table = b"FT01\xff".to_vec();
    let mut cells = Vec::new();
    for q in 0..=u8::MAX {
        for x in 0..=u8::MAX {
            table.extend([x, q ^ x, u8::from(q == x)]);
            cells.push((u16::from(q ^ x) << 8) | u16::from(q == x));
        }
    }
    let reader = Resident::check(&table, &cells).unwrap();
    let mut h = History::from_resident(&reader).unwrap();
    let input: Vec<u8> = (0..=u8::MAX).flat_map(|x| [x, x]).collect();
    h.check_resident(&reader, 0, &input).unwrap();
    assert_eq!(progress(&h), (512, 257, 0));
    assert_eq!(
        progress(&h.retarget_resident(&reader).unwrap()),
        progress(&h)
    );
    cells[65535] ^= 1;
    assert_eq!(
        Resident::check(&table, &cells).unwrap_err(),
        Failure::Disagreement
    );
}
