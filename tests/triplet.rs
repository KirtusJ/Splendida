use splendida::fold::runs::{Error, Triplet};

const SILENT: &[u8] = b"FT01\0\xff\0\0";
const SPECIAL: [u8; 3] = [34, 58, 92];

#[test]
fn rejects_invalid_laws_and_symbol_sets() {
    assert_eq!(Triplet::derive(b"", SPECIAL).unwrap_err(), Error::Table);
    for bad in [[34, 34, 92], [58, 34, 92], [92, 58, 34]] {
        assert_eq!(Triplet::derive(SILENT, bad).unwrap_err(), Error::Alphabet);
    }
    // Ordinary 0x00 emits on every visit.
    let emitting = b"FT01\0\0\0\x01\xff\0\0";
    assert!(matches!(
        Triplet::derive(emitting, SPECIAL),
        Err(Error::Pair { extra: true, .. })
    ));
    assert!(Triplet::derive(emitting, [0, 1, 2]).is_ok());
}

#[test]
fn carry_uses_marks_and_does_not_restart_inside_a_segment() {
    let binding = Triplet::derive(SILENT, SPECIAL).unwrap();
    let mut row = [b'.'; 64];
    row[0] = b'a';
    row[7] = 34;
    row[8] = b'b';
    row[63] = 58;
    for (proposed, expected) in [(&b"a\"b:"[..], true), (&b"a\":"[..], false)] {
        assert_eq!(binding.law().check(&row, proposed), expected);
        assert_eq!(binding.check(&row, proposed), expected);
    }
    let mut file = [b'x'; 129];
    file[62] = 58;
    file[63] = b'a'; // Kept, but not marked.
    file[64] = b'b';
    file[127] = 34;
    file[128] = b'c';
    assert!(binding.check(&file, b"x:a\"c"));
    assert!(!binding.check(&file, b"x:ab\"c"));
    assert!(!binding.check(&file, b"x:a\""));
    assert!(binding.check(&file[..64], b"x:a"));
    assert!(binding.check(&file[64..], b"b\"c"));
    assert!(binding.check(&file, &file));
    // Identity cannot be spliced with reduction inside one segment.
    let mut hybrid = file[..64].to_vec();
    hybrid.extend(b"b\"c");
    assert!(!binding.check(&file, &hybrid));
}

fn reference(original: &[u8], marks: [u8; 3]) -> Vec<u8> {
    (0..original.len())
        .filter(|&i| i == 0 || marks.contains(&original[i]) || marks.contains(&original[i - 1]))
        .map(|i| original[i])
        .collect()
}

#[test]
fn exact_bytes_for_full_words_empty_runs_and_tails() {
    let mut trials = 0u32;
    for marks in [[0, 1, 255], SPECIAL, [127, 128, 129], [1, 63, 201]] {
        let binding = Triplet::derive(SILENT, marks).unwrap();
        for len in 0..=257 {
            let mut x = 0x3256_79d5_ab30_f215u64;
            let mut next = || {
                x ^= x << 13;
                x ^= x >> 7;
                x ^= x << 17;
                (x >> 27) as u8
            };
            for divisor in [1, 2, 4, 32, 255] {
                let original: Vec<u8> = (0..len)
                    .map(|_| {
                        if next() % divisor == 0 {
                            marks[usize::from(next() % 3)]
                        } else {
                            next()
                        }
                    })
                    .collect();
                let mut candidate = reference(&original, marks);
                assert!(binding.check(&original, &original));
                assert!(binding.check(&original, &candidate));
                for i in 0..candidate.len() {
                    candidate[i] ^= 1;
                    assert!(!binding.check(&original, &candidate));
                    candidate[i] ^= 1;
                    trials += 1;
                }
                if !candidate.is_empty() {
                    assert!(!binding.check(&original, &candidate[..candidate.len() - 1]));
                }
                candidate.push(0);
                assert_eq!(binding.check(&original, &candidate), original == candidate);
            }
        }
    }
    println!("{trials} perturbed projections");
}

#[test]
fn every_sixteen_lane_symbol_pattern() {
    let checker = Triplet::derive(SILENT, SPECIAL).unwrap();
    let mut source = [b'a'; 129];
    for pattern in 0..=u16::MAX {
        for j in 0..16 {
            source[56 + j] = if pattern >> j & 1 == 1 {
                SPECIAL[j % 3]
            } else {
                b'a' + j as u8
            };
        }
        let keep = reference(&source, SPECIAL);
        assert!(checker.check(&source, &keep));
        assert!(checker.law().check(&source, &keep));
        let mut shifted = keep.clone();
        shifted.rotate_right(1);
        assert_eq!(checker.check(&source, &shifted), shifted == keep);
    }
}
