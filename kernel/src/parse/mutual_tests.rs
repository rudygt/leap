//! Mutual definition blocks read from NDJSON.
use super::*;
use crate::declaration::Declaration;

const CLIQUE: &str = include_str!("../../tests/mutual-definitions/unsafe-rec-clique.ndjson");
const UNSAFE_CLIQUE: &str = include_str!("../../tests/mutual-definitions/unsafe-clique.ndjson");

fn input() -> Input {
    Input::new(NonZeroUsize::new(2).unwrap())
}

#[test]
fn exported_partial_and_unsafe_cliques_are_declared_as_one_block() {
    for (text, unsafe_, partial) in [(CLIQUE, false, true), (UNSAFE_CLIQUE, true, false)] {
        let mut i = input();
        i.read(text.as_bytes(), None).unwrap();
        assert_eq!(i.count, 3);
        for name in ["loop._unsafe_rec", "getHeadInfo?._unsafe_rec"] {
            let d = i.env.get(i.env.name_map()[name]).unwrap();
            assert_eq!((d.unsafe_, d.partial), (unsafe_, partial), "{name}");
        }
    }
}

#[test]
fn malformed_cliques_are_rejected() {
    for (fixture, expected) in [
        (include_str!("../../tests/malformed-input/mutual-missing-member.ndjson"),
            "incomplete mutual definition block: missing 'getHeadInfo?._unsafe_rec'"),
        (include_str!("../../tests/malformed-input/mutual-inconsistent-all.ndjson"),
            "inconsistent mutual definition block: 'getHeadInfo?._unsafe_rec' has a different 'all' list than its block"),
        (include_str!("../../tests/malformed-input/mutual-mixed-safety.ndjson"),
            "invalid mutual definition, declarations must have the same safety annotation"),
        (include_str!("../../tests/malformed-input/mutual-safe-member.ndjson"),
            "invalid mutual definition, declarations must have the same safety annotation"),
        // Safe records sharing an `all` list are separate definitions, as
        // Lean's `defnDecl`: the first cannot refer to the second.
        (include_str!("../../tests/malformed-input/mutual-safe-block.ndjson"),
            "line 17: unknown constant getHeadInfo?._unsafe_rec"),
        (include_str!("../../tests/malformed-input/mutual-out-of-order.ndjson"),
            "mutual definition record 'getHeadInfo?._unsafe_rec' out of order: expected 'loop._unsafe_rec'"),
        (include_str!("../../tests/malformed-input/mutual-interrupted.ndjson"),
            "mutual definition block interrupted before 'getHeadInfo?._unsafe_rec'"),
    ] {
        let error = input().read(fixture.as_bytes(), None).unwrap_err().to_string();
        assert!(error.contains(expected), "{error}");
    }
}

#[test]
fn typed_and_ndjson_cliques_agree() {
    let mut ndjson = input();
    ndjson.read(CLIQUE.as_bytes(), None).unwrap();
    // The same records without the two definitions, then the block through
    // the typed path.
    let terms: String = CLIQUE.lines().filter(|l| !l.starts_with("{\"def\"")).map(|l| format!("{l}\n")).collect();
    let mut typed = input();
    typed.read(terms.as_bytes(), None).unwrap();
    let names = ["loop._unsafe_rec", "getHeadInfo?._unsafe_rec"];
    let expr = |i: &Input, n: u64| i.exprs.get(&Index::Small(n)).unwrap();
    let block = |i: &Input| Declaration::MutualDefinitions {
        defs: names.iter().zip([6, 9]).map(|(name, value)| MutualDefinition {
            signature: Signature { name: i.env.name_map()[*name], params: vec![], ty: expr(i, 2) },
            value: expr(i, value),
            hints: Hints::Opaque,
        }).collect(),
        safety: Safety::Partial,
    };
    { let b = block(&typed); typed.declare(b) }.unwrap();
    typed.flush().unwrap();
    assert_eq!(typed.count, ndjson.count);
    for name in names {
        let get = |i: &Input| format!("{:?}", i.env.get(i.env.name_map()[name]).unwrap());
        assert_eq!(get(&typed), get(&ndjson), "{name}");
    }
    // The typed path sees the block read from NDJSON as identical.
    let count = ndjson.count;
    { let b = block(&ndjson); ndjson.declare(b) }.unwrap();
    assert_eq!(ndjson.count, count);
}

#[test]
fn checkpoints_and_rollback_stay_outside_a_clique() {
    let mut i = input();
    let checkpoint = i.checkpoint().unwrap();
    let mut doc = crate::json::Document::default();
    let lines: Vec<&str> = CLIQUE.lines().skip(1).collect();
    let first = lines.iter().position(|l| l.starts_with("{\"def\"")).unwrap();
    for line in &lines[..=first] {
        i.commit(crate::ingest::decode(&mut doc, line).unwrap()).unwrap();
    }
    let error = i.checkpoint().err().unwrap().to_string();
    assert!(error.contains("incomplete mutual definition block"), "{error}");
    i.rollback(checkpoint).unwrap();
    i.read(CLIQUE.as_bytes(), None).unwrap();
    assert_eq!(i.count, 3);
}
