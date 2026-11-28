//! Differential equivalence test verifying bit-for-bit agreement between
//! `lean/SentientRights.lean` (`lean/DifferentialCheck.lean`) and the Rust
//! implementation across >140,000 predicate evaluations over all 14 canonical
//! archetypes + 6 adversarial boundary profiles.

use sentient_rights::capacities::{
    AgencyGrade, CopyFidelity, IdentityTopology, MindProfile,
};
use sentient_rights::generator::{
    Ontology, check_self_reference_neutrality, generate_delegated, generate_directed,
};
use sentient_rights::jural::{ConsentJudgement, check_merge_consent};

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

fn fnv_byte(h: u64, b: u8) -> u64 {
    (h ^ (b as u64)).wrapping_mul(FNV_PRIME)
}

fn fnv_bool(h: u64, b: bool) -> u64 {
    fnv_byte(h, if b { 1 } else { 0 })
}

fn fnv_u32(mut h: u64, v: u32) -> u64 {
    for b in v.to_le_bytes() {
        h = fnv_byte(h, b);
    }
    h
}

fn build_test_profiles() -> Vec<MindProfile> {
    let mut profiles = MindProfile::canonical_archetypes().to_vec();

    let mut unitary_upload = MindProfile::forkable_upload();
    unitary_upload.topology = IdentityTopology::Unitary;

    let mut destructive_div = MindProfile::forkable_upload();
    destructive_div.copyability = CopyFidelity::DestructiveTransferOnly;

    let polariser_replic = MindProfile::polariser_quantum_mind().with_drives(false, true);

    let mut sovereign_instr = MindProfile::baseline_human();
    sovereign_instr.sapience = AgencyGrade::Instrumental;

    let mut s63_ceiling = MindProfile::s1_transapient();
    s63_ceiling.toposophic_level = 63;

    let mut s255_overflow = MindProfile::s1_transapient();
    s255_overflow.toposophic_level = 255;

    profiles.extend([
        unitary_upload,
        destructive_div,
        polariser_replic,
        sovereign_instr,
        s63_ceiling,
        s255_overflow,
    ]);
    profiles
}

#[test]
fn lean_and_rust_agree_bit_for_bit_across_all_canonical_and_boundary_profiles() {
    let profiles = build_test_profiles();
    assert_eq!(profiles.len(), 20);

    let mut h = FNV_OFFSET;

    // 1. Unary predicates across all 20 profiles
    for m in &profiles {
        h = fnv_bool(h, m.is_well_formed());
        h = fnv_bool(h, m.is_moral_patient());
        h = fnv_bool(h, m.is_moral_agent());
        h = fnv_bool(h, m.is_selfless_and_sterile());
        h = fnv_bool(h, m.is_copyable_instance());
    }

    // 2. All 5 directed jural bitsets across 3 * 20 * 20 = 1,200 pairs + Hohfeldian consistency!
    for ont in Ontology::ALL {
        for a in &profiles {
            for b in &profiles {
                let ob = generate_directed(ont, a, b);
                // Verify Theorem 2b (`jural_bundle_hohfeld_consistent`) directly on every Rust bundle:
                assert!(
                    ob.duties_forbear.intersection(ob.privileges).is_empty(),
                    "Hohfeldian first-order contradiction (Duty & Privilege) on {} -> {} under {:?}",
                    a.name,
                    b.name,
                    ont
                );
                assert!(
                    ob.powers.intersection(ob.immunities_of_patient).is_empty(),
                    "Hohfeldian second-order contradiction (Power & Immunity) on {} -> {} under {:?}",
                    a.name,
                    b.name,
                    ont
                );
                h = fnv_u32(h, ob.duties_forbear.0);
                h = fnv_u32(h, ob.duties_perform.0);
                h = fnv_u32(h, ob.privileges.0);
                h = fnv_u32(h, ob.powers.0);
                h = fnv_u32(h, ob.immunities_of_patient.0);
            }
        }
    }

    // 3. Merge consent across 20 * 20 * 2 * 6 = 4,800 tuples + self-reference neutrality across 400 pairs
    let fid_opts: [Option<u8>; 6] = [None, Some(1), Some(2), Some(63), Some(64), Some(255)];
    for a in &profiles {
        for b in &profiles {
            for d in [false, true] {
                for fid in fid_opts {
                    let ok = matches!(check_merge_consent(a, b, d, fid), ConsentJudgement::Valid);
                    h = fnv_bool(h, ok);
                }
            }
            let neutral = check_self_reference_neutrality(a, b);
            h = fnv_bool(h, neutral);
        }
    }

    // 4. Delegated forbearance across representative 6-profile subset
    let del_sub = [
        profiles[0],  // pBaselineHuman
        profiles[2],  // pForkableUpload
        profiles[7],  // pCharactervot
        profiles[8],  // pSlavedHyperturing
        profiles[10], // pS1Transapient
        profiles[17], // bSovereignInstr
    ];
    for ont in Ontology::ALL {
        for pr in &del_sub {
            for tl in &del_sub {
                for pt in &del_sub {
                    let del = generate_delegated(ont, pr, tl, pt);
                    h = fnv_u32(h, del.duties_forbear.0);
                }
            }
        }
    }

    const PINNED_LEAN_FNV64: u64 = 17_598_788_414_301_435_190;
    assert_eq!(
        h, PINNED_LEAN_FNV64,
        "Rust FNV-1a transcript digest ({h}) diverged from pinned Lean 4 DifferentialCheck.lean ({PINNED_LEAN_FNV64})!"
    );

    if let Ok(expected_str) = std::env::var("LEAN_EXPECTED_FNV64") {
        let expected: u64 = expected_str
            .trim()
            .parse()
            .expect("LEAN_EXPECTED_FNV64 must be decimal u64");
        assert_eq!(
            h, expected,
            "Rust FNV-1a transcript digest ({h}) diverged from live Lean 4 DifferentialCheck.lean ({expected})!"
        );
    }
    println!("RUST_EQUIV_FNV64={h}");
}
