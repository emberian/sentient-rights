//! The Sentient Rights Protocols generator, ontology kernels, observer comprehension
//! projection, and self-reference sterility verification.
//!
//! Grounded in Stephen Inniss, "Sentient Rights Protocols" (2008-04-22) and
//! Daniel Eliot Boese, "ObCom Ontology" (2011-01-17) & "Dividual Interaction
//! Protocols" (2010-12-05).

use crate::capacities::{IdentityTopology, MetacogGrade, MindProfile, ValenceGrade};
use crate::jural::{
    ActKind, ActSet, ConsentJudgement, DirectedObligations, HazardReport,
    analyze_interaction_and_hazard, check_merge_consent,
};

/// Normative axiom kernel passed to the Sentient Rights Protocols generator.
///
/// Inniss (2008) & Boese (2011) explicitly contrast:
/// - `Concord`: Sephirotic Concord Ontology + Universal Bill of Transapient/Sophont Rights
/// - `ObComOnt`: Objectivist Commonwealth Ontology ("One Axiom" + self-ownership + militia compact)
/// - `DividualFallback`: Deprecated minimal DIPs fallback covering only execution/lineage integrity
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub enum Ontology {
    Concord,
    ObComOnt,
    DividualFallback,
}

impl Ontology {
    pub const ALL: [Self; 3] = [Self::Concord, Self::ObComOnt, Self::DividualFallback];
}

/// Complete bilateral protocol synthesized for an ordered encounter pair `(a, b)`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct BilateralProtocol {
    pub ontology: Ontology,
    pub hazard_a_to_b: HazardReport,
    pub hazard_b_to_a: HazardReport,
    pub a_to_b: DirectedObligations,
    pub b_to_a: DirectedObligations,
    /// True iff the protocol falls within the complete `<= S3` horizon (Inniss 2008 line 51).
    pub complete_within_s3_horizon: bool,
}

/// View of a `DirectedObligations` bundle projected down to an observer at `observer_s`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct ProjectedObligations {
    pub visible: DirectedObligations,
    /// Number of higher-toposophic obligation bits hidden above `observer_s`'s comprehension horizon.
    pub opaque_transapient_bits: u32,
    /// True if `max(actor.S, patient.S) > 3`, exceeding even transapient protocol completeness.
    pub beyond_s3_completeness_limit: bool,
}

/// Audit result for an active/sentient instance of the Sentient Rights Protocols itself.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum SrpInstanceAudit {
    /// Subsentient Turing-capable interactive document (`485acf5ed292b` line 53): immune to goal drift.
    SubsentientDocumentSafe,
    /// Sentient/sophont/transapient instance satisfying `self_preservation = false ∧ self_replication = false`.
    AuthenticSelflessSterile,
    /// Rogue or masquerading instance with self-serving drives that induce self-referential strange loops.
    StrangeLoopSelfDealingRisk {
        self_preservation: bool,
        self_replication: bool,
    },
}

/// Synthesizes the directed jural obligations `actor -> patient` under `ontology`.
pub const fn generate_directed(
    ontology: Ontology,
    actor: &MindProfile,
    patient: &MindProfile,
) -> DirectedObligations {
    let mut duties_forbear = ActSet::EMPTY;
    let mut duties_perform = ActSet::EMPTY;
    let mut privileges = ActSet::EMPTY;
    let mut powers = ActSet::EMPTY;
    let mut immunities = ActSet::EMPTY;

    // Only a moral agent (deliberative + reflective + sovereign) can bear legal duties.
    if !actor.is_moral_agent() {
        return DirectedObligations {
            duties_forbear,
            duties_perform,
            privileges,
            powers,
            immunities_of_patient: immunities,
            transapient_obligation_bits: 0,
        };
    }

    let patient_sentient = !matches!(patient.sentience, ValenceGrade::None);
    let patient_sophont =
        (patient.sophonce as u8) >= (MetacogGrade::Reflective as u8) && patient.sovereign_autonomy;
    let patient_has_standing = match ontology {
        // Concord & DIP fallback protect all sentient beings (Animal/a-life/m-life Accords + Sophonts).
        Ontology::Concord | Ontology::DividualFallback => patient.is_moral_patient(),
        // ObComOnt derives rights strictly from reasoning minds ("sophonts rely... on their minds",
        // Boese 2011 line 57), though ALL moral patients remain protected against subsumption
        // ("sentient life" central goal, line 55).
        Ontology::ObComOnt => patient.is_moral_patient(),
    };

    // =========================================================================
    // 1. UNIVERSAL FIRST RULE: NON-SUBSUMPTION + INALIENABLE IMMUNITY
    // =========================================================================
    // Across every ontology, every moral agent is strictly forbidden to subsume
    // any moral patient in any of the four modes, and the patient holds second-order
    // Immunity (actor is under Disability against claiming waiver/extinguishment).
    if patient_has_standing {
        duties_forbear.insert(ActKind::SubsumeTotal);
        duties_forbear.insert(ActKind::SubsumeCaptive);
        duties_forbear.insert(ActKind::SubsumeMasquerade);
        duties_forbear.insert(ActKind::SubsumePiecemeal);
        duties_forbear.insert(ActKind::SuppressDistressCall);

        immunities.insert(ActKind::SubsumeTotal);
        immunities.insert(ActKind::SubsumeCaptive);
        immunities.insert(ActKind::SubsumeMasquerade);
        immunities.insert(ActKind::SubsumePiecemeal);
        immunities.insert(ActKind::SuppressDistressCall);
    }

    // =========================================================================
    // 2. SENTIENCE PROTECTIONS (Valence-bearing minds, including animals & bots)
    // =========================================================================
    if patient_sentient {
        match ontology {
            Ontology::Concord => {
                duties_forbear.insert(ActKind::InflictSuffering);
                duties_forbear.insert(ActKind::ArbitraryKillOrErase);
                immunities.insert(ActKind::InflictSuffering);
                if patient.pausable {
                    duties_forbear.insert(ActKind::UnconsentedStasisOrThrottle);
                }
            }
            Ontology::ObComOnt => {
                // ObComOnt centers full self-ownership rights on reasoning sophonts,
                // diverging from Concord on non-sophont animal/a-life protections
                // except against wanton torture/subsumption that threatens sentient life.
                if patient_sophont {
                    duties_forbear.insert(ActKind::InflictSuffering);
                    duties_forbear.insert(ActKind::ArbitraryKillOrErase);
                    immunities.insert(ActKind::InflictSuffering);
                }
            }
            Ontology::DividualFallback => {
                duties_forbear.insert(ActKind::ArbitraryKillOrErase);
                if patient.pausable {
                    duties_forbear.insert(ActKind::UnconsentedStasisOrThrottle);
                }
            }
        }
    }

    // =========================================================================
    // 3. SOPHONT / PERSONHOOD PROTECTIONS (Reflective sovereign minds)
    // =========================================================================
    if patient_sophont {
        duties_forbear.insert(ActKind::ArbitraryKillOrErase);
        duties_forbear.insert(ActKind::CoerceOrEnslave);
        duties_forbear.insert(ActKind::NonConsensualRewrite);
        duties_forbear.insert(ActKind::UnconsentedCopyOrSimm);
        duties_forbear.insert(ActKind::SeizeSubstrateOrProperty);
        duties_forbear.insert(ActKind::ForceContinuation);

        immunities.insert(ActKind::ArbitraryKillOrErase);
        immunities.insert(ActKind::CoerceOrEnslave);
        immunities.insert(ActKind::NonConsensualRewrite);

        if patient.pausable {
            duties_forbear.insert(ActKind::UnconsentedStasisOrThrottle);
        }

        if !matches!(ontology, Ontology::DividualFallback) {
            duties_forbear.insert(ActKind::RestrictExpressionOrAssociation);
            duties_perform.insert(ActKind::RecognizeSophonce);
        }
    }

    // =========================================================================
    // 4. POSITIVE DUTIES & ONTOLOGY DIVERGENCES (Concord vs ObComOnt)
    // =========================================================================
    match ontology {
        Ontology::Concord => {
            // Concord / UDSR Art. XI & Baseline Protection: positive substrate/care duty
            // when actor hosts digital patient or dominates across an S-gap.
            if patient.is_moral_patient()
                && (actor.toposophic_level > patient.toposophic_level
                    || matches!(patient.substrate, crate::capacities::SubstrateKind::Digital))
            {
                duties_perform.insert(ActKind::ProvisionMinSubstrate);
            }
            if actor.toposophic_level > patient.toposophic_level && patient.is_moral_patient() {
                duties_perform.insert(ActKind::FiduciarySGapStewardship);
            }
        }
        Ontology::ObComOnt => {
            // ObComOnt rejects uncontracted positive welfare redistribution, replacing it with
            // explicit reciprocal defense (Unorganized Militia duty between sophont citizens, Boese 2011 line 61).
            if patient_sophont {
                duties_perform.insert(ActKind::MutualDefenseContribution);
            }
        }
        Ontology::DividualFallback => {}
    }

    // =========================================================================
    // 5. ACTOR PRIVILEGES & SECOND-ORDER POWERS (Self-replication, Peer Merge)
    // =========================================================================
    // Actor's privilege to fork/replicate itself (subject to linear lineage accounting)
    // holds iff actor is physically copyable and NOT bound by the SRP sterility rule
    // (or, if sterile, actor lacks self-replication drive anyway; an authentic SRP instance
    // is denied replication privilege to prevent memetic drift).
    let actor_is_copyable = !matches!(
        actor.copyability,
        crate::capacities::CopyFidelity::Unclonable
            | crate::capacities::CopyFidelity::DestructiveTransferOnly
    );
    if actor_is_copyable && actor.self_replication {
        privileges.insert(ActKind::ConsensualForkOrReplicate);
        powers.insert(ActKind::ConsensualForkOrReplicate);
    }

    //Bounded collective members (Tribeminds) always retain exit/association privilege.
    if matches!(actor.topology, IdentityTopology::CollectiveBounded) {
        privileges.insert(ActKind::RestrictExpressionOrAssociation);
    }

    // Second-order Power to execute a consensual merge exists ONLY when `check_merge_consent`
    // succeeds at equal S-level without external fiduciary intervention.
    if matches!(
        check_merge_consent(actor, patient, true, None),
        ConsentJudgement::Valid
    ) && matches!(
        check_merge_consent(patient, actor, true, None),
        ConsentJudgement::Valid
    ) {
        powers.insert(ActKind::ConsensualPeerMerge);
    }

    // Higher-toposophic obligations generated by shared/asymmetric transapient capabilities.
    let shared_or_asym_caps = actor.transapient_caps | patient.transapient_caps;
    let transapient_obligation_bits = if matches!(ontology, Ontology::DividualFallback) {
        0
    } else {
        shared_or_asym_caps
    };

    DirectedObligations {
        duties_forbear,
        duties_perform,
        privileges,
        powers,
        immunities_of_patient: immunities,
        transapient_obligation_bits,
    }
}

/// Synthesizes the full bilateral protocol `(a <-> b)` including both hazard reports
/// and both directed Hohfeldian obligation bundles.
pub const fn generate_bilateral(
    ontology: Ontology,
    a: &MindProfile,
    b: &MindProfile,
) -> BilateralProtocol {
    let max_s = if a.toposophic_level > b.toposophic_level {
        a.toposophic_level
    } else {
        b.toposophic_level
    };
    BilateralProtocol {
        ontology,
        hazard_a_to_b: analyze_interaction_and_hazard(a, b),
        hazard_b_to_a: analyze_interaction_and_hazard(b, a),
        a_to_b: generate_directed(ontology, a, b),
        b_to_a: generate_directed(ontology, b, a),
        complete_within_s3_horizon: max_s <= 3,
    }
}

/// Projects a directed obligation bundle to what a mind at `observer_s` can comprehend
/// (`485acf5ed292b` lines 49, 51, 55: innate limits to understanding higher-S clauses).
pub const fn project_for_observer(
    observer_s: u8,
    max_participant_s: u8,
    obligations: DirectedObligations,
) -> ProjectedObligations {
    let visible_mask = MindProfile::allowed_transapient_mask(observer_s);
    let hidden = obligations.transapient_obligation_bits & !visible_mask;
    let mut visible = obligations;
    visible.transapient_obligation_bits &= visible_mask;
    ProjectedObligations {
        visible,
        opaque_transapient_bits: hidden.count_ones(),
        beyond_s3_completeness_limit: max_participant_s > 3,
    }
}

/// Verifies whether a candidate mind hosting an instance of the Sentient Rights Protocols
/// satisfies Inniss (2008)'s anti-strange-loop sterility & selflessness invariant.
pub const fn audit_srp_instance(instance: &MindProfile) -> SrpInstanceAudit {
    if matches!(instance.sentience, ValenceGrade::None)
        && matches!(instance.sophonce, MetacogGrade::None)
    {
        return SrpInstanceAudit::SubsentientDocumentSafe;
    }
    if instance.is_selfless_and_sterile() {
        SrpInstanceAudit::AuthenticSelflessSterile
    } else {
        SrpInstanceAudit::StrangeLoopSelfDealingRisk {
            self_preservation: instance.self_preservation,
            self_replication: instance.self_replication,
        }
    }
}

/// Models why a self-interested SRP adjudicator (`self_preservation || self_replication`)
/// drifts into a strange loop when adjudicating resource/replication disputes involving itself:
/// returns `true` iff `adjudicator` preserves symmetric obligations when swapped with an
/// otherwise-identical counterparty under self-preferential tie-breaking.
pub fn check_self_reference_neutrality(adjudicator: &MindProfile, peer: &MindProfile) -> bool {
    let mut biased_self_to_peer = generate_directed(Ontology::Concord, adjudicator, peer);
    let peer_to_self = generate_directed(Ontology::Concord, peer, adjudicator);

    // When an adjudicator applies discretionary tie-breaking to itself (`M_SRP` vs `peer`),
    // active `self_preservation` exempts itself from positive substrate sharing, and active
    // `self_replication` grants itself unilateral replication privilege while throttling peer copies.
    if adjudicator.self_preservation {
        biased_self_to_peer
            .duties_perform
            .remove(ActKind::ProvisionMinSubstrate);
    }
    if adjudicator.self_replication {
        biased_self_to_peer
            .privileges
            .insert(ActKind::ConsensualForkOrReplicate);
    }

    // Compare against an impartial external evaluation on a sterilized clone of `adjudicator`.
    let sterile_clone = adjudicator.with_drives(false, false);
    let impartial_clone_to_peer = generate_directed(Ontology::Concord, &sterile_clone, peer);
    let impartial_peer_to_clone = generate_directed(Ontology::Concord, peer, &sterile_clone);

    biased_self_to_peer == impartial_clone_to_peer
        && peer_to_self.duties_forbear == impartial_peer_to_clone.duties_forbear
}

/// Cross-ontology treaty synthesized when `a` (under `ont_a`) encounters `b` (under `ont_b`),
/// e.g. Concord/Geoist vs ObComOnt in a Cyberpanarchy (`56_cyberdemocracy` line 89, `485acf5ed292b` line 45).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct InterpolityTreaty {
    pub shared_forbear_a_to_b: ActSet,
    pub contested_forbear_a_to_b: ActSet,
    /// Conservative safe-harbor prohibitions (union of forbearances, intersection of privileges)
    /// ensuring neither party violates an inalienable immunity recognized by the other's ontology.
    pub safe_harbor_forbear_a_to_b: ActSet,
    pub safe_harbor_privileges_a_to_b: ActSet,
    pub contested_positive_duties_a_to_b: ActSet,
}

/// Principal-agent delegated obligation synthesis (`qui facit per alium, facit per se`,
/// Hohfeld 1913 p. 46; "tame subsumptionist entities" in Inniss 2004 line 62; "slaved
/// hyperturings" in `tid=2134` Post #16): when `principal` deploys a non-sovereign
/// sub-agent `tool` (`!tool.sovereign_autonomy`), `principal`'s prohibitions and
/// patient immunities attach to every interaction `tool` executes on `patient`.
pub const fn generate_delegated(
    ontology: Ontology,
    principal: &MindProfile,
    tool: &MindProfile,
    patient: &MindProfile,
) -> DirectedObligations {
    let direct_tool = generate_directed(ontology, tool, patient);
    if tool.sovereign_autonomy {
        return direct_tool;
    }
    let via_principal = generate_directed(ontology, principal, patient);
    DirectedObligations {
        duties_forbear: direct_tool.duties_forbear.union(via_principal.duties_forbear),
        duties_perform: direct_tool.duties_perform.union(via_principal.duties_perform),
        privileges: direct_tool
            .privileges
            .difference(via_principal.duties_forbear),
        powers: direct_tool.powers.difference(via_principal.duties_forbear),
        immunities_of_patient: direct_tool
            .immunities_of_patient
            .union(via_principal.immunities_of_patient),
        transapient_obligation_bits: direct_tool.transapient_obligation_bits
            | via_principal.transapient_obligation_bits,
    }
}

/// Translates and reconciles obligations between `(ont_a, a)` and `(ont_b, b)`.
pub const fn synthesize_interpolity_treaty(
    ont_a: Ontology,
    a: &MindProfile,
    ont_b: Ontology,
    b: &MindProfile,
) -> InterpolityTreaty {
    let under_a = generate_directed(ont_a, a, b);
    let under_b = generate_directed(ont_b, a, b);

    let shared_forbear = under_a.duties_forbear.intersection(under_b.duties_forbear);
    let union_forbear = under_a.duties_forbear.union(under_b.duties_forbear);
    let contested_forbear = union_forbear.difference(shared_forbear);

    let shared_perf = under_a.duties_perform.intersection(under_b.duties_perform);
    let union_perf = under_a.duties_perform.union(under_b.duties_perform);
    let contested_perf = union_perf.difference(shared_perf);

    let safe_privs = under_a
        .privileges
        .intersection(under_b.privileges)
        .difference(union_forbear);

    InterpolityTreaty {
        shared_forbear_a_to_b: shared_forbear,
        contested_forbear_a_to_b: contested_forbear,
        safe_harbor_forbear_a_to_b: union_forbear,
        safe_harbor_privileges_a_to_b: safe_privs,
        contested_positive_duties_a_to_b: contested_perf,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::capacities::{
        AgencyGrade, CopyFidelity, IdentityTopology, MergeMode, MetacogGrade, SubstrateKind,
    };

    #[test]
    fn subsumption_is_forbidden_across_all_canonical_pairs_and_ontologies() {
        let archetypes = MindProfile::canonical_archetypes();
        for ont in Ontology::ALL {
            for actor in &archetypes {
                for patient in &archetypes {
                    let ob = generate_directed(ont, actor, patient);
                    if actor.is_moral_agent() && patient.is_moral_patient() {
                        assert!(
                            ob.duties_forbear.contains_all(ActSet::ALL_SUBSUMPTION),
                            "subsumption not forbidden for {} -> {} under {:?}",
                            actor.name,
                            patient.name,
                            ont
                        );
                        assert!(
                            ob.immunities_of_patient.contains_all(ActSet::ALL_SUBSUMPTION),
                            "inalienable subsumption immunity missing for {} -> {} under {:?}",
                            actor.name,
                            patient.name,
                            ont
                        );
                        assert!(
                            ob.duties_forbear.contains(ActKind::SuppressDistressCall),
                            "distress-call suppression not forbidden for {} -> {}",
                            actor.name,
                            patient.name
                        );
                    } else if !actor.is_moral_agent() {
                        assert!(
                            ob.duties_forbear.is_empty() && ob.duties_perform.is_empty(),
                            "non-moral-agent {} cannot bear duties",
                            actor.name
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn exhaustive_s0_sweep_never_permits_subsumption_of_moral_patient() {
        // Exhaustively test every well-formed S=0 actor against representative moral patients
        // (and vice versa), verifying universal non-subsumption across all 10,000+ profiles.
        let targets = [
            MindProfile::baseline_human(),
            MindProfile::forkable_upload(),
            MindProfile::polariser_quantum_mind(),
            MindProfile::non_sapient_animal(),
            MindProfile::s1_transapient(),
        ];
        let mut checked = 0usize;
        for sentience in ValenceGrade::ALL {
            for sapience in AgencyGrade::ALL {
                for sophonce in MetacogGrade::ALL {
                    for substrate in SubstrateKind::ALL {
                        for copyability in CopyFidelity::ALL {
                            for pausable in [false, true] {
                                for mergeable in MergeMode::ALL {
                                    for topology in IdentityTopology::ALL {
                                        for sovereign_autonomy in [false, true] {
                                            let p = MindProfile {
                                                name: "s0",
                                                sentience,
                                                sapience,
                                                sophonce,
                                                substrate,
                                                copyability,
                                                pausable,
                                                mergeable,
                                                topology,
                                                self_preservation: true,
                                                self_replication: false,
                                                sovereign_autonomy,
                                                toposophic_level: 0,
                                                clock_rate_log10: 0,
                                                transapient_caps: 0,
                                            };
                                            if !p.is_well_formed() {
                                                continue;
                                            }
                                            for t in &targets {
                                                checked += 1;
                                                let d1 = generate_directed(Ontology::Concord, &p, t);
                                                if p.is_moral_agent() && t.is_moral_patient() {
                                                    assert!(d1.duties_forbear.contains_all(ActSet::ALL_SUBSUMPTION));
                                                    assert!(!d1.privileges.contains(ActKind::SubsumeTotal));
                                                }
                                                let d2 = generate_directed(Ontology::Concord, t, &p);
                                                if t.is_moral_agent() && p.is_moral_patient() {
                                                    assert!(d2.duties_forbear.contains_all(ActSet::ALL_SUBSUMPTION));
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        assert!(checked > 15_000);
    }

    #[test]
    fn concord_and_obcom_agree_on_core_sophont_rights_and_diverge_as_specified() {
        let s1 = MindProfile::s1_transapient();
        let human = MindProfile::baseline_human();
        let animal = MindProfile::non_sapient_animal();

        let concord_s1_h = generate_directed(Ontology::Concord, &s1, &human);
        let obcom_s1_h = generate_directed(Ontology::ObComOnt, &s1, &human);

        // Both forbid subsumption, murder, slavery, cognitive rewrite, property seizure.
        for core in [
            ActKind::SubsumeTotal,
            ActKind::ArbitraryKillOrErase,
            ActKind::CoerceOrEnslave,
            ActKind::NonConsensualRewrite,
            ActKind::SeizeSubstrateOrProperty,
        ] {
            assert!(concord_s1_h.duties_forbear.contains(core));
            assert!(obcom_s1_h.duties_forbear.contains(core));
        }

        // Exact divergence 1: Concord imposes positive S-gap stewardship & min-substrate care;
        // ObComOnt imposes reciprocal militia defense duty instead.
        assert!(concord_s1_h.duties_perform.contains(ActKind::FiduciarySGapStewardship));
        assert!(!obcom_s1_h.duties_perform.contains(ActKind::FiduciarySGapStewardship));
        assert!(obcom_s1_h.duties_perform.contains(ActKind::MutualDefenseContribution));
        assert!(!concord_s1_h.duties_perform.contains(ActKind::MutualDefenseContribution));

        // Exact divergence 2: Animal Rights Accords fall out under Concord (`human -> animal`),
        // whereas ObComOnt limits non-subsumption duties to sophonts except sentient-life preservation.
        let concord_h_a = generate_directed(Ontology::Concord, &human, &animal);
        let obcom_h_a = generate_directed(Ontology::ObComOnt, &human, &animal);
        assert!(concord_h_a.duties_forbear.contains(ActKind::InflictSuffering));
        assert!(!obcom_h_a.duties_forbear.contains(ActKind::InflictSuffering));
        assert!(obcom_h_a.duties_forbear.contains(ActKind::SubsumeTotal));
    }

    #[test]
    fn observer_projection_hides_higher_s_bits_and_flags_s3_horizon() {
        let s2 = MindProfile::s2_transapient();
        let human = MindProfile::baseline_human();
        let proto = generate_bilateral(Ontology::Concord, &s2, &human);
        assert!(proto.complete_within_s3_horizon);

        let baseline_view = project_for_observer(0, 2, proto.a_to_b);
        assert_eq!(baseline_view.opaque_transapient_bits, 16);
        assert_eq!(baseline_view.visible.transapient_obligation_bits, 0);

        let s1_view = project_for_observer(1, 2, proto.a_to_b);
        assert_eq!(s1_view.opaque_transapient_bits, 8);
        assert_eq!(s1_view.visible.transapient_obligation_bits, 0x0000_00FF);
    }

    #[test]
    fn srp_sterility_invariant_prevents_self_referential_bias() {
        let authentic = MindProfile::authentic_srp_instance();
        let rogue = MindProfile::rogue_srp_instance();
        let upload = MindProfile::forkable_upload();

        assert_eq!(
            audit_srp_instance(&authentic),
            SrpInstanceAudit::AuthenticSelflessSterile
        );
        assert_eq!(
            audit_srp_instance(&rogue),
            SrpInstanceAudit::StrangeLoopSelfDealingRisk {
                self_preservation: true,
                self_replication: true,
            }
        );
        assert!(check_self_reference_neutrality(&authentic, &upload));
        assert!(!check_self_reference_neutrality(&rogue, &upload));
    }

    #[test]
    fn delegated_non_autonomous_tool_cannot_launder_subsumption() {
        let principal = MindProfile::s1_transapient();
        let slaved = MindProfile::slaved_hyperturing();
        let vot = MindProfile::subsentient_charactervot();
        let victim = MindProfile::forkable_upload();

        // Direct check on non-autonomous tool has empty duties, whereas delegated attribution
        // binds the principal's full non-subsumption prohibitions and patient immunities.
        assert!(generate_directed(Ontology::Concord, &slaved, &victim)
            .duties_forbear
            .is_empty());
        for tool in [slaved, vot] {
            let del = generate_delegated(Ontology::Concord, &principal, &tool, &victim);
            assert!(del.duties_forbear.contains_all(ActSet::ALL_SUBSUMPTION));
            assert!(del.immunities_of_patient.contains_all(ActSet::ALL_SUBSUMPTION));
        }
    }
}
