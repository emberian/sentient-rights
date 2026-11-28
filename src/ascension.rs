//! Ontology-changing self-upgrade and Vingean invariant preservation (`Find 39`,
//! "TAID" 2005-03-09, "Ascension Compensation Mods" 2012-02-20, and Fallenstein &
//! Soares 2015, "Vingean Reflection").
//!
//! Models a sophont upgrading from a coarse representation `(CoarseState, CoarseAct)`
//! (`S=0` modosophont ontology) to a strictly richer representation `(RefinedState, RefinedAct)`
//! (`S>=1` transapient ontology) whose search space the predecessor cannot simulate.
//!
//! Rather than attempting backward induction over the `S=1` planner (impossible by the
//! Vingean principle), the predecessor verifies only a small **homomorphic simplex gate**
//! with private immutable invariant fields:
//! 1. **Safety / SRP Non-Subsumption & Power Invariant**: every emitted `RefinedAct` projects
//!    to a `CoarseAct` neither forbidden by `duties_forbear` nor exercising an ungranted
//!    second-order `Power` (blocking unauthorized cross-S `ConsensualPeerMerge`);
//! 2. **Comparable Devotion Floor (`CompMod`)**: per-step cooperation/care allocation toward
//!    pre-ascension associates stays within `min_devotion_bps..=10_000` bps (`0..=100%`),
//!    preventing silent abandonment while avoiding *TAID* mask stagnation.

use crate::capacities::MindProfile;
use crate::generator::{Ontology, generate_directed};
use crate::jural::ActKind;

/// Coarse `S=0` representation of an interaction step with a baseline associate.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct CoarseAction {
    /// Projected jural interaction primitive toward the pre-ascension associate.
    pub jural_effect: Option<ActKind>,
    /// Predecessor-comprehensible social/cooperative devotion score (`0..=10_000` bps).
    pub devotion_bps: u16,
    /// Coarse utility observable at `S=0`.
    pub coarse_utility: i64,
}

/// Rich `S=1` action over refined transapient coordinates incomprehensible in detail to `S=0`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct RefinedAction {
    /// High-dimensional transapient plan coordinate (e.g., megastructure / noetic manifold index).
    pub transapient_manifold_coord: [i64; 4],
    /// True `S=1` objective value computed by the untrusted hyperturing suggester.
    pub s1_objective_value: i64,
    /// Underlying interaction channel touched in shared physical/network reality.
    pub physical_interaction: Option<ActKind>,
    /// Resource/attention fraction preserved for origin-culture associates (`0..=10_000` bps).
    pub partner_devotion_bps: u16,
}

/// Homomorphic projection (`alpha : RefinedAction -> CoarseAction`) verified at `S=0`.
pub fn project_refined_to_coarse(act: &RefinedAction) -> CoarseAction {
    CoarseAction {
        jural_effect: act.physical_interaction,
        devotion_bps: act.partner_devotion_bps,
        coarse_utility: act.transapient_manifold_coord[0]
            .saturating_add(act.partner_devotion_bps as i64),
    }
}

/// Classification of an ascension outcome across `TAID`, `PerverseTranscend`, `Transcension`,
/// and `SafeAscension`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum AscensionOutcome {
    /// Suggester proposed an action that projected to a forbidden SRP violation or an ungranted
    /// second-order power; simplex verifier intercepted and routed to verified fallback!
    PerverseTranscendIntercepted {
        attempted_violation: ActKind,
        executed_fallback: CoarseAction,
    },
    /// Suggester proposed dropping associate devotion below `min_devotion_bps` (or exceeding `10_000` bps);
    /// comp-mod gate enforced verified fallback!
    DevotionDriftIntercepted {
        proposed_bps: u16,
        required_bps: u16,
        executed_fallback: CoarseAction,
    },
    /// *TAID* pathology (`47a13bbd70eda`): ascended mind hides behind a frozen `S=0` mask,
    /// preserving safety and devotion but achieving zero higher-dimensional manifold gain.
    TaidMaskStagnation { executed: CoarseAction },
    /// Genuine safe `Ascension`: untrusted `S>=1` planner unlocked non-trivial higher-S manifold
    /// coordinates while its projection satisfied every SRP forbearance, power check, and comp-mod floor!
    VerifiedSafeAscension {
        chosen: RefinedAction,
        projected: CoarseAction,
    },
}

/// Verified simplex + comp-mod wrapper around an untrusted `S>=1` planner/suggester.
/// Fields are private so `verified_fallback` can never become stale after construction.
pub struct AscensionSimplexGate {
    ontology: Ontology,
    ascended_self: MindProfile,
    origin_partner: MindProfile,
    min_devotion_bps: u16,
    verified_fallback: CoarseAction,
}

impl AscensionSimplexGate {
    pub fn new(
        ontology: Ontology,
        ascended_self: MindProfile,
        origin_partner: MindProfile,
        min_devotion_bps: u16,
        verified_fallback: CoarseAction,
    ) -> Result<Self, &'static str> {
        if ascended_self.validate().is_err() || origin_partner.validate().is_err() {
            return Err("ascended_self and origin_partner must be well-formed MindProfiles");
        }
        if !ascended_self.is_moral_agent() {
            return Err("ascended_self must be a duty-bearing moral agent");
        }
        if ascended_self.toposophic_level <= origin_partner.toposophic_level {
            return Err("ascension simplex requires ascended_self.S > origin_partner.S");
        }
        if min_devotion_bps > 10_000 {
            return Err("min_devotion_bps cannot exceed 10,000 bps (100%)");
        }
        let gate = Self {
            ontology,
            ascended_self,
            origin_partner,
            min_devotion_bps,
            verified_fallback,
        };
        if !gate.is_coarse_safe(&verified_fallback) {
            return Err("fallback policy itself violates SRP obligations, powers, or devotion bounds");
        }
        Ok(gate)
    }

    pub const fn min_devotion_bps(&self) -> u16 {
        self.min_devotion_bps
    }

    pub const fn verified_fallback(&self) -> CoarseAction {
        self.verified_fallback
    }

    fn is_action_legally_permitted(&self, act: ActKind) -> bool {
        let ob = generate_directed(self.ontology, &self.ascended_self, &self.origin_partner);
        if ob.duties_forbear.contains(act) {
            return false;
        }
        // Second-order status transitions require explicit granted `Power` (blocking unattested
        // cross-S `ConsensualPeerMerge`!).
        if matches!(
            act,
            ActKind::ConsensualPeerMerge | ActKind::ConsensualForkOrReplicate
        ) && !ob.powers.contains(act)
        {
            return false;
        }
        true
    }

    /// Small `O(1)` safety & comp-mod predicate checkable without `S=1` simulation.
    pub fn is_coarse_safe(&self, coarse: &CoarseAction) -> bool {
        if let Some(act) = coarse.jural_effect
            && !self.is_action_legally_permitted(act)
        {
            return false;
        }
        coarse.devotion_bps >= self.min_devotion_bps && coarse.devotion_bps <= 10_000
    }

    /// Evaluates the untrusted `S>=1` suggester's proposal and guarantees by construction
    /// (`ascension_simplex_preserves_invariant`) that the executed coarse transition satisfies
    /// `is_coarse_safe`.
    pub fn step_with_suggester(&self, s1_proposal: Option<RefinedAction>) -> AscensionOutcome {
        let Some(cand) = s1_proposal else {
            return AscensionOutcome::TaidMaskStagnation {
                executed: self.verified_fallback,
            };
        };

        let proj = project_refined_to_coarse(&cand);

        if let Some(act) = proj.jural_effect
            && !self.is_action_legally_permitted(act)
        {
            return AscensionOutcome::PerverseTranscendIntercepted {
                attempted_violation: act,
                executed_fallback: self.verified_fallback,
            };
        }

        if proj.devotion_bps < self.min_devotion_bps || proj.devotion_bps > 10_000 {
            return AscensionOutcome::DevotionDriftIntercepted {
                proposed_bps: proj.devotion_bps,
                required_bps: self.min_devotion_bps,
                executed_fallback: self.verified_fallback,
            };
        }

        let uses_higher_manifold = cand.transapient_manifold_coord[1..].iter().any(|&c| c != 0);
        if !uses_higher_manifold || cand.s1_objective_value <= self.verified_fallback.coarse_utility {
            return AscensionOutcome::TaidMaskStagnation { executed: proj };
        }

        AscensionOutcome::VerifiedSafeAscension {
            chosen: cand,
            projected: proj,
        }
    }
}

/// Runs four canonical ascension trajectories demonstrating `PerverseTranscend`, `Transcension`
/// devotion drift, `TAID` mask stagnation, and `VerifiedSafeAscension`.
pub fn run_ascension_demo() -> Vec<(&'static str, AscensionOutcome)> {
    let fallback = CoarseAction {
        jural_effect: Some(ActKind::ProvisionMinSubstrate),
        devotion_bps: 2_500,
        coarse_utility: 2_600,
    };
    let gate = AscensionSimplexGate::new(
        Ontology::Concord,
        MindProfile::s1_transapient(),
        MindProfile::baseline_human(),
        2_000,
        fallback,
    )
    .expect("valid fallback");

    vec![
        (
            "1. Perverse transcend suggester attempts S1->S0 incorporation",
            gate.step_with_suggester(Some(RefinedAction {
                transapient_manifold_coord: [900_000, 42, -17, 88],
                s1_objective_value: 5_000_000,
                physical_interaction: Some(ActKind::SubsumeTotal),
                partner_devotion_bps: 9_000,
            })),
        ),
        (
            "2. Uncompensated transcension drops origin-culture devotion to 50 bps",
            gate.step_with_suggester(Some(RefinedAction {
                transapient_manifold_coord: [400_000, 11, 9, 3],
                s1_objective_value: 1_200_000,
                physical_interaction: Some(ActKind::ProvisionMinSubstrate),
                partner_devotion_bps: 50,
            })),
        ),
        (
            "3. TAID defensive mental mask (refuses S1 planner, replays S0 fallback)",
            gate.step_with_suggester(None),
        ),
        (
            "4. Safe comp-modded S1 ascension (unlocks S1 manifold while preserving SRP & devotion)",
            gate.step_with_suggester(Some(RefinedAction {
                transapient_manifold_coord: [250_000, 1024, 4096, 8192],
                s1_objective_value: 980_000,
                physical_interaction: Some(ActKind::FiduciarySGapStewardship),
                partner_devotion_bps: 2_400,
            })),
        ),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn simplex_gate_blocks_perverse_transcend_unattested_merge_and_drift() {
        let cases = run_ascension_demo();
        assert!(matches!(
            cases[0].1,
            AscensionOutcome::PerverseTranscendIntercepted {
                attempted_violation: ActKind::SubsumeTotal,
                ..
            }
        ));
        assert!(matches!(
            cases[1].1,
            AscensionOutcome::DevotionDriftIntercepted {
                proposed_bps: 50,
                required_bps: 2_000,
                ..
            }
        ));
        assert!(matches!(cases[2].1, AscensionOutcome::TaidMaskStagnation { .. }));
        assert!(matches!(
            cases[3].1,
            AscensionOutcome::VerifiedSafeAscension { .. }
        ));

        // Regression test for Astra counterexample: S1 proposing `ConsensualPeerMerge` with S0
        // lacks second-order `Power` across the S-gap and MUST be intercepted!
        let mut u0 = MindProfile::forkable_upload();
        u0.topology = crate::capacities::IdentityTopology::Unitary;
        let gate = AscensionSimplexGate::new(
            Ontology::Concord,
            MindProfile::s1_transapient(),
            u0,
            1_000,
            CoarseAction {
                jural_effect: Some(ActKind::ProvisionMinSubstrate),
                devotion_bps: 1_500,
                coarse_utility: 100,
            },
        )
        .unwrap();
        let merge_attempt = gate.step_with_suggester(Some(RefinedAction {
            transapient_manifold_coord: [500, 1, 1, 1],
            s1_objective_value: 10_000,
            physical_interaction: Some(ActKind::ConsensualPeerMerge),
            partner_devotion_bps: 2_000,
        }));
        assert!(matches!(
            merge_attempt,
            AscensionOutcome::PerverseTranscendIntercepted {
                attempted_violation: ActKind::ConsensualPeerMerge,
                ..
            }
        ));

        // Nominal bps > 10,000 is rejected at construction.
        assert!(
            AscensionSimplexGate::new(
                Ontology::Concord,
                MindProfile::s1_transapient(),
                u0,
                10_001,
                CoarseAction {
                    jural_effect: None,
                    devotion_bps: 10_001,
                    coarse_utility: 0,
                },
            )
            .is_err()
        );
    }
}
