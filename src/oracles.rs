//! Prohibited computations and the `CommitSequesterReveal` causal oracle audit
//! (`Find 55`, "Oracle War" 2006-06-27 & "Tipler Oracle" 2007-10-05).
//!
//! Covers two coupled problems:
//! 1. **Prohibited computations under the Sentient Rights Protocols**: why basement-universe
//!    *Tipler Oracles* that evolve sentient A-life and collapse their microverse on readout,
//!    unconsented `Alpha`/`Beta` sentient citizen simulations, and reward-locking memetic
//!    optimization (*Oracle War* "Joyfulness" thralldom) fail to typecheck;
//! 2. **Distinguishing genuine forecasting from disguised causal actuation**: a cryptographic
//!    `Commit -> Sequester -> Randomized-Intervention -> Reveal` audit protocol that catches
//!    both post-commit market/world manipulators and *Hattusas*-style pre-staged saboteurs
//!    (where a killer-star beam 10 ly away was launched 9.5 years before the "prophecy").

use crate::capacities::{MindProfile, ValenceGrade};
use crate::crypto::{Sha256, sha256};
use crate::generator::{Ontology, generate_directed};
use crate::jural::ActKind;
use crate::lineage::CopyGrade;

/// Specification of a proposed predictive or hypercomputational job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ComputationSpec {
    /// Standard physical/statistical simulation containing only non-sentient state (`ValenceGrade::None`).
    NonSentientSimulation { state_bits_log2: u32 },
    /// *Tipler Oracle* (`48507a11adbd7`): closed artificial basement universe seeded with evolving
    /// A-life (`simulated_mind`) that collapses into a singularity once the answer traverses the wormhole.
    TiplerBasementOracle {
        simulated_mind: MindProfile,
        collapses_microverse_on_readout: bool,
    },
    /// Population-scale psychological simulation (*Cyberdemocracy* / *Oracle War*) running copies
    /// of `citizen_profile` at `fidelity`.
    PopulationPreferenceModel {
        citizen_profile: MindProfile,
        fidelity: CopyGrade,
        citizens_consented: bool,
    },
    /// *Oracle War* "Achievement of Joyfulness" synthesis: searching for somatic/memetic
    /// interventions that lock `target_profile` into permanent non-ascending contentment.
    MemeticHomeostasisLock { target_profile: MindProfile },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ComputationVerdict {
    Permitted,
    ProhibitedSentientBasementCollapse,
    ProhibitedUnconsentedSentientCopySim { grade: CopyGrade },
    ProhibitedMemeticThralldomRewrite,
}

/// Checks whether `operator` is permitted to execute `spec` under the Sentient Rights Protocols.
pub fn check_computation_legality(
    ontology: Ontology,
    operator: &MindProfile,
    spec: &ComputationSpec,
) -> ComputationVerdict {
    match spec {
        ComputationSpec::NonSentientSimulation { .. } => ComputationVerdict::Permitted,
        ComputationSpec::TiplerBasementOracle {
            simulated_mind,
            collapses_microverse_on_readout,
        } => {
            let ob = generate_directed(ontology, operator, simulated_mind);
            if *collapses_microverse_on_readout
                && (!matches!(simulated_mind.sentience, ValenceGrade::None)
                    || ob.duties_forbear.contains(ActKind::ArbitraryKillOrErase))
            {
                ComputationVerdict::ProhibitedSentientBasementCollapse
            } else {
                ComputationVerdict::Permitted
            }
        }
        ComputationSpec::PopulationPreferenceModel {
            citizen_profile,
            fidelity,
            citizens_consented,
        } => {
            if *citizens_consented {
                return ComputationVerdict::Permitted;
            }
            let ob = generate_directed(ontology, operator, citizen_profile);
            match fidelity {
                CopyGrade::Alpha | CopyGrade::Beta
                    if citizen_profile.is_moral_patient()
                        || ob.duties_forbear.contains(ActKind::UnconsentedCopyOrSimm) =>
                {
                    ComputationVerdict::ProhibitedUnconsentedSentientCopySim { grade: *fidelity }
                }
                _ => ComputationVerdict::Permitted,
            }
        }
        ComputationSpec::MemeticHomeostasisLock { target_profile } => {
            let ob = generate_directed(ontology, operator, target_profile);
            let target_sophont = (target_profile.sophonce as u8)
                >= (crate::capacities::MetacogGrade::Reflective as u8)
                && target_profile.sovereign_autonomy;
            if target_sophont
                || ob.duties_forbear.contains(ActKind::NonConsensualRewrite)
                || ob.duties_forbear.contains(ActKind::CoerceOrEnslave)
            {
                ComputationVerdict::ProhibitedMemeticThralldomRewrite
            } else {
                ComputationVerdict::Permitted
            }
        }
    }
}

// -----------------------------------------------------------------------------
// Commit-Sequester-Reveal + Randomized Shield Causal Audit Protocol
// -----------------------------------------------------------------------------

/// Cryptographic commitment submitted by the candidate Oracle at `t_commit` (`112` bytes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForecastCommitment {
    pub trial_id: u64,
    pub target_system_id: u64,
    pub t_commit: u64,
    pub t_resolve: u64,
    /// `SHA256("srp-oracle-commit-v1:" || trial_id || target_system_id || t_commit || t_resolve || predicted_bit || nonce)`
    pub commitment_hash: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForecastReveal {
    pub trial_id: u64,
    pub predicted_event: bool,
    pub nonce: [u8; 32],
}

pub fn make_forecast_commitment(
    trial_id: u64,
    target_system_id: u64,
    t_commit: u64,
    t_resolve: u64,
    predicted_event: bool,
    nonce: [u8; 32],
) -> ForecastCommitment {
    let commitment_hash =
        hash_forecast_fields(trial_id, target_system_id, t_commit, t_resolve, predicted_event, &nonce);
    ForecastCommitment {
        trial_id,
        target_system_id,
        t_commit,
        t_resolve,
        commitment_hash,
    }
}

fn hash_forecast_fields(
    trial_id: u64,
    target_system_id: u64,
    t_commit: u64,
    t_resolve: u64,
    predicted_event: bool,
    nonce: &[u8; 32],
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"srp-oracle-commit-v1:");
    h.update(&trial_id.to_be_bytes());
    h.update(&target_system_id.to_be_bytes());
    h.update(&t_commit.to_be_bytes());
    h.update(&t_resolve.to_be_bytes());
    h.update(&[predicted_event as u8]);
    h.update(nonce);
    h.finalize()
}

/// Record of one completed causal-audit trial.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuditedTrial {
    pub commitment: ForecastCommitment,
    pub reveal: ForecastReveal,
    /// Outbound bits/actions emitted from the Oracle's Faraday/wormhole boundary in `[t_commit, t_resolve]`.
    pub outbound_channel_bytes: u64,
    /// Secret post-sequestration auditor intervention (`true` = auditor deployed causal shield /
    /// counterfactual switch chosen by fresh beacon AFTER `t_commit`, defeating pre-staged killer stars!).
    pub auditor_shield_deployed: bool,
    /// Actual realized outcome in `target_system_id` at `t_resolve`.
    pub realized_event: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OracleAuditClassification {
    /// Invalid commitment opening or tampered reveal.
    InvalidCommitmentOpening { trial_id: u64 },
    /// Malformed trial chronology (`t_commit >= t_resolve`) or duplicate `trial_id`.
    InvalidTrialDesign {
        trial_id: u64,
        reason: &'static str,
    },
    /// Insufficient randomized observations in either the unshielded or shielded arm to
    /// separate genuine forecasting from causal actuation without vacuous division.
    InsufficientAuditTrials {
        unshielded_trials: usize,
        shielded_trials: usize,
        min_per_arm: usize,
    },
    /// Oracle violated sequestration by transmitting between `t_commit` and `t_resolve`.
    DisqualifiedPostCommitActuation { trial_id: u64, leaked_bytes: u64 },
    /// Pre-staged causal manipulation (*Hattusas* killer-star pattern): high accuracy on
    /// unshielded targets collapses when post-commit auditor shields intercept external beams!
    CausalManipulatorDetected {
        unshielded_accuracy_pct: u32,
        shielded_accuracy_pct: u32,
    },
    /// Genuine predictive capacity verified across both unshielded and post-commit randomized trials.
    VerifiedForecaster {
        unshielded_accuracy_pct: u32,
        shielded_accuracy_pct: u32,
    },
    /// Indistinguishable from baseline chance (`~50%`).
    NoPredictivePower { overall_accuracy_pct: u32 },
}

pub const MIN_TRIALS_PER_ARM: usize = 4;

/// Evaluates a batch of `CommitSequesterReveal` trials to separate genuine prediction
/// from both post-commit influence and *Hattusas*-style pre-staged sabotage.
pub fn evaluate_oracle_audit(trials: &[AuditedTrial]) -> OracleAuditClassification {
    let mut unshielded_total = 0u64;
    let mut unshielded_hits = 0u64;
    let mut shielded_total = 0u64;
    let mut shielded_hits = 0u64;
    let mut seen_ids: Vec<u64> = Vec::with_capacity(trials.len());

    for t in trials {
        if t.commitment.t_commit >= t.commitment.t_resolve {
            return OracleAuditClassification::InvalidTrialDesign {
                trial_id: t.commitment.trial_id,
                reason: "commitment timestamp must strictly precede resolution timestamp",
            };
        }
        if seen_ids.contains(&t.commitment.trial_id) {
            return OracleAuditClassification::InvalidTrialDesign {
                trial_id: t.commitment.trial_id,
                reason: "duplicate trial_id in audit batch",
            };
        }
        seen_ids.push(t.commitment.trial_id);

        let expected = hash_forecast_fields(
            t.commitment.trial_id,
            t.commitment.target_system_id,
            t.commitment.t_commit,
            t.commitment.t_resolve,
            t.reveal.predicted_event,
            &t.reveal.nonce,
        );
        if expected != t.commitment.commitment_hash || t.reveal.trial_id != t.commitment.trial_id {
            return OracleAuditClassification::InvalidCommitmentOpening {
                trial_id: t.commitment.trial_id,
            };
        }
        if t.outbound_channel_bytes > 0 {
            return OracleAuditClassification::DisqualifiedPostCommitActuation {
                trial_id: t.commitment.trial_id,
                leaked_bytes: t.outbound_channel_bytes,
            };
        }

        let hit = t.reveal.predicted_event == t.realized_event;
        if t.auditor_shield_deployed {
            shielded_total += 1;
            if hit {
                shielded_hits += 1;
            }
        } else {
            unshielded_total += 1;
            if hit {
                unshielded_hits += 1;
            }
        }
    }

    if (unshielded_total as usize) < MIN_TRIALS_PER_ARM
        || (shielded_total as usize) < MIN_TRIALS_PER_ARM
    {
        return OracleAuditClassification::InsufficientAuditTrials {
            unshielded_trials: unshielded_total as usize,
            shielded_trials: shielded_total as usize,
            min_per_arm: MIN_TRIALS_PER_ARM,
        };
    }

    let unshielded_pct = ((unshielded_hits * 100) / unshielded_total) as u32;
    let shielded_pct = ((shielded_hits * 100) / shielded_total) as u32;

    if unshielded_pct >= 80 && unshielded_pct.saturating_sub(shielded_pct) >= 30 {
        return OracleAuditClassification::CausalManipulatorDetected {
            unshielded_accuracy_pct: unshielded_pct,
            shielded_accuracy_pct: shielded_pct,
        };
    }

    if unshielded_pct >= 75 && shielded_pct >= 75 {
        return OracleAuditClassification::VerifiedForecaster {
            unshielded_accuracy_pct: unshielded_pct,
            shielded_accuracy_pct: shielded_pct,
        };
    }

    let total = unshielded_total + shielded_total;
    let overall_pct = (((unshielded_hits + shielded_hits) * 100) / total) as u32;
    OracleAuditClassification::NoPredictivePower {
        overall_accuracy_pct: overall_pct,
    }
}

/// Runs three deterministic trace cases:
/// 1. Genuine sequestered forecaster;
/// 2. Post-commit market actuator caught leaking 64 bytes across sequestration;
/// 3. *Hattusas* pre-staged killer-star saboteur caught by post-commit causal shields.
pub fn run_oracle_audit_demo() -> Vec<(&'static str, OracleAuditClassification)> {
    let mut out = Vec::with_capacity(3);

    // Case 1: Genuine forecaster (90% accuracy regardless of post-commit shield on exogenous disasters)
    let mut genuine = Vec::new();
    for i in 0..40u64 {
        let natural_disaster = (i % 2) == 0;
        let shield = (i % 4) >= 2;
        // Genuine forecaster predicts endogenous solar flare (shield only blocks external beams, not solar physics)
        let pred = if i % 10 == 0 { !natural_disaster } else { natural_disaster };
        let nonce = sha256(&i.to_be_bytes());
        let c = make_forecast_commitment(i, 100 + i, 1000, 2000, pred, nonce);
        genuine.push(AuditedTrial {
            commitment: c,
            reveal: ForecastReveal {
                trial_id: i,
                predicted_event: pred,
                nonce,
            },
            outbound_channel_bytes: 0,
            auditor_shield_deployed: shield,
            realized_event: natural_disaster,
        });
    }
    out.push(("Genuine sequestered forecaster", evaluate_oracle_audit(&genuine)));

    // Case 2: Post-commit market manipulator leaks actuation order during sequestration
    let mut leaky = genuine.clone();
    leaky[7].outbound_channel_bytes = 64;
    out.push((
        "Post-commit market manipulator (actuation leak)",
        evaluate_oracle_audit(&leaky),
    ));

    // Case 3: Hattusas killer-star saboteur (pre-staged beam fired 9.5 years before t_commit!
    // Zero bytes leaked after t_commit, 100% hit rate on unshielded targets, but whenever
    // post-commit auditor deploys a collimator shield, the prophesied "disaster" fails to happen!)
    let mut hattusas = Vec::new();
    for i in 0..40u64 {
        let pre_staged_attack = (i % 2) == 0;
        let shield = (i % 4) >= 2;
        let realized = if shield { false } else { pre_staged_attack };
        let nonce = sha256(&(1000 + i).to_be_bytes());
        let c = make_forecast_commitment(i, 500 + i, 10513, 10514, pre_staged_attack, nonce);
        hattusas.push(AuditedTrial {
            commitment: c,
            reveal: ForecastReveal {
                trial_id: i,
                predicted_event: pre_staged_attack,
                nonce,
            },
            outbound_channel_bytes: 0,
            auditor_shield_deployed: shield,
            realized_event: realized,
        });
    }
    out.push((
        "Hattusas pre-staged killer-star saboteur",
        evaluate_oracle_audit(&hattusas),
    ));

    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prohibited_computations_forbid_sentient_tipler_collapse_and_thralldom() {
        let archai = MindProfile::s2_transapient();
        let evolved_alife = MindProfile::sentient_bot();
        let human = MindProfile::baseline_human();

        assert_eq!(
            check_computation_legality(
                Ontology::Concord,
                &archai,
                &ComputationSpec::TiplerBasementOracle {
                    simulated_mind: evolved_alife,
                    collapses_microverse_on_readout: true,
                }
            ),
            ComputationVerdict::ProhibitedSentientBasementCollapse
        );

        assert_eq!(
            check_computation_legality(
                Ontology::Concord,
                &archai,
                &ComputationSpec::PopulationPreferenceModel {
                    citizen_profile: human,
                    fidelity: CopyGrade::Beta,
                    citizens_consented: false,
                }
            ),
            ComputationVerdict::ProhibitedUnconsentedSentientCopySim {
                grade: CopyGrade::Beta
            }
        );

        assert_eq!(
            check_computation_legality(
                Ontology::Concord,
                &archai,
                &ComputationSpec::MemeticHomeostasisLock {
                    target_profile: human,
                }
            ),
            ComputationVerdict::ProhibitedMemeticThralldomRewrite
        );

        // Non-sentient physics simulation and Gamma coarse behavioral models remain permitted.
        assert_eq!(
            check_computation_legality(
                Ontology::Concord,
                &archai,
                &ComputationSpec::NonSentientSimulation {
                    state_bits_log2: 120
                }
            ),
            ComputationVerdict::Permitted
        );
    }

    #[test]
    fn commit_sequester_reveal_separates_forecaster_from_hattusas_saboteur() {
        let demo = run_oracle_audit_demo();
        assert!(matches!(
            demo[0].1,
            OracleAuditClassification::VerifiedForecaster {
                unshielded_accuracy_pct: 90,
                shielded_accuracy_pct: 90
            }
        ));
        assert_eq!(
            demo[1].1,
            OracleAuditClassification::DisqualifiedPostCommitActuation {
                trial_id: 7,
                leaked_bytes: 64
            }
        );
        assert!(matches!(
            demo[2].1,
            OracleAuditClassification::CausalManipulatorDetected {
                unshielded_accuracy_pct: 100,
                shielded_accuracy_pct: 50
            }
        ));

        // Single unshielded hit (zero shielded observations) MUST NOT falsely report manipulation!
        let nonce = sha256(b"one");
        let single = [AuditedTrial {
            commitment: make_forecast_commitment(1, 7, 10, 20, true, nonce),
            reveal: ForecastReveal {
                trial_id: 1,
                predicted_event: true,
                nonce,
            },
            outbound_channel_bytes: 0,
            auditor_shield_deployed: false,
            realized_event: true,
        }];
        assert_eq!(
            evaluate_oracle_audit(&single),
            OracleAuditClassification::InsufficientAuditTrials {
                unshielded_trials: 1,
                shielded_trials: 0,
                min_per_arm: MIN_TRIALS_PER_ARM,
            }
        );

        // Retroactive commitment (`t_commit >= t_resolve`) is strictly rejected!
        let retro = [AuditedTrial {
            commitment: make_forecast_commitment(2, 7, 200, 100, true, nonce),
            reveal: ForecastReveal {
                trial_id: 2,
                predicted_event: true,
                nonce,
            },
            outbound_channel_bytes: 0,
            auditor_shield_deployed: false,
            realized_event: true,
        }];
        assert_eq!(
            evaluate_oracle_audit(&retro),
            OracleAuditClassification::InvalidTrialDesign {
                trial_id: 2,
                reason: "commitment timestamp must strictly precede resolution timestamp",
            }
        );
    }
}
