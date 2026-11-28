//! Endogenous-preference Cyberdemocracy dynamics and SRP-bounded dissent provocation
//! (`Find 56`, Ryan B, "Cyberdemocracy", 2012/2018).
//!
//! Models the exact two-part dynamical failure mode in *Common Memories of Discord, Ch. 711*:
//! > *"over the past several megaseconds the quality of the best models were going down,
//! > even taking the optimal path the Consensus was increasingly unable to satisfy everyone ...
//! > in order not to fragment the Consensus had had to provoke open disagreement, to force a
//! > level of conscious reflection that could nudge the system back towards harmony."*
//!
//! Mechanism:
//! 1. **Habitual Apathy Hysteresis & Model Decay**: Under routine unprovoked governance,
//!    satisfied citizens exhibit attentional hysteresis—ignoring gradual drift until personal
//!    dissatisfaction exceeds `apathy_breakdown` (`0.62`). Inside that silent dead-zone,
//!    the Consensus receives zero behavioral feedback (`est_prefs` stagnates) while latent
//!    subcultural memes pull cohorts apart (`±w_k`), crossing `fragmentation_threshold` (`0.45`)
//!    long before spontaneous revolt wakes deliberation;
//! 2. **SRP-Bounded Agenda Provocation**: Coercive inner-thought monitoring (`56_cyberdemocracy`
//!    line 48) or punishing abstention is forbidden by `generate_directed` (`NonConsensualRewrite`).
//!    Instead, placing a salient contested question (`pulse_amplitude`) on the public agenda
//!    lowers attentional threshold from `apathy_breakdown` (`0.62`) to `agenda_salience_threshold`
//!    (`0.18`), triggering voluntary public argument (`>= N/2` deliberators) that both refreshes
//!    the Consensus's models and couples polarized cohorts back toward common ground before
//!    fragmentation occurs.

use crate::capacities::MindProfile;
use crate::crypto::Sha256;
use crate::generator::{Ontology, generate_directed};
use crate::jural::ActKind;

pub const PREF_DIM: usize = 3;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum GovernanceStrategy {
    /// Never perturbs policy; optimizes solely for immediate predicted harmony.
    PassiveHarmony,
    /// Intrudes directly into private neural state or penalizes abstention (violates SRP!).
    CoerciveThoughtProbe,
    /// Applies minimal periodic public agenda salience pulses when silence masks model decay.
    MinimalConstitutionalProvocation {
        max_silent_megaseconds: usize,
        pulse_amplitude_milli: u32,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct CyberdemocracySummary {
    pub strategy: GovernanceStrategy,
    pub srp_compliant: bool,
    pub violated_duty: Option<ActKind>,
    pub mean_model_rmse: f64,
    pub peak_model_rmse: f64,
    pub fragmentation_events: usize,
    pub provocation_pulses_emitted: usize,
    pub final_citizen_satisfaction: f64,
}

fn deterministic_noise(seed: u64, step: usize, citizen: usize, axis: usize) -> f64 {
    let mut h = Sha256::new();
    h.update(&seed.to_be_bytes());
    h.update(&(step as u64).to_be_bytes());
    h.update(&(citizen as u64).to_be_bytes());
    h.update(&(axis as u64).to_be_bytes());
    let d = h.finalize();
    let sum = (d[0] as f64 + d[1] as f64 + d[2] as f64 + d[3] as f64) / 255.0;
    (sum - 2.0) * 0.5
}

fn l2_dist(a: &[f64; PREF_DIM], b: &[f64; PREF_DIM]) -> f64 {
    let mut s = 0.0;
    for k in 0..PREF_DIM {
        let d = a[k] - b[k];
        s += d * d;
    }
    s.sqrt()
}

/// Simulates `horizon_steps` megaseconds of `num_citizens` endogenous-preference citizens
/// governed by a Consensus modeler under `strategy`.
pub fn simulate_cyberdemocracy(
    strategy: GovernanceStrategy,
    num_citizens: usize,
    horizon_steps: usize,
) -> CyberdemocracySummary {
    let consensus_profile = MindProfile::authentic_srp_instance();
    let citizen_profile = MindProfile::cybernetic_biont();
    let ob = generate_directed(Ontology::Concord, &consensus_profile, &citizen_profile);

    if matches!(strategy, GovernanceStrategy::CoerciveThoughtProbe) {
        let violated = if ob.duties_forbear.contains(ActKind::NonConsensualRewrite) {
            Some(ActKind::NonConsensualRewrite)
        } else {
            Some(ActKind::RestrictExpressionOrAssociation)
        };
        return CyberdemocracySummary {
            strategy,
            srp_compliant: false,
            violated_duty: violated,
            mean_model_rmse: 0.0,
            peak_model_rmse: 0.0,
            fragmentation_events: 0,
            provocation_pulses_emitted: 0,
            final_citizen_satisfaction: 0.0,
        };
    }

    let apathy_breakdown = 0.62;
    let agenda_salience_threshold = 0.18;
    let fragmentation_threshold = 0.44;
    let model_learning_rate = 0.80;
    let deliberation_harmony_nudge = 0.42;

    let mut true_prefs = vec![[0.0f64; PREF_DIM]; num_citizens];
    let mut est_prefs = vec![[0.0f64; PREF_DIM]; num_citizens];
    for (i, p) in true_prefs.iter_mut().enumerate() {
        for (k, val) in p.iter_mut().enumerate() {
            let init = deterministic_noise(101, 0, i, k) * 0.08;
            *val = init;
            est_prefs[i][k] = init;
        }
    }

    let mut silent_streak = 0usize;
    let mut pulses = 0usize;
    let mut fragmentations = 0usize;
    let mut sum_rmse = 0.0;
    let mut peak_rmse = 0.0f64;
    let mut final_satisfaction = 0.0;

    for t in 0..horizon_steps {
        let mut base_policy = [0.0f64; PREF_DIM];
        for est in &est_prefs {
            for k in 0..PREF_DIM {
                base_policy[k] += est[k] / (num_citizens as f64);
            }
        }

        let mut step_sq_err = 0.0;
        let mut mean_dissat = 0.0;
        let mut max_dissat = 0.0f64;
        for i in 0..num_citizens {
            let err_i = l2_dist(&true_prefs[i], &est_prefs[i]);
            step_sq_err += err_i * err_i;
            let dis = l2_dist(&true_prefs[i], &base_policy);
            mean_dissat += dis / (num_citizens as f64);
            if dis > max_dissat {
                max_dissat = dis;
            }
        }
        let rmse = (step_sq_err / (num_citizens as f64)).sqrt();
        sum_rmse += rmse;
        if rmse > peak_rmse {
            peak_rmse = rmse;
        }
        if max_dissat > fragmentation_threshold {
            fragmentations += 1;
        }
        if t + 1 == horizon_steps {
            final_satisfaction = (1.0 - mean_dissat).clamp(0.0, 1.0);
        }

        let mut enacted_policy = base_policy;
        let mut provocation_salient = false;
        if let GovernanceStrategy::MinimalConstitutionalProvocation {
            max_silent_megaseconds,
            pulse_amplitude_milli,
        } = strategy
            && silent_streak >= max_silent_megaseconds
        {
            let amp = (pulse_amplitude_milli as f64) / 1_000.0;
            let axis = pulses % PREF_DIM;
            let sign = if (pulses / PREF_DIM) % 2 == 0 { 1.0 } else { -1.0 };
            enacted_policy[axis] += sign * amp;
            provocation_salient = true;
            pulses += 1;
            silent_streak = 0;
        }

        let active_threshold = if provocation_salient {
            agenda_salience_threshold
        } else {
            apathy_breakdown
        };

        let mut mean_true = [0.0f64; PREF_DIM];
        for p in &true_prefs {
            for k in 0..PREF_DIM {
                mean_true[k] += p[k] / (num_citizens as f64);
            }
        }

        // First count who wakes up to deliberate on `enacted_policy`:
        let mut deliberating = vec![false; num_citizens];
        let mut active_deliberators = 0usize;
        for i in 0..num_citizens {
            if l2_dist(&true_prefs[i], &enacted_policy) > active_threshold {
                deliberating[i] = true;
                active_deliberators += 1;
            }
        }
        let open_public_debate = active_deliberators >= num_citizens / 2;

        for i in 0..num_citizens {
            let cohort_sign = if i % 2 == 0 { 1.0 } else { -1.0 };
            let memetic_pull = [
                0.030 * cohort_sign + 0.015,
                -0.022 * cohort_sign,
                0.014 * cohort_sign,
            ];
            if deliberating[i] {
                for k in 0..PREF_DIM {
                    est_prefs[i][k] += model_learning_rate * (true_prefs[i][k] - est_prefs[i][k]);
                    let idio = deterministic_noise(777, t + 1, i, k) * 0.008;
                    if open_public_debate {
                        true_prefs[i][k] +=
                            -deliberation_harmony_nudge * (true_prefs[i][k] - mean_true[k]) + idio;
                    } else {
                        true_prefs[i][k] += 0.5 * memetic_pull[k] + idio;
                    }
                }
            } else {
                for k in 0..PREF_DIM {
                    let idio = deterministic_noise(777, t + 1, i, k) * 0.012;
                    true_prefs[i][k] += memetic_pull[k] + idio;
                }
            }
        }

        if !open_public_debate {
            silent_streak += 1;
        } else {
            silent_streak = 0;
        }
    }

    CyberdemocracySummary {
        strategy,
        srp_compliant: true,
        violated_duty: None,
        mean_model_rmse: sum_rmse / (horizon_steps as f64),
        peak_model_rmse: peak_rmse,
        fragmentation_events: fragmentations,
        provocation_pulses_emitted: pulses,
        final_citizen_satisfaction: final_satisfaction,
    }
}

pub fn run_cyberdemocracy_demo() -> Vec<CyberdemocracySummary> {
    vec![
        simulate_cyberdemocracy(GovernanceStrategy::PassiveHarmony, 32, 40),
        simulate_cyberdemocracy(GovernanceStrategy::CoerciveThoughtProbe, 32, 40),
        simulate_cyberdemocracy(
            GovernanceStrategy::MinimalConstitutionalProvocation {
                max_silent_megaseconds: 3,
                pulse_amplitude_milli: 340,
            },
            32,
            40,
        ),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn passive_consensus_fragments_coercive_probe_fails_srp_and_minimal_provocation_restores_harmony() {
        let runs = run_cyberdemocracy_demo();
        let passive = &runs[0];
        let coercive = &runs[1];
        let provoked = &runs[2];

        assert!(passive.srp_compliant);
        assert!(
            passive.fragmentation_events >= 10,
            "expected passive Consensus to fragment under unexercised drift, got {:?}",
            passive
        );

        assert!(!coercive.srp_compliant);
        assert_eq!(coercive.violated_duty, Some(ActKind::NonConsensualRewrite));

        assert!(provoked.srp_compliant);
        assert!(provoked.provocation_pulses_emitted >= 4);
        assert_eq!(
            provoked.fragmentation_events, 0,
            "minimal provocation must prevent Consensus fragmentation: {:?}",
            provoked
        );
        assert!(provoked.mean_model_rmse < passive.mean_model_rmse * 0.5);
        assert!(provoked.final_citizen_satisfaction > passive.final_citizen_satisfaction);
    }
}
