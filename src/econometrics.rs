//! Light-cone contract calculus, Krugman relativistic trade wedges, and DIP-lineage
//! interstellar settlement (`Find 52`, Anders Sandberg & Håkan Andersson,
//! "Interstellar Econometrics", 2004-02-02; Paul Krugman, "The Theory of Interstellar
//! Trade", 1978/2010).
//!
//! Connects Krugman's two baseline theorems to Sandberg's three live failure modes:
//! 1. **Krugman Common-Frame Price Wedge**: across separation $d$ light-years (transit
//!    time $N \ge d$ years in the common planetary frame) at planetary real interest
//!    rate $r > 0$, zero-arbitrage goods prices satisfy $p_{\text{dest}} / p_{\text{orig}} = (1 + r)^{2N}$
//!    even for relativistic cargo whose shipboard proper time is $\tau \ll N$;
//! 2. **Causal-Arrival Quote & Margin Semantics**: every quote carries `(origin_system, emit_year, distance_ly)`;
//!    any contract requiring round-trip margin calls faster than $2 \cdot d_{\text{ly}}$ is
//!    rejected as **CausallyUninhabited** inside the relativistic light cone;
//! 3. **Counterparty Metamorphosis & Memberless Foundations**: settles long-horizon claims
//!    against `LineageLedger` (`Frac` split shares across forks, merges, and mortality) and
//!    charter-locked sterile Foundations (`is_selfless_and_sterile`).

use crate::capacities::MindProfile;
use crate::lineage::{Frac, InstanceState, LineageLedger};

/// Evaluates Krugman (1978/2010) Theorem 1: equilibrium goods-price ratio
/// `(1 + planetary_rate)^(2 * one_way_planetary_years)` evaluated strictly in the
/// common planetary inertial frame (independent of ship Lorentz factor `gamma`!).
pub fn krugman_roundtrip_price_wedge(planetary_rate: f64, one_way_planetary_years: f64) -> f64 {
    assert!(planetary_rate >= -0.99 && one_way_planetary_years >= 0.0);
    (1.0 + planetary_rate).powf(2.0 * one_way_planetary_years)
}

/// Candidate interstellar financial / property instrument evaluated across `distance_ly`.
#[derive(Clone, Debug, PartialEq)]
pub enum InterstellarInstrument {
    /// Traditional continuous-variation-margin futures contract requiring settlement/margin
    /// response within `margin_call_window_years`.
    ContinuousMarginFuture {
        distance_ly: f64,
        margin_call_window_years: f64,
    },
    /// Unbacked off-system ownership deed over fixed planetary capital exposed to local
    /// political/memetic expropriation hazard `annual_expropriation_hazard` without local enforcement.
    UnescrowedOffSystemDeed {
        distance_ly: f64,
        annual_expropriation_hazard: f64,
        gross_yield_rate: f64,
    },
    /// Self-enforcing cryptographic/wormhole-escrowed cargo tranche priced at Krugman's
    /// frame-invariant `2N` compound factor and indexed to a `LineageLedger` root lineage!
    EscrowedLineageTranche {
        distance_ly: f64,
        transit_years: f64,
        planetary_rate: f64,
        creditor_root_lineage_id: usize,
    },
    /// Memberless charter-governed Foundation (`52_interstellar_econ` line 78) holding
    /// in-system steward assets under an SRP-audited sterile charter mind.
    CharteredFoundationCustody {
        steward_profile: MindProfile,
        charter_horizon_years: u64,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum InstrumentViability {
    /// Instrument survives light-cone lag, regime turnover, and counterparty metamorphosis.
    Survives {
        equilibrium_wedge: f64,
        surviving_claimants: Vec<(usize, Frac)>,
    },
    /// Cannot exist physically: margin/arbitrage loop violates $2 d / c$ causal round-trip bound!
    CausallyUninhabited {
        required_window_years: f64,
        min_light_cone_roundtrip_years: f64,
    },
    /// Collapses economically: cumulative expropriation/memetic-drift loss over one causal
    /// reaction cycle `2 * distance_ly` wipes out unescrowed off-system yield (`Sandberg 2004`).
    UnenforceableAcrossLightCone {
        roundtrip_survival_prob: f64,
        net_expected_return: f64,
    },
    /// Counterparty lineage went completely extinct during transit without Foundation escheat.
    CounterpartyLineageExtinct { root_lineage_id: usize },
    /// Foundation steward has `self_preservation` or `self_replication` drives that induce
    /// centuries-scale institutional self-dealing drift (`Inniss 2008` / `Sandberg 2004`).
    FoundationCharterDriftRisk,
}

/// Evaluates whether `instrument` can exist across relativistic light-lag and `ledger` evolution.
pub fn evaluate_interstellar_instrument(
    instrument: &InterstellarInstrument,
    ledger: &LineageLedger,
) -> InstrumentViability {
    match instrument {
        InterstellarInstrument::ContinuousMarginFuture {
            distance_ly,
            margin_call_window_years,
        } => {
            let min_rt = 2.0 * distance_ly;
            if *margin_call_window_years < min_rt {
                InstrumentViability::CausallyUninhabited {
                    required_window_years: *margin_call_window_years,
                    min_light_cone_roundtrip_years: min_rt,
                }
            } else {
                InstrumentViability::Survives {
                    equilibrium_wedge: 1.0,
                    surviving_claimants: Vec::new(),
                }
            }
        }
        InterstellarInstrument::UnescrowedOffSystemDeed {
            distance_ly,
            annual_expropriation_hazard,
            gross_yield_rate,
        } => {
            // An off-system owner cannot even learn of a local seizure and respond in less than `2 * d` years!
            let reaction_years = (2.0 * distance_ly).max(1.0);
            let survival_prob = (-annual_expropriation_hazard * reaction_years).exp();
            let gross = (1.0 + gross_yield_rate).powf(reaction_years);
            let net_expected = survival_prob * gross - 1.0;
            if net_expected <= 0.0 {
                InstrumentViability::UnenforceableAcrossLightCone {
                    roundtrip_survival_prob: survival_prob,
                    net_expected_return: net_expected,
                }
            } else {
                InstrumentViability::Survives {
                    equilibrium_wedge: gross,
                    surviving_claimants: Vec::new(),
                }
            }
        }
        InterstellarInstrument::EscrowedLineageTranche {
            distance_ly,
            transit_years,
            planetary_rate,
            creditor_root_lineage_id,
        } => {
            if *transit_years < *distance_ly {
                return InstrumentViability::CausallyUninhabited {
                    required_window_years: *transit_years,
                    min_light_cone_roundtrip_years: *distance_ly,
                };
            }
            let claimants: Vec<(usize, Frac)> = ledger
                .instances()
                .iter()
                .filter(|m| {
                    m.root_lineage_id == *creditor_root_lineage_id
                        && matches!(m.state, InstanceState::Active | InstanceState::Paused)
                        && m.property_share.num() > 0
                })
                .map(|m| (m.id, m.property_share))
                .collect();
            if claimants.is_empty() {
                return InstrumentViability::CounterpartyLineageExtinct {
                    root_lineage_id: *creditor_root_lineage_id,
                };
            }
            InstrumentViability::Survives {
                equilibrium_wedge: krugman_roundtrip_price_wedge(*planetary_rate, *transit_years),
                surviving_claimants: claimants,
            }
        }
        InterstellarInstrument::CharteredFoundationCustody {
            steward_profile,
            ..
        } => {
            if !steward_profile.is_selfless_and_sterile() {
                InstrumentViability::FoundationCharterDriftRisk
            } else {
                InstrumentViability::Survives {
                    equilibrium_wedge: 1.0,
                    surviving_claimants: Vec::new(),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lineage::{CopyGrade, CopyRegime};

    #[test]
    fn light_cone_eliminates_margin_futures_and_settles_escrowed_tranches_across_forks() {
        let mut ledger = LineageLedger::new(CopyRegime::IndividualistSplit);
        let trader = ledger.genesis(MindProfile::forkable_upload());
        // During a 25-year relativistic voyage, the creditor forks into two scions (1/3 and 2/3)!
        let scion = ledger
            .fork(
                trader,
                MindProfile::forkable_upload(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, 3).unwrap(),
            )
            .unwrap();

        // 1. Sub-light-cone continuous-margin future (1-year margin window across 20 ly -> 40 yr cone) cannot exist!
        let bad_future = InterstellarInstrument::ContinuousMarginFuture {
            distance_ly: 20.0,
            margin_call_window_years: 1.0,
        };
        assert!(matches!(
            evaluate_interstellar_instrument(&bad_future, &ledger),
            InstrumentViability::CausallyUninhabited { .. }
        ));

        // 2. Unescrowed off-system deed across 30 ly (60 yr reaction lag) with 5%/yr political upheaval collapses!
        let deed = InterstellarInstrument::UnescrowedOffSystemDeed {
            distance_ly: 30.0,
            annual_expropriation_hazard: 0.05,
            gross_yield_rate: 0.03,
        };
        assert!(matches!(
            evaluate_interstellar_instrument(&deed, &ledger),
            InstrumentViability::UnenforceableAcrossLightCone { .. }
        ));

        // 3. Escrowed Krugman cargo tranche settles cleanly across the forked lineage (`2/3` + `1/3` = `1`)!
        let tranche = InterstellarInstrument::EscrowedLineageTranche {
            distance_ly: 20.0,
            transit_years: 25.0,
            planetary_rate: 0.02,
            creditor_root_lineage_id: trader,
        };
        match evaluate_interstellar_instrument(&tranche, &ledger) {
            InstrumentViability::Survives {
                equilibrium_wedge,
                surviving_claimants,
            } => {
                // (1.02)^(2 * 25) = (1.02)^50
                assert!((equilibrium_wedge - 1.02f64.powf(50.0)).abs() < 1e-10);
                assert_eq!(
                    surviving_claimants,
                    vec![
                        (trader, Frac::new(2, 3).unwrap()),
                        (scion, Frac::new(1, 3).unwrap()),
                    ]
                );
            }
            other => panic!("unexpected viability: {other:?}"),
        }

        // 4. Memberless Foundation custody requires a selfless & sterile SRP steward!
        assert_eq!(
            evaluate_interstellar_instrument(
                &InterstellarInstrument::CharteredFoundationCustody {
                    steward_profile: MindProfile::rogue_srp_instance(),
                    charter_horizon_years: 500,
                },
                &ledger
            ),
            InstrumentViability::FoundationCharterDriftRisk
        );
        assert!(matches!(
            evaluate_interstellar_instrument(
                &InterstellarInstrument::CharteredFoundationCustody {
                    steward_profile: MindProfile::authentic_srp_instance(),
                    charter_horizon_years: 500,
                },
                &ledger
            ),
            InstrumentViability::Survives { .. }
        ));
    }
}
