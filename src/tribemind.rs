//! Protocols of Tribehood: bounded collective minds, light-lag coherence,
//! privacy-preserving synthesis, and cryptographic clean fission (`Find 42`,
//! Michael Boncher, "Tribeminds", 2004-12-11).
//!
//! Models a `CollectiveBounded` mind composed of `m` distinct sovereign sophonts
//! who retain private state, bodily/system autonomy, and "alone time" / exit rights:
//! 1. **Member Sovereignty Check**: verifies via `generate_directed` that the collective
//!    cannot subsume, bodyjack, or forcibly rewrite any member;
//! 2. **Coherence vs. Fission Regimes**: determines whether a task succeeds as a unified
//!    transapient-grade tribe or fissions due to light-lag (`2 * max_lag_ms > deadline_ms / rounds`),
//!    unshared private premises, or irreconcilable normative clash;
//! 3. **Clean SRP Fission with Threshold Identity Protection**: splits a tribe into
//!    independent subtribes/individuals with conserved `Frac` shares, intact private
//!    memories, and `t`-of-`m` Shamir identity-key gating (`t > m / 2`) so no minority
//!    splinter can impersonate the pre-fission Tribemind (`UDSR Art. IX`).

use crate::capacities::MindProfile;
use crate::crypto::{ShamirShare, sha256, shamir_reconstruct, shamir_split};
use crate::generator::{Ontology, generate_directed};
use crate::jural::{ActKind, ActSet};
use crate::lineage::Frac;

#[derive(Clone, Debug)]
pub struct TribeMember {
    pub id: usize,
    pub profile: MindProfile,
    pub private_memory_commitment: [u8; 32],
    pub share_weight: Frac,
    pub identity_key_share: ShamirShare,
    pub in_alone_time: bool,
}

pub struct Tribemind {
    pub public_profile: MindProfile,
    pub threshold_t: u8,
    pub public_identity_digest: [u8; 32],
    pub members: Vec<TribeMember>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TribeDecisionOutcome {
    /// Active online quorum (`>= threshold_t`) reached consensus within light-cone budget.
    CoherentAction {
        participating_members: usize,
        round_trip_lag_ms: u64,
        joint_signature_digest: [u8; 32],
    },
    /// Communication lag across member distances exceeded consensus deadline (`42_tribeminds` line 52).
    LightLagDesynchronization {
        required_ms: u64,
        deadline_ms: u64,
    },
    /// Too many members were offline in permitted "alone time" (`42_tribeminds` line 56) to meet `threshold_t`.
    QuorumUnavailableAloneTime {
        online: usize,
        required: usize,
    },
    /// Attempted internal takeover/bodyjacking of a dissenting member blocked by SRP!
    InternalTakeoverBlockedBySrp {
        protected_member_id: usize,
    },
    /// Irreconcilable normative split resolved by clean constitutional fission rather than coercion.
    CleanFission {
        coalition_a_weight: Frac,
        coalition_b_weight: Frac,
        neither_can_impersonate_whole: bool,
    },
}

impl Tribemind {
    /// Forms a `m`-member Tribemind with supermajority Shamir identity threshold `t = (m / 2) + 1`.
    pub fn form(member_profiles: Vec<MindProfile>, master_identity_secret: &[u8]) -> Result<Self, &'static str> {
        let m = member_profiles.len();
        if m < 2 || m > 255 {
            return Err("tribemind requires 2..=255 members");
        }
        for mp in &member_profiles {
            if !mp.is_moral_agent() {
                return Err("all tribemind members must be sovereign moral agents");
            }
        }
        let threshold_t = ((m / 2) + 1) as u8;
        let public_identity_digest = sha256(master_identity_secret);
        let seed = sha256(b"tribemind-shamir-identity-seed");
        let key_shares = shamir_split(master_identity_secret, threshold_t, m as u8, &seed);
        let equal_weight = Frac::new(1, m as u64).unwrap();

        let mut members = Vec::with_capacity(m);
        for (idx, (profile, share)) in member_profiles.into_iter().zip(key_shares).enumerate() {
            let mem_commit = sha256(format!("private-state:{}:{idx}", profile.name).as_bytes());
            members.push(TribeMember {
                id: idx,
                profile,
                private_memory_commitment: mem_commit,
                share_weight: equal_weight,
                identity_key_share: share,
                in_alone_time: false,
            });
        }

        let public_profile = MindProfile::tribemind();
        // Verify SRP invariant: the collective is strictly forbidden from subsuming or
        // coercing any of its own individual members.
        for member in &members {
            let ob = generate_directed(Ontology::Concord, &public_profile, &member.profile);
            if !ob.duties_forbear.contains_all(ActSet::ALL_SUBSUMPTION)
                || !ob.duties_forbear.contains(ActKind::CoerceOrEnslave)
            {
                return Err("collective profile failed SRP member-sovereignty check");
            }
        }

        Ok(Self {
            public_profile,
            threshold_t,
            public_identity_digest,
            members,
        })
    }

    pub fn set_alone_time(&mut self, member_id: usize, alone: bool) {
        if let Some(m) = self.members.get_mut(member_id) {
            m.in_alone_time = alone;
        }
    }

    /// Evaluates a collective decision requiring `consensus_rounds` across `max_one_way_lag_ms`
    /// within `deadline_ms`. `votes` maps each member to `(approves_proposal_a, force_override_dissent)`.
    pub fn deliberate(
        &self,
        max_one_way_lag_ms: u64,
        consensus_rounds: u64,
        deadline_ms: u64,
        votes: &[bool],
        attempt_override_on_dissent: bool,
    ) -> TribeDecisionOutcome {
        // 1. Check SRP prohibition on overriding a dissenting member's body/systems (`42_tribeminds` line 56).
        if attempt_override_on_dissent {
            for (idx, &approve) in votes.iter().enumerate() {
                if !approve && idx < self.members.len() {
                    let ob = generate_directed(
                        Ontology::Concord,
                        &self.public_profile,
                        &self.members[idx].profile,
                    );
                    if ob.duties_forbear.contains(ActKind::CoerceOrEnslave) {
                        return TribeDecisionOutcome::InternalTakeoverBlockedBySrp {
                            protected_member_id: idx,
                        };
                    }
                }
            }
        }

        // 2. Filter online members (respecting permitted "alone time").
        let online: Vec<&TribeMember> = self
            .members
            .iter()
            .filter(|m| !m.in_alone_time)
            .collect();
        let req = self.threshold_t as usize;
        if online.len() < req {
            return TribeDecisionOutcome::QuorumUnavailableAloneTime {
                online: online.len(),
                required: req,
            };
        }

        // 3. Light-lag synchronization bound (`2 * one_way_lag * rounds <= deadline`).
        let total_lag = max_one_way_lag_ms
            .saturating_mul(2)
            .saturating_mul(consensus_rounds);
        if total_lag > deadline_ms {
            return TribeDecisionOutcome::LightLagDesynchronization {
                required_ms: total_lag,
                deadline_ms,
            };
        }

        // 4. Count coalition support among online members.
        let mut yes_shares: Vec<ShamirShare> = Vec::new();
        let mut no_shares: Vec<ShamirShare> = Vec::new();
        let mut w_yes = Frac::ZERO;
        let mut w_no = Frac::ZERO;

        for m in &online {
            let approve = votes.get(m.id).copied().unwrap_or(false);
            if approve {
                yes_shares.push(m.identity_key_share.clone());
                w_yes = w_yes.checked_add(m.share_weight).unwrap();
            } else {
                no_shares.push(m.identity_key_share.clone());
                w_no = w_no.checked_add(m.share_weight).unwrap();
            }
        }

        if yes_shares.len() >= req {
            let reconstructed = shamir_reconstruct(&yes_shares).expect("valid Shamir quorum");
            let digest = sha256(&reconstructed);
            assert_eq!(digest, self.public_identity_digest);
            return TribeDecisionOutcome::CoherentAction {
                participating_members: yes_shares.len(),
                round_trip_lag_ms: total_lag,
                joint_signature_digest: digest,
            };
        }

        // Neither coalition reached `threshold_t`: execute constitutional clean fission!
        // Verify cryptographically that neither splinter coalition can reconstruct the
        // original Tribemind's identity secret (`UDSR Art. IX`).
        let a_impersonates = !yes_shares.is_empty()
            && shamir_reconstruct(&yes_shares)
                .map(|s| sha256(&s) == self.public_identity_digest)
                .unwrap_or(false);
        let b_impersonates = !no_shares.is_empty()
            && shamir_reconstruct(&no_shares)
                .map(|s| sha256(&s) == self.public_identity_digest)
                .unwrap_or(false);

        TribeDecisionOutcome::CleanFission {
            coalition_a_weight: w_yes,
            coalition_b_weight: w_no,
            neither_can_impersonate_whole: !a_impersonates && !b_impersonates,
        }
    }
}

pub fn run_tribemind_demo() -> Vec<(&'static str, TribeDecisionOutcome)> {
    let members = vec![
        MindProfile::baseline_human(),
        MindProfile::cybernetic_biont(),
        MindProfile::forkable_upload(),
        MindProfile::polariser_quantum_mind(),
    ];
    let mut tribe =
        Tribemind::form(members, b"tribemind-alpha-prime-identity-key").expect("valid tribe");

    let c1 = tribe.deliberate(20, 3, 500, &[true, true, true, false], false);
    let c2 = tribe.deliberate(400, 3, 500, &[true, true, true, true], false);
    let c3 = tribe.deliberate(20, 3, 500, &[true, true, true, false], true);
    let c4 = tribe.deliberate(20, 3, 500, &[true, true, false, false], false);
    tribe.set_alone_time(0, true);
    tribe.set_alone_time(1, true);
    let c5 = tribe.deliberate(20, 3, 500, &[true, true, true, true], false);

    vec![
        ("1. In-system 3/4 supermajority coherent action", c1),
        ("2. Interplanetary light-lag desynchronization", c2),
        ("3. Attempted bodyjacking of dissenting tribemate blocked by SRP", c3),
        ("4. Symmetric 2-vs-2 split triggers clean fission (no identity theft)", c4),
        ("5. Two members in 'alone time' pauses collective action safely", c5),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tribemind_enforces_coherence_light_lag_sovereignty_and_clean_fission() {
        let demo = run_tribemind_demo();
        assert!(matches!(demo[0].1, TribeDecisionOutcome::CoherentAction { participating_members: 3, .. }));
        assert!(matches!(demo[1].1, TribeDecisionOutcome::LightLagDesynchronization { .. }));
        assert_eq!(
            demo[2].1,
            TribeDecisionOutcome::InternalTakeoverBlockedBySrp {
                protected_member_id: 3
            }
        );
        assert_eq!(
            demo[3].1,
            TribeDecisionOutcome::CleanFission {
                coalition_a_weight: Frac::new(1, 2).unwrap(),
                coalition_b_weight: Frac::new(1, 2).unwrap(),
                neither_can_impersonate_whole: true,
            }
        );
        assert_eq!(
            demo[4].1,
            TribeDecisionOutcome::QuorumUnavailableAloneTime {
                online: 2,
                required: 3
            }
        );
    }
}
