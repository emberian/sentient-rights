//! Content-addressed Dividual Interaction Protocol (`DIP`) identity log and
//! conserved copy-rights accounting (`Find 44`, `Copy Resolution Types`, `Copy Rights`).
//!
//! Resolves the multiplicity bugs diagnosed in `declarations.rs`:
//! - tracks exact GCD-reduced rational weights `Frac(num, den)` across `Genesis`,
//!   `Fork { Alpha | Beta | Gamma }`, `Pause`, `Resume`, `Merge`, and `Terminate`;
//! - enforces physical copyability bounds (`Unclonable` Polarisers cannot fork without
//!   destruction; `DestructiveTransferOnly` requires terminating the source; `Gamma`
//!   simms/Charactervots cannot claim `Alpha` identity or siphon linear title);
//! - supports all four Sandberg (2001) `CopyRegime`s (`IndividualistSplit`,
//!   `DividualCollective`, `PrimeSeniority`, plus `Gamma` `PartialAgency`);
//! - preserves distinct encumbrances across merges and prevents criminal/debt evasion
//!   via pre-offense backup rollback.

use crate::capacities::{CopyFidelity, MergeMode, MindProfile};
use crate::crypto::{Sha256, sha256};

/// Exact non-negative rational weight `num / den` (`den > 0`, `gcd(num, den) == 1`).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Frac {
    pub num: u64,
    pub den: u64,
}

const fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl Frac {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    pub fn new(num: u64, den: u64) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if num == 0 {
            return Some(Self::ZERO);
        }
        let g = gcd(num, den);
        Some(Self {
            num: num / g,
            den: den / g,
        })
    }

    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        let g = gcd(self.den, rhs.den);
        let left_scale = rhs.den / g;
        let right_scale = self.den / g;
        let den = self.den.checked_mul(left_scale)?;
        let n1 = self.num.checked_mul(left_scale)?;
        let n2 = rhs.num.checked_mul(right_scale)?;
        Self::new(n1.checked_add(n2)?, den)
    }

    pub fn checked_mul(self, rhs: Self) -> Option<Self> {
        if self.num == 0 || rhs.num == 0 {
            return Some(Self::ZERO);
        }
        let g1 = gcd(self.num, rhs.den);
        let g2 = gcd(rhs.num, self.den);
        let num = (self.num / g1).checked_mul(rhs.num / g2)?;
        let den = (self.den / g2).checked_mul(rhs.den / g1)?;
        Self::new(num, den)
    }
}

/// Resolution grade of a produced copy (`Copy Resolution Types`, Bowers/Kazlev 2001/2017).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CopyGrade {
    /// Exact state reproduction (classical copy or destructive godtech quantum state transfer).
    Alpha,
    /// Non-destructive physical/classical scan losing sub-classical microstate; diverges immediately.
    Beta,
    /// External behavioral/biometric/exoself extrapolation (simm, evocation, Charactervot).
    Gamma,
}

/// Jurisdictional copy-rights regime (Anders Sandberg, "Copy Rights", 2001-09-24).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum CopyRegime {
    /// Every Alpha/Beta sophont copy is an independent legal person; suffrage and linear
    /// property split conservatively (`w -> p*w + (1-p)*w`), while Right to Life is full (`1`).
    IndividualistSplit,
    /// Legal personhood, property, and liability attach to the whole `Dividual` lineage;
    /// erasing one instance while siblings live is property damage, and one instance's debt binds all.
    DividualCollective,
    /// Original (`Alpha` prime) retains `100%` of pre-fork property and senior identity;
    /// `Beta`/`Alpha` scions receive full Right to Life (`non_deletion = true`) and conserved suffrage split.
    PrimeSeniority,
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum InstanceState {
    Active,
    Paused,
    MergedInto(usize),
    Terminated,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MindInstance {
    pub id: usize,
    pub root_lineage_id: usize,
    pub profile: MindProfile,
    pub grade_from_origin: CopyGrade,
    pub is_prime: bool,
    pub state: InstanceState,
    pub suffrage_weight: Frac,
    pub property_share: Frac,
    /// Deduplicated penal or civil liability tags inherited across forks and unioned across merges.
    pub encumbered_liabilities: Vec<[u8; 32]>,
    pub head_event_hash: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LineageOp {
    Genesis {
        instance_id: usize,
    },
    Fork {
        source_id: usize,
        child_id: usize,
        grade: CopyGrade,
        destructive_transfer: bool,
        child_share_ratio: Frac,
    },
    Pause {
        instance_id: usize,
    },
    Resume {
        instance_id: usize,
    },
    RecordLiability {
        instance_id: usize,
        claim_hash: [u8; 32],
    },
    Merge {
        primary_id: usize,
        absorbed_id: usize,
    },
    Terminate {
        instance_id: usize,
        voluntary_mortality: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineageEvent {
    pub seq: u64,
    pub op: LineageOp,
    pub prev_hash: [u8; 32],
    pub event_hash: [u8; 32],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LineageError {
    UnknownInstance(usize),
    InstanceNotActive(usize),
    InstanceNotPaused(usize),
    InvalidSplitRatio,
    UnclonableCannotCopyNonDestructively,
    UnclonableForbidsAlphaFork,
    BiologicalCannotProduceClassicalAlphaWithoutDestructiveUpload,
    GammaSimmCannotClaimSophontShare,
    PauseUnsupportedBySubstrate,
    MergeUnsupportedByArchitecture,
    CrossLineageOrToposophicMergeRequiresProtocolCheck,
    CannotEraseEncumberedLastInstanceToEvadeLiability,
    PrecisionFloorExceeded { denominator: u64, max_den: u64 },
    ArithmeticOverflow,
}

/// Append-only content-addressed DIP lineage ledger.
pub struct LineageLedger {
    pub regime: CopyRegime,
    /// Maximum allowed suffrage/share denominator (`2^40` default) preventing adversarial
    /// `2^-64` dust fork-bombs (`DESIGN.md` Failure Mode 4).
    pub max_share_denominator: u64,
    pub instances: Vec<MindInstance>,
    pub events: Vec<LineageEvent>,
}

impl LineageLedger {
    pub const DEFAULT_MAX_DEN: u64 = 1u64 << 40;

    pub fn new(regime: CopyRegime) -> Self {
        Self {
            regime,
            max_share_denominator: Self::DEFAULT_MAX_DEN,
            instances: Vec::new(),
            events: Vec::new(),
        }
    }

    fn push_event(&mut self, prev_hash: [u8; 32], op: LineageOp) -> [u8; 32] {
        let seq = self.events.len() as u64;
        let mut h = Sha256::new();
        h.update(&seq.to_be_bytes());
        h.update(&prev_hash);
        h.update(format!("{op:?}").as_bytes());
        let event_hash = h.finalize();
        self.events.push(LineageEvent {
            seq,
            op,
            prev_hash,
            event_hash,
        });
        event_hash
    }

    /// Instantiates a new prime mind with unit suffrage (`1/1`) and unit estate (`1/1`).
    pub fn genesis(&mut self, profile: MindProfile) -> usize {
        let id = self.instances.len();
        let seed_hash = sha256(profile.name.as_bytes());
        let event_hash = self.push_event(seed_hash, LineageOp::Genesis { instance_id: id });
        self.instances.push(MindInstance {
            id,
            root_lineage_id: id,
            profile,
            grade_from_origin: CopyGrade::Alpha,
            is_prime: true,
            state: InstanceState::Active,
            suffrage_weight: if profile.is_moral_agent() {
                Frac::ONE
            } else {
                Frac::ZERO
            },
            property_share: if profile.is_moral_agent() {
                Frac::ONE
            } else {
                Frac::ZERO
            },
            encumbered_liabilities: Vec::new(),
            head_event_hash: event_hash,
        });
        id
    }

    /// Forks or extrapolates `child_profile` from `source_id` at resolution `grade`.
    pub fn fork(
        &mut self,
        source_id: usize,
        child_profile: MindProfile,
        grade: CopyGrade,
        destructive_transfer: bool,
        child_ratio: Frac,
    ) -> Result<usize, LineageError> {
        let Some(src) = self.instances.get(source_id).cloned() else {
            return Err(LineageError::UnknownInstance(source_id));
        };
        if src.state != InstanceState::Active {
            return Err(LineageError::InstanceNotActive(source_id));
        }

        // 1. Physical copyability & fidelity typechecks (`Copy Resolution Types`, Find 44).
        match (src.profile.copyability, grade, destructive_transfer) {
            (CopyFidelity::Unclonable, CopyGrade::Alpha | CopyGrade::Beta, false) => {
                return Err(LineageError::UnclonableCannotCopyNonDestructively);
            }
            (CopyFidelity::Unclonable, CopyGrade::Beta, true) => {
                return Err(LineageError::UnclonableForbidsAlphaFork);
            }
            (CopyFidelity::DestructiveTransferOnly, CopyGrade::Alpha | CopyGrade::Beta, false) => {
                return Err(LineageError::UnclonableCannotCopyNonDestructively);
            }
            (_, CopyGrade::Alpha, false)
                if !matches!(src.profile.copyability, CopyFidelity::AlphaClassical) =>
            {
                return Err(
                    LineageError::BiologicalCannotProduceClassicalAlphaWithoutDestructiveUpload,
                );
            }
            _ => {}
        }

        // 2. Gamma copies (simms / Charactervots) cannot claim sophont share or Alpha identity (UDSR Art. IX).
        if grade == CopyGrade::Gamma && child_ratio.num != 0 {
            return Err(LineageError::GammaSimmCannotClaimSophontShare);
        }

        // 3. Compute conserved suffrage & property shares under the active `CopyRegime`.
        let (new_src_suffrage, child_suffrage, new_src_prop, child_prop) = if destructive_transfer {
            (Frac::ZERO, src.suffrage_weight, Frac::ZERO, src.property_share)
        } else if grade == CopyGrade::Gamma {
            (src.suffrage_weight, Frac::ZERO, src.property_share, Frac::ZERO)
        } else {
            match self.regime {
                CopyRegime::IndividualistSplit => {
                    if child_ratio.num == 0 || child_ratio.num >= child_ratio.den {
                        return Err(LineageError::InvalidSplitRatio);
                    }
                    let rem_ratio =
                        Frac::new(child_ratio.den - child_ratio.num, child_ratio.den).unwrap();
                    let cs = src
                        .suffrage_weight
                        .checked_mul(child_ratio)
                        .ok_or(LineageError::ArithmeticOverflow)?;
                    let ss = src
                        .suffrage_weight
                        .checked_mul(rem_ratio)
                        .ok_or(LineageError::ArithmeticOverflow)?;
                    let cp = src
                        .property_share
                        .checked_mul(child_ratio)
                        .ok_or(LineageError::ArithmeticOverflow)?;
                    let sp = src
                        .property_share
                        .checked_mul(rem_ratio)
                        .ok_or(LineageError::ArithmeticOverflow)?;
                    if cs.den > self.max_share_denominator || cp.den > self.max_share_denominator {
                        return Err(LineageError::PrecisionFloorExceeded {
                            denominator: cs.den.max(cp.den),
                            max_den: self.max_share_denominator,
                        });
                    }
                    (ss, cs, sp, cp)
                }
                CopyRegime::DividualCollective => {
                    let half = Frac::new(1, 2).unwrap();
                    let ss = src
                        .suffrage_weight
                        .checked_mul(half)
                        .ok_or(LineageError::ArithmeticOverflow)?;
                    let sp = src
                        .property_share
                        .checked_mul(half)
                        .ok_or(LineageError::ArithmeticOverflow)?;
                    if ss.den > self.max_share_denominator || sp.den > self.max_share_denominator {
                        return Err(LineageError::PrecisionFloorExceeded {
                            denominator: ss.den.max(sp.den),
                            max_den: self.max_share_denominator,
                        });
                    }
                    (ss, ss, sp, sp)
                }
                CopyRegime::PrimeSeniority => {
                    let half = Frac::new(1, 2).unwrap();
                    let ss = src
                        .suffrage_weight
                        .checked_mul(half)
                        .ok_or(LineageError::ArithmeticOverflow)?;
                    if ss.den > self.max_share_denominator {
                        return Err(LineageError::PrecisionFloorExceeded {
                            denominator: ss.den,
                            max_den: self.max_share_denominator,
                        });
                    }
                    (ss, ss, src.property_share, Frac::ZERO)
                }
            }
        };

        let child_id = self.instances.len();
        let ev_hash = self.push_event(
            src.head_event_hash,
            LineageOp::Fork {
                source_id,
                child_id,
                grade,
                destructive_transfer,
                child_share_ratio: child_ratio,
            },
        );

        let src_mut = &mut self.instances[source_id];
        src_mut.suffrage_weight = new_src_suffrage;
        src_mut.property_share = new_src_prop;
        src_mut.head_event_hash = ev_hash;
        if destructive_transfer {
            src_mut.state = InstanceState::Terminated;
        }

        self.instances.push(MindInstance {
            id: child_id,
            root_lineage_id: src.root_lineage_id,
            profile: child_profile,
            grade_from_origin: grade,
            is_prime: destructive_transfer && src.is_prime && grade == CopyGrade::Alpha,
            state: InstanceState::Active,
            suffrage_weight: child_suffrage,
            property_share: child_prop,
            encumbered_liabilities: src.encumbered_liabilities.clone(),
            head_event_hash: ev_hash,
        });

        Ok(child_id)
    }

    pub fn pause(&mut self, id: usize) -> Result<(), LineageError> {
        let Some(inst) = self.instances.get(id).cloned() else {
            return Err(LineageError::UnknownInstance(id));
        };
        if inst.state != InstanceState::Active {
            return Err(LineageError::InstanceNotActive(id));
        }
        if !inst.profile.pausable {
            return Err(LineageError::PauseUnsupportedBySubstrate);
        }
        let h = self.push_event(inst.head_event_hash, LineageOp::Pause { instance_id: id });
        self.instances[id].state = InstanceState::Paused;
        self.instances[id].head_event_hash = h;
        Ok(())
    }

    pub fn resume(&mut self, id: usize) -> Result<(), LineageError> {
        let Some(inst) = self.instances.get(id).cloned() else {
            return Err(LineageError::UnknownInstance(id));
        };
        if inst.state != InstanceState::Paused {
            return Err(LineageError::InstanceNotPaused(id));
        }
        let h = self.push_event(inst.head_event_hash, LineageOp::Resume { instance_id: id });
        self.instances[id].state = InstanceState::Active;
        self.instances[id].head_event_hash = h;
        Ok(())
    }

    /// Attaches a legal/penal liability encumbrance to `id` (and under `DividualCollective`,
    /// to all living sibling instances of the same dividual, per Sandberg 2001).
    pub fn record_liability(&mut self, id: usize, claim_hash: [u8; 32]) -> Result<(), LineageError> {
        let Some(inst) = self.instances.get(id).cloned() else {
            return Err(LineageError::UnknownInstance(id));
        };
        if inst.state != InstanceState::Active {
            return Err(LineageError::InstanceNotActive(id));
        }
        let h = self.push_event(
            inst.head_event_hash,
            LineageOp::RecordLiability {
                instance_id: id,
                claim_hash,
            },
        );
        if self.regime == CopyRegime::DividualCollective {
            let root = inst.root_lineage_id;
            for m in &mut self.instances {
                if m.root_lineage_id == root
                    && matches!(m.state, InstanceState::Active | InstanceState::Paused)
                {
                    if !m.encumbered_liabilities.contains(&claim_hash) {
                        m.encumbered_liabilities.push(claim_hash);
                    }
                    m.head_event_hash = h;
                }
            }
        } else {
            if !self.instances[id].encumbered_liabilities.contains(&claim_hash) {
                self.instances[id].encumbered_liabilities.push(claim_hash);
            }
            self.instances[id].head_event_hash = h;
        }
        Ok(())
    }

    /// Re-merges two `Composable` instances at equal `S`-level, summing conserved shares
    /// and unioning all attached liabilities.
    pub fn merge(&mut self, primary_id: usize, absorbed_id: usize) -> Result<(), LineageError> {
        if primary_id == absorbed_id {
            return Err(LineageError::MergeUnsupportedByArchitecture);
        }
        let Some(p) = self.instances.get(primary_id).cloned() else {
            return Err(LineageError::UnknownInstance(primary_id));
        };
        let Some(a) = self.instances.get(absorbed_id).cloned() else {
            return Err(LineageError::UnknownInstance(absorbed_id));
        };
        if p.state != InstanceState::Active {
            return Err(LineageError::InstanceNotActive(primary_id));
        }
        if a.state != InstanceState::Active {
            return Err(LineageError::InstanceNotActive(absorbed_id));
        }
        if !matches!(p.profile.mergeable, MergeMode::Composable)
            || !matches!(a.profile.mergeable, MergeMode::Composable)
        {
            return Err(LineageError::MergeUnsupportedByArchitecture);
        }
        if p.profile.toposophic_level != a.profile.toposophic_level {
            return Err(LineageError::CrossLineageOrToposophicMergeRequiresProtocolCheck);
        }

        let merged_suffrage = p
            .suffrage_weight
            .checked_add(a.suffrage_weight)
            .ok_or(LineageError::ArithmeticOverflow)?;
        let merged_prop = p
            .property_share
            .checked_add(a.property_share)
            .ok_or(LineageError::ArithmeticOverflow)?;

        let mut mix = Sha256::new();
        mix.update(&p.head_event_hash);
        mix.update(&a.head_event_hash);
        let h = self.push_event(
            mix.finalize(),
            LineageOp::Merge {
                primary_id,
                absorbed_id,
            },
        );

        let mut combined_liab = p.encumbered_liabilities;
        for cl in a.encumbered_liabilities {
            if !combined_liab.contains(&cl) {
                combined_liab.push(cl);
            }
        }
        self.instances[primary_id].suffrage_weight = merged_suffrage;
        self.instances[primary_id].property_share = merged_prop;
        self.instances[primary_id].encumbered_liabilities = combined_liab;
        self.instances[primary_id].head_event_hash = h;

        self.instances[absorbed_id].suffrage_weight = Frac::ZERO;
        self.instances[absorbed_id].property_share = Frac::ZERO;
        self.instances[absorbed_id].state = InstanceState::MergedInto(primary_id);
        self.instances[absorbed_id].head_event_hash = h;
        Ok(())
    }

    /// Voluntarily terminates an instance (`Right to Mortality`, UDSR Art. V), redistributing
    /// surviving lineage share evenly across surviving living siblings of the same lineage
    /// while blocking debt/crime evasion if an unencumbered sibling attempts to survive free of liability.
    pub fn terminate_voluntarily(&mut self, id: usize) -> Result<(), LineageError> {
        let Some(inst) = self.instances.get(id).cloned() else {
            return Err(LineageError::UnknownInstance(id));
        };
        if inst.state != InstanceState::Active {
            return Err(LineageError::InstanceNotActive(id));
        }

        let living_siblings: Vec<usize> = self
            .instances
            .iter()
            .filter(|m| {
                m.id != id
                    && m.root_lineage_id == inst.root_lineage_id
                    && matches!(m.state, InstanceState::Active | InstanceState::Paused)
                    && m.grade_from_origin != CopyGrade::Gamma
            })
            .map(|m| m.id)
            .collect();

        if !inst.encumbered_liabilities.is_empty() {
            let unencumbered_sibling_exists = living_siblings.iter().any(|&sib_id| {
                inst.encumbered_liabilities
                    .iter()
                    .any(|l| !self.instances[sib_id].encumbered_liabilities.contains(l))
            });
            if unencumbered_sibling_exists {
                return Err(LineageError::CannotEraseEncumberedLastInstanceToEvadeLiability);
            }
        }

        if !living_siblings.is_empty() {
            let n = living_siblings.len() as u64;
            let share_part = Frac::new(1, n).unwrap();
            let add_suff = inst
                .suffrage_weight
                .checked_mul(share_part)
                .ok_or(LineageError::ArithmeticOverflow)?;
            let add_prop = inst
                .property_share
                .checked_mul(share_part)
                .ok_or(LineageError::ArithmeticOverflow)?;
            for &sib_id in &living_siblings {
                let new_s = self.instances[sib_id]
                    .suffrage_weight
                    .checked_add(add_suff)
                    .ok_or(LineageError::ArithmeticOverflow)?;
                let new_p = self.instances[sib_id]
                    .property_share
                    .checked_add(add_prop)
                    .ok_or(LineageError::ArithmeticOverflow)?;
                self.instances[sib_id].suffrage_weight = new_s;
                self.instances[sib_id].property_share = new_p;
            }
        }

        let h = self.push_event(
            inst.head_event_hash,
            LineageOp::Terminate {
                instance_id: id,
                voluntary_mortality: true,
            },
        );
        self.instances[id].state = InstanceState::Terminated;
        self.instances[id].suffrage_weight = Frac::ZERO;
        self.instances[id].property_share = Frac::ZERO;
        self.instances[id].head_event_hash = h;
        Ok(())
    }

    pub fn total_living_suffrage(&self) -> Option<Frac> {
        let mut sum = Frac::ZERO;
        for m in &self.instances {
            if matches!(m.state, InstanceState::Active | InstanceState::Paused) {
                sum = sum.checked_add(m.suffrage_weight)?;
            }
        }
        Some(sum)
    }

    pub fn total_living_property(&self) -> Option<Frac> {
        let mut sum = Frac::ZERO;
        for m in &self.instances {
            if matches!(m.state, InstanceState::Active | InstanceState::Paused) {
                sum = sum.checked_add(m.property_share)?;
            }
        }
        Some(sum)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn alpha_fork_merge_and_voluntary_termination_conserve_shares_and_liabilities() {
        let mut ledger = LineageLedger::new(CopyRegime::IndividualistSplit);
        let root = ledger.genesis(MindProfile::forkable_upload());
        assert_eq!(ledger.total_living_suffrage(), Some(Frac::ONE));

        let scion_a = ledger
            .fork(
                root,
                MindProfile::forkable_upload(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, 3).unwrap(),
            )
            .unwrap();
        let scion_b = ledger
            .fork(
                scion_a,
                MindProfile::forkable_upload(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, 2).unwrap(),
            )
            .unwrap();

        assert_eq!(ledger.total_living_suffrage(), Some(Frac::ONE));
        assert_eq!(ledger.total_living_property(), Some(Frac::ONE));
        assert_eq!(ledger.instances[root].suffrage_weight, Frac::new(2, 3).unwrap());
        assert_eq!(ledger.instances[scion_a].suffrage_weight, Frac::new(1, 6).unwrap());
        assert_eq!(ledger.instances[scion_b].suffrage_weight, Frac::new(1, 6).unwrap());

        ledger.merge(root, scion_a).unwrap();
        ledger.merge(root, scion_b).unwrap();
        assert_eq!(ledger.instances[root].suffrage_weight, Frac::ONE);
        assert_eq!(ledger.total_living_suffrage(), Some(Frac::ONE));

        // Distinct liabilities on two forks both survive merge!
        let mut ledger2 = LineageLedger::new(CopyRegime::IndividualistSplit);
        let a0 = ledger2.genesis(MindProfile::forkable_upload());
        let a1 = ledger2
            .fork(
                a0,
                MindProfile::forkable_upload(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, 2).unwrap(),
            )
            .unwrap();
        ledger2.record_liability(a0, sha256(b"claim-alpha")).unwrap();
        ledger2.record_liability(a1, sha256(b"claim-beta")).unwrap();
        ledger2.merge(a0, a1).unwrap();
        assert_eq!(ledger2.instances[a0].encumbered_liabilities.len(), 2);

        // Voluntary termination of an unencumbered task-fork returns its share to living siblings!
        let mut ledger3 = LineageLedger::new(CopyRegime::IndividualistSplit);
        let r0 = ledger3.genesis(MindProfile::forkable_upload());
        let task_fork = ledger3
            .fork(
                r0,
                MindProfile::forkable_upload(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, 4).unwrap(),
            )
            .unwrap();
        ledger3.terminate_voluntarily(task_fork).unwrap();
        assert_eq!(ledger3.instances[r0].suffrage_weight, Frac::ONE);
        assert_eq!(ledger3.total_living_suffrage(), Some(Frac::ONE));
    }

    #[test]
    fn unclonable_polariser_gamma_simm_and_rollback_evasion_are_enforced() {
        let mut ledger = LineageLedger::new(CopyRegime::IndividualistSplit);
        let pol = ledger.genesis(MindProfile::polariser_quantum_mind());

        assert_eq!(
            ledger.fork(
                pol,
                MindProfile::polariser_quantum_mind(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, 2).unwrap(),
            ),
            Err(LineageError::UnclonableCannotCopyNonDestructively)
        );

        assert_eq!(
            ledger.fork(
                pol,
                MindProfile::subsentient_charactervot(),
                CopyGrade::Gamma,
                false,
                Frac::new(1, 4).unwrap(),
            ),
            Err(LineageError::GammaSimmCannotClaimSophontShare)
        );
        let vot = ledger
            .fork(
                pol,
                MindProfile::subsentient_charactervot(),
                CopyGrade::Gamma,
                false,
                Frac::ZERO,
            )
            .unwrap();
        assert_eq!(ledger.instances[vot].suffrage_weight, Frac::ZERO);
        assert_eq!(ledger.instances[pol].suffrage_weight, Frac::ONE);

        let u0 = ledger.genesis(MindProfile::forkable_upload());
        let _clean_checkpoint = ledger
            .fork(
                u0,
                MindProfile::forkable_upload(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, 2).unwrap(),
            )
            .unwrap();
        ledger
            .record_liability(u0, sha256(b"bank-heist-tort-claim"))
            .unwrap();
        assert_eq!(
            ledger.terminate_voluntarily(u0),
            Err(LineageError::CannotEraseEncumberedLastInstanceToEvadeLiability)
        );
    }

    #[test]
    fn early_dip_fork_only_rejects_merge_and_dust_fork_bomb_hits_floor() {
        let mut ledger = LineageLedger::new(CopyRegime::IndividualistSplit);
        ledger.max_share_denominator = 16;
        let dip0 = ledger.genesis(MindProfile::early_dip_dividual());
        let dip1 = ledger
            .fork(
                dip0,
                MindProfile::early_dip_dividual(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, 2).unwrap(),
            )
            .unwrap();
        assert_eq!(
            ledger.merge(dip0, dip1),
            Err(LineageError::MergeUnsupportedByArchitecture)
        );

        let mut cur = dip1;
        for _ in 0..3 {
            cur = ledger
                .fork(
                    cur,
                    MindProfile::early_dip_dividual(),
                    CopyGrade::Alpha,
                    false,
                    Frac::new(1, 2).unwrap(),
                )
                .unwrap();
        }
        assert_eq!(
            ledger.fork(
                cur,
                MindProfile::early_dip_dividual(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, 2).unwrap(),
            ),
            Err(LineageError::PrecisionFloorExceeded {
                denominator: 32,
                max_den: 16,
            })
        );
    }
}
