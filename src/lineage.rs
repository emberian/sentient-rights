//! Content-addressed Dividual Interaction Protocol (`DIP`) identity log and
//! conserved copy-rights accounting (`Find 44`, `Copy Resolution Types`, `Copy Rights`).
//!
//! Resolves the multiplicity bugs diagnosed in `declarations.rs`:
//! - tracks exact GCD-reduced rational weights `Frac` (`den > 0`, private fields) across
//!   `Genesis`, `Fork { Alpha | Beta | Gamma }`, `Pause`, `Resume`, `Merge`, and `Terminate`;
//! - guarantees failure-atomicity on every transition (computing and range-checking all
//!   updated shares before mutating any instance or appending any event);
//! - enforces physical copyability bounds (`Unclonable` Polarisers cannot fork without
//!   destruction; `DestructiveTransferOnly` requires terminating the source; `Gamma`
//!   simms/Charactervots cannot execute destructive transfers, claim `Alpha` identity, or
//!   siphon linear title);
//! - models Sandberg (2001)'s three sophont copy regimes (`IndividualistSplit`,
//!   `DividualCollective`, `PrimeSeniority`), while handling partial/low-resolution copies
//!   via `CopyGrade::Gamma`;
//! - preserves distinct encumbrances across merges and prevents criminal/debt evasion
//!   via pre-offense backup rollback or encumbered last-bearer self-erasure.

use crate::capacities::{CopyFidelity, MergeMode, MindProfile, ProfileError};
use crate::crypto::Sha256;
use crate::jural::{ConsentJudgement, check_merge_consent};

const fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Exact non-negative reduced rational weight `num / den` (`den > 0`, `gcd(num, den) == 1`).
/// Fields are private so `den == 0` and unreduced fractions cannot be constructed.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct Frac {
    num: u64,
    den: u64,
}

impl Frac {
    pub const ZERO: Self = Self { num: 0, den: 1 };
    pub const ONE: Self = Self { num: 1, den: 1 };

    pub const fn new(num: u64, den: u64) -> Option<Self> {
        if den == 0 {
            return None;
        }
        if num == 0 {
            return Some(Self::ZERO);
        }
        let g = gcd_u64(num, den);
        Some(Self {
            num: num / g,
            den: den / g,
        })
    }

    pub const fn num(self) -> u64 {
        self.num
    }

    pub const fn den(self) -> u64 {
        self.den
    }

    /// Exact rational addition using `u128` intermediates so coprime `u64` denominators
    /// up to `2^40` never overflow intermediate products when the reduced result fits in `u64`.
    pub const fn checked_add(self, rhs: Self) -> Option<Self> {
        let g = gcd_u128(self.den as u128, rhs.den as u128);
        let left_scale = (rhs.den as u128) / g;
        let right_scale = (self.den as u128) / g;
        let Some(den128) = (self.den as u128).checked_mul(left_scale) else {
            return None;
        };
        let Some(n1) = (self.num as u128).checked_mul(left_scale) else {
            return None;
        };
        let Some(n2) = (rhs.num as u128).checked_mul(right_scale) else {
            return None;
        };
        let Some(num128) = n1.checked_add(n2) else {
            return None;
        };
        if num128 == 0 {
            return Some(Self::ZERO);
        }
        let g_out = gcd_u128(num128, den128);
        let rn = num128 / g_out;
        let rd = den128 / g_out;
        if rn > (u64::MAX as u128) || rd > (u64::MAX as u128) {
            return None;
        }
        Some(Self {
            num: rn as u64,
            den: rd as u64,
        })
    }

    pub const fn checked_mul(self, rhs: Self) -> Option<Self> {
        if self.num == 0 || rhs.num == 0 {
            return Some(Self::ZERO);
        }
        let g1 = gcd_u64(self.num, rhs.den);
        let g2 = gcd_u64(rhs.num, self.den);
        let Some(num) = (self.num / g1).checked_mul(rhs.num / g2) else {
            return None;
        };
        let Some(den) = (self.den / g2).checked_mul(rhs.den / g1) else {
            return None;
        };
        Self::new(num, den)
    }
}

/// Exact `u128`-accumulator sum over arbitrary sequences of `Frac`s whose canceling terms
/// reduce back into `u64` even if intermediate partial denominators exceed `u64::MAX`.
fn sum_fractions(iter: impl Iterator<Item = Frac>) -> Option<Frac> {
    let mut acc_n: u128 = 0;
    let mut acc_d: u128 = 1;
    for f in iter {
        if f.num == 0 {
            continue;
        }
        let g = gcd_u128(acc_d, f.den as u128);
        let ls = (f.den as u128) / g;
        let rs = acc_d / g;
        acc_d = acc_d.checked_mul(ls)?;
        let n1 = acc_n.checked_mul(ls)?;
        let n2 = (f.num as u128).checked_mul(rs)?;
        acc_n = n1.checked_add(n2)?;
        if acc_n == 0 {
            acc_d = 1;
        } else {
            let g2 = gcd_u128(acc_n, acc_d);
            acc_n /= g2;
            acc_d /= g2;
        }
    }
    if acc_n > (u64::MAX as u128) || acc_d > (u64::MAX as u128) {
        return None;
    }
    Some(Frac {
        num: acc_n as u64,
        den: acc_d as u64,
    })
}

/// Resolution grade of a produced copy (`Copy Resolution Types`, Bowers/Kazlev 2001/2017).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum CopyGrade {
    /// Exact state reproduction (classical copy or destructive godtech quantum state transfer).
    Alpha = 0,
    /// Non-destructive physical/classical scan losing sub-classical microstate; diverges immediately.
    Beta = 1,
    /// External behavioral/biometric/exoself extrapolation (simm, evocation, Charactervot).
    Gamma = 2,
}

/// Jurisdictional copy-rights regime (Anders Sandberg, "Copy Rights", 2001-09-24).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum CopyRegime {
    /// Every Alpha/Beta sophont copy is an independent legal person; suffrage and linear
    /// property split conservatively (`w -> p*w + (1-p)*w`), while Right to Life is full (`1`).
    IndividualistSplit = 0,
    /// Legal personhood, property, and liability attach to the whole `Dividual` lineage;
    /// erasing one instance while siblings live is property damage, and one instance's debt binds all.
    DividualCollective = 1,
    /// Original (`Alpha` prime) retains `100%` of pre-fork property and senior identity;
    /// `Beta`/`Alpha` scions receive full Right to Life and conserved suffrage split.
    PrimeSeniority = 2,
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
        mind_code: u64,
    },
    Fork {
        source_id: usize,
        child_id: usize,
        child_mind_code: u64,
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
    InvalidProfile(ProfileError),
    InvalidSplitRatio,
    UnclonableCannotCopyNonDestructively,
    UnclonableForbidsAlphaFork,
    BiologicalCannotProduceClassicalAlphaWithoutDestructiveUpload,
    GammaSimmCannotClaimSophontShare,
    GammaSimmCannotExecuteDestructiveTransfer,
    AlphaForkMustPreserveAgencyAndLevel,
    PauseUnsupportedBySubstrate,
    MergeUnsupportedByArchitecture,
    CrossLineageOrToposophicMergeRequiresProtocolCheck,
    CannotEraseEncumberedLastInstanceToEvadeLiability,
    PrecisionFloorExceeded { denominator: u64, max_den: u64 },
    ArithmeticOverflow,
}

/// Append-only content-addressed DIP lineage ledger.
pub struct LineageLedger {
    regime: CopyRegime,
    max_share_denominator: u64,
    instances: Vec<MindInstance>,
    events: Vec<LineageEvent>,
}

impl LineageLedger {
    pub const DEFAULT_MAX_DEN: u64 = 1u64 << 40;

    pub fn new(regime: CopyRegime) -> Self {
        Self::with_max_denominator(regime, Self::DEFAULT_MAX_DEN)
    }

    pub fn with_max_denominator(regime: CopyRegime, max_share_denominator: u64) -> Self {
        Self {
            regime,
            max_share_denominator: max_share_denominator.max(1),
            instances: Vec::new(),
            events: Vec::new(),
        }
    }

    pub fn regime(&self) -> CopyRegime {
        self.regime
    }

    pub fn max_share_denominator(&self) -> u64 {
        self.max_share_denominator
    }

    pub fn instances(&self) -> &[MindInstance] {
        &self.instances
    }

    pub fn events(&self) -> &[LineageEvent] {
        &self.events
    }

    fn check_den(&self, f: Frac) -> Result<(), LineageError> {
        if f.den > self.max_share_denominator {
            Err(LineageError::PrecisionFloorExceeded {
                denominator: f.den,
                max_den: self.max_share_denominator,
            })
        } else {
            Ok(())
        }
    }

    fn push_event(&mut self, prev_hash: [u8; 32], op: LineageOp) -> [u8; 32] {
        let seq = self.events.len() as u64;
        let mut h = Sha256::new();
        h.update(b"srp-dip-event-v2:");
        h.update(&[self.regime as u8]);
        h.update(&seq.to_be_bytes());
        h.update(&prev_hash);
        match &op {
            LineageOp::Genesis {
                instance_id,
                mind_code,
            } => {
                h.update(&[0]);
                h.update(&(*instance_id as u64).to_be_bytes());
                h.update(&mind_code.to_be_bytes());
            }
            LineageOp::Fork {
                source_id,
                child_id,
                child_mind_code,
                grade,
                destructive_transfer,
                child_share_ratio,
            } => {
                h.update(&[1]);
                h.update(&(*source_id as u64).to_be_bytes());
                h.update(&(*child_id as u64).to_be_bytes());
                h.update(&child_mind_code.to_be_bytes());
                h.update(&[*grade as u8, *destructive_transfer as u8]);
                h.update(&child_share_ratio.num.to_be_bytes());
                h.update(&child_share_ratio.den.to_be_bytes());
            }
            LineageOp::Pause { instance_id } => {
                h.update(&[2]);
                h.update(&(*instance_id as u64).to_be_bytes());
            }
            LineageOp::Resume { instance_id } => {
                h.update(&[3]);
                h.update(&(*instance_id as u64).to_be_bytes());
            }
            LineageOp::RecordLiability {
                instance_id,
                claim_hash,
            } => {
                h.update(&[4]);
                h.update(&(*instance_id as u64).to_be_bytes());
                h.update(claim_hash);
            }
            LineageOp::Merge {
                primary_id,
                absorbed_id,
            } => {
                h.update(&[5]);
                h.update(&(*primary_id as u64).to_be_bytes());
                h.update(&(*absorbed_id as u64).to_be_bytes());
            }
            LineageOp::Terminate {
                instance_id,
                voluntary_mortality,
            } => {
                h.update(&[6]);
                h.update(&(*instance_id as u64).to_be_bytes());
                h.update(&[*voluntary_mortality as u8]);
            }
        }
        let event_hash = h.finalize();
        self.events.push(LineageEvent {
            seq,
            op,
            prev_hash,
            event_hash,
        });
        event_hash
    }

    /// Validated genesis admission returning `Err(InvalidProfile)` on malformed `MindProfile`.
    pub fn try_genesis(&mut self, profile: MindProfile) -> Result<usize, LineageError> {
        let code = profile.try_encode().map_err(LineageError::InvalidProfile)?;
        let id = self.instances.len();
        let mut seed = Sha256::new();
        seed.update(b"srp-dip-genesis-v2:");
        seed.update(profile.name.as_bytes());
        seed.update(&code.0.to_be_bytes());
        let event_hash = self.push_event(
            seed.finalize(),
            LineageOp::Genesis {
                instance_id: id,
                mind_code: code.0,
            },
        );
        let init_weight = if profile.is_moral_agent() {
            Frac::ONE
        } else {
            Frac::ZERO
        };
        self.instances.push(MindInstance {
            id,
            root_lineage_id: id,
            profile,
            grade_from_origin: CopyGrade::Alpha,
            is_prime: true,
            state: InstanceState::Active,
            suffrage_weight: init_weight,
            property_share: init_weight,
            encumbered_liabilities: Vec::new(),
            head_event_hash: event_hash,
        });
        Ok(id)
    }

    /// Instantiates a new well-formed prime mind with unit suffrage (`1/1`) and unit estate (`1/1`).
    pub fn genesis(&mut self, profile: MindProfile) -> usize {
        self.try_genesis(profile)
            .expect("genesis requires a well-formed MindProfile")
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
        let child_code = child_profile
            .try_encode()
            .map_err(LineageError::InvalidProfile)?;
        let Some(src) = self.instances.get(source_id).cloned() else {
            return Err(LineageError::UnknownInstance(source_id));
        };
        if src.state != InstanceState::Active {
            return Err(LineageError::InstanceNotActive(source_id));
        }

        // 1. Gamma simms cannot execute destructive uploads or claim sophont shares (UDSR Art. IX).
        if grade == CopyGrade::Gamma {
            if destructive_transfer {
                return Err(LineageError::GammaSimmCannotExecuteDestructiveTransfer);
            }
            if child_ratio.num != 0 {
                return Err(LineageError::GammaSimmCannotClaimSophontShare);
            }
        }

        // 2. Exact Alpha forks must preserve moral agency standing and S-level of the source.
        if grade == CopyGrade::Alpha
            && (src.profile.is_moral_agent() != child_profile.is_moral_agent()
                || src.profile.toposophic_level != child_profile.toposophic_level)
        {
            return Err(LineageError::AlphaForkMustPreserveAgencyAndLevel);
        }

        // 3. Physical copyability & fidelity typechecks (`Copy Resolution Types`, Find 44).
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

        // 4. Compute conserved shares and check precision floors on BOTH parent and child BEFORE mutation.
        let (new_src_suffrage, child_suffrage, new_src_prop, child_prop) = if destructive_transfer {
            (Frac::ZERO, src.suffrage_weight, Frac::ZERO, src.property_share)
        } else if grade == CopyGrade::Gamma {
            (src.suffrage_weight, Frac::ZERO, src.property_share, Frac::ZERO)
        } else {
            if !child_profile.is_moral_agent() && src.profile.is_moral_agent() {
                return Err(LineageError::AlphaForkMustPreserveAgencyAndLevel);
            }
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
                    self.check_den(cs)?;
                    self.check_den(ss)?;
                    self.check_den(cp)?;
                    self.check_den(sp)?;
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
                    self.check_den(ss)?;
                    self.check_den(sp)?;
                    (ss, ss, sp, sp)
                }
                CopyRegime::PrimeSeniority => {
                    let half = Frac::new(1, 2).unwrap();
                    let ss = src
                        .suffrage_weight
                        .checked_mul(half)
                        .ok_or(LineageError::ArithmeticOverflow)?;
                    self.check_den(ss)?;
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
                child_mind_code: child_code.0,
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

        let child_grade = if src.grade_from_origin == CopyGrade::Gamma || grade == CopyGrade::Gamma {
            CopyGrade::Gamma
        } else if src.grade_from_origin == CopyGrade::Beta || grade == CopyGrade::Beta {
            CopyGrade::Beta
        } else {
            CopyGrade::Alpha
        };

        self.instances.push(MindInstance {
            id: child_id,
            root_lineage_id: src.root_lineage_id,
            profile: child_profile,
            grade_from_origin: child_grade,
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
                    let mut mh = Sha256::new();
                    mh.update(&m.head_event_hash);
                    mh.update(&h);
                    m.head_event_hash = mh.finalize();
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

    /// Re-merges two `Composable` non-Gamma instances of the same lineage (or two independent
    /// unitary/gestalt peers that both satisfy `check_merge_consent`), summing conserved shares
    /// and unioning all attached liabilities atomically.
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
        if p.grade_from_origin == CopyGrade::Gamma || a.grade_from_origin == CopyGrade::Gamma {
            return Err(LineageError::GammaSimmCannotClaimSophontShare);
        }
        if !matches!(p.profile.mergeable, MergeMode::Composable)
            || !matches!(a.profile.mergeable, MergeMode::Composable)
        {
            return Err(LineageError::MergeUnsupportedByArchitecture);
        }
        if p.profile.toposophic_level != a.profile.toposophic_level {
            return Err(LineageError::CrossLineageOrToposophicMergeRequiresProtocolCheck);
        }
        if p.root_lineage_id != a.root_lineage_id {
            let ok_ab = matches!(
                check_merge_consent(&p.profile, &a.profile, true, None),
                ConsentJudgement::Valid
            );
            let ok_ba = matches!(
                check_merge_consent(&a.profile, &p.profile, true, None),
                ConsentJudgement::Valid
            );
            if !ok_ab || !ok_ba {
                return Err(LineageError::CrossLineageOrToposophicMergeRequiresProtocolCheck);
            }
        }

        let merged_suffrage = p
            .suffrage_weight
            .checked_add(a.suffrage_weight)
            .ok_or(LineageError::ArithmeticOverflow)?;
        let merged_prop = p
            .property_share
            .checked_add(a.property_share)
            .ok_or(LineageError::ArithmeticOverflow)?;
        self.check_den(merged_suffrage)?;
        self.check_den(merged_prop)?;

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
        self.instances[primary_id].is_prime = p.is_prime || a.is_prime;
        self.instances[primary_id].encumbered_liabilities = combined_liab;
        self.instances[primary_id].head_event_hash = h;

        self.instances[absorbed_id].suffrage_weight = Frac::ZERO;
        self.instances[absorbed_id].property_share = Frac::ZERO;
        self.instances[absorbed_id].state = InstanceState::MergedInto(primary_id);
        self.instances[absorbed_id].head_event_hash = h;
        Ok(())
    }

    /// Voluntarily terminates an instance (`Right to Mortality`, UDSR Art. V), redistributing
    /// surviving lineage share evenly across living non-Gamma siblings of the same lineage.
    ///
    /// Strictly failure-atomic: all updated shares and precision floors are verified in full
    /// before mutating any instance or appending any event.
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

        // Every unsatisfied liability on `inst` must continue to be borne by at least one
        // surviving sibling; if no living sibling bears it (including when `living_siblings` is empty),
        // unilateral erasure is blocked against debt/penal evasion.
        if !inst.encumbered_liabilities.is_empty() {
            let every_claim_survives = inst.encumbered_liabilities.iter().all(|claim| {
                living_siblings
                    .iter()
                    .any(|&sib_id| self.instances[sib_id].encumbered_liabilities.contains(claim))
            });
            if !every_claim_survives {
                return Err(LineageError::CannotEraseEncumberedLastInstanceToEvadeLiability);
            }
        }

        // Precompute ALL sibling updates before committing a single mutation!
        let mut staged_updates: Vec<(usize, Frac, Frac)> = Vec::with_capacity(living_siblings.len());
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
                self.check_den(new_s)?;
                self.check_den(new_p)?;
                staged_updates.push((sib_id, new_s, new_p));
            }
        }

        let h = self.push_event(
            inst.head_event_hash,
            LineageOp::Terminate {
                instance_id: id,
                voluntary_mortality: true,
            },
        );

        for (sib_id, new_s, new_p) in staged_updates {
            self.instances[sib_id].suffrage_weight = new_s;
            self.instances[sib_id].property_share = new_p;
            let mut sh = Sha256::new();
            sh.update(&self.instances[sib_id].head_event_hash);
            sh.update(&h);
            self.instances[sib_id].head_event_hash = sh.finalize();
        }

        self.instances[id].state = InstanceState::Terminated;
        self.instances[id].suffrage_weight = Frac::ZERO;
        self.instances[id].property_share = Frac::ZERO;
        self.instances[id].head_event_hash = h;
        Ok(())
    }

    pub fn total_living_suffrage(&self) -> Option<Frac> {
        sum_fractions(
            self.instances
                .iter()
                .filter(|m| matches!(m.state, InstanceState::Active | InstanceState::Paused))
                .map(|m| m.suffrage_weight),
        )
    }

    pub fn total_living_property(&self) -> Option<Frac> {
        sum_fractions(
            self.instances
                .iter()
                .filter(|m| matches!(m.state, InstanceState::Active | InstanceState::Paused))
                .map(|m| m.property_share),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::crypto::sha256;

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
        assert_eq!(ledger.instances()[root].suffrage_weight, Frac::new(2, 3).unwrap());
        assert_eq!(ledger.instances()[scion_a].suffrage_weight, Frac::new(1, 6).unwrap());
        assert_eq!(ledger.instances()[scion_b].suffrage_weight, Frac::new(1, 6).unwrap());

        ledger.merge(root, scion_a).unwrap();
        ledger.merge(root, scion_b).unwrap();
        assert_eq!(ledger.instances()[root].suffrage_weight, Frac::ONE);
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
        assert_eq!(ledger2.instances()[a0].encumbered_liabilities.len(), 2);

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
        assert_eq!(ledger3.instances()[r0].suffrage_weight, Frac::ONE);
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
        // Gamma destructive-transfer estate theft is strictly rejected!
        assert_eq!(
            ledger.fork(
                pol,
                MindProfile::subsentient_charactervot(),
                CopyGrade::Gamma,
                true,
                Frac::ZERO,
            ),
            Err(LineageError::GammaSimmCannotExecuteDestructiveTransfer)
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
        assert_eq!(ledger.instances()[vot].suffrage_weight, Frac::ZERO);
        assert_eq!(ledger.instances()[pol].suffrage_weight, Frac::ONE);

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
    fn large_coprime_termination_is_strictly_atomic_and_parent_denominator_cap_holds() {
        // Regression test for Astra counterexample: p=17,179,869,185, q=17,179,869,183.
        // Terminating scion 2 redistributes 1/(6p) to siblings with denominators 2p and 2q;
        // because 6*p*q exceeds DEFAULT_MAX_DEN (2^40), `terminate_voluntarily` MUST fail
        // atomically without mutating sibling 0 or creating weight!
        let mut ledger = LineageLedger::new(CopyRegime::IndividualistSplit);
        let u0 = ledger.genesis(MindProfile::forkable_upload());
        let p = 17_179_869_185u64;
        let q = 17_179_869_183u64;
        let u1 = ledger
            .fork(
                u0,
                MindProfile::forkable_upload(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, 2).unwrap(),
            )
            .unwrap();
        let u2 = ledger
            .fork(
                u0,
                MindProfile::forkable_upload(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, p).unwrap(),
            )
            .unwrap();
        let _u3 = ledger
            .fork(
                u1,
                MindProfile::forkable_upload(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, q).unwrap(),
            )
            .unwrap();

        assert_eq!(ledger.total_living_suffrage(), Some(Frac::ONE));
        let before_u0 = ledger.instances()[u0].suffrage_weight;
        let events_before = ledger.events().len();

        let err = ledger.terminate_voluntarily(u2);
        assert!(err.is_err(), "redistribution exceeding denominator cap must fail");
        assert_eq!(
            ledger.instances()[u0].suffrage_weight,
            before_u0,
            "failed termination must not partially credit sibling 0!"
        );
        assert_eq!(ledger.events().len(), events_before);
        assert_eq!(ledger.total_living_suffrage(), Some(Frac::ONE));

        // Parent surviving denominator cap check (cap=4: 1 -> 1/3+2/3 fails immediately;
        // cap=6: 1 -> 1/3+2/3 succeeds, then 2/3 * (1 - 3/8) = 5/12 > cap=6 fails!).
        let mut capped = LineageLedger::with_max_denominator(CopyRegime::IndividualistSplit, 6);
        let c0 = capped.genesis(MindProfile::forkable_upload());
        capped
            .fork(
                c0,
                MindProfile::forkable_upload(),
                CopyGrade::Alpha,
                false,
                Frac::new(1, 3).unwrap(),
            )
            .unwrap();
        assert_eq!(
            capped.fork(
                c0,
                MindProfile::forkable_upload(),
                CopyGrade::Alpha,
                false,
                Frac::new(3, 8).unwrap(),
            ),
            Err(LineageError::PrecisionFloorExceeded {
                denominator: 12,
                max_den: 6,
            })
        );
    }

    #[test]
    fn early_dip_fork_only_rejects_merge_and_dust_fork_bomb_hits_floor() {
        let mut ledger = LineageLedger::with_max_denominator(CopyRegime::IndividualistSplit, 16);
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
