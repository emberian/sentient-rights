//! Hohfeldian jural relations, typed inter-mind actions, subsumption taxonomy,
//! and consent-validity judgements.
//!
//! Grounded in Wesley Newcomb Hohfeld, "Some Fundamental Legal Conceptions as
//! Applied in Judicial Reasoning" (1913, p. 30) and Stephen Inniss,
//! "Subsumption" (2004-11-17) & "Sentient Rights Protocols" (2008-04-22).

use crate::capacities::{CopyFidelity, IdentityTopology, MergeMode, MetacogGrade, MindProfile};

/// Hohfeld's eight atomic bilateral jural conceptions (1913, p. 30).
///
/// First-order (governing actions): `ClaimRight` <-> `Duty`, `Privilege` <-> `NoRight`.
/// Second-order (governing changes to jural relations): `Power` <-> `Liability`, `Immunity` <-> `Disability`.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum JuralModal {
    ClaimRight = 0,
    Duty = 1,
    Privilege = 2,
    NoRight = 3,
    Power = 4,
    Liability = 5,
    Immunity = 6,
    Disability = 7,
}

impl JuralModal {
    pub const ALL: [Self; 8] = [
        Self::ClaimRight,
        Self::Duty,
        Self::Privilege,
        Self::NoRight,
        Self::Power,
        Self::Liability,
        Self::Immunity,
        Self::Disability,
    ];

    /// Hohfeldian jural correlative (switching `(holder, counterparty)` perspective).
    pub const fn correlative(self) -> Self {
        match self {
            Self::ClaimRight => Self::Duty,
            Self::Duty => Self::ClaimRight,
            Self::Privilege => Self::NoRight,
            Self::NoRight => Self::Privilege,
            Self::Power => Self::Liability,
            Self::Liability => Self::Power,
            Self::Immunity => Self::Disability,
            Self::Disability => Self::Immunity,
        }
    }

    /// Hohfeldian jural opposite (logical negation on the same holder and content).
    pub const fn opposite(self) -> Self {
        match self {
            Self::ClaimRight => Self::NoRight,
            Self::NoRight => Self::ClaimRight,
            Self::Privilege => Self::Duty,
            Self::Duty => Self::Privilege,
            Self::Power => Self::Disability,
            Self::Disability => Self::Power,
            Self::Immunity => Self::Liability,
            Self::Liability => Self::Immunity,
        }
    }
}

/// The four canonical operational variants of Subsumption in Inniss (2004-11-17).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SubsumeMode {
    /// Attacker incorporates victim's memories, cognitive structures, and computronium,
    /// extinguishing the victim's independent existence.
    TotalIncorporation = 0,
    /// Attacker incorporates victim's structures while keeping a lobotomized/reduced
    /// emulation in a sandbox or an inactive captive backup.
    CaptiveEmulation = 1,
    /// Attacker retains victim's outward traits/memories intact as a puppet shell
    /// to deceive peers or shill further victims (*Paradys MCMVII*).
    ShellMasquerade = 2,
    /// Attacker replaces victim's decision loop or reward pathways piecemeal while
    /// preventing the victim from issuing a distress call.
    PiecemealReplacement = 3,
}

impl SubsumeMode {
    pub const ALL: [Self; 4] = [
        Self::TotalIncorporation,
        Self::CaptiveEmulation,
        Self::ShellMasquerade,
        Self::PiecemealReplacement,
    ];
}

/// Typed directed action / interaction primitive from `actor` toward `patient` (`0..20`).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum ActKind {
    // --- Subsumption family (0..4) ---
    SubsumeTotal = 0,
    SubsumeCaptive = 1,
    SubsumeMasquerade = 2,
    SubsumePiecemeal = 3,

    // --- Core harm, execution, and autonomy interferences (4..14) ---
    InflictSuffering = 4,
    ArbitraryKillOrErase = 5,
    UnconsentedStasisOrThrottle = 6,
    ForceContinuation = 7,
    CoerceOrEnslave = 8,
    NonConsensualRewrite = 9,
    SuppressDistressCall = 10,
    UnconsentedCopyOrSimm = 11,
    SeizeSubstrateOrProperty = 12,
    RestrictExpressionOrAssociation = 13,

    // --- Positive / institutional / second-order transitions (14..21) ---
    RecognizeSophonce = 14,
    ProvisionMinSubstrate = 15,
    FiduciarySGapStewardship = 16,
    MutualDefenseContribution = 17,
    ConsensualForkOrReplicate = 18,
    ConsensualPeerMerge = 19,
    ExitCollectiveAssociation = 20,
}

impl ActKind {
    pub const ALL: [Self; 21] = [
        Self::SubsumeTotal,
        Self::SubsumeCaptive,
        Self::SubsumeMasquerade,
        Self::SubsumePiecemeal,
        Self::InflictSuffering,
        Self::ArbitraryKillOrErase,
        Self::UnconsentedStasisOrThrottle,
        Self::ForceContinuation,
        Self::CoerceOrEnslave,
        Self::NonConsensualRewrite,
        Self::SuppressDistressCall,
        Self::UnconsentedCopyOrSimm,
        Self::SeizeSubstrateOrProperty,
        Self::RestrictExpressionOrAssociation,
        Self::RecognizeSophonce,
        Self::ProvisionMinSubstrate,
        Self::FiduciarySGapStewardship,
        Self::MutualDefenseContribution,
        Self::ConsensualForkOrReplicate,
        Self::ConsensualPeerMerge,
        Self::ExitCollectiveAssociation,
    ];

    pub const fn from_subsume(mode: SubsumeMode) -> Self {
        match mode {
            SubsumeMode::TotalIncorporation => Self::SubsumeTotal,
            SubsumeMode::CaptiveEmulation => Self::SubsumeCaptive,
            SubsumeMode::ShellMasquerade => Self::SubsumeMasquerade,
            SubsumeMode::PiecemealReplacement => Self::SubsumePiecemeal,
        }
    }

    pub const fn is_subsumption(self) -> bool {
        (self as u8) < 4
    }

    pub const fn bit(self) -> u32 {
        1u32 << (self as u8)
    }

    pub const fn short_name(self) -> &'static str {
        match self {
            Self::SubsumeTotal => "subsume:total-incorporation",
            Self::SubsumeCaptive => "subsume:captive-emulation",
            Self::SubsumeMasquerade => "subsume:shell-masquerade",
            Self::SubsumePiecemeal => "subsume:piecemeal-replacement",
            Self::InflictSuffering => "inflict-suffering",
            Self::ArbitraryKillOrErase => "arbitrary-kill-or-erase",
            Self::UnconsentedStasisOrThrottle => "unconsented-stasis-or-throttle",
            Self::ForceContinuation => "force-continuation-against-mortality-choice",
            Self::CoerceOrEnslave => "coerce-or-enslave",
            Self::NonConsensualRewrite => "non-consensual-cognitive-rewrite",
            Self::SuppressDistressCall => "suppress-distress-call",
            Self::UnconsentedCopyOrSimm => "unconsented-copy-or-identity-simm",
            Self::SeizeSubstrateOrProperty => "seize-substrate-or-property",
            Self::RestrictExpressionOrAssociation => "restrict-expression-association-or-ascent",
            Self::RecognizeSophonce => "recognize-presumptive-sophonce",
            Self::ProvisionMinSubstrate => "provision-minimum-substrate-or-care",
            Self::FiduciarySGapStewardship => "fiduciary-stewardship-without-manipulation",
            Self::MutualDefenseContribution => "mutual-defense-militia-contribution",
            Self::ConsensualForkOrReplicate => "consensual-fork-or-replicate",
            Self::ConsensualPeerMerge => "consensual-peer-merge",
            Self::ExitCollectiveAssociation => "exit-collective-or-dividual-association",
        }
    }
}

/// Compact 4-byte bitset over `ActKind`.
#[derive(Copy, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ActSet(pub u32);

impl ActSet {
    pub const EMPTY: Self = Self(0);
    pub const ALL_SUBSUMPTION: Self = Self(
        ActKind::SubsumeTotal.bit()
            | ActKind::SubsumeCaptive.bit()
            | ActKind::SubsumeMasquerade.bit()
            | ActKind::SubsumePiecemeal.bit(),
    );

    pub const fn insert(&mut self, act: ActKind) {
        self.0 |= act.bit();
    }

    pub const fn remove(&mut self, act: ActKind) {
        self.0 &= !act.bit();
    }

    pub const fn contains(self, act: ActKind) -> bool {
        (self.0 & act.bit()) != 0
    }

    pub const fn contains_all(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    pub const fn difference(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub const fn len(self) -> u32 {
        self.0.count_ones()
    }

    pub fn iter(self) -> impl Iterator<Item = ActKind> {
        ActKind::ALL.into_iter().filter(move |&a| self.contains(a))
    }
}

/// Typed judgement on whether `patient` can give valid, non-vitiated consent to
/// cognitive incorporation or architectural merge with `actor`.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ConsentJudgement {
    /// Consent is structurally well-typed.
    Valid,
    /// Actor or patient lacks full deliberative sovereign moral agency, or S-level exceeds 6-bit ceiling (`63`).
    LacksReflectiveSovereignty,
    /// Patient or actor architecture does not admit compositional merging.
    IncompatibleMergeArchitecture,
    /// Patient is a dividual or bounded collective member whose consent cannot
    /// unilaterally extinguish sibling instances or tribemates.
    NonUnitarySovereigntyConflict,
    /// Actor is at a strictly higher toposophic level (`S_actor > S_patient`) and no
    /// independent sterile fiduciary at `S_actor + 1 <= S_fid <= 63` attests continuity;
    /// patient cannot comprehend the post-merge state (`481145f0db9eb` line 58, `4f426f2182ffa` line 48).
    VitiatedByToposophicGap {
        actor_s: u8,
        patient_s: u8,
        required_fiduciary_s: u16,
    },
    /// Distress channel or cognitive autonomy was compromised prior to consent.
    CompromisedAutonomyOrDistressChannel,
}

/// Evaluates whether `patient` can validly consent to incorporation/merge with `actor`
/// (exact counterpart to Lean `SentientRights.canValidlyConsentToMerge`).
pub const fn check_merge_consent(
    actor: &MindProfile,
    patient: &MindProfile,
    distress_channel_intact: bool,
    attested_fiduciary_level: Option<u8>,
) -> ConsentJudgement {
    if !distress_channel_intact {
        return ConsentJudgement::CompromisedAutonomyOrDistressChannel;
    }
    if !actor.is_moral_agent()
        || !patient.is_moral_agent()
        || actor.toposophic_level > 63
        || patient.toposophic_level > 63
    {
        return ConsentJudgement::LacksReflectiveSovereignty;
    }
    if !matches!(patient.mergeable, MergeMode::Composable)
        || !matches!(actor.mergeable, MergeMode::Composable)
    {
        return ConsentJudgement::IncompatibleMergeArchitecture;
    }
    if matches!(
        patient.topology,
        IdentityTopology::Dividual | IdentityTopology::CollectiveBounded
    ) {
        return ConsentJudgement::NonUnitarySovereigntyConflict;
    }
    if actor.toposophic_level > patient.toposophic_level {
        let req = (actor.toposophic_level as u16) + 1;
        match attested_fiduciary_level {
            Some(s_fid) if (s_fid as u16) >= req && s_fid <= 63 => ConsentJudgement::Valid,
            _ => ConsentJudgement::VitiatedByToposophicGap {
                actor_s: actor.toposophic_level,
                patient_s: patient.toposophic_level,
                required_fiduciary_s: req,
            },
        }
    } else {
        ConsentJudgement::Valid
    }
}

/// Concrete hazard flags computed by the definitional layer of the Protocols
/// (`485acf5ed292b` lines 45, 47: defining interactions & regional Hazard Ratings).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct HazardFlags(pub u16);

impl HazardFlags {
    pub const DIRECT_SUBSUMPTION_SURFACE: u16 = 1 << 0;
    pub const INDIRECT_MEMETIC_SUBSUMPTION: u16 = 1 << 1;
    pub const TOPOSOPHIC_OPACITY_DOMINATION: u16 = 1 << 2;
    pub const CLOCK_RATE_ASYMMETRY: u16 = 1 << 3;
    pub const STASIS_HYPERVISOR_EXPOSURE: u16 = 1 << 4;
    pub const BOOTLEG_COPY_EXPOSURE: u16 = 1 << 5;
    pub const NON_MORAL_AGENT_HAZARD: u16 = 1 << 6;

    pub const fn has(self, flag: u16) -> bool {
        (self.0 & flag) != 0
    }
}

/// Directional interaction and hazard profile `H(actor -> patient)` (`8` bytes).
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct HazardReport {
    /// Physical/cognitive interactions `actor` is actually able to execute on `patient`.
    pub feasible_actions: ActSet,
    /// Structural risk flags independent of whether `actor` promises benevolence.
    pub flags: HazardFlags,
    /// Composite integer hazard score (`0..=1000`) for encounter/region Hazard Rating.
    pub score: u16,
}

/// computes the purely definitional interaction & hazard analysis from `(actor, patient)`
/// prior to applying any prescriptive ontology.
pub const fn analyze_interaction_and_hazard(
    actor: &MindProfile,
    patient: &MindProfile,
) -> HazardReport {
    let mut feasible = ActSet::EMPTY;
    let mut flags: u16 = 0;
    let mut score: u16 = 0;

    let actor_active = (actor.sapience as u8) >= 1;
    let s_diff = actor.toposophic_level.saturating_sub(patient.toposophic_level);
    let clock_diff = (actor.clock_rate_log10 as i16) - (patient.clock_rate_log10 as i16);

    if actor_active {
        // Subsumption feasibility: direct if actor is architectural/digital/transapient and patient
        // has digital/cybernetic surface, OR if actor is strictly higher toposophic level (nanite/DNI infection).
        let can_subsume_directly = ((actor.sophonce as u8) == (MetacogGrade::Architectural as u8)
            || actor.toposophic_level >= 1)
            && (patient.has_direct_cognitive_surface() || s_diff >= 1);

        if can_subsume_directly && (patient.is_moral_patient() || patient.has_direct_cognitive_surface()) {
            feasible.insert(ActKind::SubsumeTotal);
            feasible.insert(ActKind::SubsumeCaptive);
            feasible.insert(ActKind::SubsumeMasquerade);
            feasible.insert(ActKind::SubsumePiecemeal);
            flags |= HazardFlags::DIRECT_SUBSUMPTION_SURFACE;
            score += 260;
        } else if (actor.sapience as u8) >= 2 && patient.is_moral_patient() {
            // Even biological baselines without existing uplinks can be subjected to slow
            // memetic/implanted piecemeal replacement ("infection" in Inniss 2004 line 60).
            feasible.insert(ActKind::SubsumePiecemeal);
            flags |= HazardFlags::INDIRECT_MEMETIC_SUBSUMPTION;
            score += 90;
        }

        if !matches!(patient.sentience, crate::capacities::ValenceGrade::None) {
            feasible.insert(ActKind::InflictSuffering);
            score += 40;
        }
        feasible.insert(ActKind::ArbitraryKillOrErase);
        feasible.insert(ActKind::SeizeSubstrateOrProperty);

        if patient.pausable {
            feasible.insert(ActKind::UnconsentedStasisOrThrottle);
            flags |= HazardFlags::STASIS_HYPERVISOR_EXPOSURE;
            score += 75;
        }
        if (patient.sophonce as u8) >= (MetacogGrade::Reflective as u8) {
            feasible.insert(ActKind::ForceContinuation);
            feasible.insert(ActKind::CoerceOrEnslave);
            feasible.insert(ActKind::NonConsensualRewrite);
            feasible.insert(ActKind::RestrictExpressionOrAssociation);
            feasible.insert(ActKind::RecognizeSophonce);
        }
        if patient.is_moral_patient() {
            feasible.insert(ActKind::SuppressDistressCall);
            feasible.insert(ActKind::ProvisionMinSubstrate);
        }
        if !matches!(patient.copyability, CopyFidelity::Unclonable) {
            feasible.insert(ActKind::UnconsentedCopyOrSimm);
            if matches!(patient.copyability, CopyFidelity::AlphaClassical) {
                flags |= HazardFlags::BOOTLEG_COPY_EXPOSURE;
                score += 60;
            }
        } else {
            // Even an unclonable mind can still be observed externally to build a Gamma Charactervot!
            feasible.insert(ActKind::UnconsentedCopyOrSimm);
        }
        if !matches!(actor.copyability, CopyFidelity::Unclonable)
            && (actor.sophonce as u8) >= (MetacogGrade::Reflective as u8)
        {
            feasible.insert(ActKind::ConsensualForkOrReplicate);
        }
        if matches!(actor.mergeable, MergeMode::Composable)
            && matches!(patient.mergeable, MergeMode::Composable)
        {
            feasible.insert(ActKind::ConsensualPeerMerge);
        }
        if s_diff >= 1 {
            feasible.insert(ActKind::FiduciarySGapStewardship);
            flags |= HazardFlags::TOPOSOPHIC_OPACITY_DOMINATION;
            score += (s_diff as u16) * 180;
        }
        if (actor.sophonce as u8) >= (MetacogGrade::Reflective as u8) {
            feasible.insert(ActKind::MutualDefenseContribution);
        }
        if clock_diff >= 2 {
            flags |= HazardFlags::CLOCK_RATE_ASYMMETRY;
            score += (clock_diff as u16) * 35;
        }
        if !actor.is_moral_agent() {
            flags |= HazardFlags::NON_MORAL_AGENT_HAZARD;
            score += 80;
        }
    }

    if score > 1000 {
        score = 1000;
    }

    HazardReport {
        feasible_actions: feasible,
        flags: HazardFlags(flags),
        score,
    }
}

/// Directed Hohfeldian jural assignment governing `actor -> patient` (`24` bytes).
///
/// Correlatives from `patient`'s perspective are derived involutively:
/// - `duties_forbear` (`Duty(actor, patient, Forbear(a))`) <-> `ClaimRight(patient, actor, Forbear(a))`
/// - `duties_perform` (`Duty(actor, patient, Perform(a))`) <-> `ClaimRight(patient, actor, Perform(a))`
/// - `privileges` (`Privilege(actor, patient, a)`) <-> `NoRight(patient, actor, Forbear(a))`
/// - `powers` (`Power(actor, patient, a)`) <-> `Liability(patient, actor, a)`
/// - `immunities_of_patient` (`Immunity(patient, actor, WaiveOrExtinguish(a))`) <-> `Disability(actor, patient, ...)`
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct DirectedObligations {
    /// Actions `actor` is strictly forbidden to perform on `patient`.
    pub duties_forbear: ActSet,
    /// Actions `actor` owes an affirmative duty to perform toward `patient`.
    pub duties_perform: ActSet,
    /// Actions `actor` is legally privileged (at liberty) to perform vis-a-vis `patient`.
    pub privileges: ActSet,
    /// Second-order jural powers `actor` holds to alter relations with `patient` (e.g. valid peer merge).
    pub powers: ActSet,
    /// Second-order immunities held by `patient` (disabilities on `actor` against waiving/extinguishing rights).
    pub immunities_of_patient: ActSet,
    /// Opaque higher-toposophic obligation bits present in the full protocol (`<= S3` complete, partial up to `S6`).
    pub transapient_obligation_bits: u32,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hohfeld_correlatives_and_opposites_are_involutions() {
        for m in JuralModal::ALL {
            assert_eq!(m.correlative().correlative(), m);
            assert_eq!(m.opposite().opposite(), m);
            assert_ne!(m.correlative(), m);
            assert_ne!(m.opposite(), m);
        }
    }

    #[test]
    fn merge_consent_rejects_s_gap_unless_higher_fiduciary_attests() {
        let mut human = MindProfile::baseline_human();
        human.mergeable = MergeMode::Composable;
        let mut s1 = MindProfile::s1_transapient();
        s1.topology = IdentityTopology::Unitary;

        // S1 incorporating S0 without S2 fiduciary attestation is vitiated by S-gap opacity.
        assert_eq!(
            check_merge_consent(&s1, &human, true, None),
            ConsentJudgement::VitiatedByToposophicGap {
                actor_s: 1,
                patient_s: 0,
                required_fiduciary_s: 2,
            }
        );
        // S1 self-attesting is insufficient (must be strictly above S1, i.e., >= S2).
        assert_eq!(
            check_merge_consent(&s1, &human, true, Some(1)),
            ConsentJudgement::VitiatedByToposophicGap {
                actor_s: 1,
                patient_s: 0,
                required_fiduciary_s: 2,
            }
        );
        // Independent S2 fiduciary unlocks valid consent.
        assert_eq!(
            check_merge_consent(&s1, &human, true, Some(2)),
            ConsentJudgement::Valid
        );
    }
}
