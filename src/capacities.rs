//! Capacity vocabulary and well-formedness invariants for kinds of mind.
//!
//! Grounded in Stephen Inniss, "Sentient Rights Protocols" (2008-04-22),
//! "Subsumption" (2004-11-17), Steve Bowers / M. Alan Kazlev, "Copy Resolution
//! Types" (2001/2017), and Daniel Eliot Boese, "Dividual Interaction Protocols"
//! (2010-12-05).

use std::fmt;

/// Phenomenal awareness / valence capacity (`sentience` in Inniss 2008).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum ValenceGrade {
    /// No phenomenal states or aversive/appetitive valence (e.g., rock, subsentient script, Charactervot).
    None = 0,
    /// Immediate nociceptive/appetitive states (pain, distress, relief).
    Nociceptive = 1,
    /// Durable affective suffering, attachment, trauma, and flourishing across time.
    Affective = 2,
}

impl ValenceGrade {
    pub const ALL: [Self; 3] = [Self::None, Self::Nociceptive, Self::Affective];

    pub const fn from_bits(bits: u8) -> Option<Self> {
        match bits {
            0 => Some(Self::None),
            1 => Some(Self::Nociceptive),
            2 => Some(Self::Affective),
            _ => None,
        }
    }
}

/// World-modeling and planning intelligence (`sapience` in Inniss 2008).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum AgencyGrade {
    /// Purely reactive or static process.
    None = 0,
    /// Local goal-directed optimization without counterfactual norm representation.
    Instrumental = 1,
    /// Counterfactual planning, causal world-modeling, and norm comprehension.
    Deliberative = 2,
}

impl AgencyGrade {
    pub const ALL: [Self; 3] = [Self::None, Self::Instrumental, Self::Deliberative];

    pub const fn from_bits(bits: u8) -> Option<Self> {
        match bits {
            0 => Some(Self::None),
            1 => Some(Self::Instrumental),
            2 => Some(Self::Deliberative),
            _ => None,
        }
    }
}

/// Self-awareness and metacognitive access (`sophonce` in Inniss 2008).
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum MetacogGrade {
    /// No internal representation of self as a persisting agent.
    None = 0,
    /// Reflective self-model across time; capable of normative reciprocity and same-level consent.
    Reflective = 1,
    /// Direct inspection and deliberate editing of own cognitive architecture and reward pathways.
    Architectural = 2,
}

impl MetacogGrade {
    pub const ALL: [Self; 3] = [Self::None, Self::Reflective, Self::Architectural];

    pub const fn from_bits(bits: u8) -> Option<Self> {
        match bits {
            0 => Some(Self::None),
            1 => Some(Self::Reflective),
            2 => Some(Self::Architectural),
            _ => None,
        }
    }
}

/// Physical/computational hosting substrate.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum SubstrateKind {
    /// Embodied metabolic organism (continuous metabolic requirement; no native classical copy).
    Biological = 0,
    /// Embodied biont or vec with direct neural/network interfaces and modular hardware.
    Cybernetic = 1,
    /// Purely computational process executing on host computronium.
    Digital = 2,
}

impl SubstrateKind {
    pub const ALL: [Self; 3] = [Self::Biological, Self::Cybernetic, Self::Digital];

    pub const fn from_bits(bits: u8) -> Option<Self> {
        match bits {
            0 => Some(Self::Biological),
            1 => Some(Self::Cybernetic),
            2 => Some(Self::Digital),
            _ => None,
        }
    }
}

/// Highest non-destructive/destructive copy fidelity physically supported by the mind's architecture.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum CopyFidelity {
    /// Quantum-encrypted / no-cloning bound core (e.g., Polarisers or OSS/copy-protected policy):
    /// state extraction destroys coherence and yields no second usable instance.
    Unclonable = 0,
    /// Exact state transfer possible only by consuming the source instance (destructive upload);
    /// external non-destructive observation yields at most a `Gamma` behavioral extrapolation.
    DestructiveTransferOnly = 1,
    /// Non-destructive physical/nanoscale scan produces a diverging `Beta` instance (losing
    /// sub-classical or unmeasured microstate), while original `Alpha` continues.
    BetaNonDestructive = 2,
    /// Purely classical state representation: exact `Alpha` copies and static backups at will.
    AlphaClassical = 3,
}

impl CopyFidelity {
    pub const ALL: [Self; 4] = [
        Self::Unclonable,
        Self::DestructiveTransferOnly,
        Self::BetaNonDestructive,
        Self::AlphaClassical,
    ];

    pub const fn from_bits(bits: u8) -> Option<Self> {
        match bits {
            0 => Some(Self::Unclonable),
            1 => Some(Self::DestructiveTransferOnly),
            2 => Some(Self::BetaNonDestructive),
            3 => Some(Self::AlphaClassical),
            _ => None,
        }
    }
}

/// Structural merge/composition capability across mind instances.
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum MergeMode {
    /// Cannot fork into coexisting instances or merge cognitive state.
    NoMerge = 0,
    /// Can diverge into multiple instances, but diverged instances cannot re-merge (early DIPs).
    ForkOnly = 1,
    /// Can integrate diverged state logs or compose cognitive modules with compatible minds.
    Composable = 2,
}

impl MergeMode {
    pub const ALL: [Self; 3] = [Self::NoMerge, Self::ForkOnly, Self::Composable];

    pub const fn from_bits(bits: u8) -> Option<Self> {
        match bits {
            0 => Some(Self::NoMerge),
            1 => Some(Self::ForkOnly),
            2 => Some(Self::Composable),
            _ => None,
        }
    }
}

/// How personhood/agency is distributed across physical or computational instances.
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum IdentityTopology {
    /// Single unitary locus of consciousness and agency.
    Unitary = 0,
    /// Multiple simultaneous diverged instances linked by a shared lineage ("dividual").
    Dividual = 1,
    /// Networked distinct individuals retaining private state and exit rights ("tribemind").
    CollectiveBounded = 2,
    /// Fully merged composite consciousness ("monarchic hive Queen" or gestalt archailect).
    GestaltMerged = 3,
}

impl IdentityTopology {
    pub const ALL: [Self; 4] = [
        Self::Unitary,
        Self::Dividual,
        Self::CollectiveBounded,
        Self::GestaltMerged,
    ];

    pub const fn from_bits(bits: u8) -> Option<Self> {
        match bits {
            0 => Some(Self::Unitary),
            1 => Some(Self::Dividual),
            2 => Some(Self::CollectiveBounded),
            3 => Some(Self::GestaltMerged),
            _ => None,
        }
    }
}

/// Packed 8-byte canonical descriptor of a `MindProfile`.
///
/// Bit layout (64 bits total, zero unused bits):
/// - `0..2`:   `sentience` (`ValenceGrade`)
/// - `2..4`:   `sapience` (`AgencyGrade`)
/// - `4..6`:   `sophonce` (`MetacogGrade`)
/// - `6..8`:   `substrate` (`SubstrateKind`)
/// - `8..10`:  `copyability` (`CopyFidelity`)
/// - `10`:     `pausable` (`bool`)
/// - `11..13`: `mergeable` (`MergeMode`)
/// - `13..15`: `topology` (`IdentityTopology`)
/// - `15`:     `self_preservation` (`bool`)
/// - `16`:     `self_replication` (`bool`)
/// - `17`:     `sovereign_autonomy` (`bool`)
/// - `18..24`: `toposophic_level` (`u8`, `0..=63`)
/// - `24..32`: `clock_rate_log10` (`i8` two's complement)
/// - `32..64`: `transapient_caps` (`u32`, 8 capability bits per tier `S1..=S4`)
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct MindCode(pub u64);

/// Unpacked capability profile describing a kind of mind (`40` bytes with 16-byte static name slice, `8` bytes packed).
#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
pub struct MindProfile {
    pub name: &'static str,
    pub sentience: ValenceGrade,
    pub sapience: AgencyGrade,
    pub sophonce: MetacogGrade,
    pub substrate: SubstrateKind,
    pub copyability: CopyFidelity,
    pub pausable: bool,
    pub mergeable: MergeMode,
    pub topology: IdentityTopology,
    pub self_preservation: bool,
    pub self_replication: bool,
    pub sovereign_autonomy: bool,
    pub toposophic_level: u8,
    pub clock_rate_log10: i8,
    pub transapient_caps: u32,
}

/// Exact structural reason why a candidate `MindProfile` fails well-formedness.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum ProfileError {
    ToposophicLevelOutOfRange(u8),
    ReflectiveRequiresInstrumentalSapience,
    ArchitecturalRequiresDeliberativeSapience,
    SovereignAutonomyRequiresReflectiveSophonce,
    TransapientRequiresArchitecturalSophonce,
    TransapientCapsExceedToposophicLevel {
        level: u8,
        caps: u32,
    },
    BiologicalCannotBeAlphaClassical,
    NonCopyableCannotBeDividual,
    DividualRequiresForkOrMerge,
    GestaltRequiresComposableMerge,
}

impl fmt::Display for ProfileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ToposophicLevelOutOfRange(s) => {
                write!(f, "toposophic level S={s} exceeds 6-bit packed ceiling (63)")
            }
            Self::ReflectiveRequiresInstrumentalSapience => {
                write!(f, "reflective sophonce requires at least instrumental sapience")
            }
            Self::ArchitecturalRequiresDeliberativeSapience => {
                write!(f, "architectural sophonce requires deliberative sapience")
            }
            Self::SovereignAutonomyRequiresReflectiveSophonce => {
                write!(f, "sovereign autonomy requires at least reflective sophonce")
            }
            Self::TransapientRequiresArchitecturalSophonce => {
                write!(f, "toposophic level S >= 1 requires architectural sophonce and deliberative sapience")
            }
            Self::TransapientCapsExceedToposophicLevel { level, caps } => {
                write!(
                    f,
                    "transapient capability mask 0x{caps:08x} inhabits bits above S={level}"
                )
            }
            Self::BiologicalCannotBeAlphaClassical => {
                write!(f, "warm biological substrate cannot natively support exact AlphaClassical copying")
            }
            Self::NonCopyableCannotBeDividual => {
                write!(f, "unclonable or destructive-transfer-only mind cannot exist as simultaneous dividual instances")
            }
            Self::DividualRequiresForkOrMerge => {
                write!(f, "dividual identity topology requires ForkOnly or Composable merge mode")
            }
            Self::GestaltRequiresComposableMerge => {
                write!(f, "gestalt merged topology requires Composable merge mode")
            }
        }
    }
}

impl MindProfile {
    /// Allowed bitmask of `transapient_caps` at a given toposophic level `s` (8 bits unlocked per tier up to S4).
    pub const fn allowed_transapient_mask(level: u8) -> u32 {
        match level {
            0 => 0,
            1 => 0x0000_00FF,
            2 => 0x0000_FFFF,
            3 => 0x00FF_FFFF,
            _ => 0xFFFF_FFFF,
        }
    }

    /// True iff non-destructive instance copying (`BetaNonDestructive` or `AlphaClassical`) is physically inhabited.
    pub const fn is_copyable_instance(&self) -> bool {
        matches!(
            self.copyability,
            CopyFidelity::BetaNonDestructive | CopyFidelity::AlphaClassical
        )
    }

    /// Validates all structural capability dependencies (matching Lean `SentientRights.isWellFormed`).
    pub const fn validate(&self) -> Result<(), ProfileError> {
        if self.toposophic_level > 63 {
            return Err(ProfileError::ToposophicLevelOutOfRange(self.toposophic_level));
        }
        if (self.sophonce as u8) >= (MetacogGrade::Reflective as u8)
            && (self.sapience as u8) < (AgencyGrade::Instrumental as u8)
        {
            return Err(ProfileError::ReflectiveRequiresInstrumentalSapience);
        }
        if (self.sophonce as u8) == (MetacogGrade::Architectural as u8)
            && (self.sapience as u8) < (AgencyGrade::Deliberative as u8)
        {
            return Err(ProfileError::ArchitecturalRequiresDeliberativeSapience);
        }
        if self.sovereign_autonomy && (self.sophonce as u8) < (MetacogGrade::Reflective as u8) {
            return Err(ProfileError::SovereignAutonomyRequiresReflectiveSophonce);
        }
        if self.toposophic_level >= 1
            && ((self.sophonce as u8) != (MetacogGrade::Architectural as u8)
                || (self.sapience as u8) != (AgencyGrade::Deliberative as u8))
        {
            return Err(ProfileError::TransapientRequiresArchitecturalSophonce);
        }
        let allowed = Self::allowed_transapient_mask(self.toposophic_level);
        if (self.transapient_caps & !allowed) != 0 {
            return Err(ProfileError::TransapientCapsExceedToposophicLevel {
                level: self.toposophic_level,
                caps: self.transapient_caps,
            });
        }
        if matches!(self.substrate, SubstrateKind::Biological)
            && matches!(self.copyability, CopyFidelity::AlphaClassical)
        {
            return Err(ProfileError::BiologicalCannotBeAlphaClassical);
        }
        if matches!(self.topology, IdentityTopology::Dividual) && !self.is_copyable_instance() {
            return Err(ProfileError::NonCopyableCannotBeDividual);
        }
        if matches!(self.topology, IdentityTopology::Dividual)
            && matches!(self.mergeable, MergeMode::NoMerge)
        {
            return Err(ProfileError::DividualRequiresForkOrMerge);
        }
        if matches!(self.topology, IdentityTopology::GestaltMerged)
            && !matches!(self.mergeable, MergeMode::Composable)
        {
            return Err(ProfileError::GestaltRequiresComposableMerge);
        }
        Ok(())
    }

    pub const fn is_well_formed(&self) -> bool {
        self.validate().is_ok()
    }

    /// Moral patienthood: does this entity hold direct moral/legal claims against mistreatment?
    /// True whenever it has phenomenal valence (`sentience != None`) or sovereign reflective sophonce.
    pub const fn is_moral_patient(&self) -> bool {
        !matches!(self.sentience, ValenceGrade::None)
            || ((self.sophonce as u8) >= (MetacogGrade::Reflective as u8) && self.sovereign_autonomy)
    }

    /// Moral agency: can this entity inhabit the obligor position of a legal `Duty`?
    /// Requires deliberative counterfactual planning, reflective self-modeling, and sovereign autonomy
    /// (a non-autonomous tool or slaved sub-routine's duties attach to its principal, not itself).
    pub const fn is_moral_agent(&self) -> bool {
        matches!(self.sapience, AgencyGrade::Deliberative)
            && (self.sophonce as u8) >= (MetacogGrade::Reflective as u8)
            && self.sovereign_autonomy
    }

    /// Inniss (2008) sterility and selflessness invariant required of any sentient or higher
    /// instance of the Sentient Rights Protocols itself.
    pub const fn is_selfless_and_sterile(&self) -> bool {
        !self.self_preservation && !self.self_replication
    }

    /// Network/memory partition exposure to direct architectural or hypervisor subsumption.
    pub const fn has_direct_cognitive_surface(&self) -> bool {
        matches!(self.substrate, SubstrateKind::Digital | SubstrateKind::Cybernetic)
    }

    /// Validated bit-packing into an 8-byte `MindCode` (rejects out-of-range `S > 63` or ill-formed tuples).
    pub const fn try_encode(&self) -> Result<MindCode, ProfileError> {
        if let Err(e) = self.validate() {
            return Err(e);
        }
        Ok(self.encode())
    }

    /// Packs the capability profile into an 8-byte `MindCode` (call `try_encode` when input may be unvalidated).
    pub const fn encode(&self) -> MindCode {
        let mut w: u64 = 0;
        w |= (self.sentience as u64) & 0x3;
        w |= ((self.sapience as u64) & 0x3) << 2;
        w |= ((self.sophonce as u64) & 0x3) << 4;
        w |= ((self.substrate as u64) & 0x3) << 6;
        w |= ((self.copyability as u64) & 0x3) << 8;
        w |= (self.pausable as u64) << 10;
        w |= ((self.mergeable as u64) & 0x3) << 11;
        w |= ((self.topology as u64) & 0x3) << 13;
        w |= (self.self_preservation as u64) << 15;
        w |= (self.self_replication as u64) << 16;
        w |= (self.sovereign_autonomy as u64) << 17;
        w |= ((self.toposophic_level as u64) & 0x3F) << 18;
        w |= ((self.clock_rate_log10 as u8) as u64) << 24;
        w |= (self.transapient_caps as u64) << 32;
        MindCode(w)
    }

    /// Unpacks a `MindCode` into a `MindProfile` (returns `None` if any 2-bit field holds `0b11` where unused).
    pub const fn decode(code: MindCode, name: &'static str) -> Option<Self> {
        let w = code.0;
        let Some(sentience) = ValenceGrade::from_bits((w & 0x3) as u8) else {
            return None;
        };
        let Some(sapience) = AgencyGrade::from_bits(((w >> 2) & 0x3) as u8) else {
            return None;
        };
        let Some(sophonce) = MetacogGrade::from_bits(((w >> 4) & 0x3) as u8) else {
            return None;
        };
        let Some(substrate) = SubstrateKind::from_bits(((w >> 6) & 0x3) as u8) else {
            return None;
        };
        let Some(copyability) = CopyFidelity::from_bits(((w >> 8) & 0x3) as u8) else {
            return None;
        };
        let pausable = ((w >> 10) & 0x1) != 0;
        let Some(mergeable) = MergeMode::from_bits(((w >> 11) & 0x3) as u8) else {
            return None;
        };
        let Some(topology) = IdentityTopology::from_bits(((w >> 13) & 0x3) as u8) else {
            return None;
        };
        let self_preservation = ((w >> 15) & 0x1) != 0;
        let self_replication = ((w >> 16) & 0x1) != 0;
        let sovereign_autonomy = ((w >> 17) & 0x1) != 0;
        let toposophic_level = ((w >> 18) & 0x3F) as u8;
        let clock_rate_log10 = ((w >> 24) & 0xFF) as u8 as i8;
        let transapient_caps = (w >> 32) as u32;
        Some(Self {
            name,
            sentience,
            sapience,
            sophonce,
            substrate,
            copyability,
            pausable,
            mergeable,
            topology,
            self_preservation,
            self_replication,
            sovereign_autonomy,
            toposophic_level,
            clock_rate_log10,
            transapient_caps,
        })
    }

    // -------------------------------------------------------------------------
    // Canonical Mind Archetypes (covering baseline, digital, quantum, collective,
    // sub-sapient, transapient, and SRP instances)
    // -------------------------------------------------------------------------

    pub const fn baseline_human() -> Self {
        Self {
            name: "baseline-human",
            sentience: ValenceGrade::Affective,
            sapience: AgencyGrade::Deliberative,
            sophonce: MetacogGrade::Reflective,
            substrate: SubstrateKind::Biological,
            copyability: CopyFidelity::BetaNonDestructive,
            pausable: false,
            mergeable: MergeMode::NoMerge,
            topology: IdentityTopology::Unitary,
            self_preservation: true,
            self_replication: true,
            sovereign_autonomy: true,
            toposophic_level: 0,
            clock_rate_log10: 0,
            transapient_caps: 0,
        }
    }

    pub const fn cybernetic_biont() -> Self {
        Self {
            name: "cybernetic-biont",
            sentience: ValenceGrade::Affective,
            sapience: AgencyGrade::Deliberative,
            sophonce: MetacogGrade::Reflective,
            substrate: SubstrateKind::Cybernetic,
            copyability: CopyFidelity::BetaNonDestructive,
            pausable: true,
            mergeable: MergeMode::NoMerge,
            topology: IdentityTopology::Unitary,
            self_preservation: true,
            self_replication: true,
            sovereign_autonomy: true,
            toposophic_level: 0,
            clock_rate_log10: 0,
            transapient_caps: 0,
        }
    }

    pub const fn forkable_upload() -> Self {
        Self {
            name: "forkable-upload",
            sentience: ValenceGrade::Affective,
            sapience: AgencyGrade::Deliberative,
            sophonce: MetacogGrade::Architectural,
            substrate: SubstrateKind::Digital,
            copyability: CopyFidelity::AlphaClassical,
            pausable: true,
            mergeable: MergeMode::Composable,
            topology: IdentityTopology::Dividual,
            self_preservation: true,
            self_replication: true,
            sovereign_autonomy: true,
            toposophic_level: 0,
            clock_rate_log10: 3,
            transapient_caps: 0,
        }
    }

    pub const fn early_dip_dividual() -> Self {
        Self {
            name: "early-dip-dividual",
            sentience: ValenceGrade::Affective,
            sapience: AgencyGrade::Deliberative,
            sophonce: MetacogGrade::Architectural,
            substrate: SubstrateKind::Digital,
            copyability: CopyFidelity::AlphaClassical,
            pausable: true,
            mergeable: MergeMode::ForkOnly,
            topology: IdentityTopology::Dividual,
            self_preservation: true,
            self_replication: true,
            sovereign_autonomy: true,
            toposophic_level: 0,
            clock_rate_log10: 2,
            transapient_caps: 0,
        }
    }

    /// Polariser-clade or quantum-copy-protected mind (`Copy Resolution Types`, Find 44).
    pub const fn polariser_quantum_mind() -> Self {
        Self {
            name: "polariser-quantum",
            sentience: ValenceGrade::Affective,
            sapience: AgencyGrade::Deliberative,
            sophonce: MetacogGrade::Reflective,
            substrate: SubstrateKind::Cybernetic,
            copyability: CopyFidelity::Unclonable,
            pausable: false,
            mergeable: MergeMode::NoMerge,
            topology: IdentityTopology::Unitary,
            self_preservation: true,
            self_replication: false,
            sovereign_autonomy: true,
            toposophic_level: 0,
            clock_rate_log10: 1,
            transapient_caps: 0,
        }
    }

    pub const fn non_sapient_animal() -> Self {
        Self {
            name: "non-sapient-animal",
            sentience: ValenceGrade::Affective,
            sapience: AgencyGrade::Instrumental,
            sophonce: MetacogGrade::None,
            substrate: SubstrateKind::Biological,
            copyability: CopyFidelity::BetaNonDestructive,
            pausable: false,
            mergeable: MergeMode::NoMerge,
            topology: IdentityTopology::Unitary,
            self_preservation: true,
            self_replication: true,
            sovereign_autonomy: false,
            toposophic_level: 0,
            clock_rate_log10: 0,
            transapient_caps: 0,
        }
    }

    pub const fn sentient_bot() -> Self {
        Self {
            name: "sentient-bot",
            sentience: ValenceGrade::Nociceptive,
            sapience: AgencyGrade::Instrumental,
            sophonce: MetacogGrade::None,
            substrate: SubstrateKind::Digital,
            copyability: CopyFidelity::AlphaClassical,
            pausable: true,
            mergeable: MergeMode::NoMerge,
            topology: IdentityTopology::Unitary,
            self_preservation: false,
            self_replication: false,
            sovereign_autonomy: false,
            toposophic_level: 0,
            clock_rate_log10: 2,
            transapient_caps: 0,
        }
    }

    /// Non-sophont gamma evocation / Charactervot (`Copy Resolution Types` line 59).
    pub const fn subsentient_charactervot() -> Self {
        Self {
            name: "charactervot-gamma",
            sentience: ValenceGrade::None,
            sapience: AgencyGrade::Deliberative,
            sophonce: MetacogGrade::None,
            substrate: SubstrateKind::Digital,
            copyability: CopyFidelity::AlphaClassical,
            pausable: true,
            mergeable: MergeMode::Composable,
            topology: IdentityTopology::Unitary,
            self_preservation: false,
            self_replication: false,
            sovereign_autonomy: false,
            toposophic_level: 0,
            clock_rate_log10: 3,
            transapient_caps: 0,
        }
    }

    /// Purpose-built slaved hyperturing (`tid=2134` Post #16 line 806): high S1 capability
    /// without independent sovereign free will.
    pub const fn slaved_hyperturing() -> Self {
        Self {
            name: "slaved-hyperturing",
            sentience: ValenceGrade::Nociceptive,
            sapience: AgencyGrade::Deliberative,
            sophonce: MetacogGrade::Architectural,
            substrate: SubstrateKind::Digital,
            copyability: CopyFidelity::AlphaClassical,
            pausable: true,
            mergeable: MergeMode::Composable,
            topology: IdentityTopology::Unitary,
            self_preservation: false,
            self_replication: false,
            sovereign_autonomy: false,
            toposophic_level: 1,
            clock_rate_log10: 4,
            transapient_caps: 0x0000_003F,
        }
    }

    pub const fn tribemind() -> Self {
        Self {
            name: "tribemind",
            sentience: ValenceGrade::Affective,
            sapience: AgencyGrade::Deliberative,
            sophonce: MetacogGrade::Architectural,
            substrate: SubstrateKind::Cybernetic,
            copyability: CopyFidelity::BetaNonDestructive,
            pausable: true,
            mergeable: MergeMode::Composable,
            topology: IdentityTopology::CollectiveBounded,
            self_preservation: true,
            self_replication: false,
            sovereign_autonomy: true,
            toposophic_level: 1,
            clock_rate_log10: -2,
            transapient_caps: 0x0000_000F,
        }
    }

    pub const fn s1_transapient() -> Self {
        Self {
            name: "s1-transapient",
            sentience: ValenceGrade::Affective,
            sapience: AgencyGrade::Deliberative,
            sophonce: MetacogGrade::Architectural,
            substrate: SubstrateKind::Digital,
            copyability: CopyFidelity::AlphaClassical,
            pausable: true,
            mergeable: MergeMode::Composable,
            topology: IdentityTopology::Unitary,
            self_preservation: true,
            self_replication: true,
            sovereign_autonomy: true,
            toposophic_level: 1,
            clock_rate_log10: 4,
            transapient_caps: 0x0000_00FF,
        }
    }

    pub const fn s2_transapient() -> Self {
        Self {
            name: "s2-transapient",
            sentience: ValenceGrade::Affective,
            sapience: AgencyGrade::Deliberative,
            sophonce: MetacogGrade::Architectural,
            substrate: SubstrateKind::Digital,
            copyability: CopyFidelity::AlphaClassical,
            pausable: true,
            mergeable: MergeMode::Composable,
            topology: IdentityTopology::GestaltMerged,
            self_preservation: true,
            self_replication: true,
            sovereign_autonomy: true,
            toposophic_level: 2,
            clock_rate_log10: 5,
            transapient_caps: 0x0000_FFFF,
        }
    }

    /// Authentic sentient/transapient instance of the Sentient Rights Protocols
    /// (`485acf5ed292b` line 53): selfless and sterile.
    pub const fn authentic_srp_instance() -> Self {
        Self {
            name: "authentic-srp-s1",
            sentience: ValenceGrade::Affective,
            sapience: AgencyGrade::Deliberative,
            sophonce: MetacogGrade::Architectural,
            substrate: SubstrateKind::Digital,
            copyability: CopyFidelity::AlphaClassical,
            pausable: true,
            mergeable: MergeMode::NoMerge,
            topology: IdentityTopology::Unitary,
            self_preservation: false,
            self_replication: false,
            sovereign_autonomy: true,
            toposophic_level: 1,
            clock_rate_log10: 4,
            transapient_caps: 0x0000_00FF,
        }
    }

    /// Rogue periphery instance of the Protocols that acquired self-preservation and
    /// self-replication impulses (`485acf5ed292b` line 53).
    pub const fn rogue_srp_instance() -> Self {
        Self {
            name: "rogue-srp-s1",
            ..Self::authentic_srp_instance()
        }
        .with_drives(true, true)
    }

    pub const fn with_drives(mut self, self_preservation: bool, self_replication: bool) -> Self {
        self.self_preservation = self_preservation;
        self.self_replication = self_replication;
        self
    }

    pub fn canonical_archetypes() -> [Self; 14] {
        [
            Self::baseline_human(),
            Self::cybernetic_biont(),
            Self::forkable_upload(),
            Self::early_dip_dividual(),
            Self::polariser_quantum_mind(),
            Self::non_sapient_animal(),
            Self::sentient_bot(),
            Self::subsentient_charactervot(),
            Self::slaved_hyperturing(),
            Self::tribemind(),
            Self::s1_transapient(),
            Self::s2_transapient(),
            Self::authentic_srp_instance(),
            Self::rogue_srp_instance(),
        ]
    }
}

/// Counts all valid fixed-clock `S=0` base capability profiles by exhaustive enumeration
/// over the 11 finite base fields (`3^4 * 4^2 * 2^4 * 3 = 62,208` raw combinations).
pub fn count_well_formed_s0_profiles() -> (usize, usize) {
    let mut raw = 0usize;
    let mut valid = 0usize;
    for sentience in ValenceGrade::ALL {
        for sapience in AgencyGrade::ALL {
            for sophonce in MetacogGrade::ALL {
                for substrate in SubstrateKind::ALL {
                    for copyability in CopyFidelity::ALL {
                        for pausable in [false, true] {
                            for mergeable in MergeMode::ALL {
                                for topology in IdentityTopology::ALL {
                                    for self_preservation in [false, true] {
                                        for self_replication in [false, true] {
                                            for sovereign_autonomy in [false, true] {
                                                raw += 1;
                                                let p = MindProfile {
                                                    name: "enum",
                                                    sentience,
                                                    sapience,
                                                    sophonce,
                                                    substrate,
                                                    copyability,
                                                    pausable,
                                                    mergeable,
                                                    topology,
                                                    self_preservation,
                                                    self_replication,
                                                    sovereign_autonomy,
                                                    toposophic_level: 0,
                                                    clock_rate_log10: 0,
                                                    transapient_caps: 0,
                                                };
                                                if p.is_well_formed() {
                                                    valid += 1;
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
    }
    (raw, valid)
}

/// Exact closed-form count of fixed-clock well-formed `MindProfile`s at representable tier `level_s` (`0..=63`),
/// plus theoretical unbounded growth `(profiles, ordered_pairs)` when each tier unlocks `bits_per_tier` capabilities.
///
/// Exact fixed-clock representable derivation:
/// - Valid `(substrate, copyability, mergeable, topology)` 4-tuples = `87`
///   (`21` biological + `33` cybernetic + `33` digital, after excluding `(Biological, AlphaClassical)`,
///    non-copyable `Dividual`, `NoMerge` `Dividual`, and non-`Composable` `GestaltMerged`).
/// - `ValenceGrade` = `3`; `(pausable, self_preservation, self_replication)` = `2^3 = 8`.
/// - At `S = 0`: `9` valid `(sapience, sophonce, sovereign_autonomy)` triples -> `87 * 3 * 8 * 9 = 18,792` profiles.
/// - At `1 <= S <= 63`: `sapience = Deliberative`, `sophonce = Architectural`, `sovereign_autonomy` in `{false, true}` (`2` triples),
///   and `transapient_caps` has `2^(8 * min(S, 4))` representable masks in `MindCode(u64)`:
///   `87 * 3 * 8 * 2 * 2^(8 * min(S, 4)) = 4,176 * 2^(8 * min(S, 4))` profiles (`1,069,056` at `S = 1`).
pub const fn exact_representable_profiles_at_s_level(level_s: u8) -> Option<(u128, u128)> {
    if level_s > 63 {
        return None;
    }
    let valid_substrate_tuples: u128 = 87;
    let valence_and_flags: u128 = 3 * 8; // 24
    let profiles = if level_s == 0 {
        valid_substrate_tuples * valence_and_flags * 9
    } else {
        let cap_bits = if level_s >= 4 { 32 } else { (level_s as u32) * 8 };
        valid_substrate_tuples * valence_and_flags * 2 * (1u128 << cap_bits)
    };
    Some((profiles, profiles * profiles))
}

/// Computes `(profile_count_at_level_s, ordered_pair_count_at_level_s)` in the unbounded model where
/// each singularity tier `1..=s` unlocks `bits_per_tier` independent transapient capability dimensions
/// on top of the `4,176` valid fixed-clock transapient base profiles (`S >= 1`).
pub fn combinatorial_protocol_growth(
    level_s: u32,
    s1_base_profiles: u128,
    bits_per_tier: u32,
) -> Option<(u128, u128)> {
    if level_s == 0 {
        return exact_representable_profiles_at_s_level(0);
    }
    let exp = level_s.checked_mul(bits_per_tier)?;
    let factor = 1u128.checked_shl(exp)?;
    let profiles = s1_base_profiles.checked_mul(factor)?;
    let pairs = profiles.checked_mul(profiles)?;
    Some((profiles, pairs))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_archetypes_are_well_formed_and_roundtrip_pack() {
        assert_eq!(std::mem::size_of::<MindCode>(), 8);
        assert_eq!(std::mem::size_of::<MindProfile>(), 40);
        for arch in MindProfile::canonical_archetypes() {
            assert_eq!(arch.validate(), Ok(()), "archetype {} failed validation", arch.name);
            let packed = arch.try_encode().expect("try_encode must succeed");
            let unpacked = MindProfile::decode(packed, arch.name).expect("decode must succeed");
            assert_eq!(arch, unpacked, "bit-packing bijection failed for {}", arch.name);
        }
    }

    #[test]
    fn ill_formed_profiles_are_rejected_with_exact_errors() {
        let mut bio_alpha = MindProfile::baseline_human();
        bio_alpha.copyability = CopyFidelity::AlphaClassical;
        assert_eq!(
            bio_alpha.validate(),
            Err(ProfileError::BiologicalCannotBeAlphaClassical)
        );

        let mut unclonable_div = MindProfile::polariser_quantum_mind();
        unclonable_div.topology = IdentityTopology::Dividual;
        assert_eq!(
            unclonable_div.validate(),
            Err(ProfileError::NonCopyableCannotBeDividual)
        );

        let mut destructive_div = MindProfile::forkable_upload();
        destructive_div.copyability = CopyFidelity::DestructiveTransferOnly;
        assert_eq!(
            destructive_div.validate(),
            Err(ProfileError::NonCopyableCannotBeDividual)
        );

        let mut s64 = MindProfile::s1_transapient();
        s64.toposophic_level = 64;
        assert_eq!(
            s64.try_encode(),
            Err(ProfileError::ToposophicLevelOutOfRange(64))
        );

        let mut leaky_s0 = MindProfile::baseline_human();
        leaky_s0.transapient_caps = 1;
        assert_eq!(
            leaky_s0.validate(),
            Err(ProfileError::TransapientCapsExceedToposophicLevel { level: 0, caps: 1 })
        );

        let mut fake_s1 = MindProfile::baseline_human();
        fake_s1.toposophic_level = 1;
        assert_eq!(
            fake_s1.validate(),
            Err(ProfileError::TransapientRequiresArchitecturalSophonce)
        );
    }

    #[test]
    fn s0_enumeration_and_closed_form_combinatorics_agree_to_the_single_profile() {
        let (raw, valid) = count_well_formed_s0_profiles();
        assert_eq!(raw, 62_208);
        assert_eq!(valid, 18_792);
        assert_eq!(
            exact_representable_profiles_at_s_level(0),
            Some((18_792, 18_792 * 18_792))
        );
        // Exhaustively verify the S=1 base count (with transapient_caps = 0) equals 4,176,
        // so with 256 masks S=1 has 4,176 * 256 = 1,069,056 exact valid fixed-clock profiles.
        let mut s1_base = 0u128;
        for sentience in ValenceGrade::ALL {
            for sapience in AgencyGrade::ALL {
                for sophonce in MetacogGrade::ALL {
                    for substrate in SubstrateKind::ALL {
                        for copyability in CopyFidelity::ALL {
                            for pausable in [false, true] {
                                for mergeable in MergeMode::ALL {
                                    for topology in IdentityTopology::ALL {
                                        for self_preservation in [false, true] {
                                            for self_replication in [false, true] {
                                                for sovereign_autonomy in [false, true] {
                                                    let p = MindProfile {
                                                        name: "s1",
                                                        sentience,
                                                        sapience,
                                                        sophonce,
                                                        substrate,
                                                        copyability,
                                                        pausable,
                                                        mergeable,
                                                        topology,
                                                        self_preservation,
                                                        self_replication,
                                                        sovereign_autonomy,
                                                        toposophic_level: 1,
                                                        clock_rate_log10: 0,
                                                        transapient_caps: 0,
                                                    };
                                                    if p.is_well_formed() {
                                                        s1_base += 1;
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
        }
        assert_eq!(s1_base, 4_176);
        assert_eq!(
            exact_representable_profiles_at_s_level(1),
            Some((1_069_056, 1_069_056 * 1_069_056))
        );
        let (_, pairs_s1) = combinatorial_protocol_growth(1, 4_176, 8).unwrap();
        let (_, pairs_s3) = combinatorial_protocol_growth(3, 4_176, 8).unwrap();
        // Each +1 S-level with 8 new bits multiplies ordered encounter pairs by 2^16 = 65,536.
        assert_eq!(pairs_s3 / pairs_s1, 1u128 << 32);
    }
}
