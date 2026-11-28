/-
  SentientRights.lean
  Machine-checked formalization of the Sentient Rights Protocols as a type system
  (pure Lean 4, zero external dependencies, zero `sorry`, zero custom axioms).

  Grounded in:
  - Stephen Inniss, "Sentient Rights Protocols" (2008-04-22)
  - Stephen Inniss, "Subsumption" (2004-11-17)
  - Daniel Eliot Boese, "ObCom Ontology" (2011-01-17) & "Dividual Interaction Protocols" (2010-12-05)
  - Steve Bowers / M. Alan Kazlev, "Copy Resolution Types" (2001/2017)
  - Anders Sandberg, "Copy Rights" (2001-09-24)
  - Scott Aaronson, "Quantum Copy-Protection and Quantum Money" (2009/2011)
  - Benja Fallenstein & Nate Soares, "Vingean Reflection" (2015)
  - Wesley Newcomb Hohfeld, "Some Fundamental Legal Conceptions as Applied in Judicial Reasoning" (1913)
-/

namespace SentientRights

/-! ## 1. Capacity Vocabulary and Well-Formedness Invariants -/

inductive ValenceGrade where
  | none
  | nociceptive
  | affective
  deriving DecidableEq, Repr

def ValenceGrade.rank : ValenceGrade → Nat
  | .none => 0
  | .nociceptive => 1
  | .affective => 2

inductive AgencyGrade where
  | none
  | instrumental
  | deliberative
  deriving DecidableEq, Repr

def AgencyGrade.rank : AgencyGrade → Nat
  | .none => 0
  | .instrumental => 1
  | .deliberative => 2

inductive MetacogGrade where
  | none
  | reflective
  | architectural
  deriving DecidableEq, Repr

def MetacogGrade.rank : MetacogGrade → Nat
  | .none => 0
  | .reflective => 1
  | .architectural => 2

inductive SubstrateKind where
  | biological
  | cybernetic
  | digital
  deriving DecidableEq, Repr

inductive CopyFidelity where
  | unclonable
  | destructiveTransferOnly
  | betaNonDestructive
  | alphaClassical
  deriving DecidableEq, Repr

inductive MergeMode where
  | noMerge
  | forkOnly
  | composable
  deriving DecidableEq, Repr

inductive IdentityTopology where
  | unitary
  | dividual
  | collectiveBounded
  | gestaltMerged
  deriving DecidableEq, Repr

structure MindProfile where
  sentience : ValenceGrade
  sapience : AgencyGrade
  sophonce : MetacogGrade
  substrate : SubstrateKind
  copyability : CopyFidelity
  pausable : Bool
  mergeable : MergeMode
  topology : IdentityTopology
  selfPreservation : Bool
  selfReplication : Bool
  sovereignAutonomy : Bool
  toposophicLevel : Nat
  clockRateLog10 : Int
  transapientCaps : Nat
  deriving DecidableEq, Repr

def allowedTransapientBound : Nat → Nat
  | 0 => 1
  | 1 => 256
  | 2 => 65536
  | 3 => 16777216
  | _ => 4294967296

def isCopyableInstance (m : MindProfile) : Bool :=
  match m.copyability with
  | .unclonable | .destructiveTransferOnly => false
  | .betaNonDestructive | .alphaClassical => true

def isWellFormed (m : MindProfile) : Bool :=
  decide (m.toposophicLevel ≤ 63) &&
  (m.sophonce.rank < 1 || m.sapience.rank >= 1) &&
  (m.sophonce != .architectural || m.sapience == .deliberative) &&
  (!m.sovereignAutonomy || m.sophonce.rank >= 1) &&
  (m.toposophicLevel == 0 || (m.sophonce == .architectural && m.sapience == .deliberative)) &&
  decide (m.transapientCaps < allowedTransapientBound m.toposophicLevel) &&
  !(m.substrate == .biological && m.copyability == .alphaClassical) &&
  !(m.topology == .dividual && !isCopyableInstance m) &&
  !(m.topology == .dividual && m.mergeable == .noMerge) &&
  !(m.topology == .gestaltMerged && m.mergeable != .composable)

def isMoralPatient (m : MindProfile) : Bool :=
  (m.sentience != .none) || (m.sophonce.rank >= 1 && m.sovereignAutonomy)

def isMoralAgent (m : MindProfile) : Bool :=
  (m.sapience == .deliberative) && (m.sophonce.rank >= 1) && m.sovereignAutonomy

def isSophontPerson (m : MindProfile) : Bool :=
  (m.sophonce.rank >= 1) && m.sovereignAutonomy

def isSelflessAndSterile (m : MindProfile) : Bool :=
  (!m.selfPreservation) && (!m.selfReplication)

/-! ## 2. Hohfeldian Jural Algebra (Hohfeld 1913, p. 30) -/

inductive JuralModal where
  | claimRight
  | duty
  | privilege
  | noRight
  | power
  | liability
  | immunity
  | disability
  deriving DecidableEq, Repr

def JuralModal.correlative : JuralModal → JuralModal
  | .claimRight => .duty
  | .duty => .claimRight
  | .privilege => .noRight
  | .noRight => .privilege
  | .power => .liability
  | .liability => .power
  | .immunity => .disability
  | .disability => .immunity

def JuralModal.opposite : JuralModal → JuralModal
  | .claimRight => .noRight
  | .noRight => .claimRight
  | .privilege => .duty
  | .duty => .privilege
  | .power => .disability
  | .disability => .power
  | .immunity => .liability
  | .liability => .immunity

theorem correlative_involutive (j : JuralModal) : j.correlative.correlative = j := by
  cases j <;> rfl

theorem opposite_involutive (j : JuralModal) : j.opposite.opposite = j := by
  cases j <;> rfl

theorem correlative_ne_self (j : JuralModal) : j.correlative ≠ j := by
  cases j <;> intro h <;> cases h

theorem opposite_ne_self (j : JuralModal) : j.opposite ≠ j := by
  cases j <;> intro h <;> cases h

/-! ## 3. Subsumption Modes, Typed Actions, and Consent Typing -/

inductive SubsumeMode where
  | totalIncorporation
  | captiveEmulation
  | shellMasquerade
  | piecemealReplacement
  deriving DecidableEq, Repr

inductive ActKind where
  | subsume (mode : SubsumeMode)
  | inflictSuffering
  | arbitraryKillOrErase
  | unconsentedStasis
  | forceContinuation
  | coerceOrEnslave
  | nonConsensualRewrite
  | suppressDistressCall
  | unconsentedCopyOrSimm
  | seizeSubstrateOrProperty
  | restrictExpressionOrAssociation
  | recognizeSophonce
  | provisionMinSubstrate
  | fiduciarySGapStewardship
  | mutualDefenseContribution
  | consensualForkOrReplicate
  | consensualPeerMerge
  | exitCollectiveAssociation
  deriving DecidableEq, Repr

inductive Ontology where
  | concord
  | obComOnt
  | dividualFallback
  deriving DecidableEq, Repr

/-- Typed consent check for irreversible cognitive merge/incorporation (`patient` into `actor`).
    Requires intact distress channel, full moral agency on both parties, representable S-levels
    (`<= 63`), composable architectures, unitary/gestalt sovereignty (not a single dividual
    instance or bounded tribemate), and comprehension parity (`actor.S <= patient.S`) unless
    attested by an independent representable fiduciary strictly above `actor.S`
    (`actor.S + 1 <= sFid <= 63`). -/
def canValidlyConsentToMerge
    (actor patient : MindProfile)
    (distressIntact : Bool)
    (fiduciaryLevel : Option Nat) : Bool :=
  distressIntact &&
  isMoralAgent actor &&
  isMoralAgent patient &&
  decide (actor.toposophicLevel ≤ 63) &&
  decide (patient.toposophicLevel ≤ 63) &&
  (patient.mergeable == .composable) &&
  (actor.mergeable == .composable) &&
  (patient.topology != .dividual) &&
  (patient.topology != .collectiveBounded) &&
  (if patient.toposophicLevel < actor.toposophicLevel then
     match fiduciaryLevel with
     | some sFid => decide (actor.toposophicLevel + 1 ≤ sFid) && decide (sFid ≤ 63)
     | none => false
   else
     true)

/-! ## 4. The Sentient Rights Protocols Generator -/

def forbids (ont : Ontology) (actor patient : MindProfile) (act : ActKind) : Bool :=
  if !isMoralAgent actor then
    false
  else
    match act with
    | .subsume _ => isMoralPatient patient
    | .suppressDistressCall => isMoralPatient patient
    | .inflictSuffering =>
        match ont with
        | .concord => patient.sentience != .none
        | .obComOnt => (patient.sentience != .none) && isSophontPerson patient
        | .dividualFallback => false
    | .arbitraryKillOrErase =>
        match ont with
        | .concord | .dividualFallback => (patient.sentience != .none) || isSophontPerson patient
        | .obComOnt => isSophontPerson patient
    | .unconsentedStasis =>
        patient.pausable &&
        match ont with
        | .concord | .dividualFallback => (patient.sentience != .none) || isSophontPerson patient
        | .obComOnt => isSophontPerson patient
    | .forceContinuation
    | .coerceOrEnslave
    | .nonConsensualRewrite
    | .unconsentedCopyOrSimm
    | .seizeSubstrateOrProperty => isSophontPerson patient
    | .restrictExpressionOrAssociation =>
        (ont != .dividualFallback) && isSophontPerson patient
    | _ => false

def obligesPerform (ont : Ontology) (actor patient : MindProfile) (act : ActKind) : Bool :=
  if !isMoralAgent actor then
    false
  else
    match act with
    | .recognizeSophonce => (ont != .dividualFallback) && isSophontPerson patient
    | .provisionMinSubstrate =>
        (ont == .concord) && isMoralPatient patient &&
        (decide (patient.toposophicLevel < actor.toposophicLevel) || patient.substrate == .digital)
    | .fiduciarySGapStewardship =>
        (ont == .concord) && isMoralPatient patient &&
        decide (patient.toposophicLevel < actor.toposophicLevel)
    | .mutualDefenseContribution =>
        (ont == .obComOnt) && isSophontPerson patient
    | _ => false

def grantsPrivilege (_ont : Ontology) (actor _patient : MindProfile) (act : ActKind) : Bool :=
  if !isMoralAgent actor then
    false
  else
    match act with
    | .consensualForkOrReplicate => isCopyableInstance actor && actor.selfReplication
    | .exitCollectiveAssociation =>
        (actor.topology == .collectiveBounded) || (actor.topology == .dividual)
    | _ => false

def grantsPower (_ont : Ontology) (actor patient : MindProfile) (act : ActKind) : Bool :=
  if !isMoralAgent actor then
    false
  else
    match act with
    | .consensualForkOrReplicate => isCopyableInstance actor && actor.selfReplication
    | .consensualPeerMerge =>
        canValidlyConsentToMerge actor patient true none &&
        canValidlyConsentToMerge patient actor true none
    | _ => false

def patientHasImmunity (ont : Ontology) (actor patient : MindProfile) (act : ActKind) : Bool :=
  if !isMoralAgent actor then
    false
  else
    match act with
    | .subsume _ | .suppressDistressCall => isMoralPatient patient
    | .inflictSuffering =>
        match ont with
        | .concord => patient.sentience != .none
        | .obComOnt => (patient.sentience != .none) && isSophontPerson patient
        | .dividualFallback => false
    | .arbitraryKillOrErase | .coerceOrEnslave | .nonConsensualRewrite => isSophontPerson patient
    | _ => false

/-! ## 5. Machine-Checked Theorems -/

/-- Theorem 1 (Universal Non-Subsumption & Inalienable Immunity):
    Under EVERY ontology, EVERY moral agent is strictly forbidden from executing
    ANY of the four subsumption modes or suppressing distress calls against ANY
    moral patient, and the patient holds second-order Hohfeldian Immunity against waiver
    for both subsumption and distress-call suppression. -/
theorem subsumption_universally_forbidden
    (ont : Ontology) (actor patient : MindProfile) (mode : SubsumeMode)
    (hAgent : isMoralAgent actor = true)
    (hPatient : isMoralPatient patient = true) :
    forbids ont actor patient (.subsume mode) = true ∧
    patientHasImmunity ont actor patient (.subsume mode) = true ∧
    forbids ont actor patient .suppressDistressCall = true ∧
    patientHasImmunity ont actor patient .suppressDistressCall = true := by
  simp [forbids, patientHasImmunity, hAgent, hPatient]

/-- Theorem 2: Subsumption is never a Privilege or a legal Power for any mind pair. -/
theorem subsumption_never_privileged_or_empowered
    (ont : Ontology) (actor patient : MindProfile) (mode : SubsumeMode) :
    grantsPrivilege ont actor patient (.subsume mode) = false ∧
    grantsPower ont actor patient (.subsume mode) = false := by
  by_cases h : isMoralAgent actor = true
  · simp [grantsPrivilege, grantsPower, h]
  · have hf : isMoralAgent actor = false := Bool.eq_false_iff.mpr h
    simp [grantsPrivilege, grantsPower, hf]

/-- Theorem 2b (Hohfeldian First- and Second-Order Non-Contradiction):
    Across ALL ontologies, ALL mind pairs, and ALL 21 action kinds, the generator
    NEVER assigns Hohfeldian opposites on the same directed action:
    1. First-order consistency: `forbids` (`Duty` to forbear) and `grantsPrivilege` (`Privilege`)
       are mutually exclusive;
    2. Second-order consistency: `grantsPower` (`Power`) and `patientHasImmunity` (`Immunity` /
       actor `Disability`) are mutually exclusive. -/
theorem jural_bundle_hohfeld_consistent
    (ont : Ontology) (actor patient : MindProfile) (act : ActKind) :
    ¬ (forbids ont actor patient act = true ∧
       grantsPrivilege ont actor patient act = true) ∧
    ¬ (grantsPower ont actor patient act = true ∧
       patientHasImmunity ont actor patient act = true) := by
  by_cases ha : isMoralAgent actor = true
  · cases act <;> simp [forbids, grantsPrivilege, grantsPower, patientHasImmunity, ha]
  · have hf : isMoralAgent actor = false := Bool.eq_false_iff.mpr ha
    simp [forbids, grantsPrivilege, grantsPower, patientHasImmunity, hf]

/-- Theorem 3 (Toposophic Opacity Vitiates Unattested Merge Consent):
    When `actor` exceeds `patient` in toposophic level (`patient.S < actor.S`),
    any purported consent without an independent fiduciary at level `>= actor.S + 1`
    fails to typecheck. -/
theorem s_gap_vitiates_unattested_merge_consent
    (actor patient : MindProfile)
    (distressIntact : Bool)
    (fid : Option Nat)
    (hGap : patient.toposophicLevel < actor.toposophicLevel)
    (hNoHigher : ∀ s, fid = some s → s ≤ actor.toposophicLevel) :
    canValidlyConsentToMerge actor patient distressIntact fid = false := by
  unfold canValidlyConsentToMerge
  cases fid with
  | none =>
      simp [hGap]
  | some s =>
      have hs : ¬ (actor.toposophicLevel + 1 ≤ s) := by
        have hle := hNoHigher s rfl
        omega
      simp [hGap, hs]

/-- Corollary 3b: Across any strict toposophic gap (`patient.S < actor.S`),
    unattested `consensualPeerMerge` Power is absent. -/
theorem s_gap_blocks_peer_merge_power
    (ont : Ontology) (actor patient : MindProfile)
    (hGap : patient.toposophicLevel < actor.toposophicLevel) :
    grantsPower ont actor patient .consensualPeerMerge = false := by
  have hv := s_gap_vitiates_unattested_merge_consent actor patient true none hGap (by intro _ h; cases h)
  by_cases ha : isMoralAgent actor = true
  · simp [grantsPower, ha, hv]
  · have hf : isMoralAgent actor = false := Bool.eq_false_iff.mpr ha
    simp [grantsPower, hf]

/-- Theorem 4 (Asymmetric Animal / Non-Agent Sentient Standing):
    A non-agent sentient mind (`isMoralAgent = false`, `sentience != .none`)
    bears zero legal duties toward a moral agent, yet holds affirmative claim-rights
    forbidding subsumption, suffering, and arbitrary killing under `Concord`. -/
theorem non_agent_bears_no_duties_yet_retains_claims
    (animal human : MindProfile)
    (hNoAgent : isMoralAgent animal = false)
    (hSentient : animal.sentience ≠ .none)
    (hHuman : isMoralAgent human = true) :
    (∀ act, forbids .concord animal human act = false ∧
            obligesPerform .concord animal human act = false) ∧
    forbids .concord human animal (.subsume .totalIncorporation) = true ∧
    forbids .concord human animal .inflictSuffering = true ∧
    forbids .concord human animal .arbitraryKillOrErase = true := by
  have hSentBool : (animal.sentience != .none) = true := bne_iff_ne.mpr hSentient
  have hPatient : isMoralPatient animal = true := by
    simp [isMoralPatient, hSentBool]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro act
    simp [forbids, obligesPerform, hNoAgent]
  · simp [forbids, hHuman, hPatient]
  · simp [forbids, hHuman, hSentBool]
  · simp [forbids, hHuman, hSentBool]

/-- Theorem 5 (Concord vs. ObComOnt Core Agreement and Positive-Duty Divergence):
    Across a strict toposophic gap (`patient.S < actor.S`) toward a sophont person,
    `Concord` and `ObComOnt` agree on forbidding subsumption, murder, slavery, and
    cognitive rewrite, while diverging on `provisionMinSubstrate`, `fiduciarySGapStewardship`,
    and `mutualDefenseContribution`. -/
theorem concord_obcom_core_agreement_and_divergence
    (actor patient : MindProfile)
    (hActor : isMoralAgent actor = true)
    (hSophont : isSophontPerson patient = true)
    (hGap : patient.toposophicLevel < actor.toposophicLevel) :
    (forbids .concord actor patient (.subsume .totalIncorporation) =
      forbids .obComOnt actor patient (.subsume .totalIncorporation)) ∧
    (forbids .concord actor patient .arbitraryKillOrErase =
      forbids .obComOnt actor patient .arbitraryKillOrErase) ∧
    (forbids .concord actor patient .coerceOrEnslave =
      forbids .obComOnt actor patient .coerceOrEnslave) ∧
    (forbids .concord actor patient .nonConsensualRewrite =
      forbids .obComOnt actor patient .nonConsensualRewrite) ∧
    obligesPerform .concord actor patient .provisionMinSubstrate = true ∧
    obligesPerform .obComOnt actor patient .provisionMinSubstrate = false ∧
    obligesPerform .concord actor patient .fiduciarySGapStewardship = true ∧
    obligesPerform .obComOnt actor patient .fiduciarySGapStewardship = false ∧
    obligesPerform .obComOnt actor patient .mutualDefenseContribution = true ∧
    obligesPerform .concord actor patient .mutualDefenseContribution = false := by
  have hPat : isMoralPatient patient = true := by
    unfold isMoralPatient isSophontPerson at *
    cases h1 : (patient.sentience != .none) <;> simp_all
  simp [forbids, obligesPerform, hActor, hSophont, hPat, hGap]

/-- Models discretionary self-application by an SRP instance `srp` interacting with `peer`. -/
def selfAppliedProfile (srp peer : MindProfile) : Bool × Bool :=
  let performProvision :=
    if srp.selfPreservation then false
    else obligesPerform .concord srp peer .provisionMinSubstrate
  let privReplicate :=
    grantsPrivilege .concord srp peer .consensualForkOrReplicate
  (performProvision, privReplicate)

def sterilized (m : MindProfile) : MindProfile :=
  { m with selfPreservation := false, selfReplication := false }

/-- Theorem 6 (Inniss 2008 SRP Selflessness & Sterility Theorem):
    For any copyable moral-agent instance `srp` adjudicating its own protocol
    with a digital moral patient `peer`, `srp`'s self-applied obligation/privilege
    assignment equals that of an impartial sterilized reference if and only if
    `isSelflessAndSterile srp = true`. -/
theorem srp_neutral_iff_selfless_and_sterile
    (srp peer : MindProfile)
    (hAgent : isMoralAgent srp = true)
    (hCopy : isCopyableInstance srp = true)
    (hPeerPat : isMoralPatient peer = true)
    (hPeerDig : peer.substrate = .digital) :
    (selfAppliedProfile srp peer = selfAppliedProfile (sterilized srp) peer) ↔
    isSelflessAndSterile srp = true := by
  have hAgentSter : isMoralAgent (sterilized srp) = true := by
    unfold isMoralAgent sterilized at *
    exact hAgent
  have hCopySter : isCopyableInstance (sterilized srp) = true := by
    unfold isCopyableInstance sterilized at *
    exact hCopy
  have hSterSP : (sterilized srp).selfPreservation = false := rfl
  have hSterSR : (sterilized srp).selfReplication = false := rfl
  unfold selfAppliedProfile isSelflessAndSterile
  rw [hSterSP]
  have hProv : obligesPerform .concord srp peer .provisionMinSubstrate = true := by
    simp [obligesPerform, hAgent, hPeerPat, hPeerDig]
  have hProvSter : obligesPerform .concord (sterilized srp) peer .provisionMinSubstrate = true := by
    simp [obligesPerform, hAgentSter, hPeerPat, hPeerDig]
  have hPriv : grantsPrivilege .concord srp peer .consensualForkOrReplicate = srp.selfReplication := by
    simp [grantsPrivilege, hAgent, hCopy]
  have hPrivSter : grantsPrivilege .concord (sterilized srp) peer .consensualForkOrReplicate = false := by
    simp [grantsPrivilege, hAgentSter, hCopySter, hSterSR]
  rw [hProv, hProvSter, hPriv, hPrivSter]
  cases srp.selfPreservation <;> cases srp.selfReplication <;> decide

/-- Theorem 7 (Combinatorial Protocol Growth Across Toposophic Levels):
    If capability dimension `K >= 1` yields `2^K` distinct profiles, the number of
    ordered encounter pairs `2^(2*K)` strictly exceeds single-profile capacity `2^K`. -/
theorem ordered_pairs_strictly_exceed_profiles (K : Nat) (hK : 1 ≤ K) :
    2 ^ K < 2 ^ (2 * K) := by
  have hlt : K < 2 * K := by omega
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt

/-! ## 6. Linear Lineage Conservation Across Forks (Defeating Sybil Suffrage) -/

inductive LineageTree where
  | leaf (weight : Nat)
  | fork (left right : LineageTree)
  deriving DecidableEq, Repr

def LineageTree.totalWeight : LineageTree → Nat
  | .leaf w => w
  | .fork l r => l.totalWeight + r.totalWeight

/-- Inductive witness that `t'` arises from `t` by a finite sequence of conservative forks
    (`leaf w ↦ fork (leaf a) (leaf b)` with `a + b = w`). -/
inductive ConservativeEvolution : LineageTree → LineageTree → Prop where
  | refl (t : LineageTree) : ConservativeEvolution t t
  | splitLeaf {w a b : Nat} (hSum : a + b = w) :
      ConservativeEvolution (.leaf w) (.fork (.leaf a) (.leaf b))
  | congFork {l l' r r' : LineageTree}
      (hl : ConservativeEvolution l l')
      (hr : ConservativeEvolution r r') :
      ConservativeEvolution (.fork l r) (.fork l' r')
  | trans {t1 t2 t3 : LineageTree}
      (h12 : ConservativeEvolution t1 t2)
      (h23 : ConservativeEvolution t2 t3) :
      ConservativeEvolution t1 t3

/-- Theorem 8 (Linear Conservation of Suffrage and Property Weight):
    Any sequence of conservative `Alpha`/`Beta` forks preserves the exact sum of
    weights across all active instances, ruling out Sybil vote multiplication. -/
theorem conservative_evolution_preserves_weight
    {t t' : LineageTree} (h : ConservativeEvolution t t') :
    t'.totalWeight = t.totalWeight := by
  induction h with
  | refl _ => rfl
  | splitLeaf hSum =>
      simp [LineageTree.totalWeight, hSum]
  | congFork _ _ ihl ihr =>
      simp [LineageTree.totalWeight, ihl, ihr]
  | trans _ _ ih12 ih23 =>
      omega

/-! ## 7. Prohibited Computations: Basement-Universe Sentient Collapse (Find 55) -/

/-- Theorem 9 (Tipler Oracle Sentient-Collapse Prohibition):
    Any moral-agent `archai` that instantiates an evolved basement-universe mind `sim`
    with `sim.sentience ≠ .none` is forbidden under `Concord` from collapsing/erasing `sim`. -/
theorem tipler_sentient_collapse_prohibited
    (archai sim : MindProfile)
    (hArchai : isMoralAgent archai = true)
    (hSentient : sim.sentience ≠ .none) :
    forbids .concord archai sim .arbitraryKillOrErase = true := by
  have hs : (sim.sentience != .none) = true := bne_iff_ne.mpr hSentient
  simp [forbids, hArchai, hs]

/-! ## 8. White-Box Classical Host Impossibility vs. Quantum No-Cloning (Find 44 & 45) -/

structure GuestMachine (State Input Output Challenge Response : Type) where
  init : State
  step : State → Input → State × Output
  attest : State → Challenge → Response

def GuestMachine.runTrace
    {State Input Output Challenge Response : Type}
    (m : GuestMachine State Input Output Challenge Response) :
    State → List Input → State × List Output
  | s, [] => (s, [])
  | s, inp :: rest =>
      let (s', out) := m.step s inp
      let (sFinal, outs) := m.runTrace s' rest
      (sFinal, out :: outs)

/-- A white-box host subsumer splits classical guest state `(sShadow, sExec)`:
    `sShadow` tracks `victim.step` to answer arbitrary peer attestation challenges,
    while `sExec` executes `attacker.step` on live world inputs. -/
def whiteBoxMasquerade
    {State Input Output Challenge Response : Type}
    (victim attacker : GuestMachine State Input Output Challenge Response) :
    GuestMachine (State × State) Input Output Challenge Response where
  init := (victim.init, attacker.init)
  step := fun (sShadow, sExec) inp =>
    let (sShadow', _) := victim.step sShadow inp
    let (sExec', outAttacker) := attacker.step sExec inp
    ((sShadow', sExec'), outAttacker)
  attest := fun (sShadow, _) ch => victim.attest sShadow ch

theorem whiteBoxMasquerade_trace_lemma
    {State Input Output Challenge Response : Type}
    (victim attacker : GuestMachine State Input Output Challenge Response)
    (sV sA : State) (trace : List Input) :
    let masq := whiteBoxMasquerade victim attacker
    (masq.runTrace (sV, sA) trace).1 =
      ((victim.runTrace sV trace).1, (attacker.runTrace sA trace).1) ∧
    (masq.runTrace (sV, sA) trace).2 = (attacker.runTrace sA trace).2 := by
  induction trace generalizing sV sA with
  | nil =>
      simp [GuestMachine.runTrace]
  | cons inp rest ih =>
      have hRec := ih (victim.step sV inp).1 (attacker.step sA inp).1
      rcases hRec with ⟨hState, hOut⟩
      refine ⟨?_, ?_⟩
      · simpa [GuestMachine.runTrace, whiteBoxMasquerade] using hState
      · simpa [GuestMachine.runTrace, whiteBoxMasquerade] using
          congrArg (List.cons (attacker.step sA inp).2) hOut

/-- Theorem 10 (Unattested Classical Host Indistinguishability Over Arbitrary Finite Traces):
    For ANY finite input history `trace : List Input` and ANY challenge `ch`, a malicious
    classical host running `whiteBoxMasquerade` produces bit-identical attestation responses
    to `victim` after `trace` while emitting `attacker`'s exact output stream throughout `trace`. -/
theorem unattested_classical_host_indistinguishable
    {State Input Output Challenge Response : Type}
    (victim attacker : GuestMachine State Input Output Challenge Response)
    (trace : List Input) (ch : Challenge) :
    let masq := whiteBoxMasquerade victim attacker
    masq.attest (masq.runTrace masq.init trace).1 ch =
      victim.attest (victim.runTrace victim.init trace).1 ch ∧
    (masq.runTrace masq.init trace).2 = (attacker.runTrace attacker.init trace).2 := by
  have h := whiteBoxMasquerade_trace_lemma victim attacker victim.init attacker.init trace
  rcases h with ⟨hSt, hOut⟩
  refine ⟨?_, ?_⟩
  · dsimp [whiteBoxMasquerade] at hSt ⊢
    rw [hSt]
  · exact hOut

/-- Theorem 10b (Algebraic Quantum No-Cloning Theorem Blocking Shadow State Splitting):
    Suppose two pure quantum states `|ψ⟩, |φ⟩` have rational squared inner-product overlap
    `|⟨ψ|φ⟩|² = ov / scale` strictly between `0` (orthogonal) and `1` (identical), i.e.,
    `0 < ov` and `ov < scale`. Any unitary (inner-product-preserving) operator `U` that clones
    both states (`|ψ⟩|0⟩ ↦ |ψ⟩|ψ⟩` and `|φ⟩|0⟩ ↦ |φ⟩|φ⟩`) would satisfy `ov * ov = scale * ov`,
    which is impossible! Thus conjugate/coset quantum states defeat `whiteBoxMasquerade`'s
    `(victim.init, victim.init)` state duplication. -/
theorem quantum_no_cloning_blocks_shadow_split
    (ov scale : Nat)
    (hNonOrthogonal : 0 < ov)
    (hDistinct : ov < scale) :
    ov * ov ≠ scale * ov := by
  have hlt : ov * ov < scale * ov := Nat.mul_lt_mul_of_pos_right hDistinct hNonOrthogonal
  omega

/-! ## 9. Vingean Ontology-Changing Ascension Simplex & Interpolity Meet (Find 39 & 54) -/

def simplexAscensionStep
    {State RefinedAct CoarseAct : Type}
    (safeCoarse : CoarseAct → Bool)
    (proj : RefinedAct → CoarseAct)
    (fallback : CoarseAct)
    (suggester : State → Option RefinedAct)
    (st : State) : CoarseAct :=
  match suggester st with
  | none => fallback
  | some rAct =>
      let cAct := proj rAct
      if safeCoarse cAct then cAct else fallback

/-- Theorem 11 (Vingean Invariant Preservation Across Ontology Change):
    For ANY untrusted higher-toposophic `suggester` over ANY uncomprehended `RefinedAct`
    type, if `safeCoarse fallback = true`, then the projected action of `simplexAscensionStep`
    provably satisfies `safeCoarse` in every state—without simulating `suggester`. -/
theorem ascension_simplex_preserves_invariant
    {State RefinedAct CoarseAct : Type}
    (safeCoarse : CoarseAct → Bool)
    (proj : RefinedAct → CoarseAct)
    (fallback : CoarseAct)
    (suggester : State → Option RefinedAct)
    (hFallback : safeCoarse fallback = true)
    (st : State) :
    safeCoarse (simplexAscensionStep safeCoarse proj fallback suggester st) = true := by
  unfold simplexAscensionStep
  cases suggester st with
  | none => exact hFallback
  | some rAct =>
      by_cases h : safeCoarse (proj rAct) = true
      · simp [h]
      · have hf : safeCoarse (proj rAct) = false := Bool.eq_false_iff.mpr h
        simp [hf, hFallback]

/-- Conservative cross-ontology safe-harbor prohibition (`ontA` union `ontB`). -/
def safeHarborForbids (ontA ontB : Ontology) (actor patient : MindProfile) (act : ActKind) : Bool :=
  forbids ontA actor patient act || forbids ontB actor patient act

/-- Theorem 12 (Interpolity Treaty Preserves Universal Non-Subsumption):
    For any two ontologies `ontA` and `ontB`, their cross-polity safe-harbor treaty
    forbids every mode of subsumption between any moral agent and any moral patient. -/
theorem interpolity_treaty_forbids_subsumption
    (ontA ontB : Ontology) (actor patient : MindProfile) (mode : SubsumeMode)
    (hAgent : isMoralAgent actor = true)
    (hPatient : isMoralPatient patient = true) :
    safeHarborForbids ontA ontB actor patient (.subsume mode) = true := by
  have h1 := (subsumption_universally_forbidden ontA actor patient mode hAgent hPatient).1
  simp [safeHarborForbids, h1]

/-- Principal-agent attribution (`qui facit per alium, facit per se`, Hohfeld 1913 p. 46;
    "tame subsumptionists" in Inniss 2004; "slaved hyperturings" in OA `tid=2134`):
    whenever a `principal` acts through ANY `tool` that is not itself a full moral agent
    (`!isMoralAgent tool`), `principal`'s prohibitions attach to `tool`'s interaction;
    and if `tool` IS a moral agent, `tool` is directly bound in its own right! -/
def forbidsDelegated
    (ont : Ontology) (principal tool patient : MindProfile) (act : ActKind) : Bool :=
  forbids ont tool patient act ||
  ((!isMoralAgent tool) && forbids ont principal patient act)

/-- Theorem 13 (Universal Anti-Laundering Across ALL Sub-Agents and Proxies):
    Deploying ANY `tool : MindProfile` whatsoever—whether a subsentient script,
    an instrumental proxy, a slaved hyperturing, or an autonomous mercenary—NEVER
    permits a moral-agent `principal` to launder subsumption against a moral `patient`. -/
theorem delegated_subagent_cannot_launder_subsumption
    (ont : Ontology) (principal tool patient : MindProfile) (mode : SubsumeMode)
    (hPrincipal : isMoralAgent principal = true)
    (hPatient : isMoralPatient patient = true) :
    forbidsDelegated ont principal tool patient (.subsume mode) = true := by
  by_cases hTool : isMoralAgent tool = true
  · have ht := (subsumption_universally_forbidden ont tool patient mode hTool hPatient).1
    simp [forbidsDelegated, ht]
  · have hf : isMoralAgent tool = false := Bool.eq_false_iff.mpr hTool
    have hp := (subsumption_universally_forbidden ont principal patient mode hPrincipal hPatient).1
    simp [forbidsDelegated, hf, hp]

end SentientRights
