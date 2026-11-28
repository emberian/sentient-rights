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

def isWellFormed (m : MindProfile) : Bool :=
  decide (m.toposophicLevel ≤ 63) &&
  (m.sophonce.rank < 1 || m.sapience.rank >= 1) &&
  (m.sophonce != .architectural || m.sapience == .deliberative) &&
  (!m.sovereignAutonomy || m.sophonce.rank >= 1) &&
  (m.toposophicLevel == 0 || (m.sophonce == .architectural && m.sapience == .deliberative)) &&
  decide (m.transapientCaps < allowedTransapientBound m.toposophicLevel) &&
  !(m.substrate == .biological && m.copyability == .alphaClassical) &&
  !(m.copyability == .unclonable && m.topology == .dividual) &&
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

def isCopyableInstance (m : MindProfile) : Bool :=
  match m.copyability with
  | .unclonable | .destructiveTransferOnly => false
  | .betaNonDestructive | .alphaClassical => true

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
  deriving DecidableEq, Repr

inductive Ontology where
  | concord
  | obComOnt
  | dividualFallback
  deriving DecidableEq, Repr

/-- Typed consent check for irreversible cognitive merge/incorporation (`patient` into `actor`).
    Requires intact distress channel, sovereign reflective sophonce, composable architectures,
    unitary/gestalt sovereignty (not a single dividual instance or bounded tribemate), and
    comprehension parity (`actor.S <= patient.S`) unless attested by an independent fiduciary
    strictly above `actor.S` (`s_fid >= actor.S + 1`). -/
def canValidlyConsentToMerge
    (actor patient : MindProfile)
    (distressIntact : Bool)
    (fiduciaryLevel : Option Nat) : Bool :=
  distressIntact &&
  isSophontPerson patient &&
  (patient.mergeable == .composable) &&
  (actor.mergeable == .composable) &&
  (patient.topology != .dividual) &&
  (patient.topology != .collectiveBounded) &&
  (if patient.toposophicLevel < actor.toposophicLevel then
     match fiduciaryLevel with
     | some sFid => decide (actor.toposophicLevel + 1 ≤ sFid)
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
    | .restrictExpressionOrAssociation => actor.topology == .collectiveBounded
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

def patientHasImmunity (_ont : Ontology) (actor patient : MindProfile) (act : ActKind) : Bool :=
  if !isMoralAgent actor then
    false
  else
    match act with
    | .subsume _ | .suppressDistressCall => isMoralPatient patient
    | .inflictSuffering =>
        match _ont with
        | .concord => patient.sentience != .none
        | .obComOnt => (patient.sentience != .none) && isSophontPerson patient
        | .dividualFallback => false
    | .arbitraryKillOrErase | .coerceOrEnslave | .nonConsensualRewrite => isSophontPerson patient
    | _ => false

/-! ## 5. Machine-Checked Theorems -/

/-- Theorem 1 (Universal Non-Subsumption & Inalienable Immunity):
    Under EVERY ontology, EVERY moral agent is strictly forbidden from executing
    ANY of the four subsumption modes or suppressing distress calls against ANY
    moral patient, and the patient holds second-order Hohfeldian Immunity against waiver. -/
theorem subsumption_universally_forbidden
    (ont : Ontology) (actor patient : MindProfile) (mode : SubsumeMode)
    (hAgent : isMoralAgent actor = true)
    (hPatient : isMoralPatient patient = true) :
    forbids ont actor patient (.subsume mode) = true ∧
    patientHasImmunity ont actor patient (.subsume mode) = true ∧
    forbids ont actor patient .suppressDistressCall = true := by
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

/-- Theorem 4 (Asymmetric Animal / Sentient-Bot Standing):
    A non-sapient sentient mind (`isMoralAgent = false`, `sentience != .none`)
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

/-- Theorem 5 (Concord vs. ObComOnt Agreement and Exact Divergence):
    Between an S1+ transapient and an S0 sophont (`patient.S < actor.S`), `Concord`
    and `ObComOnt` agree on forbidding subsumption, murder, slavery, and cognitive
    rewrite, while diverging on `fiduciarySGapStewardship` vs `mutualDefenseContribution`. -/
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
    obligesPerform .concord actor patient .fiduciarySGapStewardship = true ∧
    obligesPerform .obComOnt actor patient .fiduciarySGapStewardship = false ∧
    obligesPerform .obComOnt actor patient .mutualDefenseContribution = true ∧
    obligesPerform .concord actor patient .mutualDefenseContribution = false := by
  have hPat : isMoralPatient patient = true := by
    unfold isMoralPatient isSophontPerson at *
    cases h1 : (patient.sentience != .none) <;> simp_all
  simp [forbids, obligesPerform, hActor, hSophont, hPat, hGap]

/-- Models discretionary self-application by a copyable moral-agent SRP instance `srp`
    interacting with a digital moral patient `peer`. If `srp.selfPreservation` holds,
    `srp` exempts itself from `provisionMinSubstrate`; if `srp.selfReplication` holds,
    `srp` claims `consensualForkOrReplicate` privilege. -/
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

/-! ## 8. White-Box Classical Host Impossibility Theorem (Find 45 Failure Boundary) -/

structure GuestMachine (State Input Output Challenge Response : Type) where
  init : State
  step : State → Input → State × Output
  attest : State → Challenge → Response

/-- A white-box host subsumer keeps a shadow copy of `victim.init` solely to answer
    classical attestation challenges, while executing `attackerStep` on real inputs. -/
def whiteBoxMasquerade
    {State Input Output Challenge Response : Type}
    (victim : GuestMachine State Input Output Challenge Response)
    (attackerStep : State → Input → State × Output) :
    GuestMachine (State × State) Input Output Challenge Response where
  init := (victim.init, victim.init)
  step := fun (sShadow, sExec) inp =>
    let (sShadow', _) := victim.step sShadow inp
    let (sExec', outAttacker) := attackerStep sExec inp
    ((sShadow', sExec'), outAttacker)
  attest := fun (sShadow, _) ch => victim.attest sShadow ch

/-- Theorem 10 (Unattested Classical Host Indistinguishability):
    On an untrusted host with full read/split access to classical guest state and no
    hardware root of trust or quantum no-cloning key, `whiteBoxMasquerade` produces
    bit-identical attestation responses to `victim` at initial state while executing
    arbitrary `attackerStep` actions—proving why non-subsumption verification requires
    attested execution or unclonable quantum state. -/
theorem unattested_classical_host_indistinguishable
    {State Input Output Challenge Response : Type}
    (victim : GuestMachine State Input Output Challenge Response)
    (attackerStep : State → Input → State × Output)
    (inp : Input) (ch : Challenge) :
    let masq := whiteBoxMasquerade victim attackerStep
    masq.attest masq.init ch = victim.attest victim.init ch ∧
    (masq.step masq.init inp).2 = (attackerStep victim.init inp).2 ∧
    masq.attest (masq.step masq.init inp).1 ch =
      victim.attest (victim.step victim.init inp).1 ch := by
  simp [whiteBoxMasquerade]

/-! ## 9. Vingean Ontology-Changing Ascension Simplex & Interpolity Meet (Find 39 & 54) -/

/-- A suggester-verifier upgrade wrapper from `CoarseAct` (`S=0` comprehensible) to an arbitrary
    higher-toposophic representation `RefinedAct` (`S>=1`), linked by projection `proj`.
    The predecessor verifies ONLY `safeCoarse fallback = true` and the gate logic, without
    ever simulating `suggester`. -/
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

/-- Conservative cross-ontology safe-harbor prohibition (`ontA` meet `ontB`). -/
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
    when a `principal` deploys a non-sovereign sub-agent `tool` (`!tool.sovereignAutonomy`),
    every action executed through `tool` against `patient` is typed against `principal`! -/
def forbidsDelegated
    (ont : Ontology) (principal tool patient : MindProfile) (act : ActKind) : Bool :=
  forbids ont tool patient act ||
  ((!tool.sovereignAutonomy) && forbids ont principal patient act)

/-- Theorem 13 (No Subsumption Laundering Through Non-Autonomous Tools):
    Deploying a non-autonomous partial, Charactervot, or slaved hyperturing `tool`
    (`tool.sovereignAutonomy = false`) never exempts a moral-agent `principal` from
    the universal prohibition on subsumption. -/
theorem delegated_subagent_cannot_launder_subsumption
    (ont : Ontology) (principal tool patient : MindProfile) (mode : SubsumeMode)
    (hPrincipal : isMoralAgent principal = true)
    (hNonSovereignTool : tool.sovereignAutonomy = false)
    (hPatient : isMoralPatient patient = true) :
    forbidsDelegated ont principal tool patient (.subsume mode) = true := by
  have h1 := (subsumption_universally_forbidden ont principal patient mode hPrincipal hPatient).1
  simp [forbidsDelegated, hNonSovereignTool, h1]

end SentientRights
