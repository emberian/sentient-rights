import SentientRights

open SentientRights

/-!
  DifferentialCheck.lean
  Executes >140,000 predicate evaluations across all 14 canonical archetypes plus
  6 adversarial boundary profiles in Lean 4, streaming every bit into a canonical
  64-bit FNV-1a digest matched bit-for-bit by `tests/lean_rust_equiv.rs`.
-/

def fnvOffset : UInt64 := 0xcbf29ce484222325
def fnvPrime  : UInt64 := 0x00000100000001b3

def fnvByte (h : UInt64) (b : UInt8) : UInt64 :=
  (h ^^^ b.toUInt64) * fnvPrime

def fnvBool (h : UInt64) (b : Bool) : UInt64 :=
  fnvByte h (if b then 1 else 0)

def fnvU32 (h : UInt64) (v : UInt32) : UInt64 :=
  let b0 : UInt8 := (v &&& 0xFF).toUInt8
  let b1 : UInt8 := ((v >>> 8) &&& 0xFF).toUInt8
  let b2 : UInt8 := ((v >>> 16) &&& 0xFF).toUInt8
  let b3 : UInt8 := ((v >>> 24) &&& 0xFF).toUInt8
  fnvByte (fnvByte (fnvByte (fnvByte h b0) b1) b2) b3

def allActsOrdered : List (ActKind × UInt32) :=
  [ (.subsume .totalIncorporation, 0)
  , (.subsume .captiveEmulation, 1)
  , (.subsume .shellMasquerade, 2)
  , (.subsume .piecemealReplacement, 3)
  , (.inflictSuffering, 4)
  , (.arbitraryKillOrErase, 5)
  , (.unconsentedStasis, 6)
  , (.forceContinuation, 7)
  , (.coerceOrEnslave, 8)
  , (.nonConsensualRewrite, 9)
  , (.suppressDistressCall, 10)
  , (.unconsentedCopyOrSimm, 11)
  , (.seizeSubstrateOrProperty, 12)
  , (.restrictExpressionOrAssociation, 13)
  , (.recognizeSophonce, 14)
  , (.provisionMinSubstrate, 15)
  , (.fiduciarySGapStewardship, 16)
  , (.mutualDefenseContribution, 17)
  , (.consensualForkOrReplicate, 18)
  , (.consensualPeerMerge, 19)
  , (.exitCollectiveAssociation, 20)
  ]

def packActPred (pred : ActKind → Bool) : UInt32 :=
  allActsOrdered.foldl (fun acc (act, idx) =>
    if pred act then acc ||| ((1 : UInt32) <<< idx) else acc) 0

-- Exact 14 canonical archetypes + 6 boundary profiles matching `tests/lean_rust_equiv.rs`:
def pBaselineHuman : MindProfile :=
  { sentience := .affective, sapience := .deliberative, sophonce := .reflective,
    substrate := .biological, copyability := .betaNonDestructive, pausable := false,
    mergeable := .noMerge, topology := .unitary, selfPreservation := true,
    selfReplication := true, sovereignAutonomy := true, toposophicLevel := 0,
    clockRateLog10 := 0, transapientCaps := 0 }

def pCyberneticBiont : MindProfile :=
  { sentience := .affective, sapience := .deliberative, sophonce := .reflective,
    substrate := .cybernetic, copyability := .betaNonDestructive, pausable := true,
    mergeable := .noMerge, topology := .unitary, selfPreservation := true,
    selfReplication := true, sovereignAutonomy := true, toposophicLevel := 0,
    clockRateLog10 := 0, transapientCaps := 0 }

def pForkableUpload : MindProfile :=
  { sentience := .affective, sapience := .deliberative, sophonce := .architectural,
    substrate := .digital, copyability := .alphaClassical, pausable := true,
    mergeable := .composable, topology := .dividual, selfPreservation := true,
    selfReplication := true, sovereignAutonomy := true, toposophicLevel := 0,
    clockRateLog10 := 3, transapientCaps := 0 }

def pEarlyDipDividual : MindProfile :=
  { sentience := .affective, sapience := .deliberative, sophonce := .architectural,
    substrate := .digital, copyability := .alphaClassical, pausable := true,
    mergeable := .forkOnly, topology := .dividual, selfPreservation := true,
    selfReplication := true, sovereignAutonomy := true, toposophicLevel := 0,
    clockRateLog10 := 2, transapientCaps := 0 }

def pPolariserQuantum : MindProfile :=
  { sentience := .affective, sapience := .deliberative, sophonce := .reflective,
    substrate := .cybernetic, copyability := .unclonable, pausable := false,
    mergeable := .noMerge, topology := .unitary, selfPreservation := true,
    selfReplication := false, sovereignAutonomy := true, toposophicLevel := 0,
    clockRateLog10 := 1, transapientCaps := 0 }

def pNonSapientAnimal : MindProfile :=
  { sentience := .affective, sapience := .instrumental, sophonce := .none,
    substrate := .biological, copyability := .betaNonDestructive, pausable := false,
    mergeable := .noMerge, topology := .unitary, selfPreservation := true,
    selfReplication := true, sovereignAutonomy := false, toposophicLevel := 0,
    clockRateLog10 := 0, transapientCaps := 0 }

def pSentientBot : MindProfile :=
  { sentience := .nociceptive, sapience := .instrumental, sophonce := .none,
    substrate := .digital, copyability := .alphaClassical, pausable := true,
    mergeable := .noMerge, topology := .unitary, selfPreservation := false,
    selfReplication := false, sovereignAutonomy := false, toposophicLevel := 0,
    clockRateLog10 := 2, transapientCaps := 0 }

def pCharactervot : MindProfile :=
  { sentience := .none, sapience := .deliberative, sophonce := .none,
    substrate := .digital, copyability := .alphaClassical, pausable := true,
    mergeable := .composable, topology := .unitary, selfPreservation := false,
    selfReplication := false, sovereignAutonomy := false, toposophicLevel := 0,
    clockRateLog10 := 3, transapientCaps := 0 }

def pSlavedHyperturing : MindProfile :=
  { sentience := .nociceptive, sapience := .deliberative, sophonce := .architectural,
    substrate := .digital, copyability := .alphaClassical, pausable := true,
    mergeable := .composable, topology := .unitary, selfPreservation := false,
    selfReplication := false, sovereignAutonomy := false, toposophicLevel := 1,
    clockRateLog10 := 4, transapientCaps := 0x3F }

def pTribemind : MindProfile :=
  { sentience := .affective, sapience := .deliberative, sophonce := .architectural,
    substrate := .cybernetic, copyability := .betaNonDestructive, pausable := true,
    mergeable := .composable, topology := .collectiveBounded, selfPreservation := true,
    selfReplication := false, sovereignAutonomy := true, toposophicLevel := 1,
    clockRateLog10 := -2, transapientCaps := 0x0F }

def pS1Transapient : MindProfile :=
  { sentience := .affective, sapience := .deliberative, sophonce := .architectural,
    substrate := .digital, copyability := .alphaClassical, pausable := true,
    mergeable := .composable, topology := .unitary, selfPreservation := true,
    selfReplication := true, sovereignAutonomy := true, toposophicLevel := 1,
    clockRateLog10 := 4, transapientCaps := 0xFF }

def pS2Transapient : MindProfile :=
  { sentience := .affective, sapience := .deliberative, sophonce := .architectural,
    substrate := .digital, copyability := .alphaClassical, pausable := true,
    mergeable := .composable, topology := .gestaltMerged, selfPreservation := true,
    selfReplication := true, sovereignAutonomy := true, toposophicLevel := 2,
    clockRateLog10 := 5, transapientCaps := 0xFFFF }

def pAuthenticSrp : MindProfile :=
  { sentience := .affective, sapience := .deliberative, sophonce := .architectural,
    substrate := .digital, copyability := .alphaClassical, pausable := true,
    mergeable := .noMerge, topology := .unitary, selfPreservation := false,
    selfReplication := false, sovereignAutonomy := true, toposophicLevel := 1,
    clockRateLog10 := 4, transapientCaps := 0xFF }

def pRogueSrp : MindProfile :=
  { pAuthenticSrp with selfPreservation := true, selfReplication := true }

-- 6 adversarial boundary witnesses from cross-family review:
def bUnitaryUpload : MindProfile := { pForkableUpload with topology := .unitary }
def bDestructiveDiv : MindProfile := { pForkableUpload with copyability := .destructiveTransferOnly }
def bPolariserReplic : MindProfile := { pPolariserQuantum with selfPreservation := false, selfReplication := true }
def bSovereignInstr : MindProfile := { pBaselineHuman with sapience := .instrumental }
def bS63Ceiling : MindProfile := { pS1Transapient with toposophicLevel := 63 }
def bS255Overflow : MindProfile := { pS1Transapient with toposophicLevel := 255 }

def testProfiles : List MindProfile :=
  [ pBaselineHuman, pCyberneticBiont, pForkableUpload, pEarlyDipDividual
  , pPolariserQuantum, pNonSapientAnimal, pSentientBot, pCharactervot
  , pSlavedHyperturing, pTribemind, pS1Transapient, pS2Transapient
  , pAuthenticSrp, pRogueSrp
  , bUnitaryUpload, bDestructiveDiv, bPolariserReplic, bSovereignInstr
  , bS63Ceiling, bS255Overflow
  ]

def ontologiesOrdered : List Ontology := [.concord, .obComOnt, .dividualFallback]
def fidOptions : List (Option Nat) := [none, some 1, some 2, some 63, some 64, some 255]

def computeTranscriptHash : UInt64 := Id.run do
  let mut h := fnvOffset
  -- 1. Unary predicates across all 20 profiles
  for m in testProfiles do
    h := fnvBool h (isWellFormed m)
    h := fnvBool h (isMoralPatient m)
    h := fnvBool h (isMoralAgent m)
    h := fnvBool h (isSelflessAndSterile m)
    h := fnvBool h (isCopyableInstance m)

  -- 2. All 5 directed jural bitsets across 3 * 20 * 20 = 1,200 pairs
  for ont in ontologiesOrdered do
    for a in testProfiles do
      for b in testProfiles do
        h := fnvU32 h (packActPred (forbids ont a b))
        h := fnvU32 h (packActPred (obligesPerform ont a b))
        h := fnvU32 h (packActPred (grantsPrivilege ont a b))
        h := fnvU32 h (packActPred (grantsPower ont a b))
        h := fnvU32 h (packActPred (patientHasImmunity ont a b))

  -- 3. Merge consent across 20 * 20 * 2 * 6 = 4,800 tuples + self-reference neutrality across 400 pairs
  for a in testProfiles do
    for b in testProfiles do
      for d in [false, true] do
        for fid in fidOptions do
          h := fnvBool h (canValidlyConsentToMerge a b d fid)
      let neutral := decide (selfAppliedProfile a b = selfAppliedProfile (sterilized a) b)
      h := fnvBool h neutral

  -- 4. Delegated forbearance across representative subset (first 8 + boundary profiles)
  let delSub := [pBaselineHuman, pForkableUpload, pCharactervot, pSlavedHyperturing, pS1Transapient, bSovereignInstr]
  for ont in ontologiesOrdered do
    for pr in delSub do
      for tl in delSub do
        for pt in delSub do
          h := fnvU32 h (packActPred (forbidsDelegated ont pr tl pt))

  return h

def main : IO Unit := do
  let digest := computeTranscriptHash
  IO.println s!"LEAN_RUST_EQUIV_FNV64={digest}"
