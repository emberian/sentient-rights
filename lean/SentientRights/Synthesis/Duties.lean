module

public import SentientRights.Synthesis.Contracts
public import SentientRights.Synthesis.Coalition

@[expose] public section

namespace SentientRights.Contracts
open EncounterGame

namespace ServiceInterface
variable {S : Type*} (E : ServiceInterface S)

instance (p : Bool) (s : S) : DecidablePred (· ∈ E.encounter.available p s) :=
  fun _ => isTrue trivial

/-- The custodian alone, or the custodian together with a host that follows
the contract. -/
def mechanism (cooperative : Bool) : Finset Bool :=
  if cooperative then insert false {true} else {true}

theorem coe_mechanism (cooperative : Bool) :
    ((mechanism cooperative : Finset Bool) : Set Bool) = coalition cooperative := by
  ext p
  cases cooperative <;> cases p <;> simp [mechanism, coalition]

/-- The two-wire arena used for the transfer derivations is the general
coalition arena of the service encounter: same operator, same region. Moving
the host between the mechanism and the adversary is the only difference
between the duty reading and the custody reading. -/
theorem arena_region_eq_coalition_region (cooperative : Bool) :
    (E.arena cooperative).winningRegion =
      (E.encounter.protectionArena ∅ (mechanism cooperative) E.safe).winningRegion := by
  have operators : (E.arena cooperative).F =
      (E.encounter.protectionArena ∅ (mechanism cooperative) E.safe).F := by
    apply OrderHom.ext
    funext X
    ext s
    rw [E.allocation_effectivity cooperative s X, operator_iff_effective, coe_mechanism]
    rfl
  unfold SynthesisArena.winningRegion
  rw [operators]

end ServiceInterface

namespace TransferState
variable {d₁ d₂ R : Nat}

/-- Custody reading, at the level of the encounter game: with the host
adversarial the custodian protects exactly the funded states. -/
theorem custodian_alone_protects_iff (s : TransferState d₁ d₂ R) :
    Protects (interface d₁ d₂ R).encounter ∅ {true} (interface d₁ d₂ R).safe s ↔
      s.served = true ∧ s.debt ≤ s.balance.val := by
  rw [← winning_iff_protects (Finset.disjoint_empty_left _)]
  have alone : ((interface d₁ d₂ R).arena false).winningRegion =
      ((interface d₁ d₂ R).encounter.protectionArena ∅ {true} (interface d₁ d₂ R).safe).winningRegion :=
    (interface d₁ d₂ R).arena_region_eq_coalition_region false
  rw [← alone]
  exact hostile_region_iff s

/-- Duty reading, from the same operator. With no escrow and a pending
transfer the protection is realizable only with the host inside the
mechanism. The general theorem then yields a restriction on the host's own
wire and a finite defeat of the custodian acting alone.
`dual_coalition_synthesis` names the restriction: keeping supply is in the
contract and withdrawing is not. -/
theorem host_is_restricted_when_needed {d : Nat} (pending : 0 < d) :
    let M := (interface d 0 0).encounter
    let safe := (interface d 0 0).safe
    let Joint := M.protectionArena ∅ (insert false {true}) safe
    (∃ t, Joint.ContractReach (initial d 0 0) t ∧ ∃ q ∈ Joint.requests t, ∃ c ∈ Joint.synthesizedContract t q,
        ∃ x ∈ M.available false t, Function.update c false x ∉ Joint.synthesizedContract t q) ∧
    ∃ k ≤ Fintype.card (TransferState d 0 0), ∀ π,
      (M.protectionArena ∅ {true} safe).PlaysLegally π →
        (M.protectionArena ∅ {true} safe).Failure π k [] (initial d 0 0) := by
  intro M safe Joint
  obtain ⟨coop, _, _, hostile⟩ := dual_coalition_synthesis pending
  have joint : ((interface d 0 0).arena true).winningRegion = Joint.winningRegion :=
    (interface d 0 0).arena_region_eq_coalition_region true
  have alone : ((interface d 0 0).arena false).winningRegion =
      (M.protectionArena ∅ {true} safe).winningRegion :=
    (interface d 0 0).arena_region_eq_coalition_region false
  exact needed_party_is_restricted (Finset.notMem_empty _) (by decide)
    (joint ▸ coop) (fun h => hostile (alone ▸ h))

end TransferState
end SentientRights.Contracts

end
