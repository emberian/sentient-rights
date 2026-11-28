module

public import SentientRights.Refinement.Alternating
public import SentientRights.Synthesis.Duties

@[expose] public section

namespace SentientRights.Refinement
open EncounterGame Contracts

section Transport

variable {P S T O O' I J A B L L' : Type*} [DecidableEq P] [Fintype P]
  {M : EncounterGame P S O I A} {N : EncounterGame P T O' J B}
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [∀ p s, DecidablePred (· ∈ M.available p s)] [∀ p t, DecidablePred (· ∈ N.available p t)]

/-- A simulation that carries a label carries every function of it. -/
def AltSim.relabel {C : Set P} {R : S → T → Prop} {l : S → L} {l' : T → L}
    (f : AltSim C R M N l l') (g : L → L') : AltSim C R M N (g ∘ l) (g ∘ l') :=
  { f with labels := fun r => congrArg g (f.labels r) }

/-- Refinement meets synthesis. If the specification game has perfect
information and the mechanism coalition wins it, then at every related
implementation state the same coalition wins the implementation, and it does
so with a strategy that reads only its own observations there. -/
theorem AltSim.transports_synthesis {C : Finset P} {R : S → T → Prop} {safeM : S → Bool}
    {safeN : T → Bool} (f : AltSim (C : Set P) R M N safeM safeN)
    (perfect : ∀ p, Function.Injective (M.obs p)) {s : S} {t : T} (r : R s t)
    (win : s ∈ (M.protectionArena ∅ C safeM).winningRegion) :
    N.InvariantEffective (C : Set P) t {v | safeN v = true} ∧
      t ∈ (N.protectionArena ∅ C safeN).winningRegion := by
  obtain ⟨σ, adm, _, inv⟩ := (winning_iff_invariant s).mp win
  have source : M.InvariantEffective (C : Set P) s (safeM ⁻¹' {true}) :=
    ⟨σ, adm, fun p a b e => by rw [perfect p e], inv⟩
  have target := f.transports_invariant {true} r source
  exact ⟨target, (winning_iff_invariant t).mpr
    (N.invariant_of_refinement (fine := fun _ => id) (coarse := N.obs)
      (fun p _ _ e => congrArg (N.obs p) e) target)⟩

end Transport

/-- The ideal functionality of a transfer: `d` ticks of service happen, one
per round, whatever anyone does. Nothing can go wrong in it. -/
def idealTransfer (d : Nat) : EncounterGame Bool (Fin (d+1)) (Fin (d+1)) Nat Bool where
  available _ _ := Set.univ
  idle _ := false
  idle_available _ _ := trivial
  step k _ := TransferState.spend k 1
  obs _ := id
  stock _ := 0
  clock _ k := d - k.val
  deadline _ _ := some d
  subjects _ := {0}

instance (d : Nat) (p : Bool) (k : Fin (d+1)) : DecidablePred (· ∈ (idealTransfer d).available p k) :=
  fun _ => isTrue trivial

/-- The implementation state matches the ideal countdown, is still served,
and the reserve covers what remains. -/
def FundedAt {d r : Nat} (k : Fin (d+1)) (t : TransferState d 0 r) : Prop :=
  t.first = k ∧ t.served = true ∧ t.debt ≤ t.balance.val

/-- A funded reserve deployment alternating-refines the ideal transfer for
the custodian. The label is the remaining tick count together with the
service flag, so the implementation keeps the ideal schedule tick for tick:
this refinement does not allow stuttering. The custodian's translated move is
to draw from the reserve; the host's wire is left to the host. -/
def fundedRefinement (d r : Nat) :
    AltSim ({true} : Set Bool) (FundedAt (d := d) (r := r)) (idealTransfer d)
      (TransferState.interface d 0 r).encounter
      (fun k => (k, true)) (fun t => (t.first, t.served)) where
  read _ t := t.first
  encode p _ a := if p then true else a
  read_uniform _ _ _ h := congrArg TransferState.first h
  encode_uniform _ _ _ _ := rfl
  read_related r _ _ := r.1.symm
  legal _ _ _ _ := trivial
  move_legal _ _ _ _ _ := trivial
  labels r := Prod.ext r.1.symm r.2.1.symm
  respond {s t} r a _ m hm := ⟨a, ⟨fun _ => trivial, fun _ _ => rfl⟩, by
    have draw : m true = true := hm.2 true rfl
    have kept := TransferState.draw_preserves t r.2.2 r.2.1 (m false)
    change FundedAt (TransferState.spend s 1) (t.tick (m true) (m false))
    rw [draw]
    exact ⟨by rw [← r.1]; rfl, kept.1, kept.2⟩⟩

private theorem ideal_wins (d : Nat) (k : Fin (d+1)) :
    k ∈ ((idealTransfer d).protectionArena ∅ {true} (fun _ => true)).winningRegion := by
  apply ((idealTransfer d).protectionArena ∅ {true} (fun _ => true)).F.le_gfp (a := Set.univ) _ trivial
  intro s _
  exact ⟨rfl, fun _ _ => ⟨(idealTransfer d).idle,
    mem_controls.mpr ((idealTransfer d).idle_isProfile _ s), fun _ _ => trivial⟩⟩

/-- The deployment refines the ideal transfer from the moment of the request
exactly when the reserve covers the latency. Sufficiency is the simulation
above. Necessity is the transport theorem read backwards: a refinement would
carry the ideal game's protection to a state the synthesis has shown lost. -/
theorem refines_ideal_transfer_iff_reserve (d r : Nat) :
    (∃ Rel : Fin (d+1) → TransferState d 0 r → Prop,
      Rel (Fin.last d) (TransferState.initial d 0 r) ∧
      Nonempty (AltSim ({true} : Set Bool) Rel (idealTransfer d)
        (TransferState.interface d 0 r).encounter (fun k => (k, true)) (fun t => (t.first, t.served)))) ↔
    d ≤ r := by
  constructor
  · rintro ⟨Rel, start, ⟨f⟩⟩
    have g : AltSim ((({true} : Finset Bool)) : Set Bool) Rel (idealTransfer d)
        (TransferState.interface d 0 r).encounter (fun _ => true) (TransferState.interface d 0 r).safe := by
      rw [Finset.coe_singleton]
      exact f.relabel Prod.snd
    have target := (g.transports_synthesis (fun _ => Function.injective_id) start (ideal_wins d _)).2
    have funded := (TransferState.custodian_alone_protects_iff _).mp
      ((winning_iff_protects (Finset.disjoint_empty_left _) _).mp target)
    simpa [TransferState.initial, TransferState.debt] using funded.2
  · intro enough
    exact ⟨FundedAt, ⟨rfl, rfl, by simpa [TransferState.initial, TransferState.debt] using enough⟩,
      ⟨fundedRefinement d r⟩⟩

end SentientRights.Refinement

end
