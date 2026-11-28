module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic

@[expose] public section

namespace SentientRights

/-- A round resolves one move per party. Histories can be carried in the state;
observations then select the part of that history available to each party. -/
structure EncounterGame (Party State Obs SubjectId Move : Type*) where
  available : Party → State → Set Move
  idle : Party → Move
  idle_available : ∀ p s, idle p ∈ available p s
  step : State → (Party → Move) → State
  obs : Party → State → Obs
  stock : State → Nat
  clock : Party → State → Nat
  deadline : Party → State → Option Nat
  subjects : State → Finset SubjectId

namespace EncounterGame

variable {P S O I A : Type*} (M : EncounterGame P S O I A)

def Indistinguishable (p : P) (s t : S) := M.obs p s = M.obs p t

abbrev Policy (P S A : Type*) := P → S → A

def IsObservationUniform (view : P → S → O) (σ : Policy P S A) :=
  ∀ p s t, view p s = view p t → σ p s = σ p t

def Admissible (σ : Policy P S A) := ∀ p s, σ p s ∈ M.available p s

/-- Free coordinates include every admissible move of every outside party. -/
def Follows (C : Set P) (σ : Policy P S A) (s : S) (m : P → A) :=
  (∀ p, m p ∈ M.available p s) ∧ ∀ p ∈ C, m p = σ p s

inductive Reach (C : Set P) (σ : Policy P S A) (s : S) : S → Prop
  | start : Reach C σ s s
  | next {t m} : Reach C σ s t → M.Follows C σ t m → Reach C σ s (M.step t m)

def EffectiveWith {V : Type*} (view : P → S → V) (C : Set P) (s : S) (X : Set S) :=
  ∃ σ, M.Admissible σ ∧ IsObservationUniform view σ ∧
    ∀ m, M.Follows C σ s m → M.step s m ∈ X

abbrev Effective := M.EffectiveWith M.obs

def InvariantWith {V : Type*} (view : P → S → V) (C : Set P) (s : S) (X : Set S) :=
  ∃ σ, M.Admissible σ ∧ IsObservationUniform view σ ∧ ∀ t, M.Reach C σ s t → t ∈ X

abbrev InvariantEffective := M.InvariantWith M.obs

theorem effective_mono {C D : Set P} {X Y : Set S} {s : S}
    (hC : C ⊆ D) (hX : X ⊆ Y) (h : M.Effective C s X) : M.Effective D s Y := by
  obtain ⟨σ, ha, hu, hw⟩ := h
  exact ⟨σ, ha, hu, fun m hm => hX (hw m ⟨hm.1, fun p hp => hm.2 p (hC hp)⟩)⟩

theorem invariant_mono {C D : Set P} {X Y : Set S} {s : S}
    (hC : C ⊆ D) (hX : X ⊆ Y) (h : M.InvariantEffective C s X) :
    M.InvariantEffective D s Y := by
  obtain ⟨σ, ha, hu, hw⟩ := h
  refine ⟨σ, ha, hu, fun t ht => hX (hw t ?_)⟩
  induction ht with
  | start => exact .start
  | next _ hm ih => exact .next ih ⟨hm.1, fun p hp => hm.2 p (hC hp)⟩

theorem uniform_of_refinement {V W : Type*} {fine : P → S → V} {coarse : P → S → W}
    (refines : ∀ p s t, fine p s = fine p t → coarse p s = coarse p t)
    {σ : Policy P S A} (h : IsObservationUniform coarse σ) : IsObservationUniform fine σ :=
  fun p s t e => h p s t (refines p s t e)

theorem effective_of_refinement {V W : Type*} {fine : P → S → V} {coarse : P → S → W}
    (refines : ∀ p s t, fine p s = fine p t → coarse p s = coarse p t)
    {C s X} (h : M.EffectiveWith coarse C s X) : M.EffectiveWith fine C s X := by
  obtain ⟨σ, ha, hu, hw⟩ := h
  exact ⟨σ, ha, uniform_of_refinement refines hu, hw⟩

theorem invariant_of_refinement {V W : Type*} {fine : P → S → V} {coarse : P → S → W}
    (refines : ∀ p s t, fine p s = fine p t → coarse p s = coarse p t)
    {C s X} (h : M.InvariantWith coarse C s X) : M.InvariantWith fine C s X := by
  obtain ⟨σ, ha, hu, hw⟩ := h
  exact ⟨σ, ha, uniform_of_refinement refines hu, hw⟩

end EncounterGame
end SentientRights

end
