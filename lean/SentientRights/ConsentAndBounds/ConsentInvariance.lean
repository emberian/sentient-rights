module

public import SentientRights.ConsentAndBounds.ConsentGame
public import SentientRights.Refinement.Observed

@[expose] public section

namespace SentientRights.ConsentAndBounds

open SentientRights.SynthesisArena

variable {W W' Obs Probe : Type} {n : Nat}

/-- Read a concrete consent position through an abstraction of its world. -/
def ConsentState.mapWorld (abs : W' → W) (t : ConsentState W' Probe n) : ConsentState W Probe n :=
  ⟨abs t.world, t.left, t.status, t.answer, t.hint⟩

theorem advance_mapWorld (abs : W' → W) (probe : Probe → W → Bool) (safeW : W → Bool)
    (t : ConsentState W' Probe n) (c : Move Probe) (u : Option Probe) :
    (advance (fun p w => probe p (abs w)) (fun w => safeW (abs w)) t c u).mapWorld abs =
      advance probe safeW (t.mapWorld abs) c u := by
  obtain ⟨w, l, st, a, h⟩ := t
  cases st <;> cases c <;> simp only [advance, ConsentState.mapWorld]
  all_goals first | rfl | (by_cases hl : l = 0 <;> simp [hl])

variable [Fintype Probe]

/-- A change of representation of the world that keeps what matters. The
concrete world has more detail than the patient's model of it. The patient's
observation, every probe and the safety of the act all factor through the
abstraction, and the actor has no messages in the concrete world that the
model did not allow. Then the concrete consent game simulates the model. -/
def faithfulRepresentation (abs : W' → W) (π : W → Obs) (probe : Probe → W → Bool)
    (safeW : W → Bool) (n : Nat) (H : Hinting W Probe) (H' : Hinting W' Probe)
    (hints : ∀ w, H'.allowed w ⊆ H.allowed (abs w)) :
    ObsSim (consentArena probe safeW n H) (patientView π)
      (consentArena (fun p w => probe p (abs w)) (fun w => safeW (abs w)) n H')
      (patientView (fun w => π (abs w)))
      (fun s t => s = t.mapWorld abs) where
  seen := id
  enc := id
  dec := id
  dec_enc _ := rfl
  seen_related r := by subst r; rfl
  safe r h := by subst r; exact h
  requests _ := rfl
  controls _ _ _ _ _ := Finset.mem_univ _
  respond r _ _ c _ u hu := ⟨u, by subst r; exact hints _ hu, by
    subst r; exact (advance_mapWorld abs probe safeW _ c u).symm⟩

/-- Substrate invariance for consent, as a theorem with its conditions. A
strategy by which the patient validly consents in its model of the world
does so, unchanged up to bookkeeping, in every concrete world the model
faithfully represents. -/
theorem consent_survives_faithful_representation (abs : W' → W) (π : W → Obs)
    (probe : Probe → W → Bool) (safeW : W → Bool) (n : Nat) (H : Hinting W Probe)
    (H' : Hinting W' Probe) (hints : ∀ w, H'.allowed w ⊆ H.allowed (abs w)) (o : Obs)
    (σ : ObsStrategy (PatientView Obs Probe n) Unit (Move Probe))
    (wins : (consentArena probe safeW n H).ObsWins (patientView π) σ (opening π n H o)) :
    (consentArena (fun p w => probe p (abs w)) (fun w => safeW (abs w)) n H').ObsWins
      (patientView (fun w => π (abs w)))
      ((faithfulRepresentation abs π probe safeW n H H' hints).transport σ)
      (opening (fun w => π (abs w)) n H' o) := by
  refine (faithfulRepresentation abs π probe safeW n H H' hints).transports_obsWins σ _ _ ?_ wins
  rintro t ⟨hπ, hl, hs, ha, hh⟩
  exact ⟨t.mapWorld abs, ⟨hπ, hl, hs, ha, hints _ hh⟩, rfl⟩

/-- The condition on safety is needed. A model with one world in which the
act is safe lets the patient consent at once. A concrete world with a second,
unsafe state that the model does not distinguish admits no strategy at all
without checking, so nothing can carry the model's strategy across. -/
theorem unfaithful_representation_loses_consent :
    (∃ σ, (consentArena (fun (_ : Unit) (_ : Unit) => false) (fun _ => true) 0 Hinting.silent).ObsWins
        (patientView (fun _ => ())) σ (opening (fun _ => ()) 0 Hinting.silent ())) ∧
    ¬ ∃ σ, (consentArena (fun (_ : Unit) (w : Bool) => w) (fun w => w) 0 Hinting.silent).ObsWins
        (patientView (fun _ => ())) σ (opening (fun _ => ()) 0 Hinting.silent ()) := by
  constructor
  · exact (consent_without_checking_iff (fun _ : Unit => ()) (fun (_ : Unit) (_ : Unit) => false)
      (fun _ => true) ()).mpr (fun _ _ _ _ => rfl)
  · rw [consent_without_checking_iff (fun _ : Bool => ()) (fun (_ : Unit) (w : Bool) => w) (fun w => w) ()]
    intro h
    exact Bool.noConfusion (h true false rfl rfl)

end SentientRights.ConsentAndBounds

end
