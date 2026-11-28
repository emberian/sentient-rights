module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.List.Count

@[expose] public section

namespace SentientRights.ConsentAndBounds

/-- A unit belongs to exactly one task. Shared work, if present, is already charged to
the guest. Only the incremental cost of a distinct operational policy is charged again. -/
inductive WorkUnit where
  | guest | additional | idle
  deriving DecidableEq

structure RoundWindow where
  nominal : Nat
  rate : Nat
  lag : Nat

def RoundWindow.capacity (w : RoundWindow) : Nat := w.nominal + w.rate * (2 * w.lag)

/-- Work completed before receipt may be arbitrarily large. An unpredictable challenge
requires all credited attestation work after receipt. The current world input also arrives
in this round. A list permits every interleaving of the two kinds of fresh work. -/
structure RoundSchedule where
  beforeArrival : List WorkUnit
  afterArrival : List WorkUnit

def RoundSchedule.Serves (s : RoundSchedule) (guestWork additionalWork : Nat) : Prop :=
  guestWork ≤ s.afterArrival.count .guest ∧ additionalWork ≤ s.afterArrival.count .additional

def RoundSchedule.OnTime (s : RoundSchedule) (w : RoundWindow) : Prop :=
  s.afterArrival.length ≤ w.capacity

def serialSchedule (guestWork additionalWork : Nat) : RoundSchedule :=
  ⟨[], List.replicate guestWork .guest ++ List.replicate additionalWork .additional⟩

theorem serialSchedule_serves (g a : Nat) : (serialSchedule g a).Serves g a := by
  simp [RoundSchedule.Serves, serialSchedule, List.count_replicate]

private theorem disjoint_work_bound (tasks : List WorkUnit) :
    tasks.count .guest + tasks.count .additional ≤ tasks.length := by
  induction tasks with
  | nil => decide
  | cons unit rest ih => cases unit <;> simp_all <;> omega

theorem physical_saturation_blocks_concurrent_shadow (w : RoundWindow) (g a : Nat)
    (saturated : w.capacity < g + a) :
    ¬ ∃ schedule : RoundSchedule, schedule.Serves g a ∧ schedule.OnTime w := by
  rintro ⟨s, ⟨hg, ha⟩, deadline⟩
  have bound := disjoint_work_bound s.afterArrival
  unfold RoundSchedule.OnTime at deadline
  omega

theorem concurrent_work_schedulable_iff (w : RoundWindow) (g a : Nat) :
    (∃ s : RoundSchedule, s.Serves g a ∧ s.OnTime w) ↔ g + a ≤ w.capacity := by
  constructor
  · intro h
    by_contra small
    exact physical_saturation_blocks_concurrent_shadow w g a (by omega) h
  · exact fun enough => ⟨serialSchedule g a, serialSchedule_serves g a, by
      simpa [RoundSchedule.OnTime, serialSchedule] using enough⟩

/-- The verifier observes the input, its own challenge, and the two values on the
mediated channel. World output and the host's work schedule are separate projections. -/
structure Exchange (I Q O R : Type) where
  input : I
  challenge : Q
  attested : O
  response : R

structure AdaptiveVerifier (I Q O R : Type) where
  nextChallenge : List (Exchange I Q O R) → Q

structure RoundOutput (S O R : Type) where
  next : S
  world : O
  attested : O
  response : R
  schedule : RoundSchedule

abbrev Machine (S I Q O R : Type) := S → I → Q → RoundOutput S O R

structure Interaction (I Q O R : Type) where
  transcript : List (Exchange I Q O R)
  worldTrace : List O
  schedules : List RoundSchedule

/-- History passed to the verifier is newest first. All returned traces are chronological. -/
def interact {S I Q O R} (machine : Machine S I Q O R) (v : AdaptiveVerifier I Q O R) :
    S → List (Exchange I Q O R) → List I → Interaction I Q O R
  | _, _, [] => ⟨[], [], []⟩
  | state, h, i :: inputs =>
    let q := v.nextChallenge h
    let result := machine state i q
    let e := ⟨i, q, result.attested, result.response⟩
    let tail := interact machine v result.next (e :: h) inputs
    ⟨e :: tail.transcript, result.world :: tail.worldTrace, result.schedule :: tail.schedules⟩

def verifierTranscript {S I Q O R} (machine : Machine S I Q O R) (v : AdaptiveVerifier I Q O R)
    (state : S) (inputs : List I) := (interact machine v state [] inputs).transcript

/-- The guest computes its next state, action, and challenge response together. -/
abbrev GuestTransition (S I Q O R : Type) := S → I → Q → S × O × R
abbrev WorldPolicy (A I O : Type) := A → I → A × O

def honestGuest {S I Q O R} (guest : GuestTransition S I Q O R) (work : Nat) :
    Machine S I Q O R := fun s i q =>
  let (t, o, r) := guest s i q
  ⟨t, o, o, r, serialSchedule work 0⟩

def whiteBoxShadowHost {S A I Q O R} (guest : GuestTransition S I Q O R)
    (policy : WorldPolicy A I O) (g a : Nat) : Machine (S × A) I Q O R := fun (s, u) i q =>
  let (t, o, r) := guest s i q
  let (u', world) := policy u i
  ⟨(t, u'), world, o, r, serialSchedule g a⟩

def policyTrace {A I O} (policy : WorldPolicy A I O) : A → List I → List O
  | _, [] => []
  | u, i :: inputs => (policy u i).2 :: policyTrace policy (policy u i).1 inputs

section Coupling

variable {S A I Q O R : Type} (guest : GuestTransition S I Q O R) (policy : WorldPolicy A I O)

private theorem couple_interactions (g a : Nat) (v : AdaptiveVerifier I Q O R)
    (inputs : List I) (s : S) (u : A) (h : List (Exchange I Q O R)) :
    interact (whiteBoxShadowHost guest policy g a) v (s, u) h inputs =
      ⟨(interact (honestGuest guest g) v s h inputs).transcript, policyTrace policy u inputs,
       List.replicate inputs.length (serialSchedule g a)⟩ := by
  induction inputs generalizing s u h with
  | nil => rfl
  | cons i inputs ih =>
    simp [interact, whiteBoxShadowHost, honestGuest, policyTrace, ih, List.replicate_succ]

/-- The shadow theorem of the machine model. A host that holds the guest's
transition function and state answers every adaptive challenge exactly as
the honest guest would, while its outputs to the world follow any policy it
likes. No resource assumption is used: `g` and `a` only label the schedule. -/
theorem adaptive_shadow_transcript_identity (g a : Nat) (v : AdaptiveVerifier I Q O R)
    (s : S) (u : A) (inputs : List I) :
    let host := whiteBoxShadowHost guest policy g a
    verifierTranscript host v (s, u) inputs = verifierTranscript (honestGuest guest g) v s inputs ∧
    (interact host v (s, u) [] inputs).worldTrace = policyTrace policy u inputs := by
  dsimp only
  unfold verifierTranscript
  rw [couple_interactions]
  exact ⟨rfl, rfl⟩

/-- The transcript identity together with the arithmetic that the shadow's
declared schedule fits the window. The two halves are independent in this
model: a schedule is a list the host declares, and nothing here makes a
missed deadline change the transcript. -/
theorem adaptive_shadow_masquerade_slack_or_lag (g a : Nat) (w : RoundWindow)
    (enough : g + a ≤ w.capacity) (v : AdaptiveVerifier I Q O R)
    (s : S) (u : A) (inputs : List I) :
    let host := whiteBoxShadowHost guest policy g a
    verifierTranscript host v (s, u) inputs = verifierTranscript (honestGuest guest g) v s inputs ∧
    (interact host v (s, u) [] inputs).worldTrace = policyTrace policy u inputs ∧
    ∀ schedule ∈ (interact host v (s, u) [] inputs).schedules,
      schedule.Serves g a ∧ schedule.OnTime w := by
  have identity := adaptive_shadow_transcript_identity guest policy g a v s u inputs
  dsimp only at identity ⊢
  refine ⟨identity.1, identity.2, ?_⟩
  rw [couple_interactions]
  intro sched mem
  have eq := (List.mem_replicate.mp mem).2
  subst sched
  exact ⟨serialSchedule_serves g a, by simpa [RoundSchedule.OnTime, serialSchedule] using enough⟩

/-- Arithmetic corollary: a lag of `g + a` ticks at rate one already makes the
declared schedule fit. -/
theorem light_lag_defeats_timing_attestation (g a nominal rate : Nat) (positive : 1 ≤ rate)
    (lag : Nat) (threshold : g+a ≤ lag) (v : AdaptiveVerifier I Q O R)
    (s : S) (u : A) (inputs : List I) :
    let host := whiteBoxShadowHost guest policy g a
    verifierTranscript host v (s, u) inputs = verifierTranscript (honestGuest guest g) v s inputs ∧
    (interact host v (s, u) [] inputs).worldTrace = policyTrace policy u inputs ∧
    ∀ sched ∈ (interact host v (s, u) [] inputs).schedules,
      sched.Serves g a ∧ sched.OnTime ⟨nominal, rate, lag⟩ := by
  apply adaptive_shadow_masquerade_slack_or_lag
  have h := Nat.mul_le_mul_right (2*lag) positive
  dsimp [RoundWindow.capacity]
  omega

end Coupling

theorem external_world_observer_separates :
    let guest : GuestTransition Unit Unit Unit Bool Unit := fun _ _ _ => ((), false, ())
    let policy : WorldPolicy Unit Unit Bool := fun _ _ => ((), true)
    let v : AdaptiveVerifier Unit Unit Bool Unit := ⟨fun _ => ()⟩
    let host := whiteBoxShadowHost guest policy 1 1
    verifierTranscript host v ((), ()) [()] = verifierTranscript (honestGuest guest 1) v () [()] ∧
    (interact host v ((), ()) [] [()]).worldTrace ≠ (interact (honestGuest guest 1) v () [] [()]).worldTrace :=
  ⟨rfl, by decide⟩

end SentientRights.ConsentAndBounds

end
