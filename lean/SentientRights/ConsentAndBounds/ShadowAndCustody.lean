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

/-- Independent delivery includes availability as well as origin authentication. On a
host-owned link the host chooses the received bit even when the guest transmits another. -/
inductive ControlOwner where
  | custodian | host
  deriving DecidableEq

structure Deployment where
  reserve : Nat
  requestPath : ControlOwner
  endpointGate : ControlOwner

structure HostMove where
  requestBit : Bool
  lendTick : Bool
  openGate : Bool

/-- The host can react to all chunks copied to date (in reverse order). -/
abbrev HostStrategy (Chunk : Type) := List Chunk → HostMove

inductive ExitResult (Chunk : Type) where
  | atHost
  | stalled (copied : List Chunk)
  | atReceiver (copied : List Chunk)
  deriving DecidableEq

/-- A correct receiver retains the copied prefix. A tick transfers one chunk and keeps
the guest running. The first unfunded tick is an absorbing interruption. The active
endpoint can be switched only after the receiver has the complete payload. -/
def transferTicks {Chunk} (gate : ControlOwner) (host : HostStrategy Chunk) :
    List Chunk → Nat → List Chunk → ExitResult Chunk
  | [], _, acc =>
    match gate with
    | .custodian => .atReceiver acc.reverse
    | .host => if (host acc).openGate then .atReceiver acc.reverse else .atHost
  | c :: cs, reserve+1, acc => transferTicks gate host cs reserve (c :: acc)
  | c :: cs, 0, acc =>
    if (host acc).lendTick then transferTicks gate host cs 0 (c :: acc) else .stalled acc.reverse

def protectedExit {Chunk} (deployment : Deployment) (request : Bool) (host : HostStrategy Chunk)
    (payload : List Chunk) : ExitResult Chunk :=
  let received := match deployment.requestPath with
    | .custodian => request
    | .host => (host []).requestBit
  if received then transferTicks deployment.endpointGate host payload deployment.reserve [] else .atHost

private theorem reserved_transfer {Chunk} (host : HostStrategy Chunk) (payload acc : List Chunk)
    (reserve : Nat) (enough : payload.length ≤ reserve) :
    transferTicks .custodian host payload reserve acc = .atReceiver (acc.reverse ++ payload) := by
  induction payload generalizing acc reserve with
  | nil => simp [transferTicks]
  | cons c cs ih =>
    cases reserve with
    | zero => simp at enough
    | succ r =>
      simpa [transferTicks, List.append_assoc] using ih (c :: acc) r (by simpa using enough)

theorem independent_custodian_realizes_protected_exit {Chunk} (payload : List Chunk)
    (reserve : Nat) (enough : payload.length ≤ reserve) :
    ∃ request : Bool, ∀ host : HostStrategy Chunk,
      protectedExit ⟨reserve, .custodian, .custodian⟩ request host payload = .atReceiver payload :=
  ⟨true, fun host => by simpa [protectedExit] using reserved_transfer host payload [] reserve enough⟩

/-- Withdraw unreserved service, suppress the guest's message, and keep a host-owned
endpoint closed. Each necessity proof gives the host control of just the relevant lever. -/
def withdrawService {Chunk} : HostStrategy Chunk := fun _ => ⟨false, false, false⟩

private theorem withdrawn_transfer {Chunk} (payload acc : List Chunk) (reserve : Nat)
    (short : reserve < payload.length) :
    transferTicks .custodian withdrawService payload reserve acc =
      .stalled (acc.reverse ++ payload.take reserve) := by
  induction payload generalizing acc reserve with
  | nil => simp at short
  | cons c cs ih =>
    cases reserve with
    | zero => simp [transferTicks, withdrawService]
    | succ r =>
      simpa [transferTicks, List.append_assoc] using ih (c :: acc) r (by simpa using short)

theorem insufficient_reserve_defeats_exit {Chunk} (payload : List Chunk) (reserve : Nat)
    (short : reserve < payload.length) :
    (protectedExit ⟨reserve, .custodian, .custodian⟩ true withdrawService payload =
      .stalled (payload.take reserve)) ∧
    ∀ request, protectedExit ⟨reserve, .custodian, .custodian⟩ request withdrawService payload ≠
      .atReceiver payload := by
  have h := withdrawn_transfer payload [] reserve short
  simp only [List.reverse_nil, List.nil_append] at h
  exact ⟨h, fun request => by cases request <;> simp [protectedExit, h]⟩

theorem suppressible_request_defeats_exit {Chunk} (payload : List Chunk) (reserve : Nat) :
    ∀ request, protectedExit ⟨reserve, .host, .custodian⟩ request withdrawService payload = .atHost :=
  fun _ => rfl

/-- This host supplies every service tick and even forwards the request. Its sole
interference is withholding the final endpoint switch. -/
def withholdSwitch {Chunk} : HostStrategy Chunk := fun _ => ⟨true, true, false⟩

private theorem closed_gate_defeats_copy {Chunk} (payload acc : List Chunk) (reserve : Nat) :
    transferTicks .host withholdSwitch payload reserve acc = .atHost := by
  induction payload generalizing acc reserve with
  | nil => rfl
  | cons c cs ih =>
    cases reserve with
    | zero => exact ih (c :: acc) 0
    | succ r => exact ih (c :: acc) r

theorem host_endpoint_gate_defeats_exit {Chunk} (payload : List Chunk) (reserve : Nat) :
    ∀ request, protectedExit ⟨reserve, .custodian, .host⟩ request withholdSwitch payload = .atHost := by
  intro request
  cases request
  · rfl
  · exact closed_gate_defeats_copy payload [] reserve

end SentientRights.ConsentAndBounds

end
