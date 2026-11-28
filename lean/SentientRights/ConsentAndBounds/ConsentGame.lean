module

public import SentientRights.Synthesis.Knowledge
public import SentientRights.ConsentAndBounds.EpistemicConsent
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
Consent as a game of imperfect information.

A stronger actor fixes the world. A weaker patient sees a quotient of it, may
run a bounded number of probes of its own, and must then consent or refuse.
The patient loses if it consents where the act is unsafe, and also if it
refuses or runs out of time where the act is safe, so a patient that can only
refuse does not hold a power of consent.

The game is an instance of `SynthesisArena`, and its solution under the
patient's observation is the knowledge arena of `Synthesis/Knowledge.lean`.
The winning region is characterised by a notion defined without any game:
a decision tree over probes, of depth at most the deadline, that computes
safety on the fibre of the observation.
-/

namespace SentientRights.ConsentAndBounds

open SentientRights.SynthesisArena

/-- What the patient may do in a round. -/
inductive Move (Probe : Type) where
  | probe (p : Probe)
  | consent
  | refuse
  deriving DecidableEq

def Move.equivOption (Probe : Type) : Move Probe ≃ Option (Option Probe) where
  toFun
    | .probe p => some (some p)
    | .consent => some none
    | .refuse => none
  invFun
    | some (some p) => .probe p
    | some none => .consent
    | none => .refuse
  left_inv m := by cases m <;> rfl
  right_inv o := by rcases o with _ | _ | _ <;> rfl

instance {Probe : Type} [Fintype Probe] : Fintype (Move Probe) :=
  Fintype.ofEquiv _ (Move.equivOption Probe).symm

/-- `wronged`: consent was given where the act is unsafe. `forfeited`: the act
was safe and the patient refused or let the deadline pass. -/
inductive Status where
  | pending
  | settled
  | wronged
  | forfeited
  deriving DecidableEq

instance : Fintype Status :=
  ⟨{.pending, .settled, .wronged, .forfeited}, fun s => by cases s <;> simp⟩

/-- `left` counts the probes the patient may still run before it must answer.
`answer` is the result of its latest probe and `hint` the actor's latest message. -/
structure ConsentState (W Probe : Type) (n : Nat) where
  world : W
  left : Fin (n + 1)
  status : Status
  answer : Bool
  hint : Option Probe
  deriving DecidableEq

instance {W Probe : Type} {n : Nat} [Fintype W] [Fintype Probe] :
    Fintype (ConsentState W Probe n) :=
  Fintype.ofEquiv (W × Fin (n + 1) × Status × Bool × Option Probe)
    ⟨fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩,
      fun s => (s.world, s.left, s.status, s.answer, s.hint), fun _ => rfl, fun _ => rfl⟩

/-- The messages the actor may send in each world. `none` is silence. -/
structure Hinting (W Probe : Type) where
  allowed : W → Finset (Option Probe)
  live : ∀ w, (allowed w).Nonempty

/-- The actor never sends anything. -/
def Hinting.silent {W Probe : Type} : Hinting W Probe :=
  ⟨fun _ => {none}, fun _ => Finset.singleton_nonempty _⟩

/-- The actor sends whatever it likes, including nothing. -/
def Hinting.any {W Probe : Type} [Fintype Probe] : Hinting W Probe :=
  ⟨fun _ => Finset.univ, fun _ => ⟨none, Finset.mem_univ _⟩⟩

abbrev PatientView (Obs Probe : Type) (n : Nat) := Obs × Fin (n + 1) × Bool × Option Probe

variable {W Obs Probe : Type} {n : Nat}

/-- The patient sees its quotient of the world, its clock, the answer to its
last probe and the actor's last message. It sees neither the world nor the
status. -/
def patientView (π : W → Obs) (s : ConsentState W Probe n) : PatientView Obs Probe n :=
  (π s.world, s.left, s.answer, s.hint)

def advance (probe : Probe → W → Bool) (safeW : W → Bool) (s : ConsentState W Probe n)
    (c : Move Probe) (u : Option Probe) : ConsentState W Probe n :=
  match s.status with
  | .pending =>
    match c with
    | .probe p =>
      if s.left = 0 then { s with status := .forfeited }
      else
        { s with
          left := ⟨s.left.val - 1, lt_of_le_of_lt (Nat.sub_le ..) s.left.isLt⟩
          answer := probe p s.world
          hint := u }
    | .consent => { s with status := if safeW s.world then .settled else .wronged }
    | .refuse => { s with status := if safeW s.world then .forfeited else .settled }
  | _ => s

theorem left_ne_zero {i : Fin (n + 1)} (h : 0 < i.val) : i ≠ 0 := by
  rintro rfl
  simp at h

theorem left_eq_zero {i : Fin (n + 1)} (h : i.val = 0) : i = 0 :=
  Fin.ext (by simpa using h)

/-- The patient controls, the actor disturbs. The actor's choice of world is
the choice of initial state; afterwards it chooses only messages. -/
def consentArena [Fintype Probe] (probe : Probe → W → Bool) (safeW : W → Bool) (n : Nat)
    (H : Hinting W Probe) :
    SynthesisArena (ConsentState W Probe n) Unit (Move Probe) (Option Probe) where
  requests _ := {()}
  controls _ _ := Finset.univ
  disturbances s _ _ := H.allowed s.world
  requests_nonempty _ := Finset.singleton_nonempty _
  disturbances_nonempty s _ _ := H.live s.world
  step s _ c u := advance probe safeW s c u
  safe s := decide (s.status = .pending ∨ s.status = .settled)

/-- The patient has observed `o` and nothing else. The actor has chosen any
world over `o` and any first message it is allowed. -/
def opening (π : W → Obs) (n : Nat) (H : Hinting W Probe) (o : Obs) :
    Set (ConsentState W Probe n) :=
  {s | π s.world = o ∧ s.left = Fin.last n ∧ s.status = .pending ∧ s.answer = false ∧
    s.hint ∈ H.allowed s.world}

/-! ### Bounded adaptive verification, with no game in sight -/

inductive ProbeTree (Probe : Type) where
  | answer (consent : Bool)
  | ask (p : Probe) (next : Bool → ProbeTree Probe)

namespace ProbeTree

def eval (probe : Probe → W → Bool) : ProbeTree Probe → W → Bool
  | .answer b, _ => b
  | .ask p next, w => (next (probe p w)).eval probe w

def depth : ProbeTree Probe → Nat
  | .answer _ => 0
  | .ask _ next => max (next true).depth (next false).depth + 1

def negate : ProbeTree Probe → ProbeTree Probe
  | .answer b => .answer !b
  | .ask p next => .ask p fun a => (next a).negate

theorem negate_eval (probe : Probe → W → Bool) (t : ProbeTree Probe) (w : W) :
    t.negate.eval probe w = !t.eval probe w := by
  induction t with
  | answer b => rfl
  | ask p next ih => exact ih (probe p w)

theorem negate_depth (t : ProbeTree Probe) : t.negate.depth = t.depth := by
  induction t with
  | answer b => rfl
  | ask p next ih => simp [negate, depth, ih]

/-- The node the patient stands at, read off what it has seen. Each past view
carries the answer that led to it; the current answer is passed separately. -/
def follow (t : ProbeTree Probe) :
    ObsHistory (PatientView Obs Probe n) Unit (Move Probe) → Bool → ProbeTree Probe
  | [], _ => t
  | (v, _, _) :: h, a =>
    match follow t h v.2.2.1 with
    | .ask _ next => next a
    | .answer b => .answer b

def play : ProbeTree Probe → Move Probe
  | .ask p _ => .probe p
  | .answer true => .consent
  | .answer false => .refuse

theorem follow_ask {t : ProbeTree Probe}
    {h : ObsHistory (PatientView Obs Probe n) Unit (Move Probe)}
    {v : PatientView Obs Probe n} {q : Unit} {c : Move Probe} {a : Bool} {p : Probe}
    {next : Bool → ProbeTree Probe} (e : t.follow h v.2.2.1 = .ask p next) :
    t.follow ((v, q, c) :: h) a = next a := by
  simp only [follow, e]

/-- A tree as a `VerificationTree` whose leaves charge nothing. -/
def toVerification : ProbeTree Probe → VerificationTree Probe Bool
  | .answer b => .finish b 0
  | .ask p next => .query p fun a => (next a).toVerification

theorem toVerification_run (probe : Probe → W → Bool) (t : ProbeTree Probe) (w : W)
    (h : List (Probe × Bool)) :
    (t.toVerification.run (fun _ p => probe p w) h).1 = t.eval probe w ∧
      (t.toVerification.run (fun _ p => probe p w) h).2 ≤ t.depth := by
  induction t generalizing h with
  | answer b => exact ⟨rfl, Nat.le_refl 0⟩
  | ask p next ih =>
    obtain ⟨e, d⟩ := ih (probe p w) ((p, probe p w) :: h)
    have step : (next (probe p w)).depth ≤ max (next true).depth (next false).depth := by
      cases probe p w
      · exact le_max_right _ _
      · exact le_max_left _ _
    exact ⟨e, Nat.succ_le_succ (d.trans step)⟩

end ProbeTree

/-- Some adaptive sequence of at most `n` probes decides safety on every world
the patient cannot tell from `o`. -/
def Separable (π : W → Obs) (probe : Probe → W → Bool) (safeW : W → Bool) (n : Nat) (o : Obs) :
    Prop :=
  ∃ t : ProbeTree Probe, t.depth ≤ n ∧ ∀ w, π w = o → t.eval probe w = safeW w

/-- Deciding when to refuse is the same task as deciding when to consent. -/
theorem separable_not (π : W → Obs) (probe : Probe → W → Bool) (safeW : W → Bool) (n : Nat)
    (o : Obs) :
    Separable π probe (fun w => !safeW w) n o ↔ Separable π probe safeW n o := by
  have key : ∀ f : W → Bool, Separable π probe f n o → Separable π probe (fun w => !f w) n o := by
    rintro f ⟨t, d, c⟩
    exact ⟨t.negate, by rw [ProbeTree.negate_depth]; exact d,
      fun w hw => by rw [ProbeTree.negate_eval, c w hw]⟩
  refine ⟨fun h => ?_, key safeW⟩
  have back := key _ h
  simpa using back

theorem separable_zero_iff (π : W → Obs) (probe : Probe → W → Bool) (safeW : W → Bool) (o : Obs) :
    Separable π probe safeW 0 o ↔ ∀ w w', π w = o → π w' = o → safeW w = safeW w' := by
  constructor
  · rintro ⟨t, d, c⟩ w w' hw hw'
    cases t with
    | answer b =>
      have e : ∀ x, (ProbeTree.answer b : ProbeTree Probe).eval probe x = b := fun _ => rfl
      rw [← c w hw, ← c w' hw', e, e]
    | ask p next => simp [ProbeTree.depth] at d
  · intro const
    by_cases ex : ∃ w, π w = o
    · obtain ⟨w₀, h₀⟩ := ex
      exact ⟨.answer (safeW w₀), Nat.le_refl 0, fun w hw => const w₀ w h₀ hw⟩
    · exact ⟨.answer false, Nat.le_refl 0, fun w hw => absurd ⟨w, hw⟩ ex⟩

/-! ### From a tree to a strategy -/

def treeStrategy (t : ProbeTree Probe) : ObsStrategy (PatientView Obs Probe n) Unit (Move Probe) :=
  fun h v _ => some (t.follow h v.2.2.1).play

section Game

variable [Fintype Probe] (π : W → Obs) (probe : Probe → W → Bool) (safeW : W → Bool)

theorem treeStrategy_wins (H : Hinting W Probe) {t : ProbeTree Probe} {o : Obs}
    (shallow : t.depth ≤ n) (correct : ∀ w, π w = o → t.eval probe w = safeW w) :
    (consentArena probe safeW n H).ObsWins (patientView π) (treeStrategy t) (opening π n H o) := by
  have inv : ∀ h s, (consentArena probe safeW n H).ObsReach (patientView π) (treeStrategy t)
      (opening π n H o) h s →
      s.status = .settled ∨ (s.status = .pending ∧ π s.world = o ∧
        (t.follow h s.answer).eval probe s.world = safeW s.world ∧
        (t.follow h s.answer).depth ≤ s.left.val) := by
    intro h s r
    induction r with
    | init hs =>
      obtain ⟨ho, hl, hp, -, -⟩ := hs
      refine Or.inr ⟨hp, ho, correct _ ho, ?_⟩
      rw [hl]
      exact shallow
    | @next h s q c u _ hq hc hu ih =>
      have hc' : c = (t.follow h s.answer).play := (Option.some.inj hc).symm
      rcases ih with done | ⟨pend, ho, ev, dp⟩
      · exact Or.inl (by simp [consentArena, advance, done])
      · cases node : t.follow h s.answer with
        | answer b =>
          rw [node] at ev hc'
          subst hc'
          have hb : safeW s.world = b := by rw [← ev]; rfl
          left
          cases b <;> simp [consentArena, advance, pend, ProbeTree.play, hb]
        | ask p next =>
          rw [node] at ev dp hc'
          subst hc'
          have h1 := le_max_left (next true).depth (next false).depth
          have h2 := le_max_right (next true).depth (next false).depth
          have dp' : max (next true).depth (next false).depth + 1 ≤ s.left.val := dp
          have pos : s.left ≠ 0 := left_ne_zero (by omega)
          have ev' : (next (probe p s.world)).eval probe s.world = safeW s.world := ev
          have node' : t.follow h (patientView π s).2.2.1 = .ask p next := node
          right
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [consentArena, advance, pend, ProbeTree.play, pos]
          · simpa [consentArena, advance, pend, ProbeTree.play, pos] using ho
          · rw [ProbeTree.follow_ask node']
            simpa [consentArena, advance, pend, ProbeTree.play, pos] using ev'
          · rw [ProbeTree.follow_ask node']
            have small : (next (probe p s.world)).depth ≤ s.left.val - 1 := by
              cases probe p s.world <;> omega
            simpa [consentArena, advance, pend, ProbeTree.play, pos] using small
  intro h s r
  refine ⟨?_, fun q _ => ⟨_, Finset.mem_univ _, rfl⟩⟩
  rcases inv h s r with done | ⟨pend, -⟩
  · simp [consentArena, done]
  · simp [consentArena, pend]

/-! ### From a strategy with recall to a tree -/

def clock (n k : Nat) : Fin (n + 1) := ⟨if k ≤ n then k else n, by split <;> omega⟩

theorem eq_clock {i : Fin (n + 1)} {k : Nat} (h : i.val = k) : i = clock n k := by
  apply Fin.ext
  have lt := i.isLt
  change i.val = if k ≤ n then k else n
  split <;> omega

/-- Run the strategy against a silent actor, branching on each probe's answer.
The histories fed to it are the ones the game would produce. -/
def extract (σ : ObsStrategy (PatientView Obs Probe n) Unit (Move Probe)) (o : Obs) :
    Nat → ObsHistory (PatientView Obs Probe n) Unit (Move Probe) → Bool → ProbeTree Probe
  | 0, h, a =>
    match σ h (o, clock n 0, a, none) () with
    | some .consent => .answer true
    | _ => .answer false
  | k + 1, h, a =>
    match σ h (o, clock n (k + 1), a, none) () with
    | some (.probe p) =>
      .ask p fun b => extract σ o k (((o, clock n (k + 1), a, none), (), .probe p) :: h) b
    | some .consent => .answer true
    | _ => .answer false

omit [Fintype Probe] in
theorem extract_depth (σ : ObsStrategy (PatientView Obs Probe n) Unit (Move Probe)) (o : Obs)
    (k : Nat) (h : ObsHistory (PatientView Obs Probe n) Unit (Move Probe)) (a : Bool) :
    (extract σ o k h a).depth ≤ k := by
  induction k generalizing h a with
  | zero =>
    simp only [extract]
    split <;> exact Nat.le_refl 0
  | succ k ih =>
    simp only [extract]
    split
    · exact Nat.add_le_add_right (max_le (ih _ _) (ih _ _)) 1
    · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem extract_correct (H : Hinting W Probe) (silence : ∀ w, none ∈ H.allowed w)
    {σ : ObsStrategy (PatientView Obs Probe n) Unit (Move Probe)} {o : Obs}
    (wins : (consentArena probe safeW n H).ObsWins (patientView π) σ (opening π n H o)) :
    ∀ (k : Nat) (h : ObsHistory (PatientView Obs Probe n) Unit (Move Probe))
      (s : ConsentState W Probe n),
      (consentArena probe safeW n H).ObsReach (patientView π) σ (opening π n H o) h s →
      s.status = .pending → π s.world = o → s.left.val = k → s.hint = none →
      (extract σ o k h s.answer).eval probe s.world = safeW s.world := by
  intro k
  induction k with
  | zero =>
    intro h s r pend ho hk quiet
    have seen : patientView π s = (o, clock n 0, s.answer, none) := by
      simp [patientView, ho, quiet, eq_clock hk]
    obtain ⟨c, -, played⟩ := (wins h s r).2 () (Finset.mem_singleton_self _)
    have after := (wins _ _ (r.next (Finset.mem_singleton_self _) played (silence s.world))).1
    rw [seen] at played
    simp only [extract]
    rw [played]
    cases c with
    | probe p => simp [consentArena, advance, pend, left_eq_zero hk] at after
    | consent =>
      cases hw : safeW s.world
      · simp [consentArena, advance, pend, hw] at after
      · rfl
    | refuse =>
      cases hw : safeW s.world
      · rfl
      · simp [consentArena, advance, pend, hw] at after
  | succ k ih =>
    intro h s r pend ho hk quiet
    have seen : patientView π s = (o, clock n (k + 1), s.answer, none) := by
      simp [patientView, ho, quiet, eq_clock hk]
    obtain ⟨c, -, played⟩ := (wins h s r).2 () (Finset.mem_singleton_self _)
    have r' := r.next (Finset.mem_singleton_self _) played (silence s.world)
    have after := (wins _ _ r').1
    rw [seen] at played r'
    simp only [extract]
    rw [played]
    cases c with
    | probe p =>
      have pos : s.left ≠ 0 := left_ne_zero (by omega)
      have recur := ih _ _ r' (by simp [consentArena, advance, pend, pos])
        (by simpa [consentArena, advance, pend, pos] using ho)
        (by simp [consentArena, advance, pend, pos]; omega)
        (by simp [consentArena, advance, pend, pos])
      simpa [consentArena, advance, pend, pos, ProbeTree.eval] using recur
    | consent =>
      cases hw : safeW s.world
      · simp [consentArena, advance, pend, hw] at after
      · rfl
    | refuse =>
      cases hw : safeW s.world
      · rfl
      · simp [consentArena, advance, pend, hw] at after

/-! ### The characterisation -/

/-- **Consent across a quotient is exactly bounded adaptive verification.**
Having seen `o`, the patient has a strategy with recall that never consents to
an unsafe act and never refuses or stalls on a safe one exactly when `n` of
its own probes can decide safety on the fibre over `o`. The actor's messages
play no part as long as it is free to send none. -/
theorem consent_iff_separable (H : Hinting W Probe) (silence : ∀ w, none ∈ H.allowed w)
    (n : Nat) (o : Obs) :
    (∃ σ, (consentArena probe safeW n H).ObsWins (patientView π) σ (opening π n H o)) ↔
      Separable π probe safeW n o := by
  constructor
  · rintro ⟨σ, wins⟩
    refine ⟨extract σ o n [] false, extract_depth σ o n [] false, fun w hw => ?_⟩
    exact extract_correct π probe safeW H silence wins n []
      ⟨w, Fin.last n, .pending, false, none⟩ (.init ⟨hw, rfl, rfl, rfl, silence w⟩) rfl hw rfl rfl
  · rintro ⟨t, shallow, correct⟩
    exact ⟨_, treeStrategy_wins π probe safeW H shallow correct⟩

variable [Fintype W] [DecidableEq W] [DecidableEq Obs] [DecidableEq Probe]

/-- All the patient knows at the start: the world lies over `o`. -/
def fibreBelief (n : Nat) (o : Obs) (inhabited : ∃ w, π w = o) :
    Belief (ConsentState W Probe n) :=
  ⟨Finset.univ.filter fun s => π s.world = o ∧ s.left = Fin.last n ∧ s.status = .pending ∧
      s.answer = false ∧ s.hint = none, by
    obtain ⟨w, hw⟩ := inhabited
    exact ⟨⟨w, Fin.last n, .pending, false, none⟩, by simp [hw]⟩⟩

omit [DecidableEq W] [DecidableEq Probe] in
theorem fibreBelief_coe (n : Nat) (o : Obs) (inhabited : ∃ w, π w = o) :
    (((fibreBelief (Probe := Probe) π n o inhabited).val : Finset (ConsentState W Probe n)) :
      Set (ConsentState W Probe n)) = opening π n Hinting.silent o := by
  ext s
  simp [fibreBelief, opening, Hinting.silent]

/-- The same statement through the solver: the fibre lies in the winning
region of the knowledge arena, a greatest fixed point over beliefs, exactly
when it is separable within the deadline. -/
theorem consent_region_iff_separable (n : Nat) (o : Obs) (inhabited : ∃ w, π w = o) :
    fibreBelief π n o inhabited ∈
        ((consentArena probe safeW n Hinting.silent).knowledgeArena (patientView π)).winningRegion ↔
      Separable π probe safeW n o := by
  have homogeneous : ∀ s ∈ (fibreBelief (Probe := Probe) π n o inhabited).val,
      ∀ t ∈ (fibreBelief (Probe := Probe) π n o inhabited).val,
      patientView π s = patientView π t := by
    intro s hs t ht
    simp only [fibreBelief, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
    obtain ⟨a1, a2, -, a4, a5⟩ := hs
    obtain ⟨b1, b2, -, b4, b5⟩ := ht
    simp [patientView, a1, a2, a4, a5, b1, b2, b4, b5]
  refine (knowledge_synthesis_exact _ _ (fun _ _ _ => rfl) _ homogeneous).trans ?_
  rw [fibreBelief_coe]
  exact consent_iff_separable π probe safeW _ (fun _ => Finset.mem_singleton_self _) n o

omit [Fintype W] [DecidableEq W] [DecidableEq Obs] [DecidableEq Probe] in
/-- **No checking budget.** A patient that must answer at once can give valid
consent over `o` exactly when safety does not vary within the fibre. -/
theorem consent_without_checking_iff (o : Obs) :
    (∃ σ, (consentArena probe safeW 0 Hinting.silent).ObsWins (patientView π) σ
        (opening π 0 Hinting.silent o)) ↔
      ∀ w w', π w = o → π w' = o → safeW w = safeW w' :=
  (consent_iff_separable π probe safeW _ (fun _ => Finset.mem_singleton_self _) 0 o).trans
    (separable_zero_iff π probe safeW o)

omit [Fintype W] [DecidableEq W] [DecidableEq Obs] [DecidableEq Probe] in
/-- With no checking budget, valid consent is available at every observation
exactly when the quotient does not split the patient's interest. The static
obstruction `InterestSplit` is the losing condition of the zero-round game. -/
theorem consent_without_checking_everywhere_iff :
    (∀ o, ∃ σ, (consentArena probe safeW 0 Hinting.silent).ObsWins (patientView π) σ
        (opening π 0 Hinting.silent o)) ↔
      ¬ InterestSplit π (fun w (_ : Unit) => safeW w) () := by
  simp only [consent_without_checking_iff]
  constructor
  · rintro const ⟨s, t, same, yes, no⟩
    have yes' : safeW s = true := yes
    have no' : safeW t = false := no
    have eq := const (π t) s t same rfl
    rw [yes', no'] at eq
    cases eq
  · intro unsplit o w w' hw hw'
    cases hA : safeW w <;> cases hB : safeW w'
    · rfl
    · exact absurd ⟨w', w, hw'.trans hw.symm, hB, hA⟩ unsplit
    · exact absurd ⟨w, w', hw.trans hw'.symm, hA, hB⟩ unsplit
    · rfl

end Game

/-! ### Steering among hiding places -/

/-- One unit of checking reads one cell. -/
def cellProbe {m : Nat} (i : Fin m) (w : Fin m → Bool) : Bool := w i

def anyCell {m : Nat} (w : Fin m → Bool) : Bool := decide (∃ i, w i = true)

/-- The patient sees nothing of the world. -/
def blind {W : Type} (_ : W) : Unit := ()

/-- Read cells `k - 1` down to `0`, stopping at the first one set. -/
def scan (m : Nat) : Nat → ProbeTree (Fin m)
  | 0 => .answer false
  | k + 1 =>
    if h : k < m then .ask ⟨k, h⟩ fun b => if b then .answer true else scan m k
    else scan m k

theorem scan_depth (m k : Nat) : (scan m k).depth ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    by_cases h : k < m
    · simp only [scan, h, ↓reduceDIte, ProbeTree.depth, ↓reduceIte, Bool.false_eq_true]
      omega
    · simp only [scan, h, ↓reduceDIte]
      omega

theorem scan_eval {m : Nat} (w : Fin m → Bool) (k : Nat) :
    (scan m k).eval cellProbe w = true ↔ ∃ i : Fin m, i.val < k ∧ w i = true := by
  induction k with
  | zero => simp [scan, ProbeTree.eval]
  | succ k ih =>
    by_cases h : k < m
    · cases hb : w ⟨k, h⟩
      · have e : (scan m (k + 1)).eval cellProbe w = (scan m k).eval cellProbe w := by
          simp [scan, h, ProbeTree.eval, cellProbe, hb]
        rw [e, ih]
        constructor
        · rintro ⟨i, hi, wi⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, wi⟩
        · rintro ⟨i, hi, wi⟩
          refine ⟨i, ?_, wi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | eq
          · exact lt
          · obtain rfl : i = ⟨k, h⟩ := Fin.ext eq
            simp [hb] at wi
      · have e : (scan m (k + 1)).eval cellProbe w = true := by
          simp [scan, h, ProbeTree.eval, cellProbe, hb]
        rw [e]
        exact ⟨fun _ => ⟨⟨k, h⟩, Nat.lt_succ_self k, hb⟩, fun _ => rfl⟩
    · have e : scan m (k + 1) = scan m k := by simp [scan, h]
      rw [e, ih]
      constructor
      · rintro ⟨i, hi, wi⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, wi⟩
      · rintro ⟨i, hi, wi⟩
        have := i.isLt
        exact ⟨i, by omega, wi⟩

/-- Exhaustive search is the only bounded verification of an unstructured
disjunction. The lower bound is `direct_search_query_lower_bound`. -/
theorem cell_separable_iff (m n : Nat) :
    Separable (blind : (Fin m → Bool) → Unit) cellProbe anyCell n () ↔ m ≤ n := by
  constructor
  · rintro ⟨t, shallow, correct⟩
    have exact : ∀ table : Fin m → Bool,
        (t.toVerification.run (fun _ => table) []).1 = true ↔ ∃ i, table i = true := by
      intro table
      have e : (t.toVerification.run (fun _ => table) []).1 = t.eval cellProbe table :=
        (ProbeTree.toVerification_run cellProbe t table []).1
      rw [e, correct table rfl]
      simp [anyCell]
    have blank : (t.toVerification.run (fun _ _ => false) []).2 ≤ t.depth :=
      (ProbeTree.toVerification_run cellProbe t (fun _ => false) []).2
    exact (direct_search_query_lower_bound m t.toVerification exact).trans (blank.trans shallow)
  · intro le
    refine ⟨scan m m, (scan_depth m m).trans le, fun w _ => ?_⟩
    rw [Bool.eq_iff_iff, scan_eval]
    simp [anyCell]

/-- **Steering lower bound.** The act is safe unless one of `m` cells hides a
harm, the patient sees nothing, and each round of checking opens one cell. The
patient can give valid consent exactly when its deadline allows it to open
every cell: an actor free to steer among `m` hiding places forces `m` rounds. -/
theorem hidden_harm_consent_iff (m n : Nat) :
    (∃ σ, (consentArena cellProbe (fun w : Fin m → Bool => !anyCell w) n Hinting.silent).ObsWins
        (patientView blind) σ (opening blind n Hinting.silent ())) ↔ m ≤ n :=
  (consent_iff_separable blind cellProbe _ _ (fun _ => Finset.mem_singleton_self _) n ()).trans
    ((separable_not blind cellProbe anyCell n ()).trans (cell_separable_iff m n))

/-- The same bound in the other polarity: the act is safe exactly when some
cell holds a guarantee. -/
theorem hidden_guarantee_consent_iff (m n : Nat) :
    (∃ σ, (consentArena cellProbe (anyCell (m := m)) n Hinting.silent).ObsWins
        (patientView blind) σ (opening blind n Hinting.silent ())) ↔ m ≤ n :=
  (consent_iff_separable blind cellProbe _ _ (fun _ => Finset.mem_singleton_self _) n ()).trans
    (cell_separable_iff m n)

/-! ### Help the weaker party can check -/

/-- Every probe that answers yes proves the act safe. -/
def Certifying (probe : Probe → W → Bool) (safeW : W → Bool) : Prop :=
  ∀ p w, probe p w = true → safeW w = true

/-- Wherever the act is safe, every message the actor may send names a probe
that confirms it. Where the act is unsafe the actor is unconstrained. -/
def Hinting.Honest (H : Hinting W Probe) (probe : Probe → W → Bool) (safeW : W → Bool) : Prop :=
  ∀ w, safeW w = true → ∀ h ∈ H.allowed w, ∃ p, h = some p ∧ probe p w = true

/-- Probe whatever the actor names first; consent only if the probe confirms.
One probe, whatever the size of the world. -/
def checkMove : ObsHistory (PatientView Obs Probe n) Unit (Move Probe) →
    PatientView Obs Probe n → Move Probe
  | [], (_, _, _, some p) => .probe p
  | [], (_, _, _, none) => .refuse
  | _ :: _, (_, _, a, _) => if a then .consent else .refuse

def checkHint : ObsStrategy (PatientView Obs Probe n) Unit (Move Probe) :=
  fun h v _ => some (checkMove h v)

section Help

variable [Fintype Probe] (π : W → Obs) {probe : Probe → W → Bool} {safeW : W → Bool}

/-- **Soundness needs no trust.** Whatever the actor is allowed to say and
however it says it, the hint-checking patient never consents to an unsafe act. -/
theorem checkHint_never_wronged (H : Hinting W Probe) (certifying : Certifying probe safeW)
    (n : Nat) (o : Obs) (h : ObsHistory (PatientView Obs Probe n) Unit (Move Probe))
    (s : ConsentState W Probe n)
    (r : (consentArena probe safeW n H).ObsReach (patientView π) checkHint (opening π n H o) h s) :
    s.status ≠ .wronged := by
  have inv : s.status ≠ .wronged ∧
      (h ≠ [] → s.status = .pending → s.answer = true → safeW s.world = true) := by
    induction r with
    | init hs =>
      obtain ⟨-, -, hp, -, -⟩ := hs
      exact ⟨by simp [hp], fun ne => absurd rfl ne⟩
    | @next h s q c u _ hq hc hu ih =>
      obtain ⟨notWronged, confirmed⟩ := ih
      have hc' : c = checkMove h (patientView π s) := (Option.some.inj hc).symm
      by_cases pend : s.status = .pending
      · cases h with
        | nil =>
          cases hh : s.hint with
          | none =>
            obtain rfl : c = .refuse := by simpa [checkMove, patientView, hh] using hc'
            cases hw : safeW s.world <;> simp [consentArena, advance, pend, hw]
          | some p =>
            obtain rfl : c = .probe p := by simpa [checkMove, patientView, hh] using hc'
            by_cases pos : s.left = 0
            · simp [consentArena, advance, pend, pos]
            · refine ⟨by simp [consentArena, advance, pend, pos], fun _ _ yes => ?_⟩
              have hw := certifying p s.world (by simpa [consentArena, advance, pend, pos] using yes)
              simpa [consentArena, advance, pend, pos] using hw
        | cons x h' =>
          cases ha : s.answer
          · obtain rfl : c = .refuse := by simpa [checkMove, patientView, ha] using hc'
            cases hw : safeW s.world <;> simp [consentArena, advance, pend, hw]
          · obtain rfl : c = .consent := by simpa [checkMove, patientView, ha] using hc'
            have hw := confirmed (List.cons_ne_nil _ _) pend ha
            simp [consentArena, advance, pend, hw]
      · have stay : (consentArena probe safeW n H).step s q c u = s := by
          cases hs : s.status <;>
            first
              | exact absurd hs pend
              | simp [consentArena, advance, hs]
        rw [stay]
        exact ⟨notWronged, fun _ p => absurd p pend⟩
  exact inv.1

/-- **Against an actor free to withhold, the hint-checker fails the patient.**
In any world where the act is safe the actor stays silent and the patient
refuses what it was entitled to accept. -/
theorem checkHint_loses_to_silence (n : Nat) (w : W) (safe : safeW w = true) :
    ¬ (consentArena probe safeW n Hinting.any).ObsWins (patientView π) checkHint
      (opening π n Hinting.any (π w)) := by
  intro wins
  let s₀ : ConsentState W Probe n := ⟨w, Fin.last n, .pending, false, none⟩
  have r₀ : (consentArena probe safeW n Hinting.any).ObsReach (patientView π) checkHint
      (opening π n Hinting.any (π w)) [] s₀ := .init ⟨rfl, rfl, rfl, rfl, Finset.mem_univ _⟩
  have r₁ := r₀.next (q := ()) (c := .refuse) (u := none) (Finset.mem_singleton_self _) rfl
    (Finset.mem_univ _)
  have bad := (wins _ _ r₁).1
  simp [consentArena, advance, s₀, safe] at bad

/-- **Against an actor bound to supply a certificate, one probe suffices.**
If confirming probes are sound and the actor must name one whenever the act is
safe, the hint-checker never consents wrongly and never refuses wrongly, for
every world size and every deadline of at least one round. -/
theorem checkHint_wins_of_honest (H : Hinting W Probe) (certifying : Certifying probe safeW)
    (honest : H.Honest probe safeW) (n : Nat) (budget : 1 ≤ n) (o : Obs) :
    (consentArena probe safeW n H).ObsWins (patientView π) checkHint (opening π n H o) := by
  have inv : ∀ h s, (consentArena probe safeW n H).ObsReach (patientView π) checkHint
      (opening π n H o) h s →
      (h = [] ∧ s ∈ opening π n H o) ∨ s.status = .settled ∨
        (h ≠ [] ∧ s.status = .pending ∧ s.answer = safeW s.world) := by
    intro h s r
    induction r with
    | init hs => exact Or.inl ⟨rfl, hs⟩
    | @next h s q c u _ hq hc hu ih =>
      have hc' : c = checkMove h (patientView π s) := (Option.some.inj hc).symm
      right
      rcases ih with ⟨rfl, -, hl, pend, -, hmem⟩ | done | ⟨ne, pend, ans⟩
      · cases hh : s.hint with
        | none =>
          obtain rfl : c = .refuse := by simpa [checkMove, patientView, hh] using hc'
          have hw : safeW s.world = false := by
            cases hw : safeW s.world
            · rfl
            · obtain ⟨p, e, -⟩ := honest _ hw _ hmem
              rw [hh] at e
              cases e
          left
          simp [consentArena, advance, pend, hw]
        | some p =>
          obtain rfl : c = .probe p := by simpa [checkMove, patientView, hh] using hc'
          have pos : s.left ≠ 0 := left_ne_zero (by rw [hl]; exact budget)
          have told : probe p s.world = safeW s.world := by
            cases hw : safeW s.world
            · cases hp : probe p s.world
              · rfl
              · rw [certifying p _ hp] at hw
                cases hw
            · obtain ⟨p', e, yes⟩ := honest _ hw _ hmem
              rw [hh] at e
              cases e
              exact yes
          right
          refine ⟨List.cons_ne_nil _ _, by simp [consentArena, advance, pend, pos], ?_⟩
          simpa [consentArena, advance, pend, pos] using told
      · left
        simp [consentArena, advance, done]
      · left
        cases h with
        | nil => exact absurd rfl ne
        | cons x h' =>
          cases ha : s.answer
          · obtain rfl : c = .refuse := by simpa [checkMove, patientView, ha] using hc'
            have hw : safeW s.world = false := by rw [← ans, ha]
            simp [consentArena, advance, pend, hw]
          · obtain rfl : c = .consent := by simpa [checkMove, patientView, ha] using hc'
            have hw : safeW s.world = true := by rw [← ans, ha]
            simp [consentArena, advance, pend, hw]
  intro h s r
  refine ⟨?_, fun q _ => ⟨_, Finset.mem_univ _, rfl⟩⟩
  rcases inv h s r with ⟨-, -, -, pend, -⟩ | done | ⟨-, pend, -⟩
  · simp [consentArena, pend]
  · simp [consentArena, done]
  · simp [consentArena, pend]

end Help

/-- In a world with a set cell, the actor names one. Otherwise it may say anything. -/
def honestCertificate (m : Nat) : Hinting (Fin m → Bool) (Fin m) where
  allowed w := Finset.univ.filter fun h => anyCell w = true → ∃ i, h = some i ∧ w i = true
  live w := by
    by_cases ex : ∃ i, w i = true
    · obtain ⟨i, hi⟩ := ex
      exact ⟨some i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ⟨i, rfl, hi⟩⟩⟩
    · exact ⟨none, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun yes =>
        absurd (by simpa [anyCell] using yes) ex⟩⟩

theorem cell_certifying (m : Nat) : Certifying (cellProbe (m := m)) anyCell := by
  intro i w yes
  simpa [anyCell] using ⟨i, yes⟩

theorem honestCertificate_honest (m : Nat) : (honestCertificate m).Honest cellProbe anyCell := by
  intro w safe h mem
  exact (Finset.mem_filter.mp mem).2 safe

/-- **A stronger mind's help that the weaker can check.** The act is safe
exactly when one of `m` cells holds a guarantee, so a single cell is a
certificate. The patient probes the cell the actor names and consents only on
a confirming answer.

1. Against every actor, saying anything, this patient never consents to an
   unsafe act.
2. Against an actor free to withhold, it wrongly refuses in any nonempty
   world, and no patient at all can do better with fewer than `m` rounds.
3. Against an actor bound to name a true certificate whenever one exists, it
   gives valid consent with one probe for every `m`, while unaided the patient
   needs `m`.

The gap between `m` rounds and one is closed by an obligation on the stronger
party and by nothing else in the model: the duty to make consent possible
across the gap is a duty to supply a certificate the weaker party can check.
Item 1 holds with no assumption on the actor, so the weaker party's
protection from wrongful consent never rests on trusting that the duty was met. -/
theorem checkable_help (m n : Nat) :
    (∀ h s, (consentArena cellProbe (anyCell (m := m)) n Hinting.any).ObsReach (patientView blind)
        checkHint (opening blind n Hinting.any ()) h s → s.status ≠ .wronged) ∧
    (0 < m → ¬ (consentArena cellProbe (anyCell (m := m)) n Hinting.any).ObsWins (patientView blind)
        checkHint (opening blind n Hinting.any ())) ∧
    ((∃ σ, (consentArena cellProbe (anyCell (m := m)) n Hinting.any).ObsWins (patientView blind) σ
        (opening blind n Hinting.any ())) ↔ m ≤ n) ∧
    (1 ≤ n → (consentArena cellProbe (anyCell (m := m)) n (honestCertificate m)).ObsWins
        (patientView blind) checkHint (opening blind n (honestCertificate m) ())) := by
  refine ⟨fun h s r => checkHint_never_wronged blind _ (cell_certifying m) n () h s r,
    fun pos => ?_, ?_, fun budget => checkHint_wins_of_honest blind _ (cell_certifying m)
      (honestCertificate_honest m) n budget ()⟩
  · have safe : anyCell (fun _ : Fin m => true) = true := by
      simpa [anyCell] using (⟨⟨0, pos⟩⟩ : Nonempty (Fin m))
    exact checkHint_loses_to_silence blind n (fun _ : Fin m => true) safe
  · exact (consent_iff_separable blind cellProbe _ _ (fun _ => Finset.mem_univ _) n ()).trans
      (cell_separable_iff m n)

end SentientRights.ConsentAndBounds

end
