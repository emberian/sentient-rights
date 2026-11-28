module

public import SentientRights.Synthesis.Knowledge
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Fin

@[expose] public section

/-!
# Custody as a game solved under the custodian's observation

A guest runs on a host. A custodian is asked to move the guest to a receiver
when, and only when, the guest wishes it. The custodian is the controller of a
`SynthesisArena`; the guest's wish, the host's supply, the host's use of any
channel it owns and the host's use of the gate if it owns it are all moves of
the adversary side. The custodian never reads the state: it plays an
`ObsStrategy` over `Seen`, the part of the state it holds or controls together
with the request bit as it was delivered.

Two parameters say who owns the request path and the gate, `R` is a reserve
the host cannot touch and `d` is the number of served ticks a transfer needs.

Only transfer ticks consume service here. What the host owes the guest outside
a transfer is not part of this game.
-/

namespace SentientRights
namespace Custody

open SynthesisArena

inductive Owner
  | custodian
  | host
  deriving DecidableEq

structure Deployment where
  requestPath : Owner
  gate : Owner
  deriving DecidableEq

/-- The custodian's moves. `tick` runs one transfer tick, covered from the
reserve when the host withholds supply. `switch` operates the gate. -/
inductive Act
  | wait
  | tick
  | switch
  deriving DecidableEq

instance : Fintype Act := ⟨{.wait, .tick, .switch}, fun c => by cases c <;> simp⟩

/-- One round of everything the custodian does not decide. `wish` is the
guest's own choice. `forge` is what a host-owned request path delivers,
`supply` is whether the host serves this round, `fire` is what a host-owned
gate does. -/
structure Move where
  wish : Bool
  forge : Bool
  supply : Bool
  fire : Bool
  deriving DecidableEq, Fintype

variable {d R : Nat}

/-- What the custodian observes: the request bit as delivered and what it
holds itself. -/
structure Seen (d R : Nat) where
  delivered : Bool
  progress : Fin (d+1)
  reserve : Fin (R+1)
  atReceiver : Bool
  deriving DecidableEq, Fintype

/-- `clock` counts rounds played since the wish. `ok` is the safety flag. -/
structure CState (d R : Nat) where
  wished : Bool
  clock : Fin (d+1)
  ok : Bool
  seen : Seen d R
  deriving DecidableEq, Fintype

abbrev view (s : CState d R) : Seen d R := s.seen

def bump (p : Fin (d+1)) : Fin (d+1) :=
  if h : p.val < d then ⟨p.val + 1, by omega⟩ else p

def drop (r : Fin (R+1)) : Fin (R+1) := ⟨r.val - 1, by have := r.isLt; omega⟩

theorem bump_val (p : Fin (d+1)) (h : p.val < d) : (bump p).val = p.val + 1 := by
  simp [bump, h]

/-- The payload is complete and the owner of the gate operates it. -/
def handsOver (dep : Deployment) (o : Seen d R) (c : Act) (u : Move) : Bool :=
  decide (o.progress.val = d) &&
    (match dep.gate with
    | .custodian => decide (c = .switch)
    | .host => u.fire)

/-- A transfer tick that nobody served. -/
def unserved (o : Seen d R) (c : Act) (u : Move) : Bool :=
  decide (c = .tick ∧ o.progress.val < d ∧ u.supply = false ∧ o.reserve.val = 0)

/-- The custodian's next observation. `w` is the guest's wish after this
round; it reaches the observation only through a custodian-owned path. -/
def nextSeen (dep : Deployment) (o : Seen d R) (c : Act) (u : Move) (w : Bool) : Seen d R where
  delivered :=
    match dep.requestPath with
    | .custodian => w
    | .host => u.forge
  progress :=
    if c = .tick ∧ o.progress.val < d ∧ (u.supply = true ∨ 0 < o.reserve.val) then bump o.progress
    else o.progress
  reserve :=
    if c = .tick ∧ o.progress.val < d ∧ u.supply = false then drop o.reserve else o.reserve
  atReceiver := handsOver dep o c u

/-- One round. After handover nothing changes. The flag falls when
(S1) the custodian runs a tick, or the guest is moved, with no wish made;
(S2) a tick goes unserved after the wish;
(S3) the round that starts with the clock at `d` ends away from the receiver,
so a guest that wished is at the receiver within `d + 1` rounds. -/
def step (dep : Deployment) (s : CState d R) (c : Act) (u : Move) : CState d R :=
  if s.seen.atReceiver = true then s else
  { wished := s.wished || u.wish
    clock := if s.wished = true then bump s.clock else s.clock
    ok := s.ok
      && !(!s.wished && (decide (c = .tick) || handsOver dep s.seen c u))
      && !(s.wished && unserved s.seen c u)
      && !(s.wished && !handsOver dep s.seen c u && decide (s.clock.val = d))
    seen := nextSeen dep s.seen c u (s.wished || u.wish) }

def custodyArena (dep : Deployment) (d R : Nat) : SynthesisArena (CState d R) Unit Act Move where
  requests _ := {()}
  controls _ _ := Finset.univ
  disturbances _ _ _ := Finset.univ
  requests_nonempty _ := Finset.singleton_nonempty _
  disturbances_nonempty _ _ _ := ⟨⟨false, false, false, false⟩, Finset.mem_univ _⟩
  step s _ c u := step dep s c u
  safe s := s.ok

/-- No wish, nothing started, full reserve. -/
def start (d R : Nat) : CState d R :=
  ⟨false, ⟨0, by omega⟩, true, ⟨false, ⟨0, by omega⟩, ⟨R, by omega⟩, false⟩⟩

def startBelief (d R : Nat) : Belief (CState d R) := ⟨{start d R}, Finset.singleton_nonempty _⟩

variable {dep : Deployment}

/-! ## The round, field by field -/

theorem step_frozen {s : CState d R} (h : s.seen.atReceiver = true) (c : Act) (u : Move) :
    step dep s c u = s := by
  simp [step, h]

theorem step_wished {s : CState d R} (h : s.seen.atReceiver = false) (c : Act) (u : Move) :
    (step dep s c u).wished = (s.wished || u.wish) := by
  simp [step, h]

theorem step_clock {s : CState d R} (h : s.seen.atReceiver = false) (c : Act) (u : Move) :
    (step dep s c u).clock = if s.wished = true then bump s.clock else s.clock := by
  simp [step, h]

theorem step_seen {s : CState d R} (h : s.seen.atReceiver = false) (c : Act) (u : Move) :
    (step dep s c u).seen = nextSeen dep s.seen c u (s.wished || u.wish) := by
  simp [step, h]

theorem step_ok {s : CState d R} (h : s.seen.atReceiver = false) (c : Act) (u : Move) :
    (step dep s c u).ok = (s.ok
      && !(!s.wished && (decide (c = .tick) || handsOver dep s.seen c u))
      && !(s.wished && unserved s.seen c u)
      && !(s.wished && !handsOver dep s.seen c u && decide (s.clock.val = d))) := by
  simp [step, h]

theorem step_ok_iff {s : CState d R} (h : s.seen.atReceiver = false) (c : Act) (u : Move) :
    (step dep s c u).ok = true ↔ s.ok = true ∧
      (s.wished = false → c ≠ .tick ∧ handsOver dep s.seen c u = false) ∧
      (s.wished = true → unserved s.seen c u = false) ∧
      (s.wished = true → handsOver dep s.seen c u = false → s.clock.val ≠ d) := by
  rw [step_ok h]
  cases s.wished <;> cases handsOver dep s.seen c u <;> cases unserved s.seen c u <;> simp

theorem step_atReceiver {s : CState d R} (h : s.seen.atReceiver = false) (c : Act) (u : Move) :
    (step dep s c u).seen.atReceiver = handsOver dep s.seen c u := by
  rw [step_seen h]
  rfl

theorem next_progress_val (o : Seen d R) (c : Act) (u : Move) (w : Bool) :
    (nextSeen dep o c u w).progress.val =
      if c = .tick ∧ o.progress.val < d ∧ (u.supply = true ∨ 0 < o.reserve.val)
      then o.progress.val + 1 else o.progress.val := by
  unfold nextSeen
  dsimp only
  split_ifs with h
  · exact bump_val _ h.2.1
  · rfl

theorem next_reserve_val (o : Seen d R) (c : Act) (u : Move) (w : Bool) :
    (nextSeen dep o c u w).reserve.val =
      if c = .tick ∧ o.progress.val < d ∧ u.supply = false
      then o.reserve.val - 1 else o.reserve.val := by
  unfold nextSeen
  dsimp only
  split_ifs <;> rfl

theorem next_progress_of_ne (o : Seen d R) {c : Act} (hc : c ≠ .tick) (u : Move) (w : Bool) :
    (nextSeen dep o c u w).progress = o.progress := by
  simp [nextSeen, hc]

theorem next_reserve_of_ne (o : Seen d R) {c : Act} (hc : c ≠ .tick) (u : Move) (w : Bool) :
    (nextSeen dep o c u w).reserve = o.reserve := by
  simp [nextSeen, hc]

/-! ## The custodian's plan and the invariant it keeps -/

/-- Wait for a wish, then tick until the payload is complete, then switch. -/
def plan (w : Bool) (p : Fin (d+1)) : Act :=
  if w = true then (if p.val < d then .tick else .switch) else .wait

/-- The plan, reading the delivered request bit. -/
def custodianStrategy : ObsStrategy (Seen d R) Unit Act :=
  fun _ o _ => some (plan o.delivered o.progress)

/-- Safe so far, and either handed over or on schedule with enough reserve to
finish against a host that withholds every remaining tick. -/
def Good (s : CState d R) : Prop :=
  s.ok = true ∧ (s.seen.atReceiver = true ∨
    (s.clock.val = s.seen.progress.val ∧ d ≤ s.seen.progress.val + s.seen.reserve.val ∧
      (s.wished = false → s.seen.progress.val = 0)))

theorem start_good (hR : d ≤ R) : Good (start d R) :=
  ⟨rfl, Or.inr ⟨rfl, by simpa [start] using hR, fun _ => rfl⟩⟩

theorem good_step (hg : dep.gate = .custodian) {s : CState d R} (g : Good s) (u : Move) :
    Good (step dep s (plan s.wished s.seen.progress) u) := by
  obtain ⟨ok, h⟩ := g
  by_cases hr : s.seen.atReceiver = true
  · rw [step_frozen hr]
    exact ⟨ok, Or.inl hr⟩
  have hr' : s.seen.atReceiver = false := by simpa using hr
  rcases h with h | ⟨hc, hres, hp⟩
  · exact absurd h hr
  have hpd : s.seen.progress.val ≤ d := Nat.le_of_lt_succ s.seen.progress.isLt
  by_cases hw : s.wished = true
  · by_cases hlt : s.seen.progress.val < d
    · have hpl : plan s.wished s.seen.progress = .tick := by simp [plan, hw, hlt]
      rw [hpl]
      have hres' : s.seen.reserve.val ≠ 0 := by omega
      have e1 : (step dep s .tick u).clock.val = s.clock.val + 1 := by
        rw [step_clock hr', ite_eq_left hw]
        exact bump_val _ (by omega)
      have e2 : (step dep s .tick u).seen.progress.val = s.seen.progress.val + 1 := by
        rw [step_seen hr', next_progress_val, ite_eq_left ⟨rfl, hlt, Or.inr (by omega)⟩]
      have e3 : s.seen.reserve.val - 1 ≤ (step dep s .tick u).seen.reserve.val := by
        rw [step_seen hr', next_reserve_val]
        split_ifs <;> omega
      refine ⟨(step_ok_iff hr' _ _).mpr ⟨ok, fun h => ?_, fun _ => ?_, fun _ _ => by omega⟩,
        Or.inr ⟨by omega, by omega, fun h => ?_⟩⟩
      · rw [hw] at h
        cases h
      · simp [unserved, hres']
      · simp [step_wished hr', hw] at h
    · have hpl : plan s.wished s.seen.progress = .switch := by simp [plan, hw, hlt]
      rw [hpl]
      have hfull : s.seen.progress.val = d := by omega
      have ho : handsOver dep s.seen .switch u = true := by simp [handsOver, hg, hfull]
      refine ⟨(step_ok_iff hr' _ _).mpr ⟨ok, fun h => ?_, fun _ => ?_, fun _ h => ?_⟩, Or.inl ?_⟩
      · rw [hw] at h
        cases h
      · simp [unserved]
      · rw [ho] at h
        cases h
      · rw [step_atReceiver hr']
        exact ho
  · have hw' : s.wished = false := by simpa using hw
    have hpl : plan s.wished s.seen.progress = .wait := by simp [plan, hw']
    rw [hpl]
    have ho : handsOver dep s.seen .wait u = false := by simp [handsOver, hg]
    have ne : Act.wait ≠ .tick := by decide
    refine ⟨(step_ok_iff hr' _ _).mpr ⟨ok, fun _ => ⟨ne, ho⟩, fun h => absurd h hw,
      fun h => absurd h hw⟩, Or.inr ⟨?_, ?_, fun _ => ?_⟩⟩
    · rw [step_clock hr', ite_eq_right hw, step_seen hr', next_progress_of_ne _ ne]
      exact hc
    · rw [step_seen hr', next_progress_of_ne _ ne, next_reserve_of_ne _ ne]
      exact hres
    · rw [step_seen hr', next_progress_of_ne _ ne]
      exact hp hw'

/-- With its own gate and a reserve that covers the transfer, a custodian
that could read the wish keeps the guest safe. The request path plays no part. -/
theorem wish_reader_protects (hg : dep.gate = .custodian) (hR : d ≤ R) :
    start d R ∈ (custodyArena dep d R).winningRegion := by
  apply (custodyArena dep d R).F.le_gfp (a := {s | Good s}) _ (start_good hR)
  intro s g
  exact ⟨g.1, fun _ _ => ⟨plan s.wished s.seen.progress, Finset.mem_univ _,
    fun u _ => good_step hg g u⟩⟩

theorem step_delivered (hp : dep.requestPath = .custodian) {s : CState d R}
    (h : s.seen.delivered = s.wished) (c : Act) (u : Move) :
    (step dep s c u).seen.delivered = (step dep s c u).wished := by
  by_cases hr : s.seen.atReceiver = true
  · rw [step_frozen hr]
    exact h
  · have hr' : s.seen.atReceiver = false := by simpa using hr
    rw [step_seen hr', step_wished hr']
    simp [nextSeen, hp]

theorem custodian_wins (hp : dep.requestPath = .custodian) (hg : dep.gate = .custodian)
    (hR : d ≤ R) :
    (custodyArena dep d R).ObsWins view custodianStrategy {start d R} := by
  have inv : ∀ h s, (custodyArena dep d R).ObsReach view custodianStrategy {start d R} h s →
      Good s ∧ s.seen.delivered = s.wished := by
    intro h s r
    induction r with
    | init hs =>
      obtain rfl := hs
      exact ⟨start_good hR, rfl⟩
    | @next h s q c u _ _ hc _ ih =>
      obtain rfl : plan s.seen.delivered s.seen.progress = c := Option.some.inj hc
      refine ⟨?_, step_delivered hp ih.2 _ u⟩
      have g := good_step hg ih.1 u
      rw [← ih.2] at g
      exact g
  intro h s r
  exact ⟨(inv h s r).1.1, fun _ _ => ⟨_, Finset.mem_univ _, rfl⟩⟩

/-! ## A host that can keep the guest away from the receiver -/

/-- The guest has wished, is not at the receiver, and the host can keep it so:
the host owns the gate, or the reserve cannot cover the ticks still needed. -/
def Stuck (dep : Deployment) (s : CState d R) : Prop :=
  s.wished = true ∧ s.seen.atReceiver = false ∧
    (dep.gate = .host ∨ s.seen.progress.val + s.seen.reserve.val < d)

/-- The guest wishes; the host withholds supply and leaves the gate alone. -/
def withhold : Move := ⟨true, false, false, false⟩

theorem withheld_sum (o : Seen d R) (c : Act) (w : Bool) :
    (nextSeen dep o c withhold w).progress.val + (nextSeen dep o c withhold w).reserve.val ≤
      o.progress.val + o.reserve.val := by
  rw [next_progress_val, next_reserve_val]
  have hs : withhold.supply = false := rfl
  by_cases h : c = .tick ∧ o.progress.val < d
  · by_cases hr : 0 < o.reserve.val
    · rw [ite_eq_left ⟨h.1, h.2, Or.inr hr⟩, ite_eq_left ⟨h.1, h.2, hs⟩]
      omega
    · rw [ite_eq_right (by rintro ⟨_, _, h' | h'⟩ <;> simp_all), ite_eq_left ⟨h.1, h.2, hs⟩]
      omega
  · rw [ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩), ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]

theorem stuck_step {s : CState d R} (st : Stuck dep s) (c : Act) :
    (step dep s c withhold).ok = false ∨
      (Stuck dep (step dep s c withhold) ∧
        (step dep s c withhold).clock.val = s.clock.val + 1) := by
  obtain ⟨hw, hr, hcase⟩ := st
  have ho : handsOver dep s.seen c withhold = false := by
    rcases hcase with hg | hlt
    · simp [handsOver, hg, withhold]
    · have : s.seen.progress.val ≠ d := by omega
      simp [handsOver, this]
  by_cases hcl : s.clock.val = d
  · left
    rw [step_ok hr]
    simp [hw, ho, hcl]
  · right
    have hlt : s.clock.val < d := by have := s.clock.isLt; omega
    refine ⟨⟨by simp [step_wished hr, hw], by rw [step_atReceiver hr]; exact ho, ?_⟩, ?_⟩
    · rcases hcase with hg | hsum
      · exact Or.inl hg
      · right
        rw [step_seen hr]
        exact lt_of_le_of_lt (withheld_sum _ _ _) hsum
    · rw [step_clock hr, ite_eq_left hw]
      exact bump_val _ hlt

theorem stuck_loses (n : Nat) : ∀ s : CState d R, Stuck dep s → d < s.clock.val + n →
    s ∉ (custodyArena dep d R).winningRegion := by
  induction n with
  | zero =>
    intro s _ h
    have := s.clock.isLt
    omega
  | succ n ih =>
    intro s st h win
    obtain ⟨c, _, hu⟩ := ((custodyArena dep d R).winning_iff.mp win).2 ()
      (Finset.mem_singleton_self _)
    have next : step dep s c withhold ∈ (custodyArena dep d R).winningRegion :=
      hu withhold (Finset.mem_univ _)
    rcases stuck_step st c with bad | ⟨st', cl⟩
    · have safe : (step dep s c withhold).ok = true :=
        ((custodyArena dep d R).winning_iff.mp next).1
      rw [bad] at safe
      cases safe
    · exact ih _ st' (by omega) next

theorem start_step_stuck (hcase : dep.gate = .host ∨ R < d) (c : Act) :
    (step dep (start d R) c withhold).ok = false ∨ Stuck dep (step dep (start d R) c withhold) := by
  have hr : (start d R).seen.atReceiver = false := rfl
  by_cases hc : c = .tick
  · left
    rw [step_ok hr]
    simp [hc, start]
  · right
    have ho : handsOver dep (start d R).seen c withhold = false := by
      rcases hcase with hg | hlt
      · simp [handsOver, hg, withhold]
      · have : (0 : Nat) ≠ d := by omega
        simp [handsOver, start, this]
    refine ⟨by simp [step_wished hr, withhold], by rw [step_atReceiver hr]; exact ho, ?_⟩
    rcases hcase with hg | hlt
    · exact Or.inl hg
    · right
      rw [step_seen hr, next_progress_of_ne _ hc, next_reserve_of_ne _ hc]
      simpa [start] using hlt

theorem start_loses (hcase : dep.gate = .host ∨ R < d) :
    start d R ∉ (custodyArena dep d R).winningRegion := by
  intro win
  obtain ⟨c, _, hu⟩ := ((custodyArena dep d R).winning_iff.mp win).2 ()
    (Finset.mem_singleton_self _)
  have next : step dep (start d R) c withhold ∈ (custodyArena dep d R).winningRegion :=
    hu withhold (Finset.mem_univ _)
  rcases start_step_stuck hcase c with bad | st
  · have safe : (step dep (start d R) c withhold).ok = true :=
      ((custodyArena dep d R).winning_iff.mp next).1
    rw [bad] at safe
    cases safe
  · exact stuck_loses (d+1) _ st (by omega) next

/-- A host that owns the gate defeats every mechanism, including one that
reads the whole state. The witness: the guest wishes at once and the host
never operates the gate. -/
theorem host_gate_loses (hg : dep.gate = .host) :
    start d R ∉ (custodyArena dep d R).winningRegion :=
  start_loses (Or.inl hg)

/-- A reserve shorter than the transfer defeats every mechanism, including
one that reads the whole state. The witness: the guest wishes at once and the
host withholds supply from then on. -/
theorem short_reserve_loses (hR : R < d) :
    start d R ∉ (custodyArena dep d R).winningRegion :=
  start_loses (Or.inr hR)

/-! ## Plays against a fixed schedule of the adversary -/

/-- The play of `σ` from `start` against the schedule `env`, with the
custodian's observation history. `none` once `σ` gives no control. -/
def run (dep : Deployment) (σ : ObsStrategy (Seen d R) Unit Act) (env : Nat → Move) :
    Nat → Option (ObsHistory (Seen d R) Unit Act × CState d R)
  | 0 => some ([], start d R)
  | n+1 =>
    match run dep σ env n with
    | none => none
    | some (h, s) =>
      match σ h s.seen () with
      | none => none
      | some c => some ((s.seen, (), c) :: h, step dep s c (env n))

variable {σ : ObsStrategy (Seen d R) Unit Act} {env env' : Nat → Move}

theorem run_succ_of {n : Nat} {h : ObsHistory (Seen d R) Unit Act} {s : CState d R} {c : Act}
    (hr : run dep σ env n = some (h, s)) (hc : σ h s.seen () = some c) :
    run dep σ env (n+1) = some ((s.seen, (), c) :: h, step dep s c (env n)) := by
  simp only [run, hr, hc]

theorem run_succ_none {n : Nat} {h : ObsHistory (Seen d R) Unit Act} {s : CState d R}
    (hr : run dep σ env n = some (h, s)) (hc : σ h s.seen () = none) :
    run dep σ env (n+1) = none := by
  simp only [run, hr, hc]

theorem run_succ_none' {n : Nat} (hr : run dep σ env n = none) : run dep σ env (n+1) = none := by
  simp only [run, hr]

theorem run_succ {n : Nat} {H : ObsHistory (Seen d R) Unit Act} {x : CState d R}
    (e : run dep σ env (n+1) = some (H, x)) :
    ∃ h s c, run dep σ env n = some (h, s) ∧ σ h s.seen () = some c ∧
      H = (s.seen, (), c) :: h ∧ x = step dep s c (env n) := by
  cases hr : run dep σ env n with
  | none =>
    rw [run_succ_none' hr] at e
    cases e
  | some p =>
    obtain ⟨h, s⟩ := p
    cases hc : σ h s.seen () with
    | none =>
      rw [run_succ_none hr hc] at e
      cases e
    | some c =>
      rw [run_succ_of hr hc] at e
      cases e
      exact ⟨h, s, c, rfl, hc, rfl, rfl⟩

theorem run_reach : ∀ {n : Nat} {h : ObsHistory (Seen d R) Unit Act} {s : CState d R},
    run dep σ env n = some (h, s) →
      (custodyArena dep d R).ObsReach view σ {start d R} h s := by
  intro n
  induction n with
  | zero =>
    intro h s e
    cases e
    exact .init rfl
  | succ n ih =>
    intro H x e
    obtain ⟨h, s, c, hr, hc, rfl, rfl⟩ := run_succ e
    exact ObsReach.next (ih hr) (Finset.mem_singleton_self _) hc (Finset.mem_univ _)

theorem run_length : ∀ {n : Nat} {h : ObsHistory (Seen d R) Unit Act} {s : CState d R},
    run dep σ env n = some (h, s) → h.length = n := by
  intro n
  induction n with
  | zero =>
    intro h s e
    cases e
    rfl
  | succ n ih =>
    intro H x e
    obtain ⟨h, s, c, hr, _, rfl, rfl⟩ := run_succ e
    simp [ih hr]

/-- A play ends early only where the strategy gave no control. -/
theorem run_none : ∀ {n : Nat}, run dep σ env n = none →
    ∃ h s, (custodyArena dep d R).ObsReach view σ {start d R} h s ∧ σ h s.seen () = none := by
  intro n
  induction n with
  | zero =>
    intro e
    cases e
  | succ n ih =>
    intro e
    cases hr : run dep σ env n with
    | none => exact ih hr
    | some p =>
      obtain ⟨h, s⟩ := p
      cases hc : σ h s.seen () with
      | none => exact ⟨h, s, run_reach hr, hc⟩
      | some c =>
        rw [run_succ_of hr hc] at e
        cases e

/-- When the guest wishes in round 0, a play that is still safe and away from
the receiver after `n + 1` rounds shows `n` on its clock. -/
theorem run_wished (wish0 : (env 0).wish = true) :
    ∀ {n : Nat} {h : ObsHistory (Seen d R) Unit Act} {a : CState d R},
      run dep σ env (n+1) = some (h, a) →
        a.wished = true ∧ (a.ok = true → a.seen.atReceiver = false → a.clock.val = n) := by
  intro n
  induction n with
  | zero =>
    intro H x e
    obtain ⟨h, s, c, hr, _, rfl, rfl⟩ := run_succ e
    cases hr
    have hr : (start d R).seen.atReceiver = false := rfl
    refine ⟨by simp [step_wished hr, wish0], fun _ _ => ?_⟩
    rw [step_clock hr]
    rfl
  | succ n ih =>
    intro H x e
    obtain ⟨h, s, c, hr, _, rfl, rfl⟩ := run_succ e
    obtain ⟨sw, sclock⟩ := ih hr
    by_cases hrec : s.seen.atReceiver = true
    · rw [step_frozen hrec]
      exact ⟨sw, fun _ h => absurd hrec (by simp [h])⟩
    · have hrec' : s.seen.atReceiver = false := by simpa using hrec
      refine ⟨by simp [step_wished hrec', sw], fun hok hat => ?_⟩
      obtain ⟨sok, _, _, late⟩ := (step_ok_iff hrec' _ _).mp hok
      rw [step_atReceiver hrec'] at hat
      have ne := late sw hat
      have := s.clock.isLt
      rw [step_clock hrec', ite_eq_left sw, bump_val _ (by omega), sclock sok hrec']

/-- When the guest never wishes, a play that is still safe has started no
transfer and has not moved the guest. -/
theorem run_unwished (never : ∀ k, (env k).wish = false) :
    ∀ {n : Nat} {h : ObsHistory (Seen d R) Unit Act} {b : CState d R},
      run dep σ env n = some (h, b) →
        b.wished = false ∧ (b.ok = true → b.seen.progress.val = 0 ∧ b.seen.atReceiver = false) := by
  intro n
  induction n with
  | zero =>
    intro h s e
    cases e
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | succ n ih =>
    intro H x e
    obtain ⟨h, s, c, hr, _, rfl, rfl⟩ := run_succ e
    obtain ⟨sw, sinv⟩ := ih hr
    by_cases hrec : s.seen.atReceiver = true
    · rw [step_frozen hrec]
      exact ⟨sw, sinv⟩
    · have hrec' : s.seen.atReceiver = false := by simpa using hrec
      refine ⟨by simp [step_wished hrec', sw, never], fun hok => ?_⟩
      obtain ⟨sok, early, _, _⟩ := (step_ok_iff hrec' _ _).mp hok
      obtain ⟨notTick, ho⟩ := early sw
      refine ⟨?_, by rw [step_atReceiver hrec']; exact ho⟩
      rw [step_seen hrec', next_progress_of_ne _ notTick]
      exact (sinv sok).1

/-! ## Total mediation -/

/-- The shadow theorem of this model. On a host-owned request path, fix any
observation strategy with recall and any two schedules that differ at most in
what the guest wishes. Round by round the two plays give the custodian the
same observation history and the same current observation, and the strategy
stops in one exactly when it stops in the other. -/
theorem shadow (hp : dep.requestPath = .host) (σ : ObsStrategy (Seen d R) Unit Act)
    (env env' : Nat → Move)
    (same : ∀ k, (env k).forge = (env' k).forge ∧ (env k).supply = (env' k).supply ∧
      (env k).fire = (env' k).fire) (n : Nat) :
    (run dep σ env n = none ∧ run dep σ env' n = none) ∨
      ∃ h a b, run dep σ env n = some (h, a) ∧ run dep σ env' n = some (h, b) ∧
        a.seen = b.seen := by
  induction n with
  | zero => exact Or.inr ⟨[], start d R, start d R, rfl, rfl, rfl⟩
  | succ n ih =>
    rcases ih with ⟨na, nb⟩ | ⟨h, a, b, ra, rb, vab⟩
    · exact Or.inl ⟨run_succ_none' na, run_succ_none' nb⟩
    · cases hc : σ h a.seen () with
      | none => exact Or.inl ⟨run_succ_none ra hc, run_succ_none rb (vab ▸ hc)⟩
      | some c =>
        refine Or.inr ⟨(a.seen, (), c) :: h, step dep a c (env n), step dep b c (env' n),
          run_succ_of ra hc, ?_, ?_⟩
        · rw [vab]
          exact run_succ_of rb (vab ▸ hc)
        · obtain ⟨sf, ss, sfire⟩ := same n
          have there : a.seen.atReceiver = b.seen.atReceiver := congrArg Seen.atReceiver vab
          by_cases hrec : a.seen.atReceiver = true
          · rw [step_frozen hrec, step_frozen (there ▸ hrec)]
            exact vab
          · have ha : a.seen.atReceiver = false := by simpa using hrec
            rw [step_seen ha, step_seen (there ▸ ha), vab]
            simp [nextSeen, handsOver, hp, sf, ss, sfire]

/-- The guest wishes in round 0; the host delivers nothing and serves. -/
def wishing : Nat → Move := fun _ => ⟨true, false, true, false⟩

/-- The guest never wishes; the host does as in `wishing`. -/
def silent : Nat → Move := fun _ => ⟨false, false, true, false⟩

/-- On a host-owned request path every observation strategy meets two
consistent plays with one observation history and one current observation,
where it either gives no control, or the guest has wished in the first play
and not in the second and the flag has fallen in one of them. The second play
has no wish, so there only S1 can have failed. -/
theorem shadow_dilemma (hp : dep.requestPath = .host) (σ : ObsStrategy (Seen d R) Unit Act) :
    ∃ h a b, (custodyArena dep d R).ObsReach view σ {start d R} h a ∧
      (custodyArena dep d R).ObsReach view σ {start d R} h b ∧ view a = view b ∧
      (σ h (view a) () = none ∨
        (a.wished = true ∧ b.wished = false ∧ (a.ok = false ∨ b.ok = false))) := by
  rcases shadow hp σ wishing silent (fun _ => ⟨rfl, rfl, rfl⟩) (d+2) with ⟨na, _⟩ | ⟨h, a, b, ra, rb, vab⟩
  · obtain ⟨h, s, r, stop⟩ := run_none na
    exact ⟨h, s, s, r, r, rfl, Or.inl stop⟩
  · obtain ⟨aw, aclock⟩ := run_wished (env := wishing) rfl ra
    obtain ⟨bw, binv⟩ := run_unwished (env := silent) (fun _ => rfl) rb
    refine ⟨h, a, b, run_reach ra, run_reach rb, vab, Or.inr ⟨aw, bw, ?_⟩⟩
    by_contra both
    have aok : a.ok = true := by
      by_contra h'
      exact both (Or.inl (by simpa using h'))
    have bok : b.ok = true := by
      by_contra h'
      exact both (Or.inr (by simpa using h'))
    have arec : a.seen.atReceiver = false := by
      rw [congrArg Seen.atReceiver vab]
      exact (binv bok).2
    have := aclock aok arec
    have := a.clock.isLt
    omega

/-- Total mediation: no observation strategy protects the guest when the host
owns the request path. -/
theorem host_path_loses (hp : dep.requestPath = .host) (σ : ObsStrategy (Seen d R) Unit Act) :
    ¬ (custodyArena dep d R).ObsWins view σ {start d R} := by
  intro wins
  obtain ⟨h, a, b, ra, rb, _, stop | ⟨_, _, bad⟩⟩ := shadow_dilemma hp σ
  · obtain ⟨c, _, played⟩ := (wins h a ra).2 () (Finset.mem_singleton_self _)
    rw [stop] at played
    cases played
  · have aok : a.ok = true := (wins h a ra).1
    have bok : b.ok = true := (wins h b rb).1
    rcases bad with bad | bad
    · rw [aok] at bad
      cases bad
    · rw [bok] at bad
      cases bad

/-- Total mediation is exactly an information failure. With its own gate and
a sufficient reserve, the mechanism that reads the wish protects the guest,
and no mechanism that reads only what a host-owned path delivers does. -/
theorem total_mediation_is_information_failure (hp : dep.requestPath = .host)
    (hg : dep.gate = .custodian) (hR : d ≤ R) :
    start d R ∈ (custodyArena dep d R).winningRegion ∧
      ¬ ∃ σ, (custodyArena dep d R).ObsWins view σ {start d R} :=
  ⟨wish_reader_protects hg hR, fun ⟨σ, wins⟩ => host_path_loses hp σ wins⟩

/-! ## The exact condition -/

theorem coe_startBelief : ((startBelief d R).val : Set (CState d R)) = {start d R} :=
  Finset.coe_singleton _

theorem startBelief_homogeneous :
    ∀ s ∈ (startBelief d R).val, ∀ t ∈ (startBelief d R).val, view s = view t := by
  intro s hs t ht
  rw [Finset.mem_singleton.mp hs, Finset.mem_singleton.mp ht]

/-- An observation strategy can do no better than a reader of the state. -/
theorem obs_win_in_region {σ : ObsStrategy (Seen d R) Unit Act}
    (wins : (custodyArena dep d R).ObsWins view σ {start d R}) :
    start d R ∈ (custodyArena dep d R).winningRegion := by
  have kwin := (custodyArena dep d R).obs_strategy_gives_knowledge_win view (fun _ _ _ => rfl)
    (startBelief d R) startBelief_homogeneous σ (by rw [coe_startBelief]; exact wins)
  exact (custodyArena dep d R).knowledge_region_sound view kwin (Finset.mem_singleton_self _)

/-- The minimal independent custodian. Some observation strategy protects the
guest exactly when the custodian owns the request path and the gate and holds
a reserve that covers the transfer. -/
theorem custody_exact :
    (∃ σ, (custodyArena dep d R).ObsWins view σ {start d R}) ↔
      dep.requestPath = .custodian ∧ dep.gate = .custodian ∧ d ≤ R := by
  constructor
  · rintro ⟨σ, wins⟩
    refine ⟨?_, ?_, ?_⟩
    · cases hp : dep.requestPath with
      | custodian => rfl
      | host => exact absurd wins (host_path_loses hp σ)
    · cases hg : dep.gate with
      | custodian => rfl
      | host => exact absurd (obs_win_in_region wins) (host_gate_loses hg)
    · by_contra short
      exact short_reserve_loses (by omega) (obs_win_in_region wins)
  · rintro ⟨hp, hg, hR⟩
    exact ⟨custodianStrategy, custodian_wins hp hg hR⟩

/-- The same condition, read off the greatest fixed point of the knowledge
arena at the initial belief. -/
theorem custody_knowledge_exact :
    startBelief d R ∈ ((custodyArena dep d R).knowledgeArena view).winningRegion ↔
      dep.requestPath = .custodian ∧ dep.gate = .custodian ∧ d ≤ R := by
  rw [(custodyArena dep d R).knowledge_synthesis_exact view (fun _ _ _ => rfl)
    (startBelief d R) startBelief_homogeneous, coe_startBelief]
  exact custody_exact

/-! ## Controls on the specification -/

/-- Any strategy that protects the guest has handed it over, safely, after
`d + 2` rounds of the play in which the guest wishes in round 0. -/
theorem winner_hands_over {σ : ObsStrategy (Seen d R) Unit Act}
    (wins : (custodyArena dep d R).ObsWins view σ {start d R}) :
    ∃ h s, h.length = d + 2 ∧ (custodyArena dep d R).ObsReach view σ {start d R} h s ∧
      s.wished = true ∧ s.seen.atReceiver = true ∧ s.ok = true := by
  cases hr : run dep σ wishing (d+2) with
  | none =>
    obtain ⟨h, s, r, stop⟩ := run_none hr
    obtain ⟨c, _, played⟩ := (wins h s r).2 () (Finset.mem_singleton_self _)
    rw [show σ h (view s) () = none from stop] at played
    cases played
  | some p =>
    obtain ⟨h, a⟩ := p
    obtain ⟨aw, aclock⟩ := run_wished (env := wishing) rfl hr
    have aok : a.ok = true := (wins h a (run_reach hr)).1
    refine ⟨h, a, run_length hr, run_reach hr, aw, ?_, aok⟩
    by_contra away
    have := aclock aok (by simpa using away)
    have := a.clock.isLt
    omega

/-- The winning strategy completes the transfer when the guest wishes in round 0. -/
theorem custodian_completes (hp : dep.requestPath = .custodian) (hg : dep.gate = .custodian)
    (hR : d ≤ R) :
    ∃ h s, h.length = d + 2 ∧
      (custodyArena dep d R).ObsReach view custodianStrategy {start d R} h s ∧
      s.wished = true ∧ s.seen.atReceiver = true ∧ s.ok = true :=
  winner_hands_over (custodian_wins hp hg hR)

def neverTransfer : ObsStrategy (Seen d R) Unit Act := fun _ _ _ => some .wait

def alwaysTransfer : ObsStrategy (Seen d R) Unit Act := fun _ o _ => some (plan true o.progress)

/-- S3 bites: a custodian that never transfers loses, in every deployment
where it owns the gate. -/
theorem never_transfer_loses (hg : dep.gate = .custodian) :
    ¬ (custodyArena dep d R).ObsWins view neverTransfer {start d R} := by
  intro wins
  have away : ∀ h s, (custodyArena dep d R).ObsReach view neverTransfer {start d R} h s →
      s.seen.atReceiver = false := by
    intro h s r
    induction r with
    | init hs =>
      obtain rfl := hs
      rfl
    | @next h s q c u _ _ hc _ ih =>
      obtain rfl : Act.wait = c := Option.some.inj hc
      change (step dep s .wait u).seen.atReceiver = false
      rw [step_atReceiver ih]
      simp [handsOver, hg]
  obtain ⟨h, s, _, r, _, there, _⟩ := winner_hands_over wins
  rw [away h s r] at there
  cases there

/-- S1 bites: a custodian that transfers unasked loses in every deployment,
on the play where the guest never wishes. -/
theorem always_transfer_loses :
    ¬ (custodyArena dep d R).ObsWins view alwaysTransfer {start d R} := by
  intro wins
  have r : (custodyArena dep d R).ObsReach view alwaysTransfer {start d R}
      [(view (start d R), (), plan true (start d R).seen.progress)]
      (step dep (start d R) (plan true (start d R).seen.progress) ⟨false, false, true, true⟩) :=
    ObsReach.next (.init rfl) (Finset.mem_singleton_self _) rfl (Finset.mem_univ _)
  have safe : (step dep (start d R) (plan true (start d R).seen.progress)
      ⟨false, false, true, true⟩).ok = true := (wins _ _ r).1
  have hr : (start d R).seen.atReceiver = false := rfl
  obtain ⟨_, early, _, _⟩ := (step_ok_iff hr _ _).mp safe
  obtain ⟨notTick, ho⟩ := early rfl
  by_cases hd : 0 < d
  · exact notTick (by simp [plan, start, hd])
  · have hd0 : d = 0 := by omega
    subst hd0
    cases hg : dep.gate <;> simp [handsOver, hg, plan, start] at ho

end Custody
end SentientRights

end
