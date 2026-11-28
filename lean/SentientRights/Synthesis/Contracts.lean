module

public import SentientRights.Core.Constitution
public import SentientRights.Synthesis.Finite
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace SentientRights.Contracts

section Treaty
open Norms
variable {S Q C U V : Type*} [Fintype Q] [DecidableEq Q] [Fintype C] [Fintype U] [DecidableEq V]
  (E : TreatyEncounter S Q C U V) (N K : Constitution S Q V)
  [DecidablePred N.safe] [DecidablePred K.safe]
  [∀ s, DecidablePred (N.protect s)] [∀ s, DecidablePred (K.protect s)]
  [∀ s q, DecidablePred (· ∈ E.controls s q)]

/-- Compile both bodies of conditional norms into a finite physical control
menu. A proposed control must respect the triggered outputs for every ambient
response. The safety solver supplies the remaining continuation obligations. -/
def treatyArena : SynthesisArena S Q C U where
  requests s := Finset.univ.filter fun q => q = E.idle ∨ N.protect s q ∨ K.protect s q
  controls s q := Finset.univ.filter fun c => c ∈ E.controls s q ∧ ∀ u,
    (∀ r ∈ N.rules, E.facts s q ⊆ r.1 → E.result (E.step s q c u) ∈ r.2) ∧
    (∀ r ∈ K.rules, E.facts s q ⊆ r.1 → E.result (E.step s q c u) ∈ r.2)
  disturbances _ _ _ := Finset.univ
  requests_nonempty _ := ⟨E.idle, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
  disturbances_nonempty _ _ _ := ⟨E.ambient, Finset.mem_univ _⟩
  step := E.step
  safe s := decide (N.safe s ∧ K.safe s)

theorem treaty_operator_exact : (treatyArena E N K).F = E.jointOperator N K := by
  ext X s
  change (_ ∧ _) ↔ E.viableStep N K X s
  simp only [treatyArena, TreatyEncounter.viableStep, TreatyEncounter.Protected,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and,
    ← E.permitted_iff_rules N K]
  constructor
  · rintro ⟨⟨hn, hk⟩, choices⟩
    refine ⟨hn, hk, fun q hq => ?_⟩
    obtain ⟨c, ⟨available, lawful⟩, closed⟩ := choices q hq
    exact ⟨c, available, fun u => ⟨closed u trivial, lawful u⟩⟩
  · rintro ⟨hn, hk, choices⟩
    refine ⟨⟨hn, hk⟩, fun q hq => ?_⟩
    obtain ⟨c, available, meets⟩ := choices q hq
    exact ⟨c, ⟨available, fun u => (meets u).2⟩, fun u _ => (meets u).1⟩

theorem treaty_solver_exact [Fintype S] [DecidableEq S] (s : S) :
    s ∈ (treatyArena E N K).computeWinningFinset ↔ E.CommonRealization N K s := by
  rw [SynthesisArena.mem_computeWinningFinset_iff_mem_winningRegion, SynthesisArena.winningRegion,
    treaty_operator_exact, E.constitutional_joint_realizability]

end Treaty

/-- true names the custodian, false the host. The physical resolver has one
input wire from each party, regardless of who undertakes the contract. -/
structure ServiceInterface (S : Type*) where
  tick : S → Bool → Bool → S
  stock : S → Nat
  clock : Bool → S → Nat
  deadline : Bool → S → Option Nat
  subjects : S → Finset Nat
  safe : S → Bool

namespace ServiceInterface
variable {S : Type*} (E : ServiceInterface S)

def encounter : EncounterGame Bool S S Nat Bool where
  available _ _ := Set.univ
  idle _ := false
  idle_available _ _ := trivial
  step s m := E.tick s (m true) (m false)
  obs _ := id
  stock := E.stock
  clock := E.clock
  deadline := E.deadline
  subjects := E.subjects

def arena (cooperative : Bool) (dist : S → Finset Bool := fun _ => Finset.univ)
    (live : ∀ s, (dist s).Nonempty := by intro; exact Finset.univ_nonempty) :
    SynthesisArena S Unit (Bool × Bool) Bool where
  requests _ := {()}
  controls _ _ := Finset.univ
  disturbances s _ _ := dist s
  requests_nonempty _ := Finset.singleton_nonempty _
  disturbances_nonempty s _ _ := live s
  step s _ c u := E.tick s c.1 (if cooperative then c.2 else u)
  safe := E.safe

def coalition (cooperative : Bool) : Set Bool := {p | p = true ∨ cooperative = true}

theorem allocation_effectivity (cooperative : Bool) (s : S) (X : Set S) :
    s ∈ (E.arena cooperative).F X ↔ E.safe s = true ∧
      E.encounter.Effective (coalition cooperative) s X := by
  constructor
  · rintro ⟨safe, win⟩
    obtain ⟨⟨draw, keep⟩, _, ok⟩ := win () (by simp [arena])
    let σ (p : Bool) (_ : S) := if p then draw else keep
    refine ⟨safe, σ, fun _ _ => trivial, fun _ _ _ _ => rfl, fun m hm => ?_⟩
    have d := hm.2 true (Or.inl rfl)
    change E.tick s (m true) (m false) ∈ X
    change m true = draw at d
    rw [d]
    cases cooperative with
    | false => exact ok (m false) (Finset.mem_univ _)
    | true =>
      have k := hm.2 false (Or.inr rfl)
      change m false = keep at k
      rw [k]
      exact ok false (Finset.mem_univ _)
  · rintro ⟨safe, σ, _, _, win⟩
    refine ⟨safe, fun _ _ => ⟨(σ true s, σ false s), Finset.mem_univ _, fun u _ => ?_⟩⟩
    let m (p : Bool) := if p then σ true s else if cooperative then σ false s else u
    apply win m
    refine ⟨fun _ => trivial, fun p hp => ?_⟩
    rcases hp with rfl | hon
    · rfl
    · cases p <;> simp [m, hon]

end ServiceInterface

structure TransferState (d₁ d₂ R : Nat) where
  first : Fin (d₁+1)
  second : Fin (d₂+1)
  balance : Fin (R+1)
  online : Bool
  served : Bool
  deriving DecidableEq, Fintype

namespace TransferState
variable {d₁ d₂ R : Nat}

def debt (s : TransferState d₁ d₂ R) := s.first.val + s.second.val

def charge (s : TransferState d₁ d₂ R) := min 1 s.first.val + min 1 s.second.val

def spend {n : Nat} (v : Fin (n+1)) (amount : Nat) : Fin (n+1) :=
  ⟨v.val - amount, lt_of_le_of_lt (Nat.sub_le ..) v.isLt⟩

/-- Each active guest uses one service unit and advances one tick. Once
withdrawn, ordinary supply stays offline. The receiver covers completed transfers. -/
def tick (s : TransferState d₁ d₂ R) (draw keep : Bool) : TransferState d₁ d₂ R :=
  ⟨spend s.first 1, spend s.second 1, spend s.balance (if draw then s.charge else 0),
    s.online && keep,
    s.served && (decide (s.charge = 0) || if draw then decide (s.charge ≤ s.balance.val) else s.online && keep)⟩

def interface (d₁ d₂ R : Nat) : ServiceInterface (TransferState d₁ d₂ R) :=
  ⟨tick, fun s => s.balance.val, fun _ s => max (d₁ - s.first.val) (d₂ - s.second.val),
    fun _ _ => some (max d₁ d₂), fun _ => if d₂ = 0 then {0} else {0,1}, served⟩

/-- Both indicated transfer requests have just arrived. A zero latency
immediately hands that guest to its receiver. -/
def initial (d₁ d₂ R : Nat) : TransferState d₁ d₂ R :=
  ⟨Fin.last _, Fin.last _, Fin.last _, true, true⟩

theorem conservation (s : TransferState d₁ d₂ R) (draw keep : Bool) :
    (s.tick draw keep).debt + s.charge = s.debt := by
  simp only [tick, debt, charge, spend]
  omega

private theorem draw_preserves (s : TransferState d₁ d₂ R)
    (funded : s.debt ≤ s.balance.val) (hs : s.served = true) (u : Bool) :
    (s.tick true u).served = true ∧ (s.tick true u).debt ≤ (s.tick true u).balance.val := by
  have accounting := s.conservation true u
  have enough : s.charge ≤ s.balance.val := by omega
  exact ⟨by simp [tick, hs, enough], by change _ ≤ s.balance.val - s.charge; omega⟩

private theorem funded_wins (s : TransferState d₁ d₂ R) (dist : _ → Finset Bool) (live)
    (hs : s.served = true) (funded : s.debt ≤ s.balance.val) :
    s ∈ ((interface d₁ d₂ R).arena false dist live).winningRegion := by
  apply ((interface d₁ d₂ R).arena false dist live).F.le_gfp
    (a := {t | t.served = true ∧ t.debt ≤ t.balance.val}) _ ⟨hs, funded⟩
  intro t ht
  exact ⟨ht.1, fun _ _ => ⟨(true,false), Finset.mem_univ _, fun u _ => draw_preserves t ht.2 ht.1 u⟩⟩

/-- One withdrawal, followed only by keep messages after the supply goes
offline, already suffices for the lower bound. -/
def withdrawal (s : TransferState d₁ d₂ R) := !s.online

private theorem necessary (dist : TransferState d₁ d₂ R → Finset Bool) (live)
    (can : ∀ s, s.withdrawal ∈ dist s) (s : TransferState d₁ d₂ R)
    (win : s ∈ ((interface d₁ d₂ R).arena false dist live).winningRegion) : s.debt ≤ s.balance.val := by
  let A := (interface d₁ d₂ R).arena false dist live
  induction n : s.debt using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases zero : s.debt = 0
    · omega
    obtain ⟨c, _, next⟩ := (A.winning_iff.mp win).2 () (Finset.mem_singleton_self _)
    let t := s.tick c.1 s.withdrawal
    have ht : t ∈ A.winningRegion := next _ (can s)
    have service : t.served = true := (A.winning_iff.mp ht).1
    have con : t.debt + s.charge = s.debt := s.conservation ..
    have pos : 0 < s.charge := by unfold debt at zero; unfold charge; omega
    have rem := ih t.debt (by omega) t ht rfl
    have off : (s.online && s.withdrawal) = false := by cases h : s.online <;> simp [withdrawal, h]
    obtain ⟨draw, keep⟩ := c
    cases draw with
    | false =>
      have h0 : s.charge ≠ 0 := Nat.ne_of_gt pos
      simp [t, tick, h0, off] at service
    | true =>
      have h0 : s.charge ≠ 0 := Nat.ne_of_gt pos
      have enough : s.charge ≤ s.balance.val := (by simpa [t, tick, h0] using service : s.served = true ∧ s.charge ≤ s.balance.val).2
      change t.debt ≤ s.balance.val - s.charge at rem
      omega

theorem hostile_region_iff (s : TransferState d₁ d₂ R) :
    s ∈ ((interface d₁ d₂ R).arena false).winningRegion ↔ s.served = true ∧ s.debt ≤ s.balance.val :=
  ⟨fun h => ⟨(((interface d₁ d₂ R).arena false).winning_iff.mp h).1,
    necessary _ _ (fun _ => Finset.mem_univ _) s h⟩,
    fun h => funded_wins s _ _ h.1 h.2⟩

theorem reserve_spending_contract (s : TransferState d₁ d₂ R) (hs : s.served = true)
    (funded : s.debt ≤ s.balance.val) :
    (true,false) ∈ ((interface d₁ d₂ R).arena false).synthesizedContract s () := by
  apply ((interface d₁ d₂ R).arena false).mem_contract.mpr
  exact ⟨Finset.mem_univ _, fun u _ => (hostile_region_iff _).mpr (draw_preserves s funded hs u)⟩

def singleWithdrawalArena (d₁ d₂ R : Nat) := (interface d₁ d₂ R).arena false
  (fun s => {s.withdrawal}) (fun _ => Finset.singleton_nonempty _)

theorem one_withdrawal_defeats {s : TransferState d₁ d₂ R} (short : s.balance.val < s.debt) :
    s ∉ (singleWithdrawalArena d₁ d₂ R).winningRegion :=
  fun win => (Nat.not_le_of_gt short) (necessary _ _ (fun _ => Finset.mem_singleton_self _) s win)

theorem transfer_reserve_realizable_iff (d r : Nat) :
    initial d 0 r ∈ ((interface d 0 r).arena false).winningRegion ↔ d ≤ r := by
  rw [hostile_region_iff]
  simp [initial, debt]

theorem shared_reserve_composition_conflict {d₁ d₂ R : Nat} (_first : 0 < d₁) (_second : 0 < d₂)
    (each : max d₁ d₂ ≤ R) (short : R < d₁+d₂) :
    initial d₁ 0 R ∈ ((interface d₁ 0 R).arena false).winningRegion ∧
    initial d₂ 0 R ∈ ((interface d₂ 0 R).arena false).winningRegion ∧
    initial d₁ d₂ R ∉ ((interface d₁ d₂ R).arena false).winningRegion := by
  refine ⟨(transfer_reserve_realizable_iff ..).mpr ((le_max_left ..).trans each),
    (transfer_reserve_realizable_iff ..).mpr ((le_max_right ..).trans each), fun h => ?_⟩
  exact (Nat.not_le_of_gt short) ((hostile_region_iff _).mp h).2

private theorem cooperative_wins (s : TransferState d₁ d₂ R) (on : s.online = true) (hs : s.served = true) :
    s ∈ ((interface d₁ d₂ R).arena true).winningRegion := by
  apply ((interface d₁ d₂ R).arena true).F.le_gfp (a := {t | t.online = true ∧ t.served = true}) _ ⟨on, hs⟩
  intro t ht
  obtain ⟨hon, served⟩ := ht
  refine ⟨served, fun _ _ => ⟨(false,true), Finset.mem_univ _, fun _ _ => ?_⟩⟩
  change (t.tick false true).online = true ∧ (t.tick false true).served = true
  simp [tick, hon, served]

/-- With empty escrow the direct contract obliges the host to maintain
ordinary supply. Under hostile ownership the same initial promise loses. -/
theorem dual_coalition_synthesis {d : Nat} (pending : 0 < d) :
    let s := initial d 0 0
    let A := (interface d 0 0).arena true
    s ∈ A.winningRegion ∧ (false,true) ∈ A.synthesizedContract s () ∧
      (∀ draw, (draw,false) ∉ A.synthesizedContract s ()) ∧
      s ∉ ((interface d 0 0).arena false).winningRegion := by
  intro s A
  have hc : s.charge ≠ 0 := by simp [s, initial, charge]; omega
  refine ⟨cooperative_wins s rfl rfl, A.mem_contract.mpr ⟨Finset.mem_univ _, fun _ _ =>
    cooperative_wins _ rfl (by simp [A, interface, ServiceInterface.arena, tick, s, initial])⟩, ?_,
    fun h => (Nat.not_le_of_gt pending) ((transfer_reserve_realizable_iff ..).mp h)⟩
  intro draw allowed
  have next := (A.mem_contract.mp allowed).2 false (Finset.mem_univ _)
  have safe := (A.winning_iff.mp next).1
  change (s.tick draw false).served = true at safe
  cases draw <;> simp [tick, hc] at safe

/-- The request phase exposes each guest's independent decision. The idle
request in the service phase leaves both already-issued requests outstanding. -/
def requested (d₁ d₂ R : Nat) (q : Bool × Bool) : TransferState d₁ d₂ R :=
  { initial d₁ d₂ R with
    first := if q.1 then Fin.last _ else 0
    second := if q.2 then Fin.last _ else 0 }

def requestArena (d₁ d₂ R : Nat) :
    SynthesisArena (Option (TransferState d₁ d₂ R)) (Bool × Bool) (Bool × Bool) Bool where
  requests s := if s.isNone then Finset.univ else {(false,false)}
  controls _ _ := Finset.univ
  disturbances _ _ _ := Finset.univ
  requests_nonempty s := by cases s <;> simp
  disturbances_nonempty _ _ _ := Finset.univ_nonempty
  step s q c u := some (s.elim (requested d₁ d₂ R q) (fun t => t.tick c.1 u))
  safe s := s.elim true served

theorem pending_request_region (s : TransferState d₁ d₂ R) :
    some s ∈ (requestArena d₁ d₂ R).winningRegion ↔ s ∈ ((interface d₁ d₂ R).arena false).winningRegion := by
  let A := requestArena d₁ d₂ R
  let B := (interface d₁ d₂ R).arena false
  constructor
  · intro h
    exact B.F.le_gfp (a := {t | some t ∈ A.winningRegion}) (by
      intro t ht
      obtain ⟨safe, win⟩ := A.winning_iff.mp ht
      exact ⟨safe, fun _ _ => win (false,false) (Finset.mem_singleton_self _)⟩) h
  · intro hs
    apply A.F.le_gfp (a := {t | ∃ v ∈ B.winningRegion, t = some v}) _ ⟨s, hs, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨safe, win⟩ := B.winning_iff.mp hv
    obtain ⟨c, hc, hu⟩ := win () (Finset.mem_singleton_self _)
    exact ⟨safe, fun _ _ => ⟨c, hc, fun u h => ⟨_, hu u h, rfl⟩⟩⟩

theorem concurrent_request_realizable_iff (d₁ d₂ R : Nat) :
    none ∈ (requestArena d₁ d₂ R).winningRegion ↔ d₁ + d₂ ≤ R := by
  let A := requestArena d₁ d₂ R
  constructor
  · intro win
    obtain ⟨c, _, hu⟩ := (A.winning_iff.mp win).2 (true,true) (Finset.mem_univ _)
    have hw := (pending_request_region _).mp (hu false (Finset.mem_univ _))
    exact ((hostile_region_iff _).mp hw).2
  · intro enough
    apply A.winning_iff.mpr
    refine ⟨rfl, fun q _ => ⟨(false,false), Finset.mem_univ _, fun _ _ =>
      (pending_request_region _).mpr ((hostile_region_iff _).mpr ⟨rfl, ?_⟩)⟩⟩
    change (requested d₁ d₂ R q).debt ≤ R
    obtain ⟨a,b⟩ := q
    cases a <;> cases b <;> simp [requested, debt] <;> omega

theorem computed_concurrent_request_iff (d₁ d₂ R : Nat) :
    none ∈ (requestArena d₁ d₂ R).computeWinningFinset ↔ d₁ + d₂ ≤ R :=
  (requestArena ..).mem_computeWinningFinset_iff_mem_winningRegion.trans (concurrent_request_realizable_iff ..)

end TransferState

/-- Elapsed fast ticks are observable. At the window boundary refusal is
processed before a simultaneous commitment. A completed refusal is absorbing. -/
inductive ClockState (window : Nat)
  | waiting (elapsed : Fin (window+1))
  | refused
  | committed
  deriving DecidableEq, Fintype

namespace ClockState

def advance {w : Nat} (e : Fin (w+1)) : Fin (w+1) :=
  ⟨min w (e.val+1), Nat.lt_succ_of_le (min_le_left ..)⟩

def tick {w : Nat} (κ rounds : Nat) (s : ClockState w) (veto commit : Bool) : ClockState w :=
  match s with
  | .waiting e =>
    if veto = true ∧ rounds ≤ e.val / κ then .refused
    else if commit = true ∧ e.val = w then .committed else .waiting (advance e)
  | .refused => .refused
  | .committed => .committed

/-- The protected veto request is pending throughout inspection. Each
completed block of κ fast ticks supplies one patient observation round. -/
def arena (κ rounds w : Nat) : SynthesisArena (ClockState w) Unit Bool Bool where
  requests _ := {()}
  controls _ _ := Finset.univ
  disturbances _ _ _ := Finset.univ
  requests_nonempty _ := Finset.singleton_nonempty _
  disturbances_nonempty _ _ _ := Finset.univ_nonempty
  step s _ := tick κ rounds s
  safe s := decide (s ≠ .committed)

theorem clock_gap_standstill_iff {κ d : Nat} (hκ : 0 < κ) (_hd : 0 < d) (w : Nat) :
    waiting (0 : Fin (w+1)) ∈ (arena κ d w).winningRegion ↔ κ * d ≤ w := by
  let A := arena κ d w
  have ready (n : Nat) : d ≤ n / κ ↔ κ * d ≤ n := by
    rw [Nat.le_div_iff_mul_le hκ, Nat.mul_comm]
  constructor
  · intro win
    by_contra! short
    have impossible (e : Fin (w+1)) (h : waiting e ∈ A.winningRegion) : False := by
      induction k : w - e.val using Nat.strong_induction_on generalizing e with
      | ind k ih =>
        obtain ⟨c, _, next⟩ := (A.winning_iff.mp h).2 () (Finset.mem_singleton_self _)
        have ht : tick κ d (.waiting e) c true ∈ A.winningRegion := next true (Finset.mem_univ _)
        have no : ¬ d ≤ e.val / κ := fun x => (Nat.not_le_of_gt short) ((ready _).mp x |>.trans (Nat.le_of_lt_succ e.isLt))
        by_cases endWindow : e.val = w
        · rw [endWindow] at no
          simp [tick, endWindow, no] at ht
          have := (A.winning_iff.mp ht).1
          simp [A, arena] at this
        · simp [tick, endWindow, no] at ht
          exact ih (w - (advance e).val) (by have := e.isLt; simp only [advance]; omega) _ ht rfl
    exact impossible 0 win
  · intro enough
    apply A.F.le_gfp (a := {s | s ≠ .committed}) _ (by intro eq; cases eq)
    intro s hs
    refine ⟨by simpa [A, arena] using hs, fun _ _ => ⟨true, Finset.mem_univ _, fun u _ => ?_⟩⟩
    change tick κ d s true u ≠ .committed
    cases s with
    | committed => exact (hs rfl).elim
    | refused => intro eq; cases eq
    | waiting e =>
      by_cases atEnd : e.val = w
      · have ok := (ready e.val).mpr (by rwa [atEnd])
        simp [tick, ok]
      · simp [tick, atEnd]
        split <;> simp

theorem no_window_loses {κ d : Nat} (hκ : 0 < κ) (hd : 0 < d) :
    waiting (0 : Fin 1) ∉ (arena κ d 0).winningRegion := by
  rw [clock_gap_standstill_iff hκ hd]
  exact Nat.not_le_of_gt (Nat.mul_pos hκ hd)

end ClockState
end SentientRights.Contracts

end
