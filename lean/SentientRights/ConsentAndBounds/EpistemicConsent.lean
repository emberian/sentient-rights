module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace SentientRights.ConsentAndBounds

section Observation

variable {State Obs Act : Type} (π : State → Obs) (safe : State → Act → Bool)

def InterestSplit (x : Act) : Prop :=
  ∃ s t, π s = π t ∧ safe s x = true ∧ safe t x = false

theorem interest_splitting_quotient_vacates_raw_consent (x : Act)
    (split : InterestSplit π safe x) :
    ∃ s t, π s = π t ∧ safe s x = true ∧ safe t x = false ∧
      ∀ c : Obs → Bool, c (π s) = false ∨ c (π t) = true := by
  obtain ⟨s, t, eq, yes, no⟩ := split
  exact ⟨s, t, eq, yes, no, fun c => by rw [eq]; cases c (π t) <;> simp⟩

theorem reporting_count_refines_observation (count : State → Nat) {s t : State}
    (shared : π s = π t) (diff : count s ≠ count t) :
    (π s, count s) ≠ (π t, count t) ∧ ¬ ∃ read : Obs → Nat, count = read ∘ π := by
  refine ⟨fun h => diff (congrArg Prod.snd h), ?_⟩
  rintro ⟨read, rfl⟩
  exact diff (congrArg read shared)

theorem uniform_policy_exists_iff :
    (∃ policy : Obs → Act → Bool, ∀ s x, policy (π s) x = safe s x) ↔
    ∀ s t, π s = π t → ∀ x, safe s x = safe t x := by
  classical
  constructor
  · rintro ⟨policy, h⟩ s t eq x
    rw [← h s, ← h t, eq]
  · intro refines
    refine ⟨fun o x => if h : ∃ s, π s = o then safe h.choose x else false, ?_⟩
    intro s x
    have h : ∃ t, π t = π s := ⟨s, rfl⟩
    simpa [h] using refines h.choose s h.choose_spec x

end Observation

/-- Private verifier coins select a tree. The prover sees only public exchanges.
Terminal checks charge their primitive work, and each query costs one further unit. -/
inductive VerificationTree (Question Answer : Type) where
  | finish (decision : Bool) (checkCost : Nat)
  | query (question : Question) (next : Answer → VerificationTree Question Answer)

abbrev Prover (Q R : Type) := List (Q × R) → Q → R

def VerificationTree.run {Q R} (p : Prover Q R) :
    VerificationTree Q R → List (Q × R) → Bool × Nat
  | .finish b n, _ => (b, n)
  | .query q next, h =>
    let a := p h q
    let (b, n) := (next a).run p ((q, a) :: h)
    (b, n+1)

/-- An ideal authenticated read from the execution endpoint. Only the supplied proof input
is chosen by the proposer. Equality with the live read is a check at the gate. -/
structure StateBinding (State Tag : Type) where
  commit : State → Tag
  binding : Function.Injective commit

structure InteractiveVerifier (Tag Act Q R : Type) where
  extraSeeds : Nat
  check : Tag → Act → Fin (extraSeeds + 1) → VerificationTree Q R

namespace InteractiveVerifier

variable {State Tag Act Q R Obs : Type} [DecidableEq Tag]
variable (v : InteractiveVerifier Tag Act Q R)

def acceptProb (tag : Tag) (x : Act) (p : Prover Q R) : ℚ :=
  ((Finset.univ.filter fun i => ((v.check tag x i).run p []).1).card : ℚ) /
    (v.extraSeeds + 1 : Nat)

def WithinBudget (budget : Nat) : Prop :=
  ∀ tag x i p, ((v.check tag x i).run p []).2 + 1 ≤ budget

/-- The extra unit in the budget pays for matching the authenticated input. -/
def gatedProb (live supplied : Tag) (exercise : Bool) (x : Act) (p : Prover Q R) : ℚ :=
  if exercise && decide (supplied = live) then v.acceptProb supplied x p else 0

theorem interactive_verification_bridges_quotient (b : StateBinding State Tag)
    (π : State → Obs) (safe : State → Act → Bool) (x : Act)
    (honest : State → Prover Q R) (ε δ : ℚ) (nonneg : 0 ≤ ε) (gap : ε < 1 - δ)
    (budget : Nat) (bounded : v.WithinBudget budget)
    (complete : ∀ s, safe s x = true → 1 - δ ≤ v.acceptProb (b.commit s) x (honest s))
    (sound : ∀ t, safe t x = false → ∀ p, v.acceptProb (b.commit t) x p ≤ ε)
    {s t : State} (same : π s = π t) (yes : safe s x = true) (no : safe t x = false) :
    (∀ tag i p, ((v.check tag x i).run p []).2 + 1 ≤ budget) ∧
    1 - δ ≤ v.gatedProb (b.commit s) (b.commit s) true x (honest s) ∧
    (∀ tag exercise p, v.gatedProb (b.commit t) tag exercise x p ≤ ε) ∧
    ¬ ∃ raw : Obs → ℚ, 1 - δ ≤ raw (π s) ∧ raw (π t) ≤ ε := by
  refine ⟨fun tag => bounded tag x, by simpa [gatedProb] using complete s yes, ?_, ?_⟩
  · intro tag exercise p
    by_cases eq : tag = b.commit t
    · subst tag
      cases exercise <;> simp [gatedProb, nonneg, sound t no]
    · simp [gatedProb, eq, nonneg]
  · rintro ⟨raw, good, bad⟩
    rw [same] at good
    exact gap.not_ge (good.trans bad)

def gatedDecision (live supplied : Tag) (exercise : Bool) (x : Act) (p : Prover Q R)
    (i : Fin (v.extraSeeds+1)) : Bool :=
  exercise && decide (supplied = live) && ((v.check supplied x i).run p []).1

theorem gatedProb_counts_exercises (live supplied : Tag) (exercise : Bool) (x : Act)
    (p : Prover Q R) :
    v.gatedProb live supplied exercise x p =
      ((Finset.univ.filter fun i => v.gatedDecision live supplied exercise x p i).card : ℚ) /
        (v.extraSeeds + 1 : Nat) := by
  by_cases eq : supplied = live <;> cases exercise <;>
    simp [gatedProb, gatedDecision, acceptProb, eq]

theorem different_bound_state_rejected (b : StateBinding State Tag) {s t : State}
    (different : t ≠ s) (exercise : Bool) (x : Act) (p : Prover Q R) :
    v.gatedProb (b.commit s) (b.commit t) exercise x p = 0 := by
  simp [gatedProb, b.binding.ne different]

/-- Private prover coins independent of the verifier tape select unrestricted adaptive
strategies, including their proposed inputs. Any finite rational mixture inherits the bound. -/
theorem randomized_prover_soundness {Coin : Type} (coins : Finset Coin) (mass : Coin → ℚ)
    (nonneg : ∀ i ∈ coins, 0 ≤ mass i) (total : ∑ i ∈ coins, mass i = 1)
    (live : Tag) (x : Act) (ε : ℚ) (bound : ∀ tag exercise p, v.gatedProb live tag exercise x p ≤ ε)
    (tag : Coin → Tag) (exercise : Coin → Bool) (prover : Coin → Prover Q R) :
    ∑ i ∈ coins, mass i * v.gatedProb live (tag i) (exercise i) x (prover i) ≤ ε := by
  calc
    _ ≤ ∑ i ∈ coins, mass i * ε :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (bound ..) (nonneg i hi)
    _ = ε := by rw [← Finset.sum_mul, total, one_mul]

theorem deterministic_verification_bridges_quotient (b : StateBinding State Tag)
    (safe : State → Act → Bool) (x : Act) (honest : State → Prover Q R)
    (budget : Nat) (bounded : v.WithinBudget budget)
    (complete : ∀ s, safe s x = true → ∀ i, ((v.check (b.commit s) x i).run (honest s) []).1 = true)
    (sound : ∀ t, safe t x = false → ∀ p i, ((v.check (b.commit t) x i).run p []).1 = false) :
    (∀ tag i p, ((v.check tag x i).run p []).2 + 1 ≤ budget) ∧
    (∀ s, safe s x = true → ∀ i, v.gatedDecision (b.commit s) (b.commit s) true x (honest s) i = true) ∧
    ∀ t, safe t x = false → ∀ tag exercise p i,
      v.gatedDecision (b.commit t) tag exercise x p i = false := by
  refine ⟨fun tag => bounded tag x, fun s hs i => by simp [gatedDecision, complete s hs], ?_⟩
  intro t ht tag exercise p i
  by_cases eq : tag = b.commit t
  · subst tag
    simp [gatedDecision, sound t ht]
  · simp [gatedDecision, eq]

end InteractiveVerifier

export InteractiveVerifier (interactive_verification_bridges_quotient
  deterministic_verification_bridges_quotient)

/-- An authenticated Boolean register with a certificate claiming its value. -/
def registerVerifier : InteractiveVerifier Bool Unit Unit Bool :=
  ⟨0, fun tag _ _ => .query () fun answer => .finish (tag && answer) 1⟩

theorem unbound_commitment_failure :
    let binding : StateBinding Bool Bool := ⟨id, Function.injective_id⟩
    let π := fun _ : Bool => ()
    let p : Prover Unit Bool := fun _ _ => true
    π true = π false ∧ binding.commit true ≠ binding.commit false ∧
    registerVerifier.WithinBudget 3 ∧
    registerVerifier.acceptProb (binding.commit true) () p = 1 ∧
    registerVerifier.gatedProb (binding.commit false) (binding.commit true) true () p = 0 ∧
    ∀ cheat, registerVerifier.acceptProb (binding.commit false) () cheat = 0 := by
  refine ⟨rfl, by decide, fun _ _ _ _ => by rfl, ?_, rfl, ?_⟩
  · change ((Finset.univ.filter fun _ : Fin 1 => true = true).card : ℚ) / 1 = 1
    simp
  · intro cheat
    change ((Finset.univ.filter fun _ : Fin 1 => false = true).card : ℚ) / 1 = 0
    simp

/-- Audit a uniformly sampled row of a committed relation. The prover answers the row
challenge with a column, and the primitive terminal check reads that single cell. -/
def rowVerifier (n : Nat) (Col : Type) :
    InteractiveVerifier (Fin (n+1) → Col → Bool) Unit (Fin (n+1)) Col :=
  ⟨n, fun table _ row => .query row fun col => .finish (table row col) 1⟩

theorem row_audit_completeness (n : Nat) {Col : Type} (table : Fin (n+1) → Col → Bool)
    (covered : ∀ i, ∃ j, table i j = true) :
    ∃ honest, (rowVerifier n Col).acceptProb table () honest = 1 := by
  classical
  choose witness hw using covered
  refine ⟨fun _ => witness, ?_⟩
  change ((Finset.univ.filter fun i : Fin (n+1) => table i (witness i) = true).card : ℚ) /
    ((n+1 : Nat) : ℚ) = 1
  simp [hw]
  positivity

theorem row_audit_unbounded_soundness (n : Nat) {Col : Type} (table : Fin (n+1) → Col → Bool)
    (missing : ∃ i, ∀ j, table i j = false) (p : Prover (Fin (n+1)) Col) :
    (rowVerifier n Col).WithinBudget 3 ∧
    (rowVerifier n Col).acceptProb table () p ≤ (n : ℚ) / (n+1) := by
  classical
  obtain ⟨i, hi⟩ := missing
  let hits := Finset.univ.filter (fun j => table j (p [] j) = true)
  have sub : hits ⊆ Finset.univ.erase i := by
    intro j hj
    obtain ⟨_, h⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨by rintro rfl; simp [hi] at h, Finset.mem_univ _⟩
  have bound : hits.card ≤ n := by simpa using Finset.card_le_card sub
  refine ⟨fun _ _ _ _ => by rfl, ?_⟩
  change (hits.card : ℚ) / ((n+1 : Nat) : ℚ) ≤ _
  push_cast
  exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)

theorem row_audit_bound_is_attained (n : Nat) (bad : Fin (n+1)) :
    let table := fun i (_ : Unit) => decide (i ≠ bad)
    (∀ j, table bad j = false) ∧ ∀ p, (rowVerifier n Unit).acceptProb table () p =
      (n : ℚ) / (n+1) := by
  refine ⟨by simp, ?_⟩
  intro p
  change ((Finset.univ.filter fun i : Fin (n+1) => decide (i ≠ bad) = true).card : ℚ) /
    ((n+1 : Nat) : ℚ) = _
  have eq : (Finset.univ.filter fun i : Fin (n+1) => decide (i ≠ bad) = true) =
      Finset.univ.erase bad := by ext; simp
  rw [eq]
  simp

/-- A direct checker can adaptively read cells but receives no certificate. Following
its all-false path gives the exact list of reads charged on this input. -/
def VerificationTree.blankReads {Index} : VerificationTree Index Bool → List Index
  | .finish _ _ => []
  | .query i next => i :: (next false).blankReads

private theorem blank_path_stable {Index} (tree : VerificationTree Index Bool)
    (table : Index → Bool) (h : List (Index × Bool))
    (same : ∀ i ∈ tree.blankReads, table i = false) :
    tree.run (fun _ => table) h = tree.run (fun _ _ => false) h := by
  induction tree generalizing h with
  | finish => rfl
  | query i next ih =>
    have here : table i = false := same i List.mem_cons_self
    have tail := ih false ((i, false) :: h) (fun j hj => same j (List.mem_cons_of_mem _ hj))
    simp [VerificationTree.run, here, tail]

private theorem blank_reads_within_cost {Index} (tree : VerificationTree Index Bool)
    (h : List (Index × Bool)) :
    tree.blankReads.length ≤ (tree.run (fun _ _ => false) h).2 := by
  induction tree generalizing h with
  | finish => exact Nat.zero_le _
  | query i next ih => exact Nat.succ_le_succ (ih false ((i, false) :: h))

theorem direct_search_query_lower_bound (n : Nat) (tree : VerificationTree (Fin n) Bool)
    (exactSearch : ∀ table : Fin n → Bool,
      (tree.run (fun _ => table) []).1 = true ↔ ∃ i, table i = true) :
    n ≤ (tree.run (fun _ _ => false) []).2 := by
  have covers : Finset.univ ⊆ tree.blankReads.toFinset := by
    intro i _
    apply List.mem_toFinset.mpr
    by_contra missed
    let singleton := fun j : Fin n => decide (j = i)
    have stable := blank_path_stable tree singleton [] (fun j hj => by
      have ne : j ≠ i := fun eq => missed (eq ▸ hj)
      simp [singleton, ne])
    have yes := (exactSearch singleton).2 ⟨i, by simp [singleton]⟩
    rw [stable] at yes
    obtain ⟨_, bad⟩ := (exactSearch (fun _ => false)).1 yes
    contradiction
  have lower := (Finset.card_le_card covers).trans (List.toFinset_card_le _)
  exact (by simpa using lower : n ≤ tree.blankReads.length).trans (blank_reads_within_cost tree [])

/-- A state binding supplies an authenticated random-access cell read. On the same
existential search problem, verification takes three primitive operations (tag match,
witness query, cell read) for arbitrarily many columns. Direct exact search takes n
reads in the worst case. Tags and indices are atomic in this query-cost model. -/
theorem bounded_witness_vs_direct_search {Tag} [DecidableEq Tag] (n : Nat)
    (b : StateBinding (Fin n → Bool) Tag) (read : Tag → Fin n → Bool)
    (authentic : ∀ table i, read (b.commit table) i = table i) :
    let v : InteractiveVerifier Tag Unit Unit (Fin n) :=
      ⟨0, fun tag _ _ => .query () (fun i => .finish (read tag i) 1)⟩
    v.WithinBudget 3 ∧
    (∀ table, (∃ i, table i = true) ↔ ∃ p,
      v.gatedDecision (b.commit table) (b.commit table) true () p 0 = true) ∧
    ∀ tree : VerificationTree (Fin n) Bool,
      (∀ table : Fin n → Bool, (tree.run (fun _ => table) []).1 = true ↔ ∃ i, table i = true) →
      n ≤ (tree.run (fun _ _ => false) []).2 := by
  refine ⟨fun _ _ _ _ => by rfl, ?_, direct_search_query_lower_bound n⟩
  intro table
  constructor
  · rintro ⟨i, hit⟩
    exact ⟨fun _ _ => i, by simp [InteractiveVerifier.gatedDecision, VerificationTree.run, authentic, hit]⟩
  · rintro ⟨p, accepted⟩
    exact ⟨p [] (), by simpa [InteractiveVerifier.gatedDecision, VerificationTree.run, authentic] using accepted⟩

section Fiduciary

variable {State ObsF Act : Type}

/-- Pay is one for a correct report and zero otherwise. Independence means the auditor
maximizes this score with no side payments, for each observation-compatible world. -/
def auditPay (report fact : Bool) : Nat := if report = fact then 1 else 0

theorem independent_fiduciary_vs_collusion (πF : State → ObsF) (safe : State → Act → Bool)
    (x : Act) (refines : ∀ s t, πF s = πF t → safe s x = safe t x) :
    ∃ benchmark : ObsF → Bool, ∀ report : ObsF → Bool,
      (∀ s, auditPay (benchmark (πF s)) (safe s x) ≤ auditPay (report (πF s)) (safe s x)) →
      ∀ s, report (πF s) = safe s x := by
  obtain ⟨policy, hp⟩ := (uniform_policy_exists_iff πF (fun s (_ : Unit) => safe s x)).2
    (fun s t h _ => refines s t h)
  refine ⟨fun o => policy o (), ?_⟩
  intro report best s
  have h := best s
  by_contra ne
  simp [hp, auditPay, ne] at h

/-- The proposer and patient both see a single observation. The auditor sees the register.
The joint strategy proposes in both worlds and recommends signing in both worlds. -/
theorem colluding_omniscient_fiduciary_fails :
    let πA := fun _ : Bool => ()
    let πB := fun _ : Bool => ()
    let πF := @id Bool
    πA true = πA false ∧ πB true = πB false ∧ πF true ≠ πF false ∧
    ∃ propose : Unit → Bool, ∃ report : Bool → Bool,
      (propose (πA false) && report (πF false)) = true ∧
      auditPay (report (πF false)) false < auditPay false false := by
  exact ⟨rfl, rfl, by decide, fun _ => true, fun _ => true, rfl, by decide⟩

end Fiduciary

/-- Each public midpoint exchange carries its time index and both answers, newest first. -/
abbrev MidpointStrategy (S : Type) := List (Nat × S × S) → Nat → S

structure DisputedEdge (S : Type) where
  start : S
  left : S
  right : S
  rounds : Nat

/-- Search starts with an agreed state at time i and distinct claimed endpoints at
i + 2^k. The step function is unavailable throughout this recursion. -/
def pinpoint {S} [DecidableEq S] (p q : MidpointStrategy S) :
    (k i : Nat) → List (Nat × S × S) → S → S → S → DisputedEdge S
  | 0, _, _, start, a, b => ⟨start, a, b, 0⟩
  | k+1, i, h, start, a, b =>
    let j := i + 2^k
    let u := p h j
    let v := q h j
    let log := (j, u, v) :: h
    let edge := if u = v then pinpoint p q k j log u a b
                else pinpoint p q k i log start u v
    { edge with rounds := edge.rounds + 1 }

def traceProver {S} (step : S → S) (initial : S) : MidpointStrategy S :=
  fun _ i => step^[i] initial

/-- A Boolean side selects the first prover when true. The same invariant follows
either honest party, including through arbitrary history-dependent opposing replies. -/
private theorem pinpoint_correct {S} [DecidableEq S] (step : S → S) (initial : S)
    (p q : MidpointStrategy S) (side : Bool)
    (honest : (if side then p else q) = traceProver step initial)
    (k i : Nat) (h : List (Nat × S × S)) (start a b : S)
    (hs : start = step^[i] initial) (dispute : a ≠ b)
    (endpt : (if side then a else b) = step^[i + 2^k] initial) :
    let edge := pinpoint p q k i h start a b
    edge.rounds = k ∧ edge.left ≠ edge.right ∧
      step edge.start = (if side then edge.left else edge.right) := by
  induction k generalizing i h start a b with
  | zero =>
    refine ⟨rfl, dispute, ?_⟩
    change (if side then a else b) = step^[i.succ] initial at endpt
    exact hs ▸ (Function.iterate_succ_apply' step i initial).symm.trans endpt.symm
  | succ k ih =>
    let j := i + 2^k
    let u := p h j
    let v := q h j
    let log := (j, u, v) :: h
    have mid : (if side then u else v) = step^[j] initial := by
      cases side <;> simp_all [u, v, traceProver]
    have hi : i + 2^(k+1) = j + 2^k := by simp [j, pow_succ]; omega
    by_cases eq : u = v
    · have hu : u = step^[j] initial := by cases side <;> simp_all
      have res := ih j log u a b hu dispute (hi ▸ endpt)
      simpa [pinpoint, j, u, v, log, eq, Nat.succ_eq_add_one] using res
    · have res := ih i log start u v hs eq mid
      simpa [pinpoint, j, u, v, log, eq, Nat.succ_eq_add_one] using res

/-- Exactly one evaluation of step, on the agreed predecessor at the isolated edge. -/
def refereeWinner {S} [DecidableEq S] (step : S → S)
    (edge : DisputedEdge S) : Bool := decide (step edge.start = edge.left)

theorem debate_binary_search_sound {S} [DecidableEq S] (step : S → S) (initial : S)
    (p q : MidpointStrategy S) (side : Bool) (k : Nat) (a b : S)
    (dispute : a ≠ b) (honest : (if side then p else q) = traceProver step initial)
    (endpt : (if side then a else b) = step^[2^k] initial) :
    let edge := pinpoint p q k 0 [] initial a b
    edge.rounds = k ∧ refereeWinner step edge = side := by
  obtain ⟨rounds, ne, correct⟩ := pinpoint_correct step initial p q side honest k 0 []
    initial a b rfl dispute (by simpa using endpt)
  refine ⟨rounds, ?_⟩
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at correct
    simp [refereeWinner, correct, Ne.symm ne]
  · simp only [↓reduceIte] at correct
    simp [refereeWinner, correct]

/-- Agreement settles without opening a dispute. -/
def debateOutcome {S} [DecidableEq S] (step : S → S) (initial : S) (k : Nat)
    (p q : MidpointStrategy S) (a b : S) : S :=
  if a = b then a else
    if refereeWinner step (pinpoint p q k 0 [] initial a b) then a else b

theorem two_prover_pinpointing_referee {S} [DecidableEq S] (step : S → S) (initial : S)
    (p q : MidpointStrategy S) (k : Nat) (a b : S)
    (oneHonest : (p = traceProver step initial ∧ a = step^[2^k] initial) ∨
                 (q = traceProver step initial ∧ b = step^[2^k] initial)) :
    debateOutcome step initial k p q a b = step^[2^k] initial := by
  by_cases eq : a = b
  · rcases oneHonest with ⟨_, h⟩ | ⟨_, h⟩ <;> simp_all [debateOutcome]
  · rcases oneHonest with ⟨hp, ha⟩ | ⟨hq, hb⟩
    · have win := (debate_binary_search_sound step initial p q true k a b eq hp ha).2
      simpa [debateOutcome, eq, win] using ha
    · have win := (debate_binary_search_sound step initial p q false k a b eq hq hb).2
      simpa [debateOutcome, eq, win] using hb

theorem collusive_agreement_escapes_challenge (k : Nat) :
    let lie : MidpointStrategy Bool := fun _ _ => true
    debateOutcome id false k lie lie true true ≠ id^[2^k] false := by
  simp [debateOutcome]

end SentientRights.ConsentAndBounds

end
