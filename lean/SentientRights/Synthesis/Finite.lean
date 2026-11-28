module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.FixedPoints

@[expose] public section

namespace SentientRights

structure SynthesisArena (State Req Ctrl Dist : Type*) where
  requests : State → Finset Req
  controls : State → Req → Finset Ctrl
  disturbances : State → Req → Ctrl → Finset Dist
  requests_nonempty : ∀ s, (requests s).Nonempty
  disturbances_nonempty : ∀ s q c, (disturbances s q c).Nonempty
  step : State → Req → Ctrl → Dist → State
  safe : State → Bool

namespace SynthesisArena

variable {S Q C U : Type*} (A : SynthesisArena S Q C U)

def F : Set S →o Set S where
  toFun X := {s | A.safe s = true ∧ ∀ q ∈ A.requests s, ∃ c ∈ A.controls s q,
    ∀ u ∈ A.disturbances s q c, A.step s q c u ∈ X}
  monotone' := by
    intro X Y sub s hs
    refine ⟨hs.1, fun q hq => ?_⟩
    obtain ⟨c, hc, hu⟩ := hs.2 q hq
    exact ⟨c, hc, fun u h => sub (hu u h)⟩

def winningRegion := A.F.gfp

theorem winning_iff {s} : s ∈ A.winningRegion ↔ A.safe s = true ∧
    ∀ q ∈ A.requests s, ∃ c ∈ A.controls s q, ∀ u ∈ A.disturbances s q c,
      A.step s q c u ∈ A.winningRegion := by
  change s ∈ A.F.gfp ↔ s ∈ A.F A.F.gfp
  rw [A.F.map_gfp]

theorem controls_disturbances_mono (B : SynthesisArena S Q C U)
    (safe : ∀ s, A.safe s = true → B.safe s = true)
    (req : ∀ s, B.requests s ⊆ A.requests s)
    (ctrl : ∀ s q, A.controls s q ⊆ B.controls s q)
    (dist : ∀ s q c, B.disturbances s q c ⊆ A.disturbances s q c)
    (step : B.step = A.step) : A.winningRegion ⊆ B.winningRegion := by
  apply B.F.le_gfp
  intro s hs
  obtain ⟨hsafe, win⟩ := A.winning_iff.mp hs
  refine ⟨safe _ hsafe, fun q hq => ?_⟩
  obtain ⟨c, hc, hu⟩ := win q (req _ hq)
  exact ⟨c, ctrl _ _ hc, fun u h => step ▸ hu u (dist _ _ _ h)⟩

theorem enlarge_controls (controls : S → Q → Finset C)
    (more : ∀ s q, A.controls s q ⊆ controls s q) :
    A.winningRegion ⊆ ({A with controls} : SynthesisArena S Q C U).winningRegion :=
  A.controls_disturbances_mono _ (fun _ h => h) (fun _ => by rfl) more (fun _ _ _ => by rfl) rfl

theorem enlarge_disturbances (disturbances : S → Q → C → Finset U) (live : ∀ s q c, (disturbances s q c).Nonempty)
    (more : ∀ s q c, A.disturbances s q c ⊆ disturbances s q c) :
    ({A with disturbances, disturbances_nonempty := live} : SynthesisArena S Q C U).winningRegion ⊆ A.winningRegion :=
  controls_disturbances_mono _ _ (fun _ h => h) (fun _ => by rfl) (fun _ _ => by rfl) more rfl

/-- Memoryless in the supplied state representation; a state may include
observation history. The request is visible when the control is chosen. -/
def uniformWinningRegion {O : Type*} (view : S → O) : Set S :=
  {s | ∃ (X : Set S) (policy : S → Q → Option C), s ∈ X ∧
    (∀ t v, view t = view v → policy t = policy v) ∧
    ∀ t ∈ X, A.safe t = true ∧ ∀ q ∈ A.requests t, ∃ c ∈ A.controls t q,
      policy t q = some c ∧ ∀ u ∈ A.disturbances t q c, A.step t q c u ∈ X}

theorem observation_mono {O V : Type*} {fine : S → O} {coarse : S → V}
    (refines : ∀ s t, fine s = fine t → coarse s = coarse t) :
    A.uniformWinningRegion coarse ⊆ A.uniformWinningRegion fine := by
  rintro s ⟨X, policy, hs, uniform, win⟩
  exact ⟨X, policy, hs, fun t v h => uniform t v (refines t v h), win⟩

theorem uniform_subset {O : Type*} (view : S → O) : A.uniformWinningRegion view ⊆ A.winningRegion := by
  rintro s ⟨X, policy, hs, _, inv⟩
  apply A.F.le_gfp _ hs
  intro t ht
  refine ⟨(inv t ht).1, fun q hq => ?_⟩
  obtain ⟨c, hc, _, hu⟩ := (inv t ht).2 q hq
  exact ⟨c, hc, hu⟩

section Finite

variable [Fintype S] [DecidableEq S]

def finStep (X : Finset S) : Finset S :=
  Finset.univ.filter fun s => A.safe s = true ∧ ∀ q ∈ A.requests s, ∃ c ∈ A.controls s q,
    ∀ u ∈ A.disturbances s q c, A.step s q c u ∈ X

theorem mem_finStep {X : Finset S} {s} : s ∈ A.finStep X ↔ s ∈ A.F (X : Set S) := by
  simp [finStep, F]

def approximant : Nat → Finset S
  | 0 => Finset.univ
  | n + 1 => A.finStep (approximant n)

theorem descending (n : Nat) : A.approximant (n+1) ⊆ A.approximant n := by
  induction n with
  | zero => exact Finset.subset_univ _
  | succ n ih =>
    intro s hs
    exact A.mem_finStep.mpr (A.F.monotone (show (A.approximant (n+1) : Set S) ⊆ A.approximant n from ih)
      (A.mem_finStep.mp hs))

private theorem stable_or_card (n : Nat) : A.approximant (n+1) = A.approximant n ∨
    (A.approximant (n+1)).card + (n+1) ≤ Fintype.card S := by
  induction n with
  | zero =>
    by_cases eq : A.approximant 1 = A.approximant 0
    · exact Or.inl eq
    · have lt := Finset.card_lt_card ((A.descending 0).ssubset_of_ne eq)
      right
      change (A.approximant 1).card < Finset.univ.card at lt
      exact lt
  | succ n ih =>
    rcases ih with eq | bound
    · exact Or.inl (congrArg A.finStep eq)
    · by_cases eq : A.approximant (n+2) = A.approximant (n+1)
      · exact Or.inl eq
      · have lt := Finset.card_lt_card ((A.descending (n+1)).ssubset_of_ne eq)
        exact Or.inr (by omega)

def computeWinningFinset := A.approximant (Fintype.card S)

theorem compute_fixed : A.finStep A.computeWinningFinset = A.computeWinningFinset := by
  rcases A.stable_or_card (Fintype.card S) with eq | bound
  · exact eq
  · omega

theorem mem_computeWinningFinset_iff_mem_winningRegion {s} :
    s ∈ A.computeWinningFinset ↔ s ∈ A.winningRegion := by
  constructor
  · apply A.F.le_gfp (a := (A.computeWinningFinset : Set S))
    intro t ht
    exact A.mem_finStep.mp (A.compute_fixed.symm ▸ ht)
  · intro hs
    suffices h : ∀ n, A.winningRegion ⊆ (A.approximant n : Set S) from h _ hs
    intro n
    induction n with
    | zero => exact fun t _ => Finset.mem_univ t
    | succ n ih => exact fun _ ht => A.mem_finStep.mpr (A.F.monotone ih (A.winning_iff.mp ht))

def synthesizedContract (s : S) (q : Q) : Finset C :=
  (A.controls s q).filter fun c => ∀ u ∈ A.disturbances s q c, A.step s q c u ∈ A.computeWinningFinset

theorem mem_contract {s q c} : c ∈ A.synthesizedContract s q ↔ c ∈ A.controls s q ∧
    ∀ u ∈ A.disturbances s q c, A.step s q c u ∈ A.winningRegion := by
  simp [synthesizedContract, A.mem_computeWinningFinset_iff_mem_winningRegion]

/-- All prefixes, including those generated by history-dependent policies. -/
inductive ContractReach (start : S) : S → Prop
  | initial : ContractReach start start
  | next {s q c u} : ContractReach start s → q ∈ A.requests s → c ∈ A.synthesizedContract s q →
      u ∈ A.disturbances s q c → ContractReach start (A.step s q c u)

theorem synthesized_contract_sound {s} (hs : s ∈ A.winningRegion) :
    A.safe s = true ∧ (∀ q ∈ A.requests s, (A.synthesizedContract s q).Nonempty) ∧
      ∀ t, A.ContractReach s t → t ∈ A.winningRegion ∧ A.safe t = true := by
  obtain ⟨safe, win⟩ := A.winning_iff.mp hs
  refine ⟨safe, fun q hq => ?_, fun t ht => ?_⟩
  · obtain ⟨c, hc⟩ := win q hq
    exact ⟨c, A.mem_contract.mpr hc⟩
  · induction ht with
    | initial => exact ⟨hs, safe⟩
    | next _ _ hc hu _ =>
      have hw := (A.mem_contract.mp hc).2 _ hu
      exact ⟨hw, (A.winning_iff.mp hw).1⟩

theorem every_contract_run_safe (states : Nat → S) (requests : Nat → Q) (controls : Nat → C)
    (disturbances : Nat → U) (start : states 0 ∈ A.winningRegion)
    (legal : ∀ n, requests n ∈ A.requests (states n) ∧
      controls n ∈ A.synthesizedContract (states n) (requests n) ∧
      disturbances n ∈ A.disturbances (states n) (requests n) (controls n))
    (steps : ∀ n, A.step (states n) (requests n) (controls n) (disturbances n) = states (n+1)) :
    ∀ n, states n ∈ A.winningRegion ∧ A.safe (states n) = true := by
  intro n
  apply (A.synthesized_contract_sound start).2.2
  induction n with
  | zero => exact .initial
  | succ n ih => exact steps n ▸ ih.next (legal n).1 (legal n).2.1 (legal n).2.2

/-- At each live node the adversary publicly requests q; after observing ANY
legal control it returns a legal disturbance and a strictly shorter defeat.
An empty control menu is therefore already a terminal loss for the controller. -/
inductive Counterstrategy : Nat → S → Type _ where
  | violation {k s} : A.safe s = false → Counterstrategy k s
  | request {k s} (q : Q) : q ∈ A.requests s →
      (reply : ∀ c, c ∈ A.controls s q → {u // u ∈ A.disturbances s q c}) →
      (∀ c hc, Counterstrategy k (A.step s q c (reply c hc).val)) → Counterstrategy (k+1) s

abbrev PlayHistory (S Q C U : Type*) := List (S × Q × C × U)

/-- The controller sees the entire past and the current request. At every
nonempty menu it selects a legal control. -/
def PlaysLegally (π : PlayHistory S Q C U → S → Q → Option C) :=
  ∀ h s q, q ∈ A.requests s → (A.controls s q).Nonempty →
    ∃ c ∈ A.controls s q, π h s q = some c

inductive Failure (π : PlayHistory S Q C U → S → Q → Option C) :
    Nat → PlayHistory S Q C U → S → Prop
  | violation {k h s} : A.safe s = false → Failure π k h s
  | blocked {k h s q} : q ∈ A.requests s → A.controls s q = ∅ → Failure π (k+1) h s
  | advance {k h s q c u} : q ∈ A.requests s → c ∈ A.controls s q → π h s q = some c →
      u ∈ A.disturbances s q c → Failure π k ((s,q,c,u)::h) (A.step s q c u) → Failure π (k+1) h s

omit [Fintype S] [DecidableEq S] in
theorem Counterstrategy.forces_failure {k s} (d : A.Counterstrategy k s) {π} (legal : A.PlaysLegally π) :
    ∀ history, A.Failure π k history s := by
  induction d with
  | violation hv => exact fun _ => .violation hv
  | @request k s q hq reply _ ih =>
    intro history
    by_cases existsControl : (A.controls s q).Nonempty
    · obtain ⟨c, hc, choice⟩ := legal history s q hq existsControl
      exact .advance hq hc choice (reply c hc).property (ih c hc _)
    · exact .blocked hq (Finset.not_nonempty_iff_eq_empty.mp existsControl)

variable [LinearOrder Q] [LinearOrder U]

/-- Order only breaks ties among equally good witnesses. Bounded search and
the returned strategy execute on finite data. -/
def extractCounterstrategy : (n : Nat) → (s : S) → s ∉ A.approximant n → A.Counterstrategy n s
  | 0, s, h => False.elim (h (Finset.mem_univ s))
  | n+1, s, h => by
    by_cases safe : A.safe s = true
    · let X := A.approximant n
      let bad := (A.requests s).filter fun q => ∀ c ∈ A.controls s q,
        ∃ u ∈ A.disturbances s q c, A.step s q c u ∉ X
      have existsBad : bad.Nonempty := by
        by_contra! empty
        apply h
        simp only [approximant, finStep, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨safe, fun q hq => ?_⟩
        by_contra! fail
        have hm : q ∈ bad := Finset.mem_filter.mpr ⟨hq, fail⟩
        simp [empty] at hm
      let q := bad.min' existsBad
      obtain ⟨hq, spoils⟩ := Finset.mem_filter.mp (bad.min'_mem existsBad)
      let reply (c : C) (hc : c ∈ A.controls s q) :
          {u // u ∈ A.disturbances s q c ∧ A.step s q c u ∉ X} := by
        let replies := (A.disturbances s q c).filter fun u => A.step s q c u ∉ X
        have hr : replies.Nonempty := by
          obtain ⟨u, hu, hl⟩ := spoils c hc
          exact ⟨u, Finset.mem_filter.mpr ⟨hu, hl⟩⟩
        let u := replies.min' hr
        have spec := Finset.mem_filter.mp (replies.min'_mem hr)
        exact ⟨u, spec⟩
      exact .request q hq (fun c hc => ⟨(reply c hc).val, (reply c hc).property.1⟩)
        (fun c hc => extractCounterstrategy n _ (reply c hc).property.2)
    · exact .violation (Bool.eq_false_iff.mpr safe)

/-- Search backwards through the descending approximants to find the first
elimination. The result is used only at states absent at the supplied bound. -/
def eliminationRank (s : S) : Nat → Nat
  | 0 => 0
  | n+1 => if s ∈ A.approximant n then n+1 else eliminationRank s n

omit [LinearOrder Q] [LinearOrder U] in
theorem eliminationRank_spec (s : S) (n : Nat) (lost : s ∉ A.approximant n) :
    A.eliminationRank s n ≤ n ∧ s ∉ A.approximant (A.eliminationRank s n) ∧
    ∀ i < A.eliminationRank s n, s ∈ A.approximant i := by
  induction n with
  | zero => exact False.elim (lost (Finset.mem_univ _))
  | succ n ih =>
    by_cases prev : s ∈ A.approximant n
    · simp only [eliminationRank, prev, ↓reduceIte]
      refine ⟨le_rfl, lost, fun i hi => ?_⟩
      have sub (a b : Nat) (ab : a ≤ b) : A.approximant b ⊆ A.approximant a := by
        induction ab with
        | refl => rfl
        | step _ ih => exact (A.descending _).trans ih
      exact sub i n (by omega) prev
    · simp only [eliminationRank, prev, ↓reduceIte]
      exact ⟨(ih prev).1.trans (Nat.le_succ _), (ih prev).2⟩

theorem completeness_and_losing_witness {s} (hs : s ∉ A.winningRegion) :
    ∃ k ≤ Fintype.card S, (∀ i < k, s ∈ A.approximant i) ∧ Nonempty (A.Counterstrategy k s) ∧
      ∀ π, A.PlaysLegally π → A.Failure π k [] s := by
  have lost : s ∉ A.computeWinningFinset := fun h => hs (A.mem_computeWinningFinset_iff_mem_winningRegion.mp h)
  obtain ⟨bound, eliminated, prior⟩ := A.eliminationRank_spec s _ lost
  let d := A.extractCounterstrategy _ s eliminated
  exact ⟨_, bound, prior, ⟨d⟩, fun _ legal => d.forces_failure A legal []⟩

end Finite

theorem dead_end_loses {s q} (hq : q ∈ A.requests s) (empty : A.controls s q = ∅) : s ∉ A.winningRegion := by
  intro h
  obtain ⟨c, hc, _⟩ := (A.winning_iff.mp h).2 q hq
  simp [empty] at hc

/-- With one losing endpoint, precisely one state disappears per iteration. -/
def countdown (n : Nat) : SynthesisArena (Fin (n+1)) Unit Unit Unit where
  requests _ := {()}
  controls _ _ := {()}
  disturbances _ _ _ := {()}
  requests_nonempty _ := Finset.singleton_nonempty _
  disturbances_nonempty _ _ _ := Finset.singleton_nonempty _
  step s _ _ _ := ⟨s.val-1, lt_of_le_of_lt (Nat.sub_le ..) s.isLt⟩
  safe s := decide (s.val ≠ 0)

theorem countdown_approximant (n k : Nat) (s : Fin (n+1)) :
    s ∈ (countdown n).approximant k ↔ k ≤ s.val := by
  induction k generalizing s with
  | zero => simp [approximant]
  | succ k ih =>
    have stage : s ∈ (countdown n).approximant (k+1) ↔ s.val ≠ 0 ∧
        (countdown n).step s () () () ∈ (countdown n).approximant k := by
      simp [approximant, finStep, countdown]
    rw [stage, ih]
    change (_ ∧ k ≤ s.val - 1) ↔ _
    omega

theorem cardinal_iteration_bound_is_sharp (n : Nat) :
    Fin.last n ∈ (countdown n).approximant n ∧ Fin.last n ∉ (countdown n).winningRegion := by
  refine ⟨(countdown_approximant ..).mpr (le_refl n), fun win => ?_⟩
  have mem := (countdown n).mem_computeWinningFinset_iff_mem_winningRegion.mpr win
  change Fin.last n ∈ (countdown n).approximant (Fintype.card (Fin (n+1))) at mem
  simp [countdown_approximant] at mem
  omega

def bitArena (controls disturbances : Finset Bool) (live : disturbances.Nonempty) :
    SynthesisArena Bool Unit Bool Bool where
  requests _ := {()}
  controls _ _ := controls
  disturbances _ _ _ := disturbances
  requests_nonempty _ := Finset.singleton_nonempty _
  disturbances_nonempty _ _ _ := live
  step _ _ c u := c && u
  safe := id

theorem control_and_disturbance_separation :
    let A := bitArena Finset.univ {true} (Finset.singleton_nonempty _)
    let B := bitArena {false} {true} (Finset.singleton_nonempty _)
    let D := bitArena Finset.univ Finset.univ Finset.univ_nonempty
    true ∈ A.winningRegion ∧ false ∉ A.synthesizedContract true () ∧
      true ∉ B.winningRegion ∧ true ∉ D.winningRegion := by
  intro A B D
  have body : ({true} : Set Bool) ⊆ A.F {true} := by
    rintro s (rfl : s = true)
    exact ⟨rfl, fun _ _ => ⟨true, Finset.mem_univ _, by simp [A, bitArena]⟩⟩
  refine ⟨A.F.le_gfp body rfl, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have next := (A.mem_contract.mp h).2 true (Finset.mem_singleton_self _)
    exact Bool.noConfusion ((A.winning_iff.mp next).1 : false = true)
  · obtain ⟨c, hc, hu⟩ := (B.winning_iff.mp h).2 () (Finset.mem_singleton_self _)
    have eq : c = false := Finset.mem_singleton.mp hc
    subst c
    exact Bool.noConfusion ((B.winning_iff.mp (hu true (Finset.mem_singleton_self _))).1 : false = true)
  · obtain ⟨c, _, hu⟩ := (D.winning_iff.mp h).2 () (Finset.mem_singleton_self _)
    have hbad := (D.winning_iff.mp (hu false (Finset.mem_univ _))).1
    simp [D, bitArena] at hbad

def switchingControls : SynthesisArena Bool Unit Bool Unit where
  requests _ := {()}
  controls s _ := {s}
  disturbances _ _ _ := {()}
  requests_nonempty _ := Finset.singleton_nonempty _
  disturbances_nonempty _ _ _ := Finset.singleton_nonempty _
  step s _ _ _ := !s
  safe _ := true

theorem uniform_region_strict_separation :
    false ∈ switchingControls.uniformWinningRegion id ∧
    false ∉ switchingControls.uniformWinningRegion (fun _ => ()) := by
  refine ⟨⟨Set.univ, fun s _ => some s, trivial, fun _ _ eq => congrArg (fun b (_ : Unit) => some b) eq,
    fun t _ => ⟨rfl, fun _ _ => ⟨t, Finset.mem_singleton_self _, rfl, fun _ _ => trivial⟩⟩⟩, ?_⟩
  rintro ⟨X, policy, hf, uniform, inv⟩
  obtain ⟨c, hc, pc, next⟩ := (inv false hf).2 () (Finset.mem_singleton_self _)
  have nextState : true ∈ X := next () (Finset.mem_singleton_self _)
  obtain ⟨d, hd, pd, _⟩ := (inv true nextState).2 () (Finset.mem_singleton_self _)
  have eq := congrFun (uniform false true rfl) ()
  rw [pc, pd] at eq
  have cf : c = false := Finset.mem_singleton.mp hc
  have dt : d = true := Finset.mem_singleton.mp hd
  simp [cf, dt] at eq

end SynthesisArena
end SentientRights

end
