module

public import SentientRights.Synthesis.Finite
public import Mathlib.Order.Extension.Well

@[expose] public section

namespace SentientRights
namespace SynthesisArena

variable {S Q C U : Type*} (A : SynthesisArena S Q C U) [Fintype S] [DecidableEq S]

/-- A history-dependent mechanism never fails from this point on: no finite
play consistent with it reaches a violation or an unanswerable request. -/
def Sustains (π : PlayHistory S Q C U → S → Q → Option C) (h : PlayHistory S Q C U) (s : S) : Prop :=
  ∀ k, ¬ A.Failure π k h s

/-- Positions that a play consistent with the mechanism can reach. -/
inductive PolicyReach (π : PlayHistory S Q C U → S → Q → Option C) (h₀ : PlayHistory S Q C U) (s₀ : S) :
    PlayHistory S Q C U → S → Prop
  | refl : PolicyReach π h₀ s₀ h₀ s₀
  | step {h t q c u} : PolicyReach π h₀ s₀ h t → q ∈ A.requests t → c ∈ A.controls t q →
      π h t q = some c → u ∈ A.disturbances t q c →
      PolicyReach π h₀ s₀ ((t, q, c, u) :: h) (A.step t q c u)

variable {A}

theorem Sustains.of_reach {π : PlayHistory S Q C U → S → Q → Option C} {h₀ s₀ h t}
    (sustains : A.Sustains π h₀ s₀) (reach : A.PolicyReach π h₀ s₀ h t) : A.Sustains π h t := by
  induction reach with
  | refl => exact sustains
  | step _ hq hc played hu ih => exact fun k fail => ih (k+1) (.advance hq hc played hu fail)

theorem losing_witness_classical {s : S} (hs : s ∉ A.winningRegion) :
    ∃ k, Nonempty (A.Counterstrategy k s) := by
  classical
  let _ : LinearOrder Q := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder U := IsWellOrder.linearOrder WellOrderingRel
  obtain ⟨k, _, _, d, _⟩ := A.completeness_and_losing_witness hs
  exact ⟨k, d⟩

theorem Sustains.winning {π : PlayHistory S Q C U → S → Q → Option C} (legal : A.PlaysLegally π)
    {h s} (sustains : A.Sustains π h s) : s ∈ A.winningRegion := by
  by_contra lost
  obtain ⟨k, ⟨d⟩⟩ := losing_witness_classical lost
  exact sustains k (d.forces_failure A legal h)

/-- Whatever a sustaining mechanism plays lies in the synthesized contract. -/
theorem Sustains.plays_contract {π : PlayHistory S Q C U → S → Q → Option C} (legal : A.PlaysLegally π)
    {h s} (sustains : A.Sustains π h s) {q} (hq : q ∈ A.requests s) :
    ∃ c ∈ A.synthesizedContract s q, π h s q = some c := by
  have nonempty : (A.controls s q).Nonempty := by
    by_contra none
    exact sustains 1 (.blocked hq (Finset.not_nonempty_iff_eq_empty.mp none))
  obtain ⟨c, hc, played⟩ := legal h s q hq nonempty
  refine ⟨c, A.mem_contract.mpr ⟨hc, fun u hu => ?_⟩, played⟩
  exact (sustains.of_reach (.step .refl hq hc played hu)).winning legal

/-- The representation theorem for this fragment. A legally playing mechanism
keeps the protection against every request sequence and every disturbance
exactly when the start is in the winning region and, at every position its
plays can reach, it answers every request from the synthesized contract. A
mechanism here is any function of the full play history and state; the
requests and disturbances are the arena's. -/
theorem sustains_iff_follows_contract (π : PlayHistory S Q C U → S → Q → Option C)
    (legal : A.PlaysLegally π) (s : S) :
    A.Sustains π [] s ↔ s ∈ A.winningRegion ∧
      ∀ h t, A.PolicyReach π [] s h t → ∀ q ∈ A.requests t,
        ∃ c ∈ A.synthesizedContract t q, π h t q = some c := by
  constructor
  · intro sustains
    exact ⟨sustains.winning legal, fun h t reach q hq => (sustains.of_reach reach).plays_contract legal hq⟩
  · rintro ⟨win, follows⟩
    have key : ∀ k h t, A.PolicyReach π [] s h t → t ∈ A.winningRegion → ¬ A.Failure π k h t := by
      intro k
      induction k with
      | zero =>
        intro h t _ ht fail
        cases fail with
        | violation bad => exact Bool.noConfusion ((A.winning_iff.mp ht).1.symm.trans bad)
      | succ k ih =>
        intro h t reach ht fail
        cases fail with
        | violation bad => exact Bool.noConfusion ((A.winning_iff.mp ht).1.symm.trans bad)
        | blocked hq empty =>
          obtain ⟨c, hc, _⟩ := follows h t reach _ hq
          have := (A.mem_contract.mp hc).1
          simp [empty] at this
        | advance hq hc played hu sub =>
          obtain ⟨c', hc', played'⟩ := follows h t reach _ hq
          obtain rfl : c' = _ := Option.some.inj (played'.symm.trans played)
          exact ih _ _ (.step reach hq hc played hu) ((A.mem_contract.mp hc').2 _ hu) sub
    exact fun k => key k [] s .refl win

/-- No permission of the contract is idle. At a winning state a control
belongs to the synthesized contract exactly when some mechanism that keeps
the protection plays it there. -/
theorem contract_is_exactly_what_realizations_play {s : S} (win : s ∈ A.winningRegion)
    {q : Q} (hq : q ∈ A.requests s) (c : C) :
    c ∈ A.synthesizedContract s q ↔
      ∃ π, A.PlaysLegally π ∧ A.Sustains π [] s ∧ π [] s q = some c := by
  classical
  constructor
  · intro hc
    let base (t : S) (r : Q) : Option C :=
      if h : (A.synthesizedContract t r).Nonempty then some h.choose
      else if h' : (A.controls t r).Nonempty then some h'.choose else none
    let π : PlayHistory S Q C U → S → Q → Option C := fun h t r =>
      if h = [] ∧ t = s ∧ r = q then some c else base t r
    have base_legal (t r) (ne : (A.controls t r).Nonempty) : ∃ x ∈ A.controls t r, base t r = some x := by
      by_cases h : (A.synthesizedContract t r).Nonempty
      · exact ⟨h.choose, (A.mem_contract.mp h.choose_spec).1, by simp [base, h]⟩
      · exact ⟨ne.choose, ne.choose_spec, by simp [base, h, ne]⟩
    have legal : A.PlaysLegally π := by
      intro h t r _ ne
      by_cases special : h = [] ∧ t = s ∧ r = q
      · obtain ⟨rfl, rfl, rfl⟩ := special
        exact ⟨c, (A.mem_contract.mp hc).1, by simp [π]⟩
      · obtain ⟨x, hx, eq⟩ := base_legal t r ne
        exact ⟨x, hx, by simp [π, special, eq]⟩
    have plays (h t r) (ht : t ∈ A.winningRegion) (hr : r ∈ A.requests t) :
        ∃ x ∈ A.synthesizedContract t r, π h t r = some x := by
      by_cases special : h = [] ∧ t = s ∧ r = q
      · obtain ⟨rfl, rfl, rfl⟩ := special
        exact ⟨c, hc, by simp [π]⟩
      · have ne := (A.synthesized_contract_sound ht).2.1 r hr
        exact ⟨ne.choose, ne.choose_spec, by simp [π, special, base, ne]⟩
    have stays : ∀ h t, A.PolicyReach π [] s h t → t ∈ A.winningRegion := by
      intro h t reach
      induction reach with
      | refl => exact win
      | step _ hr _ played hu ih =>
        obtain ⟨x, hx, eq⟩ := plays _ _ _ ih hr
        obtain rfl : x = _ := Option.some.inj (eq.symm.trans played)
        exact (A.mem_contract.mp hx).2 _ hu
    refine ⟨π, legal, (sustains_iff_follows_contract π legal s).mpr
      ⟨win, fun h t reach r hr => plays h t r (stays h t reach) hr⟩, by simp [π]⟩
  · rintro ⟨π, legal, sustains, played⟩
    obtain ⟨c', hc', played'⟩ := sustains.plays_contract legal hq
    exact Option.some.inj (played'.symm.trans played) ▸ hc'

/-- Plays that answer every request from a given table of permitted controls. -/
inductive TableReach (Γ : S → Q → Finset C) (start : S) : S → Prop
  | initial : TableReach Γ start start
  | next {t q c u} : TableReach Γ start t → q ∈ A.requests t → c ∈ Γ t q → c ∈ A.controls t q →
      u ∈ A.disturbances t q c → TableReach Γ start (A.step t q c u)

omit [Fintype S] [DecidableEq S] in
/-- A table is sound from `s` when every play that follows it stays safe and
every request met on such a play has a permitted legal control. Then every
state the table reaches is winning. -/
theorem sound_table_stays_winning (Γ : S → Q → Finset C) (s : S)
    (sound : ∀ t, A.TableReach Γ s t → A.safe t = true ∧
      ∀ q ∈ A.requests t, ∃ c ∈ Γ t q, c ∈ A.controls t q)
    {t : S} (reach : A.TableReach Γ s t) : t ∈ A.winningRegion := by
  apply A.F.le_gfp (a := {t | A.TableReach Γ s t}) _ reach
  intro t ht
  refine ⟨(sound t ht).1, fun q hq => ?_⟩
  obtain ⟨c, hΓ, hc⟩ := (sound t ht).2 q hq
  exact ⟨c, hc, fun u hu => .next ht hq hΓ hc hu⟩

/-- Maximal permissiveness. Any sound table of permitted controls, however it
was obtained, permits along its own plays only controls of the synthesized
contract. -/
theorem synthesized_contract_is_most_permissive (Γ : S → Q → Finset C) (s : S)
    (sound : ∀ t, A.TableReach Γ s t → A.safe t = true ∧
      ∀ q ∈ A.requests t, ∃ c ∈ Γ t q, c ∈ A.controls t q)
    {t : S} (reach : A.TableReach Γ s t) {q : Q} (hq : q ∈ A.requests t) {c : C}
    (permitted : c ∈ Γ t q) (legal : c ∈ A.controls t q) : c ∈ A.synthesizedContract t q :=
  A.mem_contract.mpr ⟨legal, fun _ hu =>
    sound_table_stays_winning Γ s sound (.next reach hq permitted legal hu)⟩

/-- Realizability in one line: a state is winning exactly when some legally
playing mechanism sustains the protection from it. -/
theorem winning_iff_exists_sustaining {s : S} :
    s ∈ A.winningRegion ↔ ∃ π, A.PlaysLegally π ∧ A.Sustains π [] s := by
  constructor
  · intro win
    obtain ⟨q, hq⟩ := A.requests_nonempty s
    obtain ⟨c, hc⟩ := (A.synthesized_contract_sound win).2.1 q hq
    obtain ⟨π, legal, sustains, _⟩ := (contract_is_exactly_what_realizations_play win hq c).mp hc
    exact ⟨π, legal, sustains⟩
  · rintro ⟨π, legal, sustains⟩
    exact sustains.winning legal

end SynthesisArena
end SentientRights

end
