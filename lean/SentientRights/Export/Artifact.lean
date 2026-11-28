module

public import SentientRights.Synthesis.Finite
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-!
Contract artifact, format version 1. One record per line, fields separated by
single spaces, emitted in exactly this order:

    sentient-rights-contract 1
    arena <name> <param>=<nat> ...
    states <count>
    state <id> <tag> <field>=<nat> ... safe=<0|1> win=<0|1>     ids 0..count-1, ascending
    menu <state> <request> <control> ...                         every legal request; legal controls
    step <state> <request> <control> <disturbance> <state>       every legal move and its successor
    permit <state> <request> <control> ...                       winning states only: synthesized contract
    initial <state>
    witness none                                                 initial state is winning
    witness rank=<k> rounds=<n> root=<node>                      otherwise, then the tree:
    node <node> <state> violation
    node <node> <state> request <request>
    reply <node> <control> <disturbance> <node>                  one per legal control of that request
    say <sentence>                                               the derivation in prose
    end

Tokens contain no spaces. States are numbered by position in the ascending
sort of `Finset.univ`; requests, controls and disturbances appear in ascending
order. Witness nodes are numbered in preorder from 0.
-/

namespace SentientRights.Export
open SynthesisArena

section Solver
variable {S Q C U : Type} [Fintype S] [DecidableEq S] (A : SynthesisArena S Q C U)

theorem approximant_stable {n : Nat} (h : A.approximant (n+1) = A.approximant n) (k : Nat) :
    A.approximant (n+k) = A.approximant n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change A.finStep (A.approximant (n+k)) = _
    rw [ih]
    exact h

/-- The descending iteration of `approximant`, stopping at the first repeat. -/
def descend : Nat → Finset S → Finset S
  | 0, X => X
  | fuel+1, X => (fun Y => if Y = X then X else descend fuel Y) (A.finStep X)

theorem descend_approximant (fuel n : Nat) :
    descend A fuel (A.approximant n) = A.approximant (n+fuel) := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : A.finStep (A.approximant n) = A.approximant n
    · have stop : descend A (fuel+1) (A.approximant n) = A.approximant n := by
        simp [descend, h]
      rw [stop]
      exact (approximant_stable A h (fuel+1)).symm
    · have go : descend A (fuel+1) (A.approximant n) =
          descend A fuel (A.finStep (A.approximant n)) := by
        simp [descend, h]
      rw [go]
      change descend A fuel (A.approximant (n+1)) = _
      rw [ih (n+1)]
      congr 1
      omega

def winning : Finset S := descend A (Fintype.card S) Finset.univ

theorem winning_eq : winning A = A.computeWinningFinset := by
  change descend A (Fintype.card S) (A.approximant 0) = A.approximant (Fintype.card S)
  rw [descend_approximant, Nat.zero_add]

theorem mem_winning {s : S} : s ∈ winning A ↔ s ∈ A.winningRegion := by
  rw [winning_eq, A.mem_computeWinningFinset_iff_mem_winningRegion]

/-- The first approximant that excludes `s`, found in one ascending pass. -/
def lossRank (s : S) : (fuel n : Nat) → (X : Finset S) → X = A.approximant n →
    s ∉ A.approximant (n+fuel) → {k : Nat // s ∉ A.approximant k}
  | 0, n, _, _, lost => ⟨n, lost⟩
  | fuel+1, n, X, h, lost =>
    if hs : s ∈ X then
      lossRank s fuel (n+1) (A.finStep X) (congrArg A.finStep h)
        (by rw [Nat.add_right_comm]; exact lost)
    else ⟨n, h ▸ hs⟩

def contractWith (W : Finset S) (s : S) (q : Q) : Finset C :=
  (A.controls s q).filter fun c => ∀ u ∈ A.disturbances s q c, A.step s q c u ∈ W

theorem contractWith_winning (s : S) (q : Q) :
    contractWith A (winning A) s q = A.synthesizedContract s q := by
  rw [winning_eq]
  rfl

variable [LinearOrder S] [LinearOrder Q] [LinearOrder C] [LinearOrder U]

/-- Ascending by the order instance in scope at the call, never by a default one. -/
def ascending {α : Type} [LinearOrder α] (s : Finset α) : List α := s.sort (· ≤ ·)

def stateList (S : Type) [Fintype S] [LinearOrder S] : List S :=
  (Finset.univ : Finset S).sort (· ≤ ·)

omit [DecidableEq S] in
theorem mem_stateList (s : S) : s ∈ stateList S := by
  simp [stateList]

omit [DecidableEq S] in
theorem stateList_nodup : (stateList S).Nodup :=
  Finset.sort_nodup ..

omit [DecidableEq S] in
theorem stateList_sorted : (stateList S).SortedLT :=
  Finset.sortedLT_sort _

def menuRows : List (S × Q × List C) :=
  (stateList S).flatMap fun s => ((A.requests s).sort (· ≤ ·)).map fun q =>
    (s, q, (A.controls s q).sort (· ≤ ·))

def stepRows : List (S × Q × C × U × S) :=
  (stateList S).flatMap fun s => ((A.requests s).sort (· ≤ ·)).flatMap fun q =>
    ((A.controls s q).sort (· ≤ ·)).flatMap fun c =>
      ((A.disturbances s q c).sort (· ≤ ·)).map fun u => (s, q, c, u, A.step s q c u)

def permitRows (W : Finset S) : List (S × Q × List C) :=
  ((stateList S).filter (· ∈ W)).flatMap fun s => ((A.requests s).sort (· ≤ ·)).map fun q =>
    (s, q, (contractWith A W s q).sort (· ≤ ·))

omit [DecidableEq S] [LinearOrder U] in
theorem mem_menuRows {s : S} {q : Q} {cs : List C} :
    (s, q, cs) ∈ menuRows A ↔ q ∈ A.requests s ∧ cs = (A.controls s q).sort (· ≤ ·) := by
  simp only [menuRows, List.mem_flatMap, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨_, -, _, hq, rfl, rfl, rfl⟩
    exact ⟨hq, rfl⟩
  · rintro ⟨hq, rfl⟩
    exact ⟨s, mem_stateList s, q, hq, rfl, rfl, rfl⟩

omit [DecidableEq S] in
theorem mem_stepRows {s t : S} {q : Q} {c : C} {u : U} :
    (s, q, c, u, t) ∈ stepRows A ↔
      q ∈ A.requests s ∧ c ∈ A.controls s q ∧ u ∈ A.disturbances s q c ∧ t = A.step s q c u := by
  simp only [stepRows, List.mem_flatMap, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨_, -, _, hq, _, hc, _, hu, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨hq, hc, hu, rfl⟩
  · rintro ⟨hq, hc, hu, rfl⟩
    exact ⟨s, mem_stateList s, q, hq, c, hc, u, hu, rfl, rfl, rfl, rfl, rfl⟩

omit [LinearOrder U] in
/-- The permit rows printed for the computed region are exactly the
synthesized contract at every state of the greatest fixed point. -/
theorem mem_permitRows {s : S} {q : Q} {cs : List C} :
    (s, q, cs) ∈ permitRows A (winning A) ↔ s ∈ A.winningRegion ∧ q ∈ A.requests s ∧
      cs = (A.synthesizedContract s q).sort (· ≤ ·) := by
  simp only [permitRows, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_sort,
    Prod.mk.injEq, decide_eq_true_eq, contractWith_winning, mem_winning]
  constructor
  · rintro ⟨_, ⟨-, hw⟩, _, hq, rfl, rfl, rfl⟩
    exact ⟨hw, hq, rfl⟩
  · rintro ⟨hw, hq, rfl⟩
    exact ⟨s, ⟨mem_stateList s, hw⟩, q, hq, rfl, rfl, rfl⟩

/-- A counterstrategy with its control menus laid out in ascending order. -/
inductive Defeat (S Q C U : Type) where
  | violation (s : S)
  | request (s : S) (q : Q) (replies : List (C × U × Defeat S Q C U))

omit [Fintype S] [DecidableEq S] [LinearOrder S] [LinearOrder Q] [LinearOrder U] in
def defeatOf : {k : Nat} → {s : S} → A.Counterstrategy k s → Defeat S Q C U
  | _, s, .violation _ => .violation s
  | _, s, .request q _ reply sub => .request s q
      (((A.controls s q).sort (· ≤ ·)).attach.map fun
          (c : {c : C // c ∈ (A.controls s q).sort (· ≤ ·)}) =>
        have hc : c.val ∈ A.controls s q := (Finset.mem_sort ..).mp c.property
        (c.val, (reply c.val hc).val, defeatOf (sub c.val hc)))

/-- `none` at a winning state. Otherwise the rank at which `s` leaves the
approximants and the counterstrategy `extractCounterstrategy` returns there. -/
def defeatAt (s : S) : Option (Nat × Defeat S Q C U) :=
  if hs : s ∈ winning A then none
  else
    let rank := lossRank A s (Fintype.card S) 0 Finset.univ rfl (by
      rw [Nat.zero_add]
      rw [winning_eq] at hs
      exact hs)
    some (rank.val, defeatOf A (A.extractCounterstrategy rank.val s rank.property))

omit [LinearOrder S] in
theorem defeatAt_eq_none {s : S} : defeatAt A s = none ↔ s ∈ A.winningRegion := by
  rw [← mem_winning]
  unfold defeatAt
  split <;> simp_all

end Solver

section Render
variable {S Q C U : Type}

partial def Defeat.rounds : Defeat S Q C U → Nat
  | .violation _ => 0
  | .request _ _ replies => 1 + (replies.map fun r => r.2.2.rounds).foldl max 0

/-- One entry of the line of play on which the controller holds out longest,
taking the least such control at each node. `blocked` is a request with an
empty control menu. -/
inductive SpineStep (S Q C U : Type) where
  | move (s : S) (q : Q) (c : C) (u : U)
  | broken (s : S)
  | blocked (s : S) (q : Q)

partial def Defeat.spine : Defeat S Q C U → List (SpineStep S Q C U)
  | .violation s => [.broken s]
  | .request s q replies =>
    let best := replies.foldl (fun (acc : Option (C × U × Defeat S Q C U)) r =>
      match acc with
      | none => some r
      | some b => if b.2.2.rounds < r.2.2.rounds then some r else some b) none
    match best with
    | none => [.blocked s q]
    | some (c, u, t) => .move s q c u :: t.spine

structure Codec (S Q C U : Type) where
  arena : String
  state : S → String
  request : Q → String
  control : C → String
  disturbance : U → String

def bit (b : Bool) : String := if b then "1" else "0"

partial def Defeat.lines (cd : Codec S Q C U) (sid : S → Nat) :
    Defeat S Q C U → Nat → Array String → Array String × Nat
  | .violation s, id, acc => (acc.push s!"node {id} {sid s} violation", id+1)
  | .request s q replies, id, acc =>
    replies.foldl (fun (state : Array String × Nat) r =>
        Defeat.lines cd sid r.2.2 state.2
          (state.1.push s!"reply {id} {cd.control r.1} {cd.disturbance r.2.1} {state.2}"))
      (acc.push s!"node {id} {sid s} request {cd.request q}", id+1)

def row (head : String) (cells : List String) : String :=
  " ".intercalate (head :: cells)

variable [Fintype S] [DecidableEq S] [LinearOrder S] [LinearOrder Q] [LinearOrder C] [LinearOrder U]

/-- Every line of the artifact. `region` is `winning A` and `defeat` is
`defeatAt A initial`; both are passed in so that each is computed once. -/
def artifactLines (A : SynthesisArena S Q C U) (cd : Codec S Q C U) (initial : S)
    (region : Finset S) (defeat : Option (Nat × Defeat S Q C U)) (prose : List String) :
    Array String :=
  let states := stateList S
  let sid (s : S) : String := toString (states.idxOf s)
  let head := #["sentient-rights-contract 1", s!"arena {cd.arena}", s!"states {states.length}"]
  let head := states.foldl (fun acc s => acc.push
    (row "state" [sid s, cd.state s, s!"safe={bit (A.safe s)}", s!"win={bit (decide (s ∈ region))}"])) head
  let head := (menuRows A).foldl (fun acc r => acc.push
    (row "menu" (sid r.1 :: cd.request r.2.1 :: r.2.2.map cd.control))) head
  let head := (stepRows A).foldl (fun acc r => acc.push
    (row "step" [sid r.1, cd.request r.2.1, cd.control r.2.2.1, cd.disturbance r.2.2.2.1,
      sid r.2.2.2.2])) head
  let head := (permitRows A region).foldl (fun acc r => acc.push
    (row "permit" (sid r.1 :: cd.request r.2.1 :: r.2.2.map cd.control))) head
  let head := head.push s!"initial {sid initial}"
  let head := match defeat with
    | none => head.push "witness none"
    | some (rank, tree) =>
      (tree.lines cd (fun s => states.idxOf s) 0
        (head.push s!"witness rank={rank} rounds={tree.rounds} root=0")).1
  (prose.foldl (fun acc sentence => acc.push s!"say {sentence}") head).push "end"

end Render

end SentientRights.Export

end
