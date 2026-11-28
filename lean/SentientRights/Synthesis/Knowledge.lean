module

public import SentientRights.Synthesis.Finite
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace SentientRights
namespace SynthesisArena

variable {S Q C U O : Type*} (A : SynthesisArena S Q C U) (view : S → O)

/-- What the controller has seen: past observations, the requests made in
them, and its own past controls, newest first. -/
abbrev ObsHistory (O Q C : Type*) := List (O × Q × C)

/-- A strategy with perfect recall that reads only observations. It is never
given the state. -/
abbrev ObsStrategy (O Q C : Type*) := ObsHistory O Q C → O → Q → Option C

/-- Plays consistent with an observation strategy, started anywhere in `B₀`. -/
inductive ObsReach (σ : ObsStrategy O Q C) (B₀ : Set S) : ObsHistory O Q C → S → Prop
  | init {s} : s ∈ B₀ → ObsReach σ B₀ [] s
  | next {h s q c u} : ObsReach σ B₀ h s → q ∈ A.requests s → σ h (view s) q = some c →
      u ∈ A.disturbances s q c → ObsReach σ B₀ ((view s, q, c) :: h) (A.step s q c u)

/-- The strategy keeps every consistent play safe and always answers a
request with a control that is legal in the actual state. -/
def ObsWins (σ : ObsStrategy O Q C) (B₀ : Set S) : Prop :=
  ∀ h s, A.ObsReach view σ B₀ h s → A.safe s = true ∧
    ∀ q ∈ A.requests s, ∃ c ∈ A.controls s q, σ h (view s) q = some c

variable {A view} in
theorem ObsReach.inv {σ : ObsStrategy O Q C} {B₀ : Set S} {H : ObsHistory O Q C} {x : S}
    (r : A.ObsReach view σ B₀ H x) :
    (H = [] ∧ x ∈ B₀) ∨ ∃ h s q c u, H = (view s, q, c) :: h ∧ A.ObsReach view σ B₀ h s ∧
      q ∈ A.requests s ∧ σ h (view s) q = some c ∧ u ∈ A.disturbances s q c ∧ x = A.step s q c u := by
  cases r with
  | init h => exact Or.inl ⟨rfl, h⟩
  | next r hq hc hu => exact Or.inr ⟨_, _, _, _, _, rfl, r, hq, hc, hu, rfl⟩

section Knowledge

variable [DecidableEq S] [DecidableEq Q] [DecidableEq O] [Fintype C] [DecidableEq C]

/-- Everything the state could be after the control, before the next observation. -/
def post (B : Finset S) (q : Q) (c : C) : Finset S :=
  B.biUnion fun s => (A.disturbances s q c).image (A.step s q c)

variable {A} in
theorem mem_post {B : Finset S} {q : Q} {c : C} {x : S} :
    x ∈ A.post B q c ↔ ∃ s ∈ B, ∃ u ∈ A.disturbances s q c, A.step s q c u = x := by
  simp [post]

/-- A nonempty set of states the controller cannot tell apart. -/
abbrev Belief (S : Type*) := {B : Finset S // B.Nonempty}

def refine (B : Finset S) (q : Q) (c : C) (t : S) : Finset S :=
  (A.post B q c).filter fun x => view x = view t

/-- The same kind of arena one level up. A state is a belief. A control must
be legal in every state of the belief. The adversary picks the actual
successor, and the controller learns only its observation. -/
def knowledgeArena : SynthesisArena (Belief S) Q C S where
  requests B := B.val.biUnion A.requests
  controls B q := Finset.univ.filter fun c => ∀ s ∈ B.val, c ∈ A.controls s q
  disturbances B q c := A.post B.val q c
  requests_nonempty B := by
    obtain ⟨s, hs⟩ := B.property
    obtain ⟨q, hq⟩ := A.requests_nonempty s
    exact ⟨q, Finset.mem_biUnion.mpr ⟨s, hs, hq⟩⟩
  disturbances_nonempty B q c := by
    obtain ⟨s, hs⟩ := B.property
    obtain ⟨u, hu⟩ := A.disturbances_nonempty s q c
    exact ⟨_, mem_post.mpr ⟨s, hs, u, hu, rfl⟩⟩
  step B q c t :=
    if h : t ∈ A.post B.val q c then
      ⟨A.refine view B.val q c t, ⟨t, Finset.mem_filter.mpr ⟨h, rfl⟩⟩⟩
    else B
  safe B := decide (∀ s ∈ B.val, A.safe s = true)

/-- The belief the controller holds after a history and a fresh observation. -/
def belief (B₀ : Finset S) : ObsHistory O Q C → O → Finset S
  | [], _ => B₀
  | (o', q, c) :: h, o => (A.post (belief B₀ h o') q c).filter fun x => view x = o

variable [Fintype S]

/-- Track the belief and play the knowledge arena's synthesized contract. -/
noncomputable def knowledgeStrategy (B₀ : Finset S) : ObsStrategy O Q C := fun h o q =>
  if hne : (A.belief view B₀ h o).Nonempty then
    if hc : ((A.knowledgeArena view).synthesizedContract ⟨_, hne⟩ q).Nonempty then some hc.choose
    else none
  else none

theorem knowledge_strategy_wins (B₀ : Belief S) (win : B₀ ∈ (A.knowledgeArena view).winningRegion) :
    A.ObsWins view (A.knowledgeStrategy view B₀.val) (B₀.val : Set S) := by
  let K := A.knowledgeArena view
  have inv : ∀ h s, A.ObsReach view (A.knowledgeStrategy view B₀.val) (B₀.val : Set S) h s →
      ∃ hmem : s ∈ A.belief view B₀.val h (view s),
        (⟨A.belief view B₀.val h (view s), ⟨s, hmem⟩⟩ : Belief S) ∈ K.winningRegion := by
    intro h s r
    induction r with
    | init hs => exact ⟨hs, win⟩
    | @next h s q c u _ hq hc hu ih =>
      obtain ⟨hmem, hwin⟩ := ih
      have hne : (A.belief view B₀.val h (view s)).Nonempty := ⟨s, hmem⟩
      have chosen : c ∈ K.synthesizedContract ⟨_, hne⟩ q := by
        unfold knowledgeStrategy at hc
        rw [dif_pos hne] at hc
        by_cases ex : (K.synthesizedContract ⟨_, hne⟩ q).Nonempty
        · rw [dif_pos ex] at hc
          exact Option.some.inj hc ▸ ex.choose_spec
        · rw [dif_neg ex] at hc
          cases hc
      have inPost : A.step s q c u ∈ A.post (A.belief view B₀.val h (view s)) q c :=
        mem_post.mpr ⟨s, hmem, u, hu, rfl⟩
      have next := (K.mem_contract.mp chosen).2 (A.step s q c u) inPost
      have stepEq : K.step ⟨_, hne⟩ q c (A.step s q c u) =
          ⟨A.refine view (A.belief view B₀.val h (view s)) q c (A.step s q c u),
            ⟨_, Finset.mem_filter.mpr ⟨inPost, rfl⟩⟩⟩ := by
        change (if h' : _ then _ else _) = _
        rw [dif_pos inPost]
      rw [stepEq] at next
      exact ⟨Finset.mem_filter.mpr ⟨inPost, rfl⟩, next⟩
  intro h s r
  obtain ⟨hmem, hwin⟩ := inv h s r
  have hne : (A.belief view B₀.val h (view s)).Nonempty := ⟨s, hmem⟩
  obtain ⟨ksafe, kcontract, _⟩ := K.synthesized_contract_sound hwin
  refine ⟨?_, fun q hq => ?_⟩
  · have all : ∀ t ∈ A.belief view B₀.val h (view s), A.safe t = true := by
      simpa [K, knowledgeArena] using ksafe
    exact all s hmem
  · have ex := kcontract q (Finset.mem_biUnion.mpr ⟨s, hmem, hq⟩)
    have legal := (K.mem_contract.mp ex.choose_spec).1
    have all : ∀ t ∈ A.belief view B₀.val h (view s), ex.choose ∈ A.controls t q := by
      simpa [K, knowledgeArena] using legal
    refine ⟨ex.choose, all s hmem, ?_⟩
    unfold knowledgeStrategy
    rw [dif_pos hne, dif_pos ex]

omit [Fintype S] in
/-- Conversely an observation strategy can do no better than the knowledge
arena allows, provided indistinguishable states offer the same requests (the
request is visible to the controller, so a differing menu would itself be an
observation) and the initial states share one observation. -/
theorem obs_strategy_gives_knowledge_win
    (requests_obs : ∀ s t, view s = view t → A.requests s = A.requests t)
    (B₀ : Belief S) (homogeneous : ∀ s ∈ B₀.val, ∀ t ∈ B₀.val, view s = view t)
    (σ : ObsStrategy O Q C) (wins : A.ObsWins view σ (B₀.val : Set S)) :
    B₀ ∈ (A.knowledgeArena view).winningRegion := by
  let K := A.knowledgeArena view
  let X : Set (Belief S) := {B | ∃ h o, ∀ s, s ∈ B.val ↔ A.ObsReach view σ (B₀.val : Set S) h s ∧ view s = o}
  have start : B₀ ∈ X := by
    obtain ⟨s₀, hs₀⟩ := B₀.property
    refine ⟨[], view s₀, fun s => ⟨fun hs => ⟨.init hs, homogeneous s hs s₀ hs₀⟩, fun hs => ?_⟩⟩
    rcases hs.1.inv with ⟨_, mem⟩ | ⟨_, _, _, _, _, eq, _⟩
    · exact mem
    · cases eq
  apply K.F.le_gfp (a := X) _ start
  rintro B ⟨h, o, spec⟩
  have reach (s) (hs : s ∈ B.val) := (spec s).mp hs
  refine ⟨?_, fun q hq => ?_⟩
  · have : ∀ s ∈ B.val, A.safe s = true := fun s hs => (wins h s (reach s hs).1).1
    simpa [K, knowledgeArena] using this
  · obtain ⟨s₁, hs₁, hq₁⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨c, _, played⟩ := (wins h s₁ (reach s₁ hs₁).1).2 q hq₁
    rw [(reach s₁ hs₁).2] at played
    have requested (s) (hs : s ∈ B.val) : q ∈ A.requests s := by
      rw [requests_obs s s₁ ((reach s hs).2.trans (reach s₁ hs₁).2.symm)]
      exact hq₁
    have legal : ∀ s ∈ B.val, c ∈ A.controls s q := by
      intro s hs
      obtain ⟨c', hc', played'⟩ := (wins h s (reach s hs).1).2 q (requested s hs)
      rw [(reach s hs).2, played] at played'
      exact Option.some.inj played' ▸ hc'
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, legal⟩, fun t ht => ?_⟩
    have inPost : t ∈ A.post B.val q c := ht
    have stepEq : K.step B q c t =
        ⟨A.refine view B.val q c t, ⟨t, Finset.mem_filter.mpr ⟨inPost, rfl⟩⟩⟩ := by
      change (if h' : _ then _ else _) = _
      rw [dif_pos inPost]
    rw [stepEq]
    refine ⟨(o, q, c) :: h, view t, fun x => ?_⟩
    change x ∈ (A.post B.val q c).filter (fun x => view x = view t) ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨xin, xview⟩
      obtain ⟨s, hs, u, hu, rfl⟩ := mem_post.mp xin
      have r := ObsReach.next (reach s hs).1 (requested s hs)
        (by rw [(reach s hs).2]; exact played) hu
      rw [(reach s hs).2] at r
      exact ⟨r, xview⟩
    · rintro ⟨r, xview⟩
      rcases r.inv with ⟨eq, _⟩ | ⟨h', s, q', c', u, eq, rs, _, _, hu, rfl⟩
      · cases eq
      · injection eq with head tail
        injection head with ho rest
        injection rest with hq' hc'
        subst tail hq' hc'
        exact ⟨mem_post.mpr ⟨s, (spec s).mpr ⟨rs, ho.symm⟩, u, hu, rfl⟩, xview⟩

/-- Synthesis under an observation quotient. From an initial belief the
controller has an observation strategy with recall exactly when the belief
lies in the greatest fixed point of the knowledge arena. The operator and the
solver are those of the perfect-information theorem, applied to beliefs. -/
theorem knowledge_synthesis_exact
    (requests_obs : ∀ s t, view s = view t → A.requests s = A.requests t)
    (B₀ : Belief S) (homogeneous : ∀ s ∈ B₀.val, ∀ t ∈ B₀.val, view s = view t) :
    B₀ ∈ (A.knowledgeArena view).winningRegion ↔ ∃ σ, A.ObsWins view σ (B₀.val : Set S) :=
  ⟨fun win => ⟨_, A.knowledge_strategy_wins view B₀ win⟩,
   fun ⟨σ, wins⟩ => A.obs_strategy_gives_knowledge_win view requests_obs B₀ homogeneous σ wins⟩

/-- The first observation of a play, read off the history. -/
def firstObs : ObsHistory O Q C → O → O
  | [], o => o
  | (o', _, _) :: h, _ => firstObs h o'

/-- Initial states with different observations. The controller's first
observation tells it which fibre of the initial set it is in, so it wins
from the whole set exactly when each inhabited fibre is a winning belief. -/
theorem knowledge_synthesis_exact_mixed
    (requests_obs : ∀ s t, view s = view t → A.requests s = A.requests t) (B₀ : Finset S) :
    (∃ σ, A.ObsWins view σ (B₀ : Set S)) ↔
      ∀ s₀ (h₀ : s₀ ∈ B₀), (⟨B₀.filter (fun x => view x = view s₀),
        ⟨s₀, Finset.mem_filter.mpr ⟨h₀, rfl⟩⟩⟩ : Belief S) ∈ (A.knowledgeArena view).winningRegion := by
  constructor
  · rintro ⟨σ, wins⟩ s₀ h₀
    refine A.obs_strategy_gives_knowledge_win view requests_obs _
      (fun s hs t ht => (Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm) σ ?_
    intro h s reach
    refine wins h s ?_
    induction reach with
    | init hs => exact .init (Finset.mem_filter.mp hs).1
    | next _ hq hc hu ih => exact .next ih hq hc hu
  · intro fibres
    let τ (o : O) : ObsStrategy O Q C := A.knowledgeStrategy view (B₀.filter (fun x => view x = o))
    let σ : ObsStrategy O Q C := fun h o q => τ (firstObs h o) h o q
    refine ⟨σ, fun h s reach => ?_⟩
    have located : ∃ s₀ ∈ B₀, firstObs h (view s) = view s₀ ∧
        A.ObsReach view (τ (view s₀)) ((B₀.filter (fun x => view x = view s₀) : Finset S) : Set S) h s := by
      induction reach with
      | @init s hs => exact ⟨s, hs, rfl, .init (Finset.mem_filter.mpr ⟨hs, rfl⟩)⟩
      | @next h s q c u _ hq hc hu ih =>
        obtain ⟨s₀, h₀, first, r⟩ := ih
        refine ⟨s₀, h₀, first, .next r hq ?_ hu⟩
        have : σ h (view s) q = τ (view s₀) h (view s) q := by simp only [σ, first]
        rw [← this]
        exact hc
    obtain ⟨s₀, h₀, first, r⟩ := located
    obtain ⟨safe, answers⟩ := A.knowledge_strategy_wins view _ (fibres s₀ h₀) h s r
    refine ⟨safe, fun q hq => ?_⟩
    obtain ⟨c, hc, played⟩ := answers q hq
    exact ⟨c, hc, by simp only [σ, first]; exact played⟩

omit [Fintype S] in
/-- A smaller belief is easier to protect. -/
theorem belief_antitone {B B' : Belief S} (sub : B'.val ⊆ B.val)
    (win : B ∈ (A.knowledgeArena view).winningRegion) : B' ∈ (A.knowledgeArena view).winningRegion := by
  let K := A.knowledgeArena view
  apply K.F.le_gfp (a := {D | ∃ E ∈ K.winningRegion, D.val ⊆ E.val}) _ ⟨B, win, sub⟩
  rintro D ⟨E, hE, DE⟩
  obtain ⟨esafe, ewin⟩ := K.winning_iff.mp hE
  refine ⟨?_, fun q hq => ?_⟩
  · have all : ∀ s ∈ E.val, A.safe s = true := by simpa [K, knowledgeArena] using esafe
    have : ∀ s ∈ D.val, A.safe s = true := fun s hs => all s (DE hs)
    simpa [K, knowledgeArena] using this
  · obtain ⟨s, hs, hqs⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨c, hc, hu⟩ := ewin q (Finset.mem_biUnion.mpr ⟨s, DE hs, hqs⟩)
    have legal : ∀ s ∈ E.val, c ∈ A.controls s q := (Finset.mem_filter.mp hc).2
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => legal s (DE hs)⟩, fun t ht => ?_⟩
    have inD : t ∈ A.post D.val q c := ht
    have inE : t ∈ A.post E.val q c := by
      obtain ⟨s, hs, u, hu', eq⟩ := mem_post.mp inD
      exact mem_post.mpr ⟨s, DE hs, u, hu', eq⟩
    refine ⟨K.step E q c t, hu t inE, ?_⟩
    change (if h' : _ then _ else _ : Belief S).val ⊆ (if h' : _ then _ else _ : Belief S).val
    rw [dif_pos inD, dif_pos inE]
    intro x hx
    obtain ⟨xin, xview⟩ := Finset.mem_filter.mp hx
    obtain ⟨s, hs, u, hu', eq⟩ := mem_post.mp xin
    exact Finset.mem_filter.mpr ⟨mem_post.mpr ⟨s, DE hs, u, hu', eq⟩, xview⟩

omit [Fintype S] in
/-- Seeing more can only help: refining the observation enlarges the region. -/
theorem finer_observation_enlarges {V : Type*} [DecidableEq V] (coarse : S → V)
    (refines : ∀ s t, view s = view t → coarse s = coarse t) :
    (A.knowledgeArena coarse).winningRegion ⊆ (A.knowledgeArena view).winningRegion := by
  let K := A.knowledgeArena coarse
  let L := A.knowledgeArena view
  intro B₀ hB₀
  apply L.F.le_gfp (a := {D | ∃ E ∈ K.winningRegion, D.val ⊆ E.val}) _ ⟨B₀, hB₀, by rfl⟩
  rintro D ⟨E, hE, DE⟩
  obtain ⟨esafe, ewin⟩ := K.winning_iff.mp hE
  refine ⟨?_, fun q hq => ?_⟩
  · have all : ∀ s ∈ E.val, A.safe s = true := by simpa [K, knowledgeArena] using esafe
    have : ∀ s ∈ D.val, A.safe s = true := fun s hs => all s (DE hs)
    simpa [L, knowledgeArena] using this
  · obtain ⟨s, hs, hqs⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨c, hc, hu⟩ := ewin q (Finset.mem_biUnion.mpr ⟨s, DE hs, hqs⟩)
    have legal : ∀ s ∈ E.val, c ∈ A.controls s q := (Finset.mem_filter.mp hc).2
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => legal s (DE hs)⟩, fun t ht => ?_⟩
    have inD : t ∈ A.post D.val q c := ht
    have inE : t ∈ A.post E.val q c := by
      obtain ⟨s, hs, u, hu', eq⟩ := mem_post.mp inD
      exact mem_post.mpr ⟨s, DE hs, u, hu', eq⟩
    refine ⟨K.step E q c t, hu t inE, ?_⟩
    change (if h' : _ then _ else _ : Belief S).val ⊆ (if h' : _ then _ else _ : Belief S).val
    rw [dif_pos inD, dif_pos inE]
    intro x hx
    obtain ⟨xin, xview⟩ := Finset.mem_filter.mp hx
    obtain ⟨s, hs, u, hu', eq⟩ := mem_post.mp xin
    exact Finset.mem_filter.mpr ⟨mem_post.mpr ⟨s, DE hs, u, hu', eq⟩, refines _ _ xview⟩

omit [Fintype S] in
/-- Every state of a winning belief is winning in the underlying arena. -/
theorem knowledge_region_sound {B : Belief S} (win : B ∈ (A.knowledgeArena view).winningRegion)
    {s : S} (hs : s ∈ B.val) : s ∈ A.winningRegion := by
  let K := A.knowledgeArena view
  apply A.F.le_gfp (a := {s | ∃ B ∈ K.winningRegion, s ∈ B.val}) _ ⟨B, win, hs⟩
  rintro s ⟨B, hB, hs⟩
  obtain ⟨ksafe, kwin⟩ := K.winning_iff.mp hB
  have all : ∀ t ∈ B.val, A.safe t = true := by simpa [K, knowledgeArena] using ksafe
  refine ⟨all s hs, fun q hq => ?_⟩
  obtain ⟨c, hc, hu⟩ := kwin q (Finset.mem_biUnion.mpr ⟨s, hs, hq⟩)
  refine ⟨c, (Finset.mem_filter.mp hc).2 s hs, fun u hu' => ?_⟩
  have inPost : A.step s q c u ∈ A.post B.val q c := mem_post.mpr ⟨s, hs, u, hu', rfl⟩
  refine ⟨K.step B q c (A.step s q c u), hu _ inPost, ?_⟩
  change A.step s q c u ∈ (if h' : _ then _ else _ : Belief S).val
  rw [dif_pos inPost]
  exact Finset.mem_filter.mpr ⟨inPost, rfl⟩

omit [Fintype S] in
/-- When the observation determines the state, a winning state is a winning
singleton belief. With `knowledge_region_sound` the two regions agree on
singletons. -/
theorem knowledge_region_of_injective (inj : Function.Injective view) {s : S}
    (win : s ∈ A.winningRegion) : (⟨{s}, Finset.singleton_nonempty s⟩ : Belief S) ∈
      (A.knowledgeArena view).winningRegion := by
  let K := A.knowledgeArena view
  apply K.F.le_gfp (a := {B | ∃ s ∈ A.winningRegion, B.val = {s}}) _ ⟨s, win, rfl⟩
  rintro B ⟨s, hs, eq⟩
  obtain ⟨hsafe, hwin⟩ := A.winning_iff.mp hs
  refine ⟨?_, fun q hq => ?_⟩
  · have : ∀ t ∈ B.val, A.safe t = true := by rw [eq]; simpa using hsafe
    simpa [K, knowledgeArena] using this
  · have hq' : q ∈ A.requests s := by
      obtain ⟨t, ht, hqt⟩ := Finset.mem_biUnion.mp hq
      rw [eq] at ht
      exact Finset.mem_singleton.mp ht ▸ hqt
    obtain ⟨c, hc, hu⟩ := hwin q hq'
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩, fun t ht => ?_⟩
    · rw [eq] at ht
      exact Finset.mem_singleton.mp ht ▸ hc
    · have inPost : t ∈ A.post B.val q c := ht
      obtain ⟨s', hs', u, hu', rfl⟩ := mem_post.mp inPost
      rw [eq] at hs'
      obtain rfl := Finset.mem_singleton.mp hs'
      refine ⟨_, hu u hu', ?_⟩
      change (if h' : _ then _ else _ : Belief S).val = _
      rw [dif_pos inPost]
      ext x
      simp only [refine, Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => inj h.2, fun h => by subst h; exact ⟨inPost, rfl⟩⟩

end Knowledge

/-- Memory matters under partial observation. In the blind switching plant
the only legal control is the current state. The initial belief is in the
knowledge region (each belief stays a singleton), and no rule that reads only
the present observation answers legally. The memoryless region of
`Finite.lean` therefore under-approximates what an observer can enforce. -/
theorem recall_strictly_beats_memoryless :
    (⟨{false}, Finset.singleton_nonempty _⟩ : Belief Bool) ∈
        (switchingControls.knowledgeArena (fun _ => ())).winningRegion ∧
      false ∉ switchingControls.uniformWinningRegion (fun _ => ()) := by
  refine ⟨?_, uniform_region_strict_separation.2⟩
  let K := switchingControls.knowledgeArena (fun _ : Bool => ())
  apply K.F.le_gfp (a := {B | ∃ b, B.val = {b}}) _ ⟨false, rfl⟩
  rintro B ⟨b, hB⟩
  refine ⟨by simp [K, knowledgeArena, switchingControls], fun q _ => ⟨b, ?_, fun t ht => ⟨!b, ?_⟩⟩⟩
  · simp [K, knowledgeArena, hB, switchingControls]
  · have inPost : t ∈ switchingControls.post B.val q b := ht
    change (if h' : _ then _ else _ : Belief Bool).val = _
    rw [dif_pos inPost]
    ext x
    simp [refine, post, hB, switchingControls]

end SynthesisArena
end SentientRights

end
