module

public import SentientRights.Synthesis.Knowledge

@[expose] public section

namespace SentientRights
namespace SynthesisArena

variable {S T Q C C' U U' O O' : Type*}

/-- An implementation arena simulates a specification arena for a controller
that only observes. The request interface is the same on related states (the
implementation may neither delete nor invent requests). What the controller
sees in the implementation determines what it would see in the specification.
Its specification controls have implementation encodings it can decode from
its own record. Every implementation disturbance is matched by a
specification disturbance that restores the relation. -/
structure ObsSim (A : SynthesisArena S Q C U) (view : S → O)
    (A' : SynthesisArena T Q C' U') (view' : T → O') (R : S → T → Prop) where
  seen : O' → O
  enc : C → C'
  dec : C' → C
  dec_enc : ∀ c, dec (enc c) = c
  seen_related : ∀ {s t}, R s t → view s = seen (view' t)
  safe : ∀ {s t}, R s t → A.safe s = true → A'.safe t = true
  requests : ∀ {s t}, R s t → A'.requests t = A.requests s
  controls : ∀ {s t}, R s t → ∀ q ∈ A.requests s, ∀ c ∈ A.controls s q, enc c ∈ A'.controls t q
  respond : ∀ {s t}, R s t → ∀ q ∈ A.requests s, ∀ c ∈ A.controls s q,
    ∀ u' ∈ A'.disturbances t q (enc c), ∃ u ∈ A.disturbances s q c,
      R (A.step s q c u) (A'.step t q (enc c) u')

namespace ObsSim

variable {A : SynthesisArena S Q C U} {view : S → O} {A' : SynthesisArena T Q C' U'}
  {view' : T → O'} {R : S → T → Prop}

/-- The implementation history as the specification strategy would have
recorded it. One pass over the history, one decoding per round. -/
def translate (f : ObsSim A view A' view' R) : ObsHistory O' Q C' → ObsHistory O Q C :=
  List.map fun e => (f.seen e.1, e.2.1, f.dec e.2.2)

/-- Run the specification strategy on the translated record and encode its answer. -/
def transport (f : ObsSim A view A' view' R) (σ : ObsStrategy O Q C) : ObsStrategy O' Q C' :=
  fun h o q => (σ (f.translate h) (f.seen o) q).map f.enc

/-- Strategy transport with recall. A specification strategy that reads only
observations and wins from `B₀` becomes an implementation strategy that reads
only implementation observations and wins from every set of implementation
states related to `B₀`. The construction is by induction on the play: each
implementation play is shadowed by a specification play with the translated
history. -/
theorem transports_obsWins (f : ObsSim A view A' view' R) (σ : ObsStrategy O Q C)
    (B₀ : Set S) (B₀' : Set T) (start : ∀ t ∈ B₀', ∃ s ∈ B₀, R s t)
    (wins : A.ObsWins view σ B₀) : A'.ObsWins view' (f.transport σ) B₀' := by
  have shadow : ∀ h t, A'.ObsReach view' (f.transport σ) B₀' h t →
      ∃ s, R s t ∧ A.ObsReach view σ B₀ (f.translate h) s := by
    intro h t reach
    induction reach with
    | init ht =>
      obtain ⟨s, hs, r⟩ := start _ ht
      exact ⟨s, r, .init hs⟩
    | @next h t q c' u' _ hq played hu ih =>
      obtain ⟨s, r, reachS⟩ := ih
      have hqS : q ∈ A.requests s := f.requests r ▸ hq
      obtain ⟨c, hc, playedS⟩ := (wins _ s reachS).2 q hqS
      have eq : c' = f.enc c := by
        have : (σ (f.translate h) (f.seen (view' t)) q).map f.enc = some c' := played
        rw [← f.seen_related r, playedS] at this
        exact (Option.some.inj this).symm
      subst eq
      obtain ⟨u, hu', r'⟩ := f.respond r q hqS c hc u' hu
      refine ⟨_, r', ?_⟩
      have next := ObsReach.next reachS hqS playedS hu'
      simpa [translate, f.seen_related r, f.dec_enc] using next
  intro h t reach
  obtain ⟨s, r, reachS⟩ := shadow h t reach
  obtain ⟨safeS, answers⟩ := wins _ s reachS
  refine ⟨f.safe r safeS, fun q hq => ?_⟩
  have hqS : q ∈ A.requests s := f.requests r ▸ hq
  obtain ⟨c, hc, played⟩ := answers q hqS
  refine ⟨f.enc c, f.controls r q hqS c hc, ?_⟩
  change (σ (f.translate h) (f.seen (view' t)) q).map f.enc = _
  rw [← f.seen_related r, played]
  rfl

/-- The same statement for the solver's regions. A winning specification
belief gives a winning implementation belief at any related, observationally
homogeneous implementation belief. -/
theorem transports_knowledge_region [DecidableEq S] [DecidableEq T] [DecidableEq Q] [DecidableEq O]
    [DecidableEq O'] [Fintype C] [DecidableEq C] [Fintype C'] [DecidableEq C'] [Fintype S]
    (f : ObsSim A view A' view' R)
    (requests_obs : ∀ s t, view' s = view' t → A'.requests s = A'.requests t)
    (B : Belief S) (B' : Belief T) (related : ∀ t ∈ B'.val, ∃ s ∈ B.val, R s t)
    (homogeneous : ∀ s ∈ B'.val, ∀ t ∈ B'.val, view' s = view' t)
    (win : B ∈ (A.knowledgeArena view).winningRegion) :
    B' ∈ (A'.knowledgeArena view').winningRegion :=
  A'.obs_strategy_gives_knowledge_win view' requests_obs B' homogeneous _
    (f.transports_obsWins _ (B.val : Set S) (B'.val : Set T) related (A.knowledge_strategy_wins view B win))

end ObsSim

/-- The identity simulation between one arena seen two ways, when the finer
observation determines the coarser one. -/
def ObsSim.ofCoarsening (A : SynthesisArena S Q C U) (fine : S → O') (coarse : S → O)
    (g : O' → O) (factor : ∀ s, coarse s = g (fine s)) : ObsSim A coarse A fine Eq where
  seen := g
  enc := id
  dec := id
  dec_enc _ := rfl
  seen_related r := r ▸ factor _
  safe r h := r ▸ h
  requests r := r ▸ rfl
  controls r _ _ _ hc := r ▸ hc
  respond r _ _ _ _ u hu := ⟨u, r ▸ hu, r ▸ rfl⟩

/-- A controller that sees more can run any strategy written for seeing
less: it forgets the extra detail round by round. -/
theorem ObsWins.of_finer (A : SynthesisArena S Q C U) (fine : S → O') (coarse : S → O)
    (g : O' → O) (factor : ∀ s, coarse s = g (fine s)) (σ : ObsStrategy O Q C) (B₀ : Set S)
    (wins : A.ObsWins coarse σ B₀) :
    A.ObsWins fine ((ObsSim.ofCoarsening A fine coarse g factor).transport σ) B₀ :=
  (ObsSim.ofCoarsening A fine coarse g factor).transports_obsWins σ B₀ B₀
    (fun t ht => ⟨t, ht, rfl⟩) wins

end SynthesisArena
end SentientRights

end
