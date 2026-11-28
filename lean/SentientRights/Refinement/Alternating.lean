module

public import SentientRights.Core.Encounter
public import Mathlib.Logic.Relation

@[expose] public section

namespace SentientRights.Refinement
open EncounterGame

variable {P S T V O O' O'' I J K A B D L : Type*}

def Admits (M : EncounterGame P S O I A) (C : Set P) (s : S) (a : P → A) :=
  ∀ p ∈ C, a p ∈ M.available p s

def Completes (M : EncounterGame P S O I A) (C : Set P) (s : S) (a m : P → A) :=
  (∀ p, m p ∈ M.available p s) ∧ ∀ p ∈ C, m p = a p

/-- An observation-compatible AHKV witness. The coalition's move translator
is local to each player's observation. The responder sees both states and
the completed target move; it is used to explain outcomes, never to play the
target coalition. Labels identify the safety and target propositions to carry. -/
structure AltSim (C : Set P) (R : S → T → Prop)
    (M : EncounterGame P S O I A) (N : EncounterGame P T O' J B)
    (label : S → L) (label' : T → L) where
  read : P → T → S
  encode : P → T → A → B
  read_uniform : ∀ p t v, N.obs p t = N.obs p v → M.obs p (read p t) = M.obs p (read p v)
  encode_uniform : ∀ p t v, N.obs p t = N.obs p v → encode p t = encode p v
  read_related : ∀ {s t}, R s t → ∀ p ∈ C, M.obs p s = M.obs p (read p t)
  legal : ∀ p t a, a ∈ M.available p (read p t) → encode p t a ∈ N.available p t
  move_legal : ∀ {s t}, R s t → ∀ a, Admits M C s a → Admits N C t (fun p => encode p t (a p))
  labels : ∀ {s t}, R s t → label s = label' t
  respond : ∀ {s t}, R s t → ∀ a, Admits M C s a → ∀ m,
    Completes N C t (fun p => encode p t (a p)) m →
      {u // Completes M C s a u ∧ R (M.step s u) (N.step t m)}

namespace AltSim
variable {C : Set P} {R : S → T → Prop} {H : T → V → Prop}
  {M : EncounterGame P S O I A} {N : EncounterGame P T O' J B} {Z : EncounterGame P V O'' K D}
  {l : S → L} {l' : T → L} {l'' : V → L}

theorem alternating_step (f : AltSim C R M N l l') {s t} (r : R s t) :
    ∀ a, Admits M C s a → ∃ b, Admits N C t b ∧
    ∀ m, Completes N C t b m → ∃ u, Completes M C s a u ∧ R (M.step s u) (N.step t m) := by
  intro a ha
  exact ⟨_, f.move_legal r a ha, fun m hm => ⟨_, (f.respond r a ha m hm).property⟩⟩

def refl (C : Set P) (M : EncounterGame P S O I A) (l : S → L) : AltSim C Eq M M l l where
  read _ := id
  encode _ _ := id
  read_uniform _ _ _ h := h
  encode_uniform _ _ _ _ := rfl
  read_related r _ _ := r ▸ rfl
  legal _ _ _ h := h
  move_legal r _ h := r ▸ h
  labels r := congrArg l r
  respond r _ _ m hm := ⟨m, r ▸ hm, r ▸ rfl⟩

/-- Composition needs a middle-state witness only on the outcome-matching
side. The composed observation and action translators are ordinary functions. -/
def compUsing (f : AltSim C R M N l l') (g : AltSim C H N Z l' l'')
    (middle : ∀ s v, Relation.Comp R H s v → {t // R s t ∧ H t v}) :
    AltSim C (Relation.Comp R H) M Z l l'' where
  read p v := f.read p (g.read p v)
  encode p v a := g.encode p v (f.encode p (g.read p v) a)
  read_uniform p t v eq := f.read_uniform p _ _ (g.read_uniform p t v eq)
  encode_uniform p t v eq := by
    funext a
    rw [g.encode_uniform p t v eq, f.encode_uniform p _ _ (g.read_uniform p t v eq)]
  read_related := by
    rintro s v ⟨t, r, h⟩ p hp
    exact (f.read_related r p hp).trans (f.read_uniform p _ _ (g.read_related h p hp))
  legal p v a ha := g.legal p v _ (f.legal p _ a ha)
  move_legal := by
    rintro s v ⟨t, r, h⟩ a ha p hp
    change g.encode p v (f.encode p (g.read p v) (a p)) ∈ _
    rw [← f.encode_uniform p t _ (g.read_related h p hp)]
    exact g.move_legal h _ (f.move_legal r a ha) p hp
  labels := by
    rintro s v ⟨t, r, h⟩
    exact (f.labels r).trans (g.labels h)
  respond := by
    intro s v rel a ha m hm
    let t := (middle s v rel).val
    have mid : R s t ∧ H t v := (middle s v rel).property
    let b p := f.encode p t (a p)
    have legal := f.move_legal mid.1 a ha
    have target : Completes Z C v (fun p => g.encode p v (b p)) m := by
      refine ⟨hm.1, fun p hp => ?_⟩
      exact (hm.2 p hp).trans (congrArg (fun enc : A → B => g.encode p v (enc (a p)))
        (f.encode_uniform p t _ (g.read_related mid.2 p hp)).symm)
    let u := g.respond mid.2 b legal m target
    let z := f.respond mid.1 a ha u.val u.property.1
    exact ⟨z.val, z.property.1, N.step t u.val, z.property.2, u.property.2⟩

noncomputable def comp (f : AltSim C R M N l l') (g : AltSim C H N Z l' l'') :
    AltSim C (Relation.Comp R H) M Z l l'' :=
  f.compUsing g (fun _ _ h => ⟨Classical.choose h, Classical.choose_spec h⟩)

def transport (f : AltSim C R M N l l') (σ : Policy P S A) : Policy P T B :=
  fun p t => f.encode p t (σ p (f.read p t))

theorem transported_uniform (f : AltSim C R M N l l') {σ} (hu : IsObservationUniform M.obs σ) :
    IsObservationUniform N.obs (f.transport σ) := by
  intro p t v h
  simp only [transport, f.encode_uniform p t v h, hu p _ _ (f.read_uniform p t v h)]

def reply (f : AltSim C R M N l l') {σ} (ha : M.Admissible σ)
    (hu : IsObservationUniform M.obs σ) {s t} (r : R s t) (m) (hm : N.Follows C (f.transport σ) t m) :
    {u // M.Follows C σ s u ∧ R (M.step s u) (N.step t m)} := by
  apply f.respond r (fun p => σ p s) (fun p _ => ha p s) m
  refine ⟨hm.1, fun p hp => ?_⟩
  exact (hm.2 p hp).trans (congrArg (f.encode p t) (hu p s _ (f.read_related r p hp)).symm)

theorem alternating_simulation_transports_strategy (f : AltSim C R M N l l') {σ}
    (ha : M.Admissible σ) (hu : IsObservationUniform M.obs σ) {s t} (r : R s t) :
    N.Admissible (f.transport σ) ∧ IsObservationUniform N.obs (f.transport σ) ∧
      ∀ v, N.Reach C (f.transport σ) t v → ∃ x, M.Reach C σ s x ∧ R x v ∧ l x = l' v := by
  refine ⟨fun p v => f.legal p v _ (ha p _), f.transported_uniform hu, fun v hv => ?_⟩
  induction hv with
  | start => exact ⟨s, .start, r, f.labels r⟩
  | next _ hm ih =>
    obtain ⟨x, hx, rel, _⟩ := ih
    let u := f.reply ha hu rel _ hm
    exact ⟨_, .next hx u.property.1, u.property.2, f.labels u.property.2⟩

theorem transports_effective (f : AltSim C R M N l l') (X : Set L) {s t} (r : R s t)
    (win : M.Effective C s (l ⁻¹' X)) : N.Effective C t (l' ⁻¹' X) := by
  obtain ⟨σ, ha, hu, hw⟩ := win
  refine ⟨f.transport σ, fun p v => f.legal p v _ (ha p _), f.transported_uniform hu, fun m hm => ?_⟩
  let u := f.reply ha hu r m hm
  change l' (N.step t m) ∈ X
  rw [← f.labels u.property.2]
  exact hw u.val u.property.1

/-- Match a whole stream by recursion, using the very same strategy on all
prefixes. The witnesses for successive horizons form one coherent play. -/
theorem transports_infinite_play (f : AltSim C R M N l l') {σ} (ha : M.Admissible σ)
    (hu : IsObservationUniform M.obs σ) (t : Nat → T) (m : Nat → P → B)
    (moves : ∀ n, N.Follows C (f.transport σ) (t n) (m n))
    (step : ∀ n, N.step (t n) (m n) = t (n+1)) {s} (r : R s (t 0)) :
    ∃ (x : Nat → S) (u : Nat → P → A), x 0 = s ∧ ∀ n,
      R (x n) (t n) ∧ l (x n) = l' (t n) ∧ M.Follows C σ (x n) (u n) ∧ M.step (x n) (u n) = x (n+1) := by
  let lift : (n : Nat) → {x // R x (t n)} := Nat.rec ⟨s, r⟩ (fun n prev => by
    let u := f.reply ha hu prev.property (m n) (moves n)
    exact ⟨M.step prev.val u.val, step n ▸ u.property.2⟩)
  let u n := f.reply ha hu (lift n).property (m n) (moves n)
  exact ⟨fun n => (lift n).val, fun n => (u n).val, rfl, fun n =>
    ⟨(lift n).property, f.labels (lift n).property, (u n).property.1, rfl⟩⟩

theorem transports_invariant (f : AltSim C R M N l l') (X : Set L) {s t} (r : R s t)
    (win : M.InvariantEffective C s (l ⁻¹' X)) : N.InvariantEffective C t (l' ⁻¹' X) := by
  obtain ⟨σ, ha, hu, hw⟩ := win
  obtain ⟨legal, uniform, relate⟩ := f.alternating_simulation_transports_strategy ha hu r
  refine ⟨_, legal, uniform, fun v hv => ?_⟩
  obtain ⟨x, hx, _, eq⟩ := relate v hv
  change l' v ∈ X
  rw [← eq]
  exact hw x hx

end AltSim

/-- Public observation is the channel bit. The joint move itself is private.
The guest owns coordinate true and the host owns coordinate false. -/
def channel (resolve : (Bool → Bool) → Bool) : EncounterGame Bool Bool Bool Nat Bool where
  available _ _ := Set.univ
  idle _ := false
  idle_available _ _ := trivial
  step _ := resolve
  obs _ := id
  subjects _ := {0}
  stock _ := 1
  clock _ _ := 0
  deadline _ _ := none

def G_subjectChoice := channel (fun m => m true)
def G_hostConfiscated := channel (fun m => m false)
def G_idealTransfer := G_subjectChoice
def G_redirect := channel (fun m => m true && !m false)

def guest : Set Bool := {true}

def publicTraces (M : EncounterGame Bool Bool Bool Nat Bool) : Set (Nat → Bool) :=
  {trace | ∃ (states : Nat → Bool) (joint : Nat → Bool → Bool), states 0 = false ∧
    (∀ n, trace n = M.obs true (states n)) ∧ ∀ n,
      (∀ p, joint n p ∈ M.available p (states n)) ∧ states (n+1) = M.step (states n) (joint n)}

private theorem trace_start (resolve : (Bool → Bool) → Bool) (surj : ∀ b, resolve (fun _ => b) = b) :
    publicTraces (channel resolve) = {t | t 0 = false} := by
  ext t
  constructor
  · rintro ⟨x, m, h0, obs, _⟩
    exact (obs 0).trans h0
  · intro h
    exact ⟨t, fun n _ => t (n+1), h, fun _ => rfl, fun n => ⟨fun _ => trivial, (surj _).symm⟩⟩

theorem guest_opens : G_subjectChoice.Effective guest false {true} := by
  refine ⟨fun _ _ => true, fun _ _ => trivial, fun _ _ _ _ => rfl, fun m hm => ?_⟩
  exact hm.2 true rfl

private theorem host_can_close (σ : Policy Bool Bool Bool) :
    G_hostConfiscated.Follows guest σ false (fun p => p && σ p false) :=
  ⟨fun _ => trivial, by rintro p (rfl : p = true); simp⟩

theorem public_trace_equiv_insufficient_for_protected_choice :
    publicTraces G_subjectChoice = publicTraces G_hostConfiscated ∧
    G_subjectChoice.Effective guest false {true} ∧ ¬ G_hostConfiscated.Effective guest false {true} := by
  refine ⟨(trace_start _ (fun _ => rfl)).trans (trace_start _ (fun _ => rfl)).symm, guest_opens, ?_⟩
  rintro ⟨σ, _, _, h⟩
  exact Bool.noConfusion (h _ (host_can_close σ) : false = true)

theorem covert_move_matches_cooperative_traces (m : Nat → Bool → Bool)
    (abstains : ∀ n, m n false = false) (s : Nat → Bool) :
    ∀ n, G_redirect.step (s n) (m n) = G_idealTransfer.step (s n) (m n) := by
  intro n
  simp [G_redirect, G_idealTransfer, G_subjectChoice, channel, abstains]

theorem hidden_host_redirection_breaks_altSim (R : Bool → Bool → Prop) (initial : R false false) :
    ¬ Nonempty (AltSim guest R G_idealTransfer G_redirect id id) := by
  rintro ⟨f⟩
  obtain ⟨b, _, h⟩ := f.alternating_step initial (fun _ => true) (fun _ _ => trivial)
  let m (p : Bool) := if p then b p else true
  obtain ⟨u, hu, hr⟩ := h m ⟨fun _ => trivial, by rintro p (rfl : p = true); rfl⟩
  have label := f.labels hr
  have gu := hu.2 true rfl
  change u true = (m true && !m false) at label
  simp [m, gu] at label

inductive Challenge | start | hidden (bit : Bool) | lost
  deriving DecidableEq

def challenge : EncounterGame Bool Challenge Unit Nat Bool where
  available _ _ := Set.univ
  idle _ := false
  idle_available _ _ := trivial
  step s m := match s with
    | .start => .hidden (m false)
    | .hidden b => if m true = b then .start else .lost
    | .lost => .lost
  obs _ _ := ()
  subjects _ := {0}
  stock _ := 1
  clock _ _ := 0
  deadline _ _ := none

def answer (p : Bool) (s : Challenge) : Bool := match s with
  | .hidden b => b
  | _ => p

theorem omniscient_vs_observation_uniform_separation :
    challenge.InvariantWith (fun _ => id) guest .start {s | s ≠ .lost} ∧
    ¬ challenge.InvariantEffective guest .start {s | s ≠ .lost} := by
  constructor
  · refine ⟨answer, fun _ _ => trivial, fun _ _ _ eq => congrArg _ eq, fun s hs => ?_⟩
    induction hs with
    | start => intro eq; cases eq
    | @next t m _ hm ih =>
      cases t with
      | start => intro eq; cases eq
      | lost => exact (ih rfl).elim
      | hidden b =>
        have eq := hm.2 true rfl
        change m true = b at eq
        simp [challenge, eq]
  · rintro ⟨σ, _, uniform, inv⟩
    let b := !(σ true .start)
    let pick (p : Bool) := if p then σ p .start else b
    have h₁ : challenge.Reach guest σ .start (.hidden b) :=
      .next (m := pick) .start ⟨fun _ => trivial, by rintro p (rfl : p = true); rfl⟩
    let reply p := σ p (.hidden b)
    have h₂ := h₁.next (m := reply) ⟨fun _ => trivial, fun _ _ => rfl⟩
    have eq := uniform true (.hidden b) .start rfl
    have wrong : reply true ≠ b := by simp [reply, b, eq]
    have lost : challenge.step (.hidden b) reply = .lost := by simp [challenge, wrong]
    exact inv .lost (lost ▸ h₂) rfl

def visibleChallenge : EncounterGame Bool Challenge Challenge Nat Bool :=
  { challenge with obs := fun _ => id }

/-- On the identical plant the ordinary four-quantifier state test succeeds
at every state. Forgetting the hidden bit still invalidates strategy transport. -/
theorem pointwise_matching_without_observation_fails :
    (∀ s a, Admits visibleChallenge guest s a → ∃ b, Admits challenge guest s b ∧
      ∀ m, Completes challenge guest s b m → ∃ u, Completes visibleChallenge guest s a u ∧
        visibleChallenge.step s u = challenge.step s m) ∧
    ∀ R, R Challenge.start Challenge.start →
      ¬ Nonempty (AltSim guest R visibleChallenge challenge id id) := by
  refine ⟨fun _ a ha => ⟨a, ha, fun m hm => ⟨m, hm, rfl⟩⟩, ?_⟩
  rintro R hr ⟨f⟩
  obtain ⟨wins, loses⟩ := omniscient_vs_observation_uniform_separation
  obtain ⟨σ, ha, hu, hw⟩ := wins
  have source : visibleChallenge.InvariantEffective guest .start {s | s ≠ .lost} := by
    refine ⟨σ, ha, hu, fun t ht => hw t ?_⟩
    induction ht with
    | start => exact .start
    | next _ hm ih => exact .next ih hm
  exact loses (f.transports_invariant {s | s ≠ .lost} hr source)

end SentientRights.Refinement

end
