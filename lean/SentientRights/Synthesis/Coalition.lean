module

public import SentientRights.Core.Encounter
public import SentientRights.Synthesis.Finite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Extension.Well

@[expose] public section

namespace SentientRights
namespace EncounterGame

variable {P S O I A : Type*} (M : EncounterGame P S O I A)
variable [DecidableEq P]

/-- A joint move in which the parties in `B` play `q`, those in `C` play `c`
and everyone else plays `u`. `B` has priority, so `B` and `C` should be disjoint. -/
def assemble (B C : Finset P) (q c u : P → A) : P → A :=
  fun p => if p ∈ B then q p else if p ∈ C then c p else u p

/-- The part of a joint move chosen by `D`; all other coordinates are idle. -/
def restrict (D : Finset P) (m : P → A) : P → A :=
  fun p => if p ∈ D then m p else M.idle p

/-- `D` chooses legally and nobody else chooses. -/
def IsProfile (D : Finset P) (s : S) (m : P → A) : Prop :=
  ∀ p, if p ∈ D then m p ∈ M.available p s else m p = M.idle p

theorem idle_isProfile (D : Finset P) (s : S) : M.IsProfile D s M.idle := by
  intro p
  split
  · exact M.idle_available p s
  · rfl

theorem IsProfile.legal {D : Finset P} {s : S} {m : P → A} (h : M.IsProfile D s m) (p : P) :
    m p ∈ M.available p s := by
  have := h p
  split at this
  · exact this
  · exact this ▸ M.idle_available p s

theorem IsProfile.outside {D : Finset P} {s : S} {m : P → A} (h : M.IsProfile D s m) {p : P}
    (hp : p ∉ D) : m p = M.idle p := by
  have := h p
  simpa [hp] using this

theorem IsProfile.inside {D : Finset P} {s : S} {m : P → A} (h : M.IsProfile D s m) {p : P}
    (hp : p ∈ D) : m p ∈ M.available p s := by
  have := h p
  simpa [hp] using this

theorem restrict_isProfile (D : Finset P) {s : S} {m : P → A} (legal : ∀ p, m p ∈ M.available p s) :
    M.IsProfile D s (M.restrict D m) := by
  intro p
  by_cases hp : p ∈ D <;> simp [restrict, hp, legal p]

theorem restrict_of_isProfile {D : Finset P} {s : S} {m : P → A} (h : M.IsProfile D s m) :
    M.restrict D m = m := by
  funext p
  by_cases hp : p ∈ D
  · simp [restrict, hp]
  · simp [restrict, hp, h.outside M hp]

theorem IsProfile.mono {D E : Finset P} (sub : D ⊆ E) {s : S} {m : P → A} (h : M.IsProfile D s m) :
    M.IsProfile E s m := by
  intro p
  by_cases hE : p ∈ E
  · simpa [hE] using h.legal M p
  · simpa [hE] using h.outside M (fun hD => hE (sub hD))

section Arena

variable [Fintype P] [Fintype A] [DecidableEq A] [∀ p s, DecidablePred (· ∈ M.available p s)]

instance (D : Finset P) (s : S) : DecidablePred (M.IsProfile D s) := fun m => by
  unfold IsProfile
  infer_instance

def profiles (D : Finset P) (s : S) : Finset (P → A) :=
  Finset.univ.filter fun m => M.IsProfile D s m

/-- The parties in neither the protected set nor the mechanism. -/
def rest (B C : Finset P) : Finset P := Finset.univ \ (B ∪ C)

/-- One round of the encounter read as a protection game. The protected
parties `B` publish their moves first and keep every legal move (the request
interface is never restricted). The mechanism coalition `C` answers. Every
other party then moves adversarially. Moving a party between `C` and the rest
changes who is constrained and who is guarded against; the solver is the same. -/
def protectionArena (B C : Finset P) (safe : S → Bool) :
    SynthesisArena S (P → A) (P → A) (P → A) where
  requests s := M.profiles B s
  controls s _ := M.profiles C s
  disturbances s _ _ := M.profiles (rest B C) s
  requests_nonempty s := ⟨M.idle, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.idle_isProfile B s⟩⟩
  disturbances_nonempty s _ _ :=
    ⟨M.idle, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.idle_isProfile _ s⟩⟩
  step s q c u := M.step s (assemble B C q c u)
  safe := safe

variable {M}
variable {B C D : Finset P} {safe : S → Bool}

theorem mem_requests {s : S} {q : P → A} :
    q ∈ (M.protectionArena B C safe).requests s ↔ M.IsProfile B s q := by
  simp [protectionArena, profiles]

theorem mem_controls {s : S} {q c : P → A} :
    c ∈ (M.protectionArena B C safe).controls s q ↔ M.IsProfile C s c := by
  simp [protectionArena, profiles]

theorem mem_disturbances {s : S} {q c u : P → A} :
    u ∈ (M.protectionArena B C safe).disturbances s q c ↔ M.IsProfile (rest B C) s u := by
  simp [protectionArena, profiles]

theorem mem_rest {p : P} : p ∈ rest B C ↔ p ∉ B ∧ p ∉ C := by
  simp [rest]

theorem assemble_legal {s : S} {q c u : P → A} (hq : M.IsProfile B s q) (hc : M.IsProfile C s c)
    (hu : M.IsProfile D s u) (p : P) : assemble B C q c u p ∈ M.available p s := by
  unfold assemble
  split
  · exact hq.legal M p
  · split
    · exact hc.legal M p
    · exact hu.legal M p

/-- Every legal joint move splits into its request, mechanism and outside parts. -/
theorem assemble_restrict (m : P → A) :
    assemble B C (M.restrict B m) (M.restrict C m) (M.restrict (rest B C) m) = m := by
  funext p
  by_cases hB : p ∈ B
  · simp [assemble, restrict, hB]
  · by_cases hC : p ∈ C
    · simp [assemble, restrict, hB, hC]
    · simp [assemble, restrict, hB, hC, mem_rest]

/-- The semantic object the solver computes. The mechanism has a response rule
that reads the state and the protected parties' current moves. It keeps the
play safe against every legal behaviour of everyone outside the mechanism. -/
inductive ProtReach (M : EncounterGame P S O I A) (B C : Finset P) (ρ : S → (P → A) → P → A) (s : S) :
    S → Prop
  | start : ProtReach M B C ρ s s
  | next {t m} : ProtReach M B C ρ s t → (∀ p, m p ∈ M.available p t) →
      (∀ p ∈ C, m p = ρ t (M.restrict B m) p) → ProtReach M B C ρ s (M.step t m)

def Protects (M : EncounterGame P S O I A) (B C : Finset P) (safe : S → Bool) (s : S) : Prop :=
  ∃ ρ : S → (P → A) → P → A, (∀ t q, M.IsProfile C t (ρ t q)) ∧
    ∀ t, ProtReach M B C ρ s t → safe t = true

/-- The greatest fixed point is exactly the set of states from which the
mechanism coalition can protect. -/
theorem winning_iff_protects (disjoint : Disjoint B C) (s : S) :
    s ∈ (M.protectionArena B C safe).winningRegion ↔ Protects M B C safe s := by
  classical
  let Ar := M.protectionArena B C safe
  constructor
  · intro hs
    let good (t : S) (q : P → A) (c : P → A) : Prop :=
      M.IsProfile C t c ∧ ∀ u, M.IsProfile (rest B C) t u → M.step t (assemble B C q c u) ∈ Ar.winningRegion
    let ρ (t : S) (q : P → A) : P → A := if h : ∃ c, good t q c then h.choose else M.idle
    have ρ_profile : ∀ t q, M.IsProfile C t (ρ t q) := by
      intro t q
      by_cases h : ∃ c, good t q c
      · simpa [ρ, h] using h.choose_spec.1
      · simpa [ρ, h] using M.idle_isProfile C t
    refine ⟨ρ, ρ_profile, fun t ht => ?_⟩
    suffices inW : t ∈ Ar.winningRegion from (Ar.winning_iff.mp inW).1
    induction ht with
    | start => exact hs
    | @next t m _ legal follows ih =>
      have hq : M.IsProfile B t (M.restrict B m) := M.restrict_isProfile B legal
      obtain ⟨c, hc, hu⟩ := (Ar.winning_iff.mp ih).2 _ (mem_requests.mpr hq)
      have ex : ∃ c, good t (M.restrict B m) c :=
        ⟨c, mem_controls.mp hc, fun u hu' => hu u (mem_disturbances.mpr hu')⟩
      have spec : good t (M.restrict B m) (ρ t (M.restrict B m)) := by
        simpa [ρ, ex] using ex.choose_spec
      have eq : assemble B C (M.restrict B m) (ρ t (M.restrict B m)) (M.restrict (rest B C) m) = m := by
        funext p
        by_cases hB : p ∈ B
        · simp [assemble, restrict, hB]
        · by_cases hC : p ∈ C
          · simp [assemble, hB, hC, follows p hC]
          · simp [assemble, restrict, hB, hC, mem_rest]
      have := spec.2 _ (M.restrict_isProfile (rest B C) legal)
      rwa [eq] at this
  · rintro ⟨ρ, profile, inv⟩
    apply Ar.F.le_gfp (a := {t | ProtReach M B C ρ s t}) _ ProtReach.start
    intro t ht
    refine ⟨inv t ht, fun q hq => ⟨ρ t q, mem_controls.mpr (profile t q), fun u hu => ?_⟩⟩
    have hq' := mem_requests.mp hq
    have hu' := mem_disturbances.mp hu
    refine ProtReach.next ht (assemble_legal hq' (profile t q) hu') (fun p hp => ?_)
    have notB : p ∉ B := fun hB => Finset.disjoint_left.mp disjoint hB hp
    have req : M.restrict B (assemble B C q (ρ t q) u) = q := by
      funext r
      by_cases hr : r ∈ B
      · simp [restrict, assemble, hr]
      · simp [restrict, hr, hq'.outside M hr]
    rw [req]
    simp [assemble, notB, hp]

/-- With no protected publisher the solver's region is the perfect-information
invariant effectivity of the encounter game itself. -/
theorem winning_iff_invariant (s : S) :
    s ∈ (M.protectionArena ∅ C safe).winningRegion ↔
      M.InvariantWith (fun _ => id) (C : Set P) s {t | safe t = true} := by
  rw [winning_iff_protects (Finset.disjoint_empty_left C)]
  have idleReq (m : P → A) : M.restrict ∅ m = M.idle := by funext p; simp [restrict]
  constructor
  · rintro ⟨ρ, profile, inv⟩
    refine ⟨fun p t => ρ t M.idle p, fun p t => (profile t M.idle).legal M p,
      fun _ _ _ eq => by cases eq; rfl, fun t ht => inv t ?_⟩
    induction ht with
    | start => exact .start
    | next _ hm ih => exact .next ih hm.1 (fun p hp => by rw [idleReq]; exact hm.2 p hp)
  · rintro ⟨σ, admissible, _, inv⟩
    refine ⟨fun t _ => M.restrict C (fun p => σ p t),
      fun t _ => M.restrict_isProfile C (fun p => admissible p t), fun t ht => inv t ?_⟩
    induction ht with
    | start => exact .start
    | next _ legal follows ih =>
      refine .next ih ⟨legal, fun p hp => ?_⟩
      have hp' : p ∈ C := hp
      simpa [restrict, hp'] using follows p hp'

/-- One round of the solver's operator is one-step effectivity in the encounter. -/
theorem operator_iff_effective (s : S) (X : Set S) :
    s ∈ (M.protectionArena ∅ C safe).F X ↔
      safe s = true ∧ M.EffectiveWith (fun _ => id) (C : Set P) s X := by
  constructor
  · rintro ⟨hsafe, win⟩
    obtain ⟨c, hc, hu⟩ := win M.idle (mem_requests.mpr (M.idle_isProfile ∅ s))
    have hc' := mem_controls.mp hc
    classical
    refine ⟨hsafe, fun p t => if t = s then c p else M.idle p, fun p t => ?_,
      fun _ _ _ eq => by cases eq; rfl, fun m hm => ?_⟩
    · by_cases e : t = s
      · subst e; simpa using hc'.legal M p
      · simpa [e] using M.idle_available p t
    · have eq : assemble ∅ C M.idle c (M.restrict (rest ∅ C) m) = m := by
        funext p
        by_cases hC : p ∈ C
        · have := hm.2 p hC
          simp [assemble, hC, this]
        · simp [assemble, restrict, hC, mem_rest]
      have := hu _ (mem_disturbances.mpr (M.restrict_isProfile (rest ∅ C) hm.1))
      change M.step s _ ∈ X at this
      rwa [eq] at this
  · rintro ⟨hsafe, σ, admissible, _, win⟩
    refine ⟨hsafe, fun q hq => ⟨M.restrict C (fun p => σ p s),
      mem_controls.mpr (M.restrict_isProfile C (fun p => admissible p s)), fun u hu => ?_⟩⟩
    have hq' := mem_requests.mp hq
    have hu' := mem_disturbances.mp hu
    refine win _ ⟨assemble_legal hq' (M.restrict_isProfile C (fun p => admissible p s)) hu', fun p hp => ?_⟩
    have hp' : p ∈ C := hp
    simp [assemble, restrict, hp']

/-- Recruiting more parties into the mechanism can only enlarge the region.
In particular what an untrusted party can be guarded against by the others
(`C`) is contained in what is realizable when that party follows the contract. -/
theorem coalition_mono (sub : C ⊆ D) :
    (M.protectionArena B C safe).winningRegion ⊆ (M.protectionArena B D safe).winningRegion := by
  let Ar := M.protectionArena B C safe
  apply (M.protectionArena B D safe).F.le_gfp
  intro s hs
  obtain ⟨hsafe, win⟩ := Ar.winning_iff.mp hs
  refine ⟨hsafe, fun q hq => ?_⟩
  obtain ⟨c, hc, hu⟩ := win q (mem_requests.mpr (mem_requests.mp hq))
  have hc' := mem_controls.mp hc
  refine ⟨c, mem_controls.mpr (hc'.mono M sub), fun u hu' => ?_⟩
  have hu'' := mem_disturbances.mp hu'
  let v : P → A := fun p => if p ∈ D then M.idle p else u p
  have hv : M.IsProfile (rest B C) s v := by
    intro p
    by_cases hD : p ∈ D
    · by_cases hr : p ∈ rest B C <;> simp [v, hD, hr, M.idle_available p s]
    · by_cases hr : p ∈ rest B C
      · simpa [v, hD, hr] using hu''.legal M p
      · have nr : p ∉ rest B D := fun h => hr (mem_rest.mpr ⟨(mem_rest.mp h).1, fun hC => hD (sub hC)⟩)
        simpa [v, hD, hr] using hu''.outside M nr
  have eq : assemble B D q c u = assemble B C q c v := by
    funext p
    by_cases hB : p ∈ B
    · simp [assemble, hB]
    · by_cases hC : p ∈ C
      · simp [assemble, hB, hC, sub hC]
      · by_cases hD : p ∈ D
        · simp [assemble, hB, hC, hD, v, hc'.outside M hC]
        · simp [assemble, hB, hC, hD, v]
  change M.step s (assemble B D q c u) ∈ _
  rw [eq]
  exact hu v (mem_disturbances.mpr hv)

variable [Fintype S] [DecidableEq S]

/-- The contract places no restriction on `a` along any play it permits from
`s`: overwriting `a`'s coordinate of a contract control by any legal move of
`a` stays in the contract. -/
def Unconstrained (M : EncounterGame P S O I A) [∀ p s, DecidablePred (· ∈ M.available p s)]
    (B C : Finset P) (safe : S → Bool) (a : P) (s : S) : Prop :=
  ∀ t, (M.protectionArena B (insert a C) safe).ContractReach s t →
    ∀ q ∈ (M.protectionArena B (insert a C) safe).requests t,
      ∀ c ∈ (M.protectionArena B (insert a C) safe).synthesizedContract t q,
        ∀ x ∈ M.available a t,
          Function.update c a x ∈ (M.protectionArena B (insert a C) safe).synthesizedContract t q

/-- A party on whom the synthesized contract places no restriction is not
needed in the mechanism: the remaining coalition already protects, with that
party free to do anything it physically can. -/
theorem unconstrained_party_is_dispensable {a : P} (ha : a ∉ B) (haC : a ∉ C) {s : S}
    (free : Unconstrained M B C safe a s)
    (hs : s ∈ (M.protectionArena B (insert a C) safe).winningRegion) :
    s ∈ (M.protectionArena B C safe).winningRegion := by
  let Big := M.protectionArena B (insert a C) safe
  apply (M.protectionArena B C safe).F.le_gfp (a := {t | Big.ContractReach s t}) _ .initial
  intro t reach
  have ht : t ∈ Big.winningRegion := ((Big.synthesized_contract_sound hs).2.2 t reach).1
  obtain ⟨hsafe, win⟩ := Big.winning_iff.mp ht
  refine ⟨hsafe, fun q hq => ?_⟩
  have hqB : q ∈ Big.requests t := mem_requests.mpr (mem_requests.mp hq)
  obtain ⟨c, hc, hu⟩ := win q hqB
  have hcC : c ∈ Big.synthesizedContract t q := Big.mem_contract.mpr ⟨hc, hu⟩
  have hc' : M.IsProfile (insert a C) t c := mem_controls.mp hc
  let c₀ : P → A := Function.update c a (M.idle a)
  have hc₀ : M.IsProfile C t c₀ := by
    intro p
    by_cases pa : p = a
    · subst pa; simp [c₀, haC]
    · by_cases hC : p ∈ C
      · simpa [c₀, pa, hC] using hc'.inside M (Finset.mem_insert_of_mem hC)
      · simpa [c₀, pa, hC] using hc'.outside M (by simp [pa, hC])
  refine ⟨c₀, mem_controls.mpr hc₀, fun u hu' => ?_⟩
  have hu'' : M.IsProfile (rest B C) t u := mem_disturbances.mp hu'
  have arest : a ∈ rest B C := mem_rest.mpr ⟨ha, haC⟩
  have moved := free t reach q hqB c hcC (u a) (hu''.inside M arest)
  let v : P → A := Function.update u a (M.idle a)
  have hv : M.IsProfile (rest B (insert a C)) t v := by
    intro p
    by_cases pa : p = a
    · subst pa; simp [v, mem_rest]
    · by_cases hr : p ∈ rest B C
      · have : p ∈ rest B (insert a C) := mem_rest.mpr ⟨(mem_rest.mp hr).1, by simp [pa, (mem_rest.mp hr).2]⟩
        simpa [v, pa, this] using hu''.inside M hr
      · have : p ∉ rest B (insert a C) := fun h =>
          hr (mem_rest.mpr ⟨(mem_rest.mp h).1, fun hC => (mem_rest.mp h).2 (Finset.mem_insert_of_mem hC)⟩)
        simpa [v, pa, this] using hu''.outside M hr
  have eq : assemble B C q c₀ u = assemble B (insert a C) q (Function.update c a (u a)) v := by
    funext p
    by_cases pa : p = a
    · subst pa; simp [assemble, ha, haC]
    · by_cases hB : p ∈ B
      · simp [assemble, hB]
      · by_cases hC : p ∈ C <;> simp [assemble, hB, hC, pa, c₀, v]
  change Big.ContractReach s (M.step t (assemble B C q c₀ u))
  rw [eq]
  exact .next reach hqB moved (mem_disturbances.mpr hv)

/-- The duty of a needed party is derived, not listed. If the protection is
realizable from `s` with `a` inside the mechanism and not without it, then on
some play the contract permits from `s` the contract forbids `a` a move it is
physically able to make, and guarding against `a` instead fails with a finite
losing witness. -/
theorem needed_party_has_derived_duty {a : P} (ha : a ∉ B) (haC : a ∉ C) {s : S}
    (with_a : s ∈ (M.protectionArena B (insert a C) safe).winningRegion)
    (without_a : s ∉ (M.protectionArena B C safe).winningRegion) :
    (∃ t, (M.protectionArena B (insert a C) safe).ContractReach s t ∧
      ∃ q ∈ (M.protectionArena B (insert a C) safe).requests t,
        ∃ c ∈ (M.protectionArena B (insert a C) safe).synthesizedContract t q,
          ∃ x ∈ M.available a t,
            Function.update c a x ∉ (M.protectionArena B (insert a C) safe).synthesizedContract t q) ∧
    ∃ k ≤ Fintype.card S, ∀ π, (M.protectionArena B C safe).PlaysLegally π →
      (M.protectionArena B C safe).Failure π k [] s := by
  constructor
  · by_contra none
    apply without_a
    refine unconstrained_party_is_dispensable ha haC (fun t ht q hq c hc x hx => ?_) with_a
    by_contra bad
    exact none ⟨t, ht, q, hq, c, hc, x, hx, bad⟩
  · let _ : LinearOrder (P → A) := IsWellOrder.linearOrder WellOrderingRel
    obtain ⟨k, hk, _, _, fails⟩ := (M.protectionArena B C safe).completeness_and_losing_witness without_a
    exact ⟨k, hk, fails⟩

end Arena

end EncounterGame
end SentientRights

end
