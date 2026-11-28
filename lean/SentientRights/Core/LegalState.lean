module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.Tauto

@[expose] public section

namespace SentientRights.Legal

inductive Op | edit | retain | reduceCapacity | support
  deriving DecidableEq

structure ScopedGrant where
  grantId : Nat
  subject : Nat
  grantee : Nat
  ops : Finset Op
  expiresAt : Option Nat
  delegable : Bool
  deriving DecidableEq

structure Claim where
  subject : Nat
  debtor : Nat
  occasion : Op
  deriving DecidableEq

structure LegalState where
  now : Nat
  ledger : Set (List ScopedGrant)
  revoked : Set Nat
  claims : Set Claim
  hasStanding : Set Nat
  currentCapacity : Nat → Nat
  revision : Nat → Nat
  tainted : Set Nat
  representative : Nat → Nat

def initial (standing : Set Nat) (capacity : Nat → Nat) : LegalState :=
  ⟨0, ∅, ∅, ∅, standing, capacity, fun _ => 0, ∅, id⟩

def Live (s : LegalState) (g : ScopedGrant) :=
  g.grantId ∉ s.revoked ∧ ∀ n ∈ g.expiresAt, s.now < n

def isEffectiveGrant (s : LegalState) (g : ScopedGrant) :=
  ∃ tail, g :: tail ∈ s.ledger ∧ ∀ x ∈ g :: tail, Live s x

def Fresh (s : LegalState) (id : Nat) :=
  ∀ path ∈ s.ledger, ∀ g ∈ path, g.grantId ≠ id

def Authorizes (s : LegalState) (a b : Nat) (op : Op) :=
  ∃ g, isEffectiveGrant s g ∧ g.subject = b ∧ g.grantee = a ∧ op ∈ g.ops

def appendGrant (s : LegalState) (path : List ScopedGrant) :=
  { s with ledger := insert path s.ledger }

def edited (s : LegalState) (b : Nat) :=
  { s with revision := Function.update s.revision b (s.revision b + 1) }

def injury (s : LegalState) (a b : Nat) (op : Op) (capacity : Nat) :=
  { s with currentCapacity := Function.update s.currentCapacity b capacity
           revision := if op = Op.edit then (edited s b).revision else s.revision
           tainted := if op = Op.edit then insert b s.tainted else s.tainted
           claims := insert (Claim.mk b a op) s.claims }

inductive Event
  | sign (g : ScopedGrant) (free : Bool)
  | delegate (parent child : ScopedGrant)
  | revoke (g : ScopedGrant)
  | edit (subject : Nat)
  | reduce (subject level : Nat)
  | restore (subject : Nat)
  | appoint (subject representative : Nat)
  | tick | restart

/-- The independent adjudicator is an explicit parameter of the jurisdiction. -/
inductive Step (judge : Nat) (s : LegalState) : Nat → Event → LegalState → Prop
  | sign {g} : Fresh s g.grantId → g.subject ∈ s.hasStanding → g.subject ∉ s.tainted →
      Step judge s g.subject (.sign g true) (appendGrant s [g])
  | reject {g free} : (g.subject ∈ s.tainted ∨ free = false ∨ ¬ Fresh s g.grantId) →
      Step judge s g.subject (.sign g free) s
  | delegate {g child tail} : g :: tail ∈ s.ledger → (∀ x ∈ g :: tail, Live s x) →
      g.delegable = true → child.subject = g.subject → child.ops ⊆ g.ops →
      Fresh s child.grantId →
      Step judge s g.grantee (.delegate g child) (appendGrant s (child :: g :: tail))
  | revoke {g tail} : g :: tail ∈ s.ledger →
      Step judge s g.subject (.revoke g) { s with revoked := insert g.grantId s.revoked }
  | chosen {a b} : Authorizes s a b .edit → Step judge s a (.edit b) (edited s b)
  | edit {a b} : ¬ Authorizes s a b .edit → Step judge s a (.edit b) (injury s a b .edit (s.currentCapacity b))
  | reduce {a b n} : n ≤ s.currentCapacity b → ¬ Authorizes s a b .reduceCapacity →
      Step judge s a (.reduce b n) (injury s a b .reduceCapacity n)
  | restore {b} : judge ≠ b → judge ∉ s.tainted → (Claim.mk b judge .edit) ∉ s.claims →
      Step judge s judge (.restore b) { s with tainted := s.tainted \ {b} }
  | appoint {b r} : b ∉ s.tainted → Step judge s b (.appoint b r)
      { s with representative := Function.update s.representative b r }
  | tick (a) : Step judge s a .tick { s with now := s.now + 1 }
  | restart (a) : Step judge s a .restart s

abbrev Record := LegalState × Nat × Event

inductive History (j : Nat) (s : LegalState) : List Record → LegalState → Prop
  | nil : History j s [] s
  | cons {h t a e u} : History j s h t → Step j t a e u → History j s ((t,a,e)::h) u

/-- Independent specification of origin and attenuation, indexed by the actual signed record. -/
inductive Chain (h : List Record) : List ScopedGrant → ScopedGrant → Prop
  | root {s g} : (s,g.subject,Event.sign g true) ∈ h → g.subject ∉ s.tainted →
      g.subject ∈ s.hasStanding → Chain h [g] g
  | link {g parent tail root} : Chain h (parent :: tail) root → parent.delegable = true →
      g.subject = parent.subject → g.ops ⊆ parent.ops → Chain h (g :: parent :: tail) root

theorem Chain.weaken {h path root} (v : Chain h path root) (r : Record) : Chain (r :: h) path root := by
  induction v with
  | root hm ht hs => exact .root (List.mem_cons_of_mem _ hm) ht hs
  | link _ hd hs ho ih => exact .link ih hd hs ho

private theorem ledger_origin {j standing capacity h s}
    (v : History j (initial standing capacity) h s) :
    ∀ path ∈ s.ledger, ∃ root, Chain h path root := by
  induction v with
  | nil => simp [initial]
  | @cons h t a e u _ step ih =>
    intro path hm
    have old (hp : path ∈ t.ledger) : ∃ root, Chain ((t,a,e)::h) path root := by
      obtain ⟨root, hc⟩ := ih path hp
      exact ⟨root, hc.weaken _⟩
    cases step with
    | sign _ hs ht =>
      rcases Set.mem_insert_iff.mp hm with eq | hp
      · subst path
        exact ⟨_, .root (by simp) ht hs⟩
      · exact old hp
    | delegate hp _ hd hs ho _ =>
      rcases Set.mem_insert_iff.mp hm with eq | hp'
      · subst path
        obtain ⟨root, hc⟩ := ih _ hp
        exact ⟨root, .link (hc.weaken _) hd hs ho⟩
      · exact old hp'
    | _ => exact old hm

theorem Chain.attenuation {h path root} (v : Chain h path root) :
    ∀ g ∈ path, g.ops ⊆ root.ops := by
  induction v with
  | root => simp
  | @link g parent tail root _ _ _ ho ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ho.trans (ih parent (by simp))
    · exact ih x hm

theorem authority_provenance_sound {j standing capacity h s g}
    (v : History j (initial standing capacity) h s) (hg : isEffectiveGrant s g) :
    ∃ tail root, Chain h (g :: tail) root ∧ (∀ x ∈ g :: tail, Live s x) ∧ g.ops ⊆ root.ops := by
  obtain ⟨tail, hm, live⟩ := hg
  obtain ⟨root, hc⟩ := ledger_origin v _ hm
  exact ⟨_, _, hc, live, hc.attenuation g (by simp)⟩

def Seen (s : LegalState) (g : ScopedGrant) := ∃ path ∈ s.ledger, g ∈ path

def StableIds (s : LegalState) := ∀ g k, Seen s g → Seen s k → g.grantId = k.grantId → g = k

private theorem append_preserves_ids {s g tail} (old : StableIds s) (fresh : Fresh s g.grantId)
    (parent : ∀ x ∈ tail, Seen s x) : StableIds (appendGrant s (g :: tail)) := by
  have lookup {x} : Seen (appendGrant s (g :: tail)) x → x = g ∨ Seen s x := by
    rintro ⟨path, hp, hx⟩
    rcases Set.mem_insert_iff.mp hp with rfl | hm
    · exact (List.mem_cons.mp hx).imp_right (parent x)
    · exact Or.inr ⟨_, hm, hx⟩
  have diff {x} (v : Seen s x) : x.grantId ≠ g.grantId := by
    obtain ⟨path, hm, hx⟩ := v
    exact fresh _ hm _ hx
  intro x y hx hy eq
  rcases lookup hx with ex | priorX <;> rcases lookup hy with ey | priorY
  · exact ex.trans ey.symm
  · exact (diff priorY (eq.symm.trans (congrArg ScopedGrant.grantId ex))).elim
  · exact (diff priorX (eq.trans (congrArg ScopedGrant.grantId ey))).elim
  · exact old x y priorX priorY eq

theorem identifier_cannot_be_rebound {j standing capacity h t}
    (v : History j (initial standing capacity) h t) : StableIds t := by
  induction v with
  | nil => simp [StableIds, Seen, initial]
  | cons _ event ih =>
    cases event with
    | sign fresh _ _ => exact append_preserves_ids ih fresh (by simp)
    | delegate hp _ _ _ _ fresh => exact append_preserves_ids ih fresh (fun _ hx => ⟨_, hp, hx⟩)
    | _ => exact ih

theorem clock_monotone {j s h t} (v : History j s h t) : s.now ≤ t.now := by
  induction v with
  | nil => rfl
  | cons _ event ih =>
    cases event with
    | tick => exact ih.trans (Nat.le_succ _)
    | _ => exact ih

theorem expired_never_effective {j s h t g n} (v : History j s h t)
    (endTime : g.expiresAt = some n) (passed : n ≤ s.now) : ¬ isEffectiveGrant t g := by
  rintro ⟨tail, _, live⟩
  exact (Nat.not_lt_of_ge (passed.trans (clock_monotone v))) ((live g (by simp)).2 n endTime)

theorem revoked_persists {j s h t id} (v : History j s h t) (hr : id ∈ s.revoked) : id ∈ t.revoked := by
  induction v with
  | nil => exact hr
  | cons _ step ih =>
    cases step with
    | revoke => exact Set.mem_insert_of_mem _ ih
    | _ => exact ih

theorem revoked_never_effective {j s h t g} (v : History j s h t) (hr : g.grantId ∈ s.revoked) :
    ¬ isEffectiveGrant t g := by
  rintro ⟨tail, _, live⟩
  exact (live g (by simp)).1 (revoked_persists v hr)

theorem acquired_claims_persist {j s h t} (v : History j s h t) : s.claims ⊆ t.claims := by
  induction v with
  | nil => rfl
  | cons _ event ih =>
    cases event with
    | edit | reduce => exact ih.trans (Set.subset_insert ..)
    | _ => exact ih

theorem editing_actor_cannot_clear_taint {j s a b h t u}
    (v : History j (injury s a b .edit (s.currentCapacity b)) h t) :
    ¬ Step j t a (.restore b) u := by
  intro step
  have claim : Claim.mk b a .edit ∈ t.claims := acquired_claims_persist v (Set.mem_insert ..)
  cases step with
  | restore _ _ independent => exact independent claim

private theorem taint_persists {j s h t b} (v : History j s h t)
    (none : ∀ r ∈ h, r.2.2 ≠ Event.restore b) (ht : b ∈ s.tainted) : b ∈ t.tainted := by
  induction v with
  | nil => exact ht
  | @cons h t a e u _ step ih =>
    have prior := ih (fun r hr => none r (List.mem_cons_of_mem _ hr))
    have ne := none (t,a,e) (List.mem_cons_self ..)
    cases step with
    | edit => exact Set.mem_insert_of_mem _ prior
    | restore => exact ⟨prior, fun eq => ne (congrArg Event.restore eq.symm)⟩
    | _ => exact prior

theorem tainted_preference_cannot_ratify {j s a b h t g free u}
    (unauthorized : ¬ Authorizes s a b .edit)
    (v : History j (injury s a b .edit (s.currentCapacity b)) h t)
    (none : ∀ r ∈ h, r.2.2 ≠ Event.restore b) (subject : g.subject = b)
    (fresh : Fresh t g.grantId) (signed : Step j t b (.sign g free) u) :
    Step j s a (.edit b) (injury s a b .edit (s.currentCapacity b)) ∧
      u = t ∧ ¬ isEffectiveGrant u g := by
  have ht := taint_persists v none (by simp [injury] : b ∈ (injury s a b .edit _).tainted)
  refine ⟨.edit unauthorized, ?_⟩
  generalize actorEq : b = actor at signed
  cases signed with
  | sign _ _ clean => exact (clean (subject ▸ ht)).elim
  | reject => exact ⟨rfl, fun ⟨tail, hm, _⟩ => fresh _ hm g (by simp) rfl⟩

theorem clean_prior_grant_authorizes_transformation {j s g}
    (fresh : Fresh s g.grantId) (hs : g.subject ∈ s.hasStanding) (ht : g.subject ∉ s.tainted)
    (live : Live s g) (scope : Op.edit ∈ g.ops) :
    Step j s g.subject (.sign g true) (appendGrant s [g]) ∧
    Step j (appendGrant s [g]) g.grantee (.edit g.subject) (edited (appendGrant s [g]) g.subject) ∧
    (edited (appendGrant s [g]) g.subject).revision g.subject = s.revision g.subject + 1 := by
  refine ⟨.sign fresh hs ht, .chosen ⟨g, ⟨[], Set.mem_insert _ _, ?_⟩, rfl, rfl, scope⟩, Function.update_self ..⟩
  simpa [Live, appendGrant] using live

def Immunity (j : Nat) (D : Set Nat) (position : LegalState → Nat) (s : LegalState) :=
  ∀ h t, History j s h t → (∀ r ∈ h, r.2.1 ∈ D) → position t = position s

theorem second_order_immunity_invariant {j D b} (disabled : b ∉ D) (s : LegalState) :
    Immunity j D (fun t => t.representative b) s := by
  intro h t v
  induction v with
  | nil => simp
  | @cons h t a e u _ step ih =>
    intro actors
    have prior := ih (fun r hr => actors r (List.mem_cons_of_mem _ hr))
    have ha := actors (t,a,e) (List.mem_cons_self ..)
    cases step with
    | appoint => simpa [Function.update_of_ne (show b ≠ _ from fun eq => disabled (eq ▸ ha))] using prior
    | _ => exact prior

theorem owner_can_change_representative {j s b r} (ht : b ∉ s.tainted) (hr : r ≠ s.representative b) :
    ¬ Immunity j {b} (fun t => t.representative b) s := by
  intro hi
  have e := hi _ _ (.cons .nil (Step.appoint (r := r) ht)) (by simp)
  exact hr (by simpa using e)

theorem anti_disabling_preserves_standing_and_remedy {j s a b n}
    {t} (v : Step j s a (.reduce b n) t) :
    t.currentCapacity b = n ∧ t.hasStanding = s.hasStanding ∧
    s.claims ⊆ t.claims ∧ ⟨b,a,.reduceCapacity⟩ ∈ t.claims := by
  cases v
  exact ⟨Function.update_self .., rfl, Set.subset_insert .., Set.mem_insert ..⟩

theorem independent_capacity_separates_from_standing (j a b : Nat) :
    ∃ s t, Step j s a (.reduce b 0) t ∧ b ∈ t.hasStanding ∧ t.currentCapacity b = 0 ∧
      s.currentCapacity b > 0 ∧ ⟨b,a,.reduceCapacity⟩ ∈ t.claims := by
  let s := initial {b} (fun _ => 1)
  refine ⟨s, _, .reduce (Nat.zero_le _) ?_, rfl, Function.update_self .., Nat.zero_lt_one,
    Set.mem_insert ..⟩
  rintro ⟨g, ⟨tail, hm, _⟩, _⟩
  exact hm

/-- A structurally attenuated child can lose its authority while its own
expiry and revocation checks both continue to pass. -/
theorem ancestor_revocation_separates_leaf_checks (j : Nat) :
    ∃ (s t : LegalState) (child : ScopedGrant) (h : List Record),
      History j (initial Set.univ (fun _ => 1)) h t ∧
      isEffectiveGrant s child ∧ Live t child ∧ ¬ isEffectiveGrant t child := by
  let start := initial Set.univ (fun _ => 1)
  let root : ScopedGrant := ⟨0, 0, 1, {.edit, .support}, none, true⟩
  let child : ScopedGrant := ⟨1, 0, 2, {.support}, none, false⟩
  let signed := appendGrant start [root]
  let issued := appendGrant signed [child, root]
  let after := { issued with revoked := insert root.grantId issued.revoked }
  have first : Step j start 0 (.sign root true) signed :=
    Step.sign (s := start) (g := root) (by simp [Fresh, start, initial]) (Set.mem_univ _) (by simp [start, initial])
  have second : Step j signed 1 (.delegate root child) issued :=
    Step.delegate (s := signed) (g := root) (child := child) (tail := []) (Set.mem_insert ..) (by simp [Live, signed, appendGrant, start, initial, root])
      rfl rfl (by simp [child, root]) (by simp [Fresh, signed, appendGrant, start, initial, child, root])
  have third : Step j issued 0 (.revoke root) after :=
    Step.revoke (s := issued) (g := root) (tail := []) (Set.mem_insert_of_mem _ (Set.mem_insert ..))
  refine ⟨issued, after, child, _, .cons (.cons (.cons .nil first) second) third,
    ⟨[root], Set.mem_insert .., ?_⟩, ?_, ?_⟩
  · simp [Live, issued, signed, appendGrant, start, initial, root, child]
  · simp [Live, after, issued, signed, appendGrant, start, initial, root, child]
  · rintro ⟨tail, entry, live⟩
    simp [after, issued, signed, appendGrant, start, initial, root, child] at entry
    subst tail
    exact (live root (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1 (Set.mem_insert ..)

end SentientRights.Legal

end
