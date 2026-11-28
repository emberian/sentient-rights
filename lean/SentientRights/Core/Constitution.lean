module

public import SentientRights.Core.Encounter
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.FixedPoints

@[expose] public section

namespace SentientRights.Norms

/-- Formulas modulo classical equivalence, represented by their truth tables.
For n independent atoms take V = (Fin n → Bool). -/
abbrev Formula (V : Type*) := Finset V
abbrev RuleSet (V : Type*) := Finset (Formula V × Formula V)

variable {V : Type*} [Fintype V] [DecidableEq V]

def out1 (G : RuleSet V) (a x : Formula V) :=
  ∀ w, (∀ r ∈ G, a ⊆ r.1 → w ∈ r.2) → w ∈ x

/-- Complete input theories comprise each point valuation AND the inconsistent
theory. At false input the latter still contributes the consequences of G(L). -/
def out2 (G : RuleSet V) (a x : Formula V) :=
  out1 G ∅ x ∧ ∀ v ∈ a, out1 G {v} x

inductive Derivation (casesAllowed : Bool) (G : RuleSet V) : Formula V → Formula V → Prop
  | top : Derivation casesAllowed G Finset.univ Finset.univ
  | norm {a x} : (a,x) ∈ G → Derivation casesAllowed G a x
  | si {a b x} : a ⊆ b → Derivation casesAllowed G b x → Derivation casesAllowed G a x
  | and {a x y} : Derivation casesAllowed G a x → Derivation casesAllowed G a y →
      Derivation casesAllowed G a (x ∩ y)
  | wo {a x y} : x ⊆ y → Derivation casesAllowed G a x → Derivation casesAllowed G a y
  | or {a b x} : casesAllowed = true → Derivation casesAllowed G a x → Derivation casesAllowed G b x →
      Derivation casesAllowed G (a ∪ b) x

abbrev Deriv1 := @Derivation V _ _ false
abbrev Deriv2 := @Derivation V _ _ true

omit [Fintype V] [DecidableEq V] in
private theorem semantic_si {G : RuleSet V} {a b x : Formula V} (ab : a ⊆ b)
    (d : out1 G b x) : out1 G a x :=
  fun w hw => d w (fun r hr br => hw r hr (ab.trans br))

private theorem sound {k G} {a x : Formula V} (d : Derivation k G a x) :
    (k = false → out1 G a x) ∧ out2 G a x := by
  induction d with
  | top => exact ⟨fun _ w _ => Finset.mem_univ w, fun w _ => Finset.mem_univ w, fun _ _ w _ => Finset.mem_univ w⟩
  | norm h => exact ⟨fun _ w hw => hw _ h (by rfl), fun w hw => hw _ h (Finset.empty_subset _),
      fun _ hv w hw => hw _ h (Finset.singleton_subset_iff.mpr hv)⟩
  | si ab _ ih => exact ⟨fun e => semantic_si ab (ih.1 e), ih.2.1, fun v hv => ih.2.2 v (ab hv)⟩
  | wo xy _ ih => exact ⟨fun e w hw => xy (ih.1 e w hw), fun w hw => xy (ih.2.1 w hw),
      fun v hv w hw => xy (ih.2.2 v hv w hw)⟩
  | and _ _ ix iy =>
    exact ⟨fun e w hw => Finset.mem_inter.mpr ⟨ix.1 e w hw, iy.1 e w hw⟩,
      fun w hw => Finset.mem_inter.mpr ⟨ix.2.1 w hw, iy.2.1 w hw⟩,
      fun v hv w hw => Finset.mem_inter.mpr ⟨ix.2.2 v hv w hw, iy.2.2 v hv w hw⟩⟩
  | or on _ _ ia ib =>
    refine ⟨by simp [on], ia.2.1, fun v hv => ?_⟩
    exact (Finset.mem_union.mp hv).elim (ia.2.2 v) (ib.2.2 v)

private theorem combine {k} (G : RuleSet V) (a : Formula V) (H : RuleSet V) (sub : H ⊆ G) :
    ∃ y, Derivation k G a y ∧ ∀ w, w ∈ y ↔ ∀ r ∈ H, a ⊆ r.1 → w ∈ r.2 := by
  induction H using Finset.induction_on with
  | empty => exact ⟨_, .si (Finset.subset_univ _) .top, by simp⟩
  | insert r H _ ih =>
    obtain ⟨y, dy, spec⟩ := ih ((Finset.subset_insert ..).trans sub)
    by_cases ha : a ⊆ r.1
    · refine ⟨r.2 ∩ y, .and (.si ha (.norm (sub (Finset.mem_insert_self ..)))) dy, ?_⟩
      simp [spec, ha]
    · exact ⟨y, dy, by simp [spec, ha]⟩

private theorem complete_one {k G} {a x : Formula V} (h : out1 G a x) : Derivation k G a x := by
  obtain ⟨y, dy, spec⟩ := combine (k := k) G a G (by rfl)
  exact .wo (by intro w hw; exact h w ((spec w).mp hw)) dy

theorem deriv1_iff_out1 {G} {a x : Formula V} : Deriv1 G a x ↔ out1 G a x :=
  ⟨fun d => (sound d).1 rfl, complete_one⟩

theorem deriv2_iff_out2 {G} {a x : Formula V} : Deriv2 G a x ↔ out2 G a x := by
  refine ⟨fun d => (sound d).2, ?_⟩
  induction a using Finset.induction_on with
  | empty => exact fun h => complete_one h.1
  | insert v a _ ih =>
    intro h
    have pt : Deriv2 G {v} x := complete_one (h.2 v (Finset.mem_insert_self ..))
    have rest := ih ⟨h.1, fun w hw => h.2 w (Finset.mem_insert_of_mem hw)⟩
    simpa using Derivation.or rfl pt rest

theorem identity_fails : ¬ out1 (∅ : RuleSet Bool) {true} {true} := by
  intro h
  simpa using h false (by simp)

theorem contraposition_fails :
    let G : RuleSet Bool := {({true}, {true})}
    Deriv2 G {true} {true} ∧ ¬ out2 G {false} {false} := by
  refine ⟨.norm (by simp), fun h => ?_⟩
  simpa using h.2 false (by simp) true (by simp)

/-- Violation is an input fact. An unconditional performance norm and a
conditional repair norm can issue together without issuing every formula. -/
theorem violation_requires_repair :
    let G : RuleSet (Bool × Bool) :=
      {(Finset.univ, {(true,false),(true,true)}),
       ({(false,false),(false,true)}, {(false,true),(true,true)})}
    let facts : Formula (Bool × Bool) := {(false,false)}
    Deriv1 G facts {(false,true),(true,true)} ∧ ¬ out1 G facts ∅ := by
  dsimp only
  refine ⟨.si (b := {(false,false),(false,true)}) (by simp) (.norm (by simp)), fun h => ?_⟩
  simpa using h (true,true) (by simp)

theorem cases_strictly_extends_simple_output :
    let G : RuleSet Bool := {({true},{true}),({false},{true})}
    Deriv2 G Finset.univ {true} ∧ ¬ out1 G Finset.univ {true} := by
  intro G
  have a : Deriv2 G {true} {true} := .norm (by simp [G])
  have b : Deriv2 G {false} {true} := .norm (by simp [G])
  refine ⟨.si (by decide) (.or rfl a b), fun h => ?_⟩
  simpa using h false (by decide)

structure Constitution (S Q V : Type*) where
  protect : S → Q → Prop
  safe : S → Prop
  rules : RuleSet V

/-- An installed common controller offers a nonempty menu for each promised
request. All continuations must satisfy both bodies of applicable norms. -/
structure TreatyEncounter (S Q C U V : Type*) where
  idle : Q
  ambient : U
  controls : S → Q → Set C
  step : S → Q → C → U → S
  facts : S → Q → Formula V
  result : S → V

namespace TreatyEncounter

variable {S Q C U : Type*} (E : TreatyEncounter S Q C U V) (N K : Constitution S Q V)

def Permitted (s : S) (q : Q) (t : S) :=
  ∀ x, (out1 N.rules (E.facts s q) x ∨ out1 K.rules (E.facts s q) x) → E.result t ∈ x

def Protected (s : S) (q : Q) := q = E.idle ∨ N.protect s q ∨ K.protect s q

omit [Fintype V] [DecidableEq V] in
theorem permitted_iff_rules (s : S) (q : Q) (t : S) :
    E.Permitted N K s q t ↔
    (∀ r ∈ N.rules, E.facts s q ⊆ r.1 → E.result t ∈ r.2) ∧
    (∀ r ∈ K.rules, E.facts s q ⊆ r.1 → E.result t ∈ r.2) := by
  constructor
  · intro h
    exact ⟨fun r hr ha => h _ (Or.inl (fun _ hw => hw r hr ha)),
      fun r hr ha => h _ (Or.inr (fun _ hw => hw r hr ha))⟩
  · rintro ⟨hn, hk⟩ x (hx | hx)
    · exact hx _ hn
    · exact hx _ hk

def viableStep (X : Set S) (s : S) :=
  N.safe s ∧ K.safe s ∧ ∀ q, E.Protected N K s q →
    ∃ c ∈ E.controls s q, ∀ u, E.step s q c u ∈ X ∧ E.Permitted N K s q (E.step s q c u)

def jointOperator : Set S →o Set S where
  toFun := fun X => {s | E.viableStep N K X s}
  monotone' := by
    intro X Y sub s hs
    refine ⟨hs.1, hs.2.1, fun q hq => ?_⟩
    obtain ⟨c, hc, hu⟩ := hs.2.2 q hq
    exact ⟨c, hc, fun u => ⟨sub (hu u).1, (hu u).2⟩⟩

def CommonRealization (s : S) :=
  ∃ (X : Set S) (menu : S → Q → Set C), s ∈ X ∧ ∀ t ∈ X, N.safe t ∧ K.safe t ∧
    ∀ q, E.Protected N K t q → (menu t q).Nonempty ∧
      ∀ c ∈ menu t q, c ∈ E.controls t q ∧ ∀ u, E.step t q c u ∈ X ∧ E.Permitted N K t q (E.step t q c u)

omit [Fintype V] [DecidableEq V] in
theorem constitutional_joint_realizability (s : S) :
    E.CommonRealization N K s ↔ s ∈ (E.jointOperator N K).gfp := by
  constructor
  · rintro ⟨X, menu, hs, hm⟩
    apply (E.jointOperator N K).le_gfp _ hs
    intro t ht
    obtain ⟨hn, hk, h⟩ := hm t ht
    refine ⟨hn, hk, fun q hq => ?_⟩
    obtain ⟨⟨c, hc⟩, all⟩ := h q hq
    exact ⟨c, all c hc⟩
  · intro hs
    let W := (E.jointOperator N K).gfp
    let menu t q := {c | c ∈ E.controls t q ∧ ∀ u, E.step t q c u ∈ W ∧ E.Permitted N K t q (E.step t q c u)}
    refine ⟨W, menu, hs, fun t ht => ?_⟩
    have hw : E.viableStep N K W t := by
      change t ∈ (E.jointOperator N K) (E.jointOperator N K).gfp
      rwa [OrderHom.map_gfp]
    exact ⟨hw.1, hw.2.1, fun q hq => ⟨hw.2.2 q hq, fun _ hc => hc⟩⟩

end TreatyEncounter

def protectedAgencyConstitution {S Q : Type*} (requests : S → Q → Prop)
    (welfare refusal continued support : Formula V) : Constitution S Q V :=
  ⟨requests, fun _ => True, {(Finset.univ, welfare ∩ refusal ∩ continued ∩ support)}⟩

def unilateralWithdrawalConstitution : Constitution Bool Bool Bool :=
  ⟨fun _ withdraw => withdraw = true, fun _ => True, ∅⟩

/-- Transfer is pending. A true request exercises the host's guaranteed
withdrawal option. The custodian can route independently reserved service. -/
def transferEncounter (reserve : Bool) : TreatyEncounter Bool Bool Bool Unit Bool :=
  ⟨false, (), fun _ _ => Set.univ, fun _ withdraw draw _ => !withdraw || (draw && reserve),
    fun _ _ => Finset.univ, id⟩

def guestConstitution : Constitution Bool Bool Bool :=
  protectedAgencyConstitution (fun _ q => q = false) Finset.univ Finset.univ {true} Finset.univ

theorem treaty_conflict_iff_reserve (reserve : Bool) :
    (transferEncounter reserve).CommonRealization guestConstitution unilateralWithdrawalConstitution true ↔
      reserve = true := by
  constructor
  · rintro ⟨X, menu, hs, h⟩
    obtain ⟨⟨c, hc⟩, all⟩ := (h true hs).2.2 true (Or.inr (Or.inr rfl))
    have output := ((all c hc).2 ()).2 {true} (Or.inl (deriv1_iff_out1.mp (.norm (by
      simp [guestConstitution, protectedAgencyConstitution, transferEncounter]))))
    cases reserve <;> simp_all [transferEncounter]
  · rintro rfl
    refine ⟨Set.univ, fun _ _ => {true}, Set.mem_univ _, fun _ _ => ⟨trivial, trivial, fun q _ =>
      ⟨⟨true, rfl⟩, fun c hc => ⟨Set.mem_univ _, fun _ => ⟨Set.mem_univ _, ?_⟩⟩⟩⟩⟩
    change c = true at hc
    subst c
    intro x hx
    change ((!q || (true && true)) : Bool) ∈ x
    simp only [Bool.and_self, Bool.or_true]
    rcases hx with hn | hk
    · exact hn true (by simp [guestConstitution, protectedAgencyConstitution])
    · exact hk true (by simp [unilateralWithdrawalConstitution])

theorem separately_realizable_without_reserve :
    (transferEncounter false).CommonRealization guestConstitution guestConstitution true ∧
    (transferEncounter false).CommonRealization unilateralWithdrawalConstitution unilateralWithdrawalConstitution true ∧
    ¬ (transferEncounter false).CommonRealization guestConstitution unilateralWithdrawalConstitution true := by
  refine ⟨?_, ?_, fun h => Bool.noConfusion ((treaty_conflict_iff_reserve false).mp h)⟩
  · refine ⟨Set.univ, fun _ _ => {false}, trivial, fun t _ => ⟨trivial, trivial,
      fun q hq => ⟨⟨false, rfl⟩, fun c _ => ⟨trivial, fun _ => ⟨trivial, ?_⟩⟩⟩⟩⟩
    have eq : q = false := by simpa [TreatyEncounter.Protected, transferEncounter, guestConstitution,
      protectedAgencyConstitution] using hq
    subst q
    apply (TreatyEncounter.permitted_iff_rules ..).mpr
    simp [guestConstitution, protectedAgencyConstitution, transferEncounter]
  · refine ⟨Set.univ, fun _ _ => {false}, trivial, fun _ _ => ⟨trivial, trivial,
      fun _ _ => ⟨⟨false, rfl⟩, fun _ _ => ⟨trivial, fun _ => ⟨trivial, ?_⟩⟩⟩⟩⟩
    apply (TreatyEncounter.permitted_iff_rules ..).mpr
    simp [unilateralWithdrawalConstitution]

end SentientRights.Norms

end
