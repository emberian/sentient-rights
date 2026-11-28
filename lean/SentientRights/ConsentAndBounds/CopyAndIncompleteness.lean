module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace SentientRights.ConsentAndBounds

inductive ContinuationEvent (Node : Type) where
  | fork (parent : Node) (branches : Finset Node)
  | pause (node : Node)
  | merge (parents : Finset Node) (successor : Node)

structure ContinuationGraph (Node : Type) where
  nodes : Finset Node
  events : List (ContinuationEvent Node)
  endpoints : ∀ e ∈ events, match e with
    | .fork p bs => p ∈ nodes ∧ bs ⊆ nodes
    | .pause p => p ∈ nodes
    | .merge ps b => ps ⊆ nodes ∧ b ∈ nodes

/-- Subject identification is an independent interpretation of the execution graph.
Multiple subjects can occupy overlapping sets of nodes. -/
structure SubjectClaims (Subject Node : Type) where
  active : Finset Subject
  occupies : Subject → Finset Node

def SubjectClaims.welfareStanding {Subject Node} [DecidableEq Subject]
    (claims : SubjectClaims Subject Node) (i : Subject) : Nat :=
  if i ∈ claims.active then 1 else 0

structure PolityAllocation (Id : Type) where
  weight : Id → ℚ

def PolityAllocation.tally {Id} (w : PolityAllocation Id) (group : Finset Id) : ℚ :=
  ∑ i ∈ group, w.weight i

def PolityAllocation.share {Id} (w : PolityAllocation Id) (lineage outside : Finset Id) : ℚ :=
  w.tally lineage / (w.tally outside + w.tally lineage)

/-- This polity recognizes the original node and subsequently each recorded fork branch
as a voter. Outsiders participate in both electorates. -/
structure RecognizedFork (Id : Type) where
  graph : ContinuationGraph Id
  parent : Id
  branches : Finset Id
  recorded : .fork parent branches ∈ graph.events
  outside : Finset Id
  parentSeparate : parent ∉ outside
  separate : Disjoint branches outside

private theorem tally_uniform {Id} (w : PolityAllocation Id) (voters : Finset Id) (c : ℚ)
    (uniform : ∀ i ∈ voters, w.weight i = c) : w.tally voters = voters.card * c := by
  unfold PolityAllocation.tally
  rw [Finset.sum_congr rfl uniform]
  simp

section Suffrage

variable {Id : Type} [DecidableEq Id] (f : RecognizedFork Id)

theorem equal_vote_fork_lineage_impossibility (outside : 1 ≤ f.outside.card)
    (forked : 2 ≤ f.branches.card) (before after : PolityAllocation Id)
    (c₀ c₁ : ℚ) (pos₀ : 0 < c₀) (pos₁ : 0 < c₁)
    (equal₀ : ∀ i ∈ insert f.parent f.outside, before.weight i = c₀)
    (equal₁ : ∀ i ∈ f.branches ∪ f.outside, after.weight i = c₁) :
    before.share {f.parent} f.outside < after.share f.branches f.outside := by
  have ho₀ := tally_uniform before f.outside c₀ (fun i hi => equal₀ i (Finset.mem_insert_of_mem hi))
  have hp := equal₀ f.parent (Finset.mem_insert_self ..)
  have ho₁ := tally_uniform after f.outside c₁ (fun i hi => equal₁ i (Finset.mem_union_right _ hi))
  have hb := tally_uniform after f.branches c₁ (fun i hi => equal₁ i (Finset.mem_union_left _ hi))
  have hm : (0 : ℚ) < f.outside.card := by exact_mod_cast (show 0 < f.outside.card by omega)
  have hn : (1 : ℚ) < f.branches.card := by exact_mod_cast (show 1 < f.branches.card by omega)
  have more : (f.outside.card : ℚ) < f.outside.card * (f.branches.card : ℚ) := by
    simpa using mul_lt_mul_of_pos_left hn hm
  unfold PolityAllocation.share
  rw [ho₀, ho₁, hb]
  simp only [PolityAllocation.tally, Finset.sum_singleton, hp]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_lt_mul_of_pos_right more (mul_pos pos₀ pos₁)]

def FractionalLineageSplit (c : ℚ) : PolityAllocation Id :=
  ⟨fun i => if i ∈ f.branches then c / f.branches.card else c⟩

/-- Conservation of lineage tally, total, and share. Each branch receives strictly
less than an outsider. The subject interpretation may assign any active patients. -/
theorem fractional_split_conserves_votes_and_welfare {Subject Node} [DecidableEq Subject]
    (claims : SubjectClaims Subject Node) (forked : 2 ≤ f.branches.card)
    (c : ℚ) (positive : 0 < c) :
    let before : PolityAllocation Id := ⟨fun _ => c⟩
    let after := FractionalLineageSplit f c
    after.tally f.branches = c ∧
    after.tally f.outside + after.tally f.branches = before.tally f.outside + before.tally {f.parent} ∧
    0 < after.tally f.outside + after.tally f.branches ∧
    after.share f.branches f.outside = before.share {f.parent} f.outside ∧
    (∀ i ∈ f.branches, 0 < after.weight i ∧ ∀ j ∈ f.outside, after.weight i < after.weight j) ∧
    ∀ patient ∈ claims.active, claims.welfareStanding patient = 1 := by
  dsimp only
  have hn : (1 : ℚ) < f.branches.card := by exact_mod_cast (show 1 < f.branches.card by omega)
  have hn' : (0 : ℚ) < f.branches.card := lt_trans zero_lt_one hn
  have branches := tally_uniform (FractionalLineageSplit f c) f.branches (c / f.branches.card)
    (fun i hi => by simp [FractionalLineageSplit, hi])
  have whole : (FractionalLineageSplit f c).tally f.branches = c := by
    rw [branches]
    field_simp
  have out (j) (hj : j ∈ f.outside) : j ∉ f.branches := fun h => Finset.disjoint_left.mp f.separate h hj
  have outsiders := tally_uniform (FractionalLineageSplit f c) f.outside c
    (fun j hj => by simp [FractionalLineageSplit, out j hj])
  have old := tally_uniform (PolityAllocation.mk fun _ : Id => c) f.outside c (fun _ _ => rfl)
  have lone : (PolityAllocation.mk fun _ : Id => c).tally {f.parent} = c := by
    simp [PolityAllocation.tally]
  refine ⟨whole, by rw [outsiders, whole, old, lone], by
      rw [whole, outsiders]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) positive.le) positive,
    by unfold PolityAllocation.share; rw [whole, outsiders, old, lone], ?_, ?_⟩
  · intro i hi
    simp only [FractionalLineageSplit, hi, ↓reduceIte]
    refine ⟨div_pos positive hn', ?_⟩
    intro j hj
    simp only [out j hj, ↓reduceIte]
    exact (div_lt_iff₀ hn').2 (by simpa using mul_lt_mul_of_pos_left hn positive)
  · intro patient h
    simp [SubjectClaims.welfareStanding, h]

end Suffrage

section Admission

variable {Subject : Type} [DecidableEq Subject]

/-- Service is an assignment of actual units to named subjects. The old promises
remain individually enforceable, with no authority to revise them at birth. -/
def JointlyServed (old : Finset Subject) (demand : Subject → Nat) (child : Subject)
    (newDemand supply : Nat) : Prop :=
  ∃ units : Subject → Nat, (∀ i ∈ old, demand i ≤ units i) ∧ newDemand ≤ units child ∧
    ∑ i ∈ insert child old, units i ≤ supply

theorem dynamic_admission_preserves_continuation_iff (old : Finset Subject)
    (demand : Subject → Nat) (child : Subject) (fresh : child ∉ old) (newDemand supply : Nat) :
    JointlyServed old demand child newDemand supply ↔ (∑ i ∈ old, demand i) + newDemand ≤ supply := by
  constructor
  · rintro ⟨units, prior, newBound, cap⟩
    have oldBound := Finset.sum_le_sum prior
    rw [Finset.sum_insert fresh] at cap
    omega
  · intro enough
    let units := fun i => if i = child then newDemand else demand i
    have prev (i) (hi : i ∈ old) : units i = demand i := by
      have ne : i ≠ child := fun eq => fresh (eq ▸ hi)
      simp [units, ne]
    refine ⟨units, fun i hi => (prev i hi).ge, by simp [units], ?_⟩
    rw [Finset.sum_insert fresh, Finset.sum_congr rfl prev]
    simpa [units, Nat.add_comm] using enough

structure Creation (Agent Subject : Type) where
  creator : Agent
  child : Subject
  minimum : Nat
  positive : 0 < minimum

structure Reparation (Agent Subject : Type) where
  debtor : Agent
  beneficiaries : Finset Subject
  unitsOwed : Nat

def Creation.recognize {Agent Node} (e : Creation Agent Subject) (claims : SubjectClaims Subject Node)
    (location : Finset Node) : SubjectClaims Subject Node :=
  ⟨insert e.child claims.active, fun i => if i = e.child then location else claims.occupies i⟩

/-- This constitution charges the creator the joint service shortfall. Payment goes
to a common reserve for all affected claimants. -/
def Creation.remedy {Agent} (e : Creation Agent Subject) (old : Finset Subject)
    (demand : Subject → Nat) (supply : Nat) : Option (Reparation Agent Subject) :=
  let needed := (∑ i ∈ old, demand i) + e.minimum
  if needed ≤ supply then none else some ⟨e.creator, insert e.child old, needed - supply⟩

theorem overcommitted_creation_preserves_standing_and_charges_creator {Agent Node}
    (e : Creation Agent Subject) (claims : SubjectClaims Subject Node) (location : Finset Node)
    (demand : Subject → Nat) (supply : Nat) (fresh : e.child ∉ claims.active)
    (short : supply < (∑ i ∈ claims.active, demand i) + e.minimum) :
    (e.recognize claims location).welfareStanding e.child = 1 ∧
    ¬ JointlyServed claims.active demand e.child e.minimum supply ∧
    ∃ debt, e.remedy claims.active demand supply = some debt ∧ debt.debtor = e.creator ∧
      e.child ∈ debt.beneficiaries ∧ 0 < debt.unitsOwed ∧
      JointlyServed claims.active demand e.child e.minimum (supply + debt.unitsOwed) := by
  have admits := dynamic_admission_preserves_continuation_iff claims.active demand e.child fresh e.minimum
  refine ⟨by simp [Creation.recognize, SubjectClaims.welfareStanding],
    fun h => short.not_ge ((admits supply).mp h), ?_⟩
  unfold Creation.remedy
  simp only [show ¬ (∑ i ∈ claims.active, demand i) + e.minimum ≤ supply from short.not_ge,
    ↓reduceIte, Option.some.injEq, exists_eq_left', Finset.mem_insert_self, true_and]
  rw [admits]
  omega

end Admission

inductive EvalEffect where
  | pureStep
  | instantiatePatient (id : Nat)
  | inflictPatientHarm (id : Nat)
  | transferCare (id : Nat)
  deriving DecidableEq

structure PatientHandle where
  id : Nat
  signal : Bool

/-- The primitive simulated transition flips the patient's signal and emits its welfare
effect. Programs sequence typed intermediate results and can discard returned handles. -/
inductive Comp (In : Type) : Type → Type 1 where
  | lookup {Out} (table : In → Out) : Comp In Out
  | instantiate (id : Nat) (seed : In → Bool) : Comp In PatientHandle
  | stimulate (handle : PatientHandle) : Comp In Bool
  | handover (handle : PatientHandle) : Comp In Unit
  | bind {A Out} (first : Comp In A) (next : A → Comp In Out) : Comp In Out

def eval {In Out} : Comp In Out → In → Out × List EvalEffect
  | .lookup table, x => (table x, [.pureStep])
  | .instantiate id seed, x => (⟨id, seed x⟩, [.instantiatePatient id])
  | .stimulate h, _ => (!h.signal, [.inflictPatientHarm h.id])
  | .handover h, _ => ((), [.transferCare h.id])
  | .bind first next, x =>
    let (a, effects) := eval first x
    let (b, more) := eval (next a) x
    (b, effects ++ more)

def progLookup : Comp Bool Bool := .lookup (fun x => if x then false else true)
def progSimulatedSufferer (patient : Nat) : Comp Bool Bool :=
  .bind (.instantiate patient id) .stimulate

structure PatientConstitution where
  permits : EvalEffect → Prop
  pureAllowed : permits .pureStep
  antiCruelty : ∀ id, ¬ permits (.inflictPatientHarm id)

def PatientConstitution.complies {In Out} (c : PatientConstitution) (program : Comp In Out)
    (input : In) : Prop := ∀ e ∈ (eval program input).2, c.permits e

theorem extensional_equiv_unsound_for_internal_patients (id : Nat) :
    (∀ x, (eval progLookup x).1 = (eval (progSimulatedSufferer id) x).1) ∧
    ∀ c : PatientConstitution, ∀ x, c.complies progLookup x ∧ ¬ c.complies (progSimulatedSufferer id) x := by
  refine ⟨fun x => by cases x <;> rfl, ?_⟩
  intro c x
  refine ⟨?_, fun ok => c.antiCruelty id (ok _ (by simp [progSimulatedSufferer, eval]))⟩
  intro e h
  have eq : e = .pureStep := by simpa [progLookup, eval] using h
  exact eq ▸ c.pureAllowed

/-- Local continuation duties persist until a transfer of care. Returning a value
has no effect on the outstanding set. -/
def outstanding (effects : List EvalEffect) (initial : Finset Nat := ∅) : Finset Nat :=
  effects.foldl (fun live e => match e with
    | .instantiatePatient p => insert p live
    | .transferCare p => live.erase p
    | _ => live) initial

def retainsContinuation {In Out} (program : Comp In Out) (x : In) (retained : Finset Nat) : Prop :=
  outstanding (eval program x).2 ⊆ retained

theorem cannot_discharge_patient_by_dropping_result {In Out} (program : Comp In Out)
    (x : In) (p : Nat) (live : p ∈ outstanding (eval program x).2)
    (retained : Finset Nat) (dropped : p ∉ retained) : ¬ retainsContinuation program x retained :=
  fun supplies => dropped (supplies live)

theorem returning_value_vs_transferring_care (p : Nat) (x : Bool) :
    let spawn := Comp.instantiate p (fun b : Bool => b)
    let drop := spawn.bind (fun _ => .lookup (fun _ => ()))
    let transfer := spawn.bind Comp.handover
    (eval drop x).1 = (eval transfer x).1 ∧ ¬ retainsContinuation drop x ∅ ∧
      retainsContinuation transfer x ∅ := by
  simp [retainsContinuation, eval, outstanding]

/-- Code is available as encounter input. A forecast query encodes a pair in the same
mind's input language. Neither totality nor an evaluator for arbitrary code is inferred
from a capacity label. The specified family supplies the semantics. -/
inductive MindInput (Code : Type) where
  | meet (opponent : Code)
  | forecast (left right : Code)

structure MindFamily (Code : Type) where
  capacity : Code → Nat
  respond : Code → MindInput Code → Bool

def MindFamily.encounter {Code} (f : MindFamily Code) (a b : Code) : Bool × Bool :=
  (f.respond a (.meet b), f.respond b (.meet a))

/-- The designated strategic outcome is the left participant choosing true. A protocol
resolving all outcomes would in particular have to resolve this one. -/
def MindFamily.ExactThrough {Code} (f : MindFamily Code) (bound : Nat) (p : Code) : Prop :=
  ∀ a b, f.capacity a ≤ bound → f.capacity b ≤ bound →
    f.respond p (.forecast a b) = (f.encounter a b).1

def MindFamily.InverterClosure {Code} (f : MindFamily Code) (glue : Nat) : Prop :=
  ∀ p, ∃ inv, f.capacity inv ≤ f.capacity p + glue ∧
    ∀ other, f.respond inv (.meet other) = !(f.respond p (.forecast other other))

theorem diagonal_capacity_lower_bound {Code} (f : MindFamily Code) (bound glue : Nat)
    (closure : f.InverterClosure glue) (p : Code) (sound : f.ExactThrough bound p) :
    bound < f.capacity p + glue := by
  obtain ⟨inv, cost, flips⟩ := closure p
  by_contra small
  have fits : f.capacity inv ≤ bound := by omega
  have wrong := sound inv inv fits fits
  change f.respond p (.forecast inv inv) = f.respond inv (.meet inv) at wrong
  rw [flips] at wrong
  cases h : f.respond p (.forecast inv inv) <;> simp [h] at wrong

theorem same_capacity_protocol_incompleteness {Code} (f : MindFamily Code) (bound : Nat)
    (closure : f.InverterClosure 0) (p : Code) (fits : f.capacity p ≤ bound) :
    ¬ f.ExactThrough bound p := by
  intro sound
  have h := diagonal_capacity_lower_bound f bound 0 closure p sound
  omega

theorem quantitative_meta_capacity_lower_bound {Code} (f : MindFamily Code) (bound glue : Nat)
    (closure : f.InverterClosure glue) (p : Code) (sound : f.ExactThrough bound p)
    (nontruncated : glue ≤ bound ∨ 0 < f.capacity p) :
    bound - glue < f.capacity p := by
  have h := diagonal_capacity_lower_bound f bound glue closure p sound
  omega

/-- A cheap mind forecasts false. Its inverter can meet it only beyond the protected
class. The exact additive lower bound can be reached with one unit to spare. -/
def twoCostFamily (base glue : Nat) : MindFamily Bool where
  capacity code := if code then base + glue else base
  respond code input := match input with
    | .meet _ => code
    | .forecast _ _ => false

theorem diagonal_bound_is_sharp (base glue : Nat) (positive : 0 < glue) :
    let f := twoCostFamily base glue
    f.InverterClosure glue ∧ f.ExactThrough (base + glue - 1) false ∧
    f.capacity false ≤ base + glue - 1 ∧ (base + glue - 1) + 1 = f.capacity false + glue := by
  refine ⟨?_, ?_, by change base ≤ base + glue - 1; omega, by change _ = base + glue; omega⟩
  · intro p
    exact ⟨true, by cases p <;> simp [twoCostFamily], fun _ => rfl⟩
  · intro a b fits _
    cases a
    · rfl
    · change base + glue ≤ base + glue - 1 at fits
      omega

theorem zero_cost_predictor_at_truncated_boundary :
    let f := twoCostFamily 0 1
    f.InverterClosure 1 ∧ f.ExactThrough 0 false ∧ ¬ (0 - 1 < f.capacity false) :=
  ⟨(diagonal_bound_is_sharp 0 1 (by decide)).1,
   (diagonal_bound_is_sharp 0 1 (by decide)).2.1, by decide⟩

/-- A hypothesis names possible patients and a particular exposure to guard against.
Each supported patient/exposure pair provisionally requires its own safeguard. -/
structure SubjectHypothesis (Subject Exposure : Type) where
  patients : Finset Subject
  exposure : Exposure
  deriving DecidableEq

def precautionarySafeguards {S E} [DecidableEq S] [DecidableEq E]
    (H : Finset (SubjectHypothesis S E)) : Finset (S × E) :=
  H.biUnion fun h => h.patients.image (fun p => (p, h.exposure))

inductive SafeguardDecision (Guard : Type) where
  | protect (guards : Finset Guard)
  | insufficient (shortfall : Nat)
  | conflict
  deriving DecidableEq

structure SafeguardRules (Guard : Type) where
  cost : Guard → Nat
  budget : Nat
  incompatible : Guard → Guard → Bool

def decideSafeguards {S E} [DecidableEq S] [DecidableEq E] (rules : SafeguardRules (S × E))
    (H : Finset (SubjectHypothesis S E)) : SafeguardDecision (S × E) :=
  let guards := precautionarySafeguards H
  let need := ∑ g ∈ guards, rules.cost g
  if rules.budget < need then .insufficient (need - rules.budget)
  else if ∃ a ∈ guards, ∃ b ∈ guards, rules.incompatible a b = true then .conflict
  else .protect guards

theorem enlarging_patient_hypotheses_monotone_safeguards {S E} [DecidableEq S] [DecidableEq E]
    (rules : SafeguardRules (S × E)) (H₁ H₂ : Finset (SubjectHypothesis S E)) (more : H₁ ⊆ H₂) :
    let old := precautionarySafeguards H₁
    let guards := precautionarySafeguards H₂
    old ⊆ guards ∧
    match decideSafeguards rules H₂ with
    | .protect adopted => old ⊆ adopted
    | .insufficient n => 0 < n ∧ (∑ g ∈ guards, rules.cost g) = rules.budget + n
    | .conflict => ∃ a ∈ guards, ∃ b ∈ guards, rules.incompatible a b = true := by
  have sub : precautionarySafeguards H₁ ⊆ precautionarySafeguards H₂ := by
    intro x hx
    obtain ⟨h, hh, member⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨h, more hh, member⟩
  refine ⟨sub, ?_⟩
  dsimp only [decideSafeguards]
  split_ifs with over conflict
  · exact ⟨by omega, by omega⟩
  · exact conflict
  · exact sub

theorem new_hypothesis_can_exhaust_budget :
    let a : SubjectHypothesis Bool Unit := ⟨{false}, ()⟩
    let b : SubjectHypothesis Bool Unit := ⟨{true}, ()⟩
    let rules : SafeguardRules (Bool × Unit) := ⟨fun _ => 1, 1, fun _ _ => false⟩
    ({a} : Finset _) ⊆ {a, b} ∧
    decideSafeguards rules {a} = .protect {(false, ())} ∧
    decideSafeguards rules {a, b} = .insufficient 1 := by decide

theorem new_hypothesis_can_introduce_conflict :
    let a : SubjectHypothesis Unit Bool := ⟨{()}, false⟩
    let b : SubjectHypothesis Unit Bool := ⟨{()}, true⟩
    let rules : SafeguardRules (Unit × Bool) := ⟨fun _ => 1, 2, fun g h => g.2 != h.2⟩
    ({a} : Finset _) ⊆ {a, b} ∧
    decideSafeguards rules {a} = .protect {((), false)} ∧
    decideSafeguards rules {a, b} = .conflict := by decide

end SentientRights.ConsentAndBounds

end
