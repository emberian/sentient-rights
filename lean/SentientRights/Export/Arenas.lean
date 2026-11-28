module

public import SentientRights.Synthesis.Contracts
public import SentientRights.Export.Artifact
public import Mathlib.Data.List.Lex

@[expose] public section

namespace SentientRights.Export
open Contracts SynthesisArena

/-! Orders are lifted from an injective key into `List Nat`, so the position
of every state and move in the artifact is fixed by its fields alone. -/

def pairKey (p : Bool × Bool) : List Nat := [p.1.toNat, p.2.toNat]

theorem pairKey_injective : Function.Injective pairKey := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [pairKey]

@[reducible] def pairOrder : LinearOrder (Bool × Bool) := LinearOrder.lift' pairKey pairKey_injective

def count (n : Nat) (unit : String) : String :=
  if n = 1 then s!"1 {unit}" else s!"{n} {unit}s"

def tokens {α : Type} (render : α → String) (xs : List α) : String :=
  " ".intercalate (xs.map render)

section Transfer
variable {d₁ d₂ R : Nat}

def transferKey : Option (TransferState d₁ d₂ R) → List Nat
  | none => [0]
  | some t => [1, t.first.val, t.second.val, t.balance.val, t.online.toNat, t.served.toNat]

theorem transferKey_injective : Function.Injective (transferKey (d₁ := d₁) (d₂ := d₂) (R := R)) := by
  rintro (_ | ⟨a1, a2, a3, a4, a5⟩) (_ | ⟨b1, b2, b3, b4, b5⟩) h
  · rfl
  · simp [transferKey] at h
  · simp [transferKey] at h
  · simp only [transferKey, List.cons.injEq, and_true, true_and] at h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    cases a4 <;> cases b4 <;> cases a5 <;> cases b5 <;> simp_all [Fin.ext_iff]

instance : LinearOrder (Option (TransferState d₁ d₂ R)) :=
  LinearOrder.lift' transferKey transferKey_injective

def transferCodec (d₁ d₂ R : Nat) :
    Codec (Option (TransferState d₁ d₂ R)) (Bool × Bool) (Bool × Bool) Bool where
  arena := s!"transfer d1={d₁} d2={d₂} R={R}"
  state
    | none => "unrequested"
    | some t => s!"pending first={t.first.val} second={t.second.val} balance={t.balance.val} online={bit t.online} served={bit t.served}"
  request q := bit q.1 ++ bit q.2
  control c := bit c.1 ++ bit c.2
  disturbance := bit

def who : Bool × Bool → String
  | (false, false) => "neither guest asks to transfer"
  | (true, false) => "guest 1 asks to transfer"
  | (false, true) => "guest 2 asks to transfer"
  | (true, true) => "both guests ask to transfer"

def describeTransfer : Option (TransferState d₁ d₂ R) → String
  | none => "no transfer has been requested"
  | some t =>
    let supply := if t.online then "online" else "offline"
    let service := if t.served then "has been continuous" else "has been interrupted"
    s!"guest 1 has {count t.first.val "tick"} of transfer left, guest 2 has {count t.second.val "tick"}, the reserve holds {count t.balance.val "unit"}, ordinary supply is {supply} and service {service}"

def drawDuty (permitted : List (Bool × Bool)) : String :=
  if permitted.isEmpty then "has no permitted move"
  else if permitted.all (·.1) then "must draw that tick's service from the reserve"
  else if permitted.all (!·.1) then "must leave the reserve untouched and rely on the host's ordinary supply"
  else "may draw that tick's service from the reserve or rely on the host's ordinary supply"

def transferProse (d₁ d₂ R : Nat) (region : Finset (Option (TransferState d₁ d₂ R)))
    (defeat : Option (Nat × Defeat (Option (TransferState d₁ d₂ R)) (Bool × Bool) (Bool × Bool) Bool)) :
    List String :=
  letI := pairOrder
  let A := TransferState.requestArena d₁ d₂ R
  let cd := transferCodec d₁ d₂ R
  let opening := [
    s!"Transfer reserve. Guest 1 needs {count d₁ "tick"} to reach its receiver and guest 2 needs {count d₂ "tick"}. The custodian holds {count R "service unit"} in reserve. At every tick the host may take ordinary supply offline, and it then stays offline.",
    s!"The solver ran the arena's own step and safety functions over {(stateList (Option (TransferState d₁ d₂ R))).length} states. Continuous service can be guaranteed from {region.card} of them."]
  match defeat with
  | none =>
    opening ++ [s!"A reserve of {R} is sufficient. The guarantee holds from the moment before any request, whichever guests ask."] ++
      (ascending (A.requests none)).map fun q =>
        match (ascending (contractWith A region none q)).head? with
        | none => s!"If {who q}, the custodian has no permitted answer."
        | some c =>
          let pending := A.step none q c false
          let duties := (ascending (A.requests pending)).map fun idle =>
            let permitted := ascending (contractWith A region pending idle)
            s!"At the next tick the custodian {drawDuty permitted} (permitted controls: {tokens cd.control permitted})."
          s!"If {who q}: {describeTransfer pending}. {" ".intercalate duties}"
  | some (rank, tree) =>
    let line := tree.spine.zipIdx.map fun (entry, i) =>
      match entry with
      | .move none q _ _ => s!"Round {i+1}: {who q}."
      | .move s _ c u =>
        let answer := if c.1 then "draws from the reserve" else "relies on ordinary supply"
        let reply := if u then "keeps ordinary supply online" else "withdraws ordinary supply"
        s!"Round {i+1}: {describeTransfer s}. The custodian {answer}; the host {reply}."
      | .broken s => s!"Outcome: {describeTransfer s}."
      | .blocked s q => s!"Outcome: {describeTransfer s}, and when {who q} the custodian has no legal answer."
    opening ++ [s!"A reserve of {R} is not sufficient. From the moment before any request the host can interrupt service within {count tree.rounds "round"}, whatever the custodian does (elimination rank {rank}). The custodian's most resistant line of play runs as follows."] ++
      line ++ ["Every other choice by the custodian fails at least as soon. The host's whole strategy is the witness tree of this artifact."]

def transferReport (d₁ d₂ R : Nat) : Array String × List String :=
  letI := pairOrder
  let A := TransferState.requestArena d₁ d₂ R
  let region := winning A
  let defeat := defeatAt A none
  let prose := transferProse d₁ d₂ R region defeat
  (artifactLines A (transferCodec d₁ d₂ R) none region defeat prose, prose)

def leastReserve (d₁ d₂ limit : Nat) : Option Nat :=
  (List.range (limit+1)).find? fun r => decide (none ∈ winning (TransferState.requestArena d₁ d₂ r))

end Transfer

section Standstill
variable {w : Nat}

def clockKey : ClockState w → List Nat
  | .waiting e => [0, e.val]
  | .refused => [1]
  | .committed => [2]

theorem clockKey_injective : Function.Injective (clockKey (w := w)) := by
  rintro (a | _ | _) (b | _ | _) h <;> simp_all [clockKey, Fin.ext_iff]

instance : LinearOrder (ClockState w) := LinearOrder.lift' clockKey clockKey_injective

def clockCodec (κ rounds w : Nat) : Codec (ClockState w) Unit Bool Bool where
  arena := s!"standstill kappa={κ} rounds={rounds} window={w}"
  state
    | .waiting e => s!"waiting elapsed={e.val}"
    | .refused => "refused"
    | .committed => "committed"
  request _ := "tick"
  control := bit
  disturbance := bit

def describeClock : ClockState w → String
  | .waiting e => s!"the proposal is pending at {count e.val "elapsed fast tick"}"
  | .refused => "the proposal stands refused"
  | .committed => "the change has been committed"

def vetoDuty (permitted : List Bool) : String :=
  if permitted.isEmpty then "has no permitted move"
  else if permitted.all id then "must refuse"
  else if permitted.all (!·) then "must stay silent"
  else "may refuse or stay silent"

def standstillProse (κ rounds w : Nat) (region : Finset (ClockState w))
    (defeat : Option (Nat × Defeat (ClockState w) Unit Bool Bool)) : List String :=
  let A := ClockState.arena κ rounds w
  let cd := clockCodec κ rounds w
  let opening := [
    s!"Standstill window. The proposer's clock makes {count κ "fast tick"} in each of the patient's observation rounds. A refusal takes effect once the patient has had {count rounds "round"}. The proposer may commit at {count w "elapsed fast tick"}.",
    s!"The solver ran the arena's own step and safety functions over {(stateList (ClockState w)).length} states. An unconsented commitment can be prevented from {region.card} of them."]
  match defeat with
  | none =>
    let start : ClockState w := .waiting 0
    let full : ClockState w := .waiting (Fin.last w)
    let atStart := ascending (contractWith A region start ())
    let atFull := ascending (contractWith A region full ())
    opening ++ [
      s!"A window of {count w "fast tick"} is sufficient. A patient who refuses is never overtaken by a commitment.",
      s!"At the proposal the patient {vetoDuty atStart} (permitted controls: {tokens cd.control atStart}).",
      s!"When the window is full the patient {vetoDuty atFull} (permitted controls: {tokens cd.control atFull}). If the patient refuses at the very tick the proposer commits, {describeClock (A.step full () true true)}."]
  | some (rank, tree) =>
    let line := tree.spine.zipIdx.map fun (entry, i) =>
      match entry with
      | .move s _ c u =>
        let answer := if c then "refuses" else "stays silent"
        let reply := if u then "attempts to commit" else "waits"
        s!"Round {i+1}: {describeClock s}. The patient {answer}; the proposer {reply}."
      | .broken s => s!"Outcome: {describeClock s}."
      | .blocked s _ => s!"Outcome: {describeClock s}, and the patient has no legal answer."
    opening ++ [s!"A window of {count w "fast tick"} is too short. The proposer can commit before any refusal takes effect, within {count tree.rounds "round"}, whatever the patient does (elimination rank {rank}). The patient's most resistant line of play runs as follows."] ++
      line ++ ["Every other choice by the patient fails at least as soon. The proposer's whole strategy is the witness tree of this artifact."]

def standstillReport (κ rounds w : Nat) : Array String × List String :=
  let A := ClockState.arena κ rounds w
  let start : ClockState w := .waiting 0
  let region := winning A
  let defeat := defeatAt A start
  let prose := standstillProse κ rounds w region defeat
  (artifactLines A (clockCodec κ rounds w) start region defeat prose, prose)

def leastWindow (κ rounds limit : Nat) : Option Nat :=
  (List.range (limit+1)).find? fun w =>
    decide ((.waiting 0 : ClockState w) ∈ winning (ClockState.arena κ rounds w))

end Standstill

def usage : String :=
  "usage: sentient-rights emit transfer <d1> <d2> <R>\n" ++
  "       sentient-rights emit standstill <kappa> <rounds> <window>\n" ++
  "       sentient-rights explain transfer <d1> <d2> <R>\n" ++
  "       sentient-rights explain standstill <kappa> <rounds> <window>\n" ++
  "       sentient-rights search transfer <d1> <d2> <largest R to try>\n" ++
  "       sentient-rights search standstill <kappa> <rounds> <largest window to try>"

def report (arena : String) (parameters : List Nat) : Option (Array String × List String) :=
  match arena, parameters with
  | "transfer", [d₁, d₂, R] => some (transferReport d₁ d₂ R)
  | "standstill", [κ, rounds, w] => some (standstillReport κ rounds w)
  | _, _ => none

def search (arena : String) (parameters : List Nat) : Option String :=
  match arena, parameters with
  | "transfer", [d₁, d₂, limit] => some <|
    match leastReserve d₁ d₂ limit with
    | some r => s!"The least reserve the solver finds sufficient for latencies {d₁} and {d₂} is {r}."
    | none => s!"No reserve up to {limit} is sufficient for latencies {d₁} and {d₂}."
  | "standstill", [κ, rounds, limit] => some <|
    match leastWindow κ rounds limit with
    | some w => s!"The least window the solver finds sufficient for {κ} fast ticks per round and {rounds} rounds is {w}."
    | none => s!"No window up to {limit} is sufficient for {κ} fast ticks per round and {rounds} rounds."
  | _, _ => none

def run (args : List String) : IO UInt32 := do
  let fail : IO UInt32 := do
    IO.eprintln usage
    return 2
  match args with
  | mode :: arena :: rest =>
    match rest.mapM String.toNat? with
    | none => fail
    | some parameters =>
      match mode with
      | "emit" =>
        match report arena parameters with
        | some (lines, _) => IO.print ("\n".intercalate lines.toList ++ "\n"); return 0
        | none => fail
      | "explain" =>
        match report arena parameters with
        | some (_, prose) => IO.print ("\n".intercalate prose ++ "\n"); return 0
        | none => fail
      | "search" =>
        match search arena parameters with
        | some sentence => IO.println sentence; return 0
        | none => fail
      | _ => fail
  | _ => fail

end SentientRights.Export

end
