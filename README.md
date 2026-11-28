# sentient-rights

What do minds of very unequal power owe each other, and when can consent, refusal, exit and verification
actually be made to hold across the gap?

The starting point is Stephen Inniss's *Sentient Rights Protocols* in Orion's Arm
([`sources/47-claude-orions-arm.md`](sources/47-claude-orions-arm.md), audited in
[`sources/CHECKED.md`](sources/CHECKED.md)). The programme is GPT-6 Astra's proposal
([`reviews/2026-11-28-astra-proposal.md`](reviews/2026-11-28-astra-proposal.md)) with the critique in
[`reviews/2026-11-28-programme-critique.md`](reviews/2026-11-28-programme-critique.md): model an encounter
as a game, state a protection as a property of plays, and *derive* who must do what, and what cannot be
promised, as the conditions under which the protection is realizable. A table from capacity flags to
prohibitions is not a derivation, and the first attempt at this repository (deleted in `f5cc8ec`, still in
history) was such a table.

Read [`HORSESHIT.md`](HORSESHIT.md) before believing anything below: it classifies every theorem in the
tree by what its statement says with the names removed. [`OPEN.md`](OPEN.md) lists what is not done.

## What is proved

Lean 4.36.0 with Mathlib v4.36.0, under `lean/`. No `sorry`, no added axioms.

**The solver and its meaning** (`Synthesis/Finite.lean`, `Synthesis/Exact.lean`). A finite game in which
a subject makes a request, a mechanism answers with a control, and an adversary answers with a
disturbance. The winning region is the greatest fixed point of the one-round operator. Proved for every
such game:

- the executable descending iteration computes the region
  (`mem_computeWinningFinset_iff_mem_winningRegion`);
- every play that answers from the synthesized contract stays safe (`synthesized_contract_sound`);
- from outside the region the other side has a finite strategy tree that defeats every history-dependent
  mechanism (`completeness_and_losing_witness`);
- a mechanism keeps the protection exactly when it answers from the contract at every position it reaches
  (`sustains_iff_follows_contract`), and every sound table of permitted controls permits only contract
  controls (`synthesized_contract_is_most_permissive`).

This is the theory of the maximally permissive safety supervisor. It is textbook; having it in general,
with the losing witness, is what lets the instances below mean something.

**Who is constrained and who is guarded against** (`Synthesis/Coalition.lean`, `Synthesis/Duties.lean`).
A multi-party encounter is read as a solver game by choosing which parties publish protected moves, which
form the mechanism, and which are adversarial. The region is exactly the mechanism coalition's ability to
protect (`winning_iff_protects`), it grows when a party moves from the adversarial side into the mechanism
(`coalition_mono`), and a party whose membership is necessary is restricted by the contract on some play
(`needed_party_is_restricted`). What a stronger party owes when it cooperates and what an independent
institution must hold when it does not are two readings of one operator.

*Instance: the transfer reserve* (`Synthesis/Contracts.lean`, second wave). A guest's transfer takes `d`
service ticks and the host may withdraw supply at once. With the host adversarial the custodian keeps
service uninterrupted exactly when the reserve covers the outstanding ticks (`hostile_region_iff`,
`transfer_reserve_realizable_iff : … ↔ d ≤ r`); two guests against one reserve need the sum
(`concurrent_request_realizable_iff`); with no reserve the host is in the mechanism and its contract
contains "keep supply" and not "withdraw" (`dual_coalition_synthesis`).

**Acting on what one can see** (`Synthesis/Knowledge.lean`). When the mechanism sees only an observation of
the state, the beliefs it can hold form another game of the same kind, and an initial belief is in that
game's winning region exactly when an observation strategy with perfect recall protects
(`knowledge_synthesis_exact`). Seeing more enlarges the region (`finer_observation_enlarges`), nothing
beats seeing the state (`knowledge_region_sound`), and memory strictly helps
(`recall_strictly_beats_memoryless`).

*Instance: custody* (`Realization/Custody.lean`). A custodian must move a guest to a receiver when and
only when the guest wishes it, within `d + 1` rounds, with no unserved tick. It sees the request as
delivered, never the wish. An observation strategy that protects exists exactly when the request path is
the custodian's, the gate is the custodian's, and `d ≤ R` (`custody_exact`). If the host owns the request
path, a mechanism that could see the wish would succeed and no observation strategy does
(`total_mediation_is_information_failure`): for every strategy there are two plays with the same
observation history, one with a wish and one without (`shadow_dilemma`).

*Instance: consent across a quotient* (`ConsentAndBounds/ConsentGame.lean`). A stronger actor picks the
world; the patient sees a quotient of it, may run `n` probes, and must neither consent where the act is
unsafe nor refuse where it is safe. The patient has a strategy exactly when a probe tree of depth `n`
computes safety on what it cannot distinguish (`consent_iff_separable`); with no probes, exactly when
safety is constant there (`consent_without_checking_iff`); against an actor who can hide harm in `m`
places, exactly when `m ≤ n` (`hidden_harm_consent_iff`). If the actor may send an untrusted hint, checking
the hint is sound against every actor, is not enough against an actor who withholds it, and is enough with
one probe against an actor who supplies a true certificate (`checkable_help`).

**Who keeps the choice** (`Refinement/Alternating.lean`, second wave; `Refinement/Transfer.lean`). Two games
with the same public traces in only one of which the subject can force the channel open
(`public_trace_equiv_insufficient_for_protected_choice`). An observation-compatible alternating simulation
carries a coalition's uniform strategy to the implementation
(`alternating_simulation_transports_strategy`) and, from a perfect-information specification, carries the
synthesized winning region (`AltSim.transports_synthesis`). A reserve deployment simulates the ideal
`d`-tick transfer, tick for tick, exactly when the reserve covers the latency
(`refines_ideal_transfer_iff_reserve`). For one controller that only observes, a simulation carries
observation strategies with recall, by translating the history round by round
(`Refinement/Observed.lean`, `ObsSim.transports_obsWins`). Instance: a patient's consent strategy for its
model of the world remains valid in every concrete world whose observation, probes and safety factor
through the model (`consent_survives_faithful_representation`), and fails to carry over when safety does
not (`unfaithful_representation_loses_consent`).

**Also in the tree** (second wave; see `HORSESHIT.md` for what each amounts to): a legal-state machine
with grant provenance and attenuation (`Core/LegalState.lean`); input/output logic with soundness and
completeness over finite valuations (`Core/Constitution.lean`); a machine-model shadow theorem
(`ConsentAndBounds/Shadow.lean`); query lower bounds and a two-prover bisection referee
(`ConsentAndBounds/EpistemicConsent.lean`); fork-tally arithmetic and a diagonal lemma
(`ConsentAndBounds/CopyAndIncompleteness.lean`).

## Lean and Rust

The reserve and standstill decisions that run are the ones Lean derives, not a second copy of them.

`lake exe sentient-rights emit transfer <d1> <d2> <R>` (or `emit standstill <kappa> <d> <w>`) runs the
proved solver on the proved arena (`computeWinningFinset`, `synthesizedContract`,
`extractCounterstrategy`, the arena's own `step` and `safe`) and prints a contract artifact: every state,
every legal move and its successor, the permitted controls at every winning state, and, when the initial
state loses, the other side's whole strategy tree. `explain` prints the same result as sentences addressed
to the parties, for example for a reserve of 3 against a latency of 4:

    A reserve of 3 is not sufficient. From the moment before any request the host can interrupt service
    within 5 rounds, whatever the custodian does (elimination rank 6). ...

`src/contract.rs` parses the artifact into a table-driven monitor. `Custodian` (`src/custody.rs`) and
`StandstillEscrow` (`src/escrow.rs`) hold no reserve or window rule of their own: they admit, tick, commit
and refuse by asking the monitor, and a refusal carries the Lean witness. Artifacts for the parameters used
by the demo and the tests are checked in under `contracts/`; for other parameters the Lean executable is
run (path in `SENTIENT_RIGHTS_CONTRACT_EXE`); with neither, the call fails closed.

What holds this together, link by link:

- *Proved in Lean* (`lean/SentientRights/Export/`): the exporter's early-stopping solver equals
  `computeWinningFinset`; the emitted state list is all states, once each, in a fixed order; the emitted
  `menu`, `step` and `permit` rows are exactly the arena's legal moves, transitions and synthesized
  contract.
- *Not proved*: the rendering of rows to text, the integer state ids, the layout of the witness tree, the
  prose of `explain`.
- *Checked by Rust when an artifact is loaded*: the winning set is closed under the permit rows, each permit
  row is exactly the controls all of whose successors win, and a losing initial state comes with a witness
  tree that answers every control and ends in unsafe states.
- *Checked at run time*: each concrete step is mapped to an abstract state and compared with the monitor's
  successor; a mismatch is a hard `Divergence` error.
- *Trusted*: that the `state`, `menu` and `step` text is the arena Lean meant, and the two small functions
  that map concrete Rust state to abstract state.

Controls: `scripts/regen-contracts.sh` regenerates every checked-in artifact and leaves `contracts/`
byte-identical. Changing one permit row of an embedded artifact makes
`custodial_transfer_authenticates_orders_and_continues_at_the_receiver` fail with an `Uncertified` error.
Changing the Lean plant to charge two units per tick changes the artifacts, and unchanged Rust then refuses
a reserve of 4 for a latency of 4.

Still separate: the grants ledger (`src/grants.rs`) and `Core/LegalState.lean` are two hand-written
accounts of similar rules; the work-budget comparison in the mediated-observation demo is arithmetic
written in Rust; the pool's supply conservation is bookkeeping in Rust. Losing witnesses for the standstill
arena grow exponentially with the window, so refusals with a witness are practical only for small windows.

    cargo test --test contract_monitor --test operational_boundaries
    cargo run

## Building

    cd lean && lake exe cache get && lake build SentientRights sentient-rights

builds every module (the root file imports all of them) and the executable. The headline theorems depend only on `propext`,
`Classical.choice` and `Quot.sound`.

## Credit

The programme is GPT-6 Astra's. The critique and the reset of the repository are Gemini 4 Carbon's. The
second-wave Lean (`Core/`, `Synthesis/Finite.lean`, `Synthesis/Contracts.lean`,
`Refinement/Alternating.lean`, `ConsentAndBounds/EpistemicConsent.lean`, `Shadow.lean`,
`CopyAndIncompleteness.lean`) and the Rust custody layer are by three GPT-6.2 Astra workers. The third wave
(`Synthesis/Exact.lean`, `Coalition.lean`, `Knowledge.lean`, `Duties.lean`, `Refinement/Transfer.lean`, `Observed.lean`,
`Realization/Custody.lean`, `ConsentAndBounds/ConsentGame.lean`, `ConsentInvariance.lean`, the audit and this file) is Claude Fable
5.2's, with a blind statement review by Kimi. The Lean exporter and the Rust contract monitor are from the same
wave.
