# HORSESHIT.md

What in this repository is smaller than its name, restates its own definition, or is not connected to the
thing next to it. Written against the code on `dev` after the third wave (2026-11-28). Every Lean theorem
was read as a statement with its names stripped. The earlier file of this name described code that was
deleted in `f5cc8ec`; this one describes what is here now.

The classes used below:

- **general**: a theorem with content, proved for every instance of its structure.
- **instance**: a specific model whose result is obtained through a general theorem, by an argument that
  could have come out otherwise.
- **example**: a finite countermodel or witness. Useful, and small.
- **arithmetic**: an inequality or counting fact about numbers or lists, with a domain name on it.
- **definitional**: the conclusion is the definition unfolded, sits in the hypotheses, or holds because the
  model has no transition that could falsify it.

## 1. What builds

The whole Lean tree (`lake build`, default target `SentientRights`, Lean 4.36.0, Mathlib v4.36.0) builds
on a Linux build box with no `sorry`, no `axiom`, no `native_decide`. The headline theorems depend only on
`propext`, `Classical.choice` and `Quot.sound`. Until the third wave the root file imported nothing but
Mathlib, so "the tree builds" had been true of an empty tree.

## 2. Statement audit, file by file

### `Synthesis/Finite.lean` (second wave)

This is the real thing the programme asked for first, and it is textbook safety-game theory, as the
proposal said it would be.

| Statement | Class | What it says without the names |
|---|---|---|
| `winning_iff` | definitional | A greatest fixed point is a fixed point. |
| `controls_disturbances_mono`, `enlarge_controls`, `enlarge_disturbances` | general, easy | More moves for the existential player, or fewer for the universal one, enlarge the fixed point. |
| `mem_computeWinningFinset_iff_mem_winningRegion` | general | On a finite state space the descending iteration started at the top stabilises within `card S` steps at the greatest fixed point. The executable solver is the fixed point. |
| `synthesized_contract_sound`, `every_contract_run_safe` | general | Any play that only uses contract controls stays in the region. |
| `completeness_and_losing_witness` (`extractCounterstrategy`, `Counterstrategy.forces_failure`) | general | Outside the region there is a finite strategy tree for the other side that defeats every history-dependent controller, with depth at most `card S`. |
| `cardinal_iteration_bound_is_sharp` | example | A countdown needs every one of the `card S` iterations. |
| `control_and_disturbance_separation`, `uniform_region_strict_separation` | example | Two-state witnesses that the monotonicity results are strict. |
| `observation_mono`, `uniform_subset` | general, easy | About `uniformWinningRegion`, which is the *memoryless* observation class. It under-approximates what an observer with memory can enforce (`recall_strictly_beats_memoryless`). The exact notion is in `Knowledge.lean`. |

### `Synthesis/Contracts.lean` (second wave)

| Statement | Class | Notes |
|---|---|---|
| `treaty_operator_exact`, `treaty_solver_exact` | definitional | The treaty arena is defined so that its operator is the joint operator. |
| `allocation_effectivity` | general, small | One round of the two-wire arena is one-step effectivity of a coalition. |
| `hostile_region_iff`, `transfer_reserve_realizable_iff` | instance | The reserve derivation. The plant charges one unit per tick and checks `charge ≤ balance` per tick; the theorem lifts that to the whole horizon by induction on outstanding debt, in both directions, through the fixed point. Necessity uses one host behaviour: withdraw at once. |
| `shared_reserve_composition_conflict`, `concurrent_request_realizable_iff`, `computed_concurrent_request_iff` | instance | Two promises against one reserve; the request profile is quantified. |
| `dual_coalition_synthesis` | instance | Same plant, host inside or outside the mechanism. |
| `clock_gap_standstill_iff` | arithmetic | The plant itself says a refusal is processed only after `rounds` blocks of `κ` fast ticks and a commit only at tick `w`. The theorem is `d ≤ w / κ ↔ κ·d ≤ w` plus a countdown. The speed ratio is a parameter of a hand-written `tick`, not derived from two clocks in an encounter. |

### `Core/Encounter.lean`

Definitions and three monotonicity lemmas (easy). The structure used to carry `stock`, `clock`, `deadline`
and `subjects` fields that nothing read; they were removed in the third wave. Strategies in this file are
functions of the current state only.

### `Core/LegalState.lean` (second wave)

| Statement | Class | Notes |
|---|---|---|
| `authority_provenance_sound`, `Chain.attenuation` | general (over histories) | Every effective grant in a reachable ledger has a delegation chain back to a recorded signing by a subject with standing, and never more operations than the root. A real invariant. |
| `identifier_cannot_be_rebound` | general (over histories) | Grant identifiers stay unique. |
| `revoked_never_effective`, `expired_never_effective`, `clock_monotone` | general, easy | |
| `acquired_claims_persist`, `anti_disabling_preserves_standing_and_remedy`, `independent_capacity_separates_from_standing` | definitional | No transition in `Step` removes a claim or changes `hasStanding`. The proposal asked for this not to be obtained by leaving the transitions out; it was obtained by leaving the transitions out. |
| `tainted_preference_cannot_ratify`, `editing_actor_cannot_clear_taint` | definitional | `Step.sign` requires an untainted subject; `Step.restore` requires a judge with no claim against it. |
| `second_order_immunity_invariant`, `owner_can_change_representative` | definitional | Only `appoint` by the subject touches its representative. |
| `ancestor_revocation_separates_leaf_checks` | example | |

`Event.sign g (free : Bool)`: whether a signature was free is a Boolean supplied by whoever builds the
event. That is the "signed bit" the programme says consent is not. Nothing in the legal layer is connected
to the games: no safety predicate in `Synthesis/` is computed from a `LegalState`.

### `Core/Constitution.lean` (second wave)

| Statement | Class | Notes |
|---|---|---|
| `deriv1_iff_out1`, `deriv2_iff_out2` | general | Soundness and completeness of two input/output proof systems, over formulas represented as finite sets of valuations (so the logic underneath is a finite Boolean algebra and completeness is short). |
| `identity_fails`, `contraposition_fails`, `violation_requires_repair`, `cases_strictly_extends_simple_output` | example | |
| `constitutional_joint_realizability` | definitional | "A post-fixed point containing `s` exists iff `s` is in the greatest fixed point." |
| `treaty_conflict_iff_reserve`, `separately_realizable_without_reserve` | example | The reserve is a `Bool` and the state space has two points. |

### `Refinement/Alternating.lean` (second wave)

| Statement | Class | Notes |
|---|---|---|
| `alternating_simulation_transports_strategy`, `transports_effective`, `transports_invariant`, `transports_infinite_play` | general | An observation-compatible alternating simulation carries a coalition's state-based, observation-uniform strategy to the target, preserving labels along every play. |
| `AltSim.compUsing`, `comp` | general | Composition. |
| `alternating_step` | definitional | A projection of the structure. |
| `public_trace_equiv_insufficient_for_protected_choice` | example | Two one-bit games; both trace sets are "starts at false". |
| `hidden_host_redirection_breaks_altSim`, `omniscient_vs_observation_uniform_separation`, `pointwise_matching_without_observation_fails` | example | Good small separations. |
| `covert_move_matches_cooperative_traces` | definitional | |

Until the third wave the only inhabitant of `AltSim` was the identity. Strategies are memoryless; there is
no transport theorem for strategies with recall.

### `ConsentAndBounds/ShadowAndCustody.lean` (second wave, edited)

| Statement | Class | Notes |
|---|---|---|
| `adaptive_shadow_transcript_identity` | general (in the machine model) | A host holding the guest's transition function and state answers every adaptive challenge as the guest would while sending the world anything. True by construction of the host; the quantifier over verifiers is the content. |
| `physical_saturation_blocks_concurrent_shadow`, `concurrent_work_schedulable_iff` | arithmetic | A list has at least as many entries as two disjoint kinds counted in it. |
| `adaptive_shadow_masquerade_slack_or_lag`, `light_lag_defeats_timing_attestation` | arithmetic bolted to the above | The "two regimes" are not two regimes of one model. A schedule is a list the host declares; no semantics makes a late response change a transcript. The saturation half says nothing about attestation. |
| `external_world_observer_separates` | example | |

### `ConsentAndBounds/EpistemicConsent.lean` (second wave)

| Statement | Class | Notes |
|---|---|---|
| `interest_splitting_quotient_vacates_raw_consent`, `reporting_count_refines_observation` | definitional | A function of `π s` takes equal values where `π` does. |
| `uniform_policy_exists_iff` | textbook | A function factors through a quotient iff it is constant on fibres. |
| `interactive_verification_bridges_quotient`, `deterministic_verification_bridges_quotient` | definitional | Completeness and soundness of the verifier are hypotheses; the conclusions are those hypotheses behind an equality test on a tag. No interactive proof system is constructed. This is not a GKR-style theorem. |
| `randomized_prover_soundness` | arithmetic | A convex combination of numbers at most `ε` is at most `ε`. |
| `row_audit_unbounded_soundness`, `row_audit_bound_is_attained` | general, small | Sampling one of `n+1` rows catches a missing row with probability `1/(n+1)`, exactly. |
| `direct_search_query_lower_bound`, `bounded_witness_vs_direct_search` | general (textbook) | A decision tree for OR of `n` cells reads `n` cells on the all-false input; a supplied witness is checked with one read. |
| `debate_binary_search_sound`, `two_prover_pinpointing_referee` | general (textbook) | Bisection between two provers, one honest, isolates one step for the referee to evaluate. |
| `independent_fiduciary_vs_collusion` | definitional | An auditor paid for correct reports reports correctly. |
| `colluding_omniscient_fiduciary_fails`, `collusive_agreement_escapes_challenge`, `unbound_commitment_failure` | example | |

### `ConsentAndBounds/CopyAndIncompleteness.lean` (second wave)

| Statement | Class | Notes |
|---|---|---|
| `equal_vote_fork_lineage_impossibility` | arithmetic | `1/(m+1) < n/(m+n)` for `m ≥ 1`, `n ≥ 2`. |
| `fractional_split_conserves_votes_and_welfare` | arithmetic | Its last conjunct, "welfare standing is 1", unfolds `if i ∈ active then 1 else 0`. |
| `dynamic_admission_preserves_continuation_iff` | arithmetic | Demands can be met from a supply iff their sum fits. |
| `overcommitted_creation_preserves_standing_and_charges_creator` | definitional | `remedy` is defined to charge the creator. |
| `extensional_equiv_unsound_for_internal_patients`, `returning_value_vs_transferring_care` | example | The countermodel the programme asked for. The effect that distinguishes the programs is a constructor named `inflictPatientHarm`. |
| `cannot_discharge_patient_by_dropping_result` | definitional | Its hypothesis is the negation of its conclusion's premise. |
| `diagonal_capacity_lower_bound`, `same_capacity_protocol_incompleteness` | general, one line | Cantor's diagonal under an assumed `InverterClosure`. No class of minds or protocols is exhibited for which the closure is proved, so nothing is yet known to be incomplete. |
| `enlarging_patient_hypotheses_monotone_safeguards` | definitional | A union over more hypotheses is larger, then a case split on the definition. |

### Third-wave files

These were written by the session that wrote this file, so read them with more suspicion, not less. A
reviewer from another model family read the statements of the first five blind; its findings are folded in.

| File and statement | Class | Notes |
|---|---|---|
| `Synthesis/Exact.lean`: `sustains_iff_follows_contract`, `contract_is_exactly_what_realizations_play`, `synthesized_contract_is_most_permissive` | general (textbook) | The synthesized contract is the maximally permissive safe supervisor. A "mechanism" is any function of the full history and state: nothing about observation, cost or who implements it. |
| `Synthesis/Coalition.lean`: `winning_iff_protects`, `winning_iff_invariant`, `operator_iff_effective` | general, bookkeeping | The solver's region on `protectionArena` is the coalition's ability to protect. The coalition acts as one controller that sees the state. |
| `coalition_mono` | general, easy | |
| `unconstrained_party_is_dispensable`, `needed_party_is_restricted` | general | The second is the contrapositive of the first plus the losing witness. It proves that a restriction on the needed party exists on some contract play. It does not say which move, and "restriction" is a statement about a solver-generated table, not a deontic operator. |
| `Synthesis/Knowledge.lean`: `knowledge_synthesis_exact` | general (textbook) | The subset construction for safety games with one partially informed controller (Reif 1984). Both directions. |
| `belief_antitone`, `finer_observation_enlarges`, `knowledge_region_sound`, `knowledge_region_of_injective` | general, easy | |
| `recall_strictly_beats_memoryless` | example | |
| `Synthesis/Duties.lean`: `arena_region_eq_coalition_region`, `custodian_alone_protects_iff` | instance | The second-wave two-wire arena and the general coalition arena have the same operator. |
| `host_is_restricted_when_needed` | instance | Existential. `dual_coalition_synthesis` (second wave) is what names the restriction. |
| `Refinement/Transfer.lean`: `AltSim.transports_synthesis` | general, short | A corollary of the second wave's transport theorem and `winning_iff_invariant`. Needs a perfect-information specification. |
| `refines_ideal_transfer_iff_reserve` | instance | The ideal game cannot fail, so for the safety flag alone "a simulation from it exists" is another way to say "the implementation state is winning". What the simulation adds is the label: remaining ticks match round for round. |
| `Refinement/Observed.lean`: `ObsSim.transports_obsWins`, `transports_knowledge_region` | general | Strategy transport with recall for one observing controller. Instances: a change of observation on a fixed arena (`ObsWins.of_finer`) and the consent game under a change of world representation (`consent_survives_faithful_representation`), where the simulation is a state map that commutes with the step. No hosting or migration has been put through it. |
| `Realization/Custody.lean`: `custody_exact`, `custody_knowledge_exact`, `total_mediation_is_information_failure`, `shadow`, `shadow_dilemma`, `host_gate_loses`, `short_reserve_loses` | instance | A hand-built arena with one custodian, one host, one guest, three Boolean levers. "Minimal" means: within this model each of the three conditions is necessary. It does not range over other designs of custodian. |
| `ConsentAndBounds/ConsentGame.lean`: `consent_iff_separable`, `consent_region_iff_separable` | instance, with content | An observation strategy with recall is unrolled into a probe tree and back. Probes are noiseless and deterministic. |
| `consent_without_checking_iff`, `hidden_harm_consent_iff`, `checkable_help` | instance | The `m ≤ n` bound reuses the second wave's decision-tree bound. |

### Rust (`src/`, `tests/`, `contracts/`)

- The reserve and standstill decisions are read from artifacts printed by the Lean solver (see the README
  for which links are proved, checked or trusted). The printing of rows to text and the mapping from
  concrete Rust state to the artifact's states are not proved. An edit to a `step` row between two losing
  states of an artifact is not detected by the load-time check.
- `src/grants.rs` (signed, attenuating, revocable grants with a SQLite ledger) is tested Rust with no Lean
  counterpart that it is checked against. `Core/LegalState.lean` describes similar rules independently.
- `WorkBudget::check_round` in `src/custody.rs` compares `w_vic + w_atk` with `b_host + 2·r_host·lag` on
  numbers the caller supplies. Nothing measures work. It is the Rust twin of the list-counting lemma in
  `Shadow.lean`.
- The 21 tests in `tests/` exercise the Rust on inert counters. They are tests, not verification.

## 3. Seams: things that sit next to each other and are not connected

1. **Norms to safety.** Every arena's `safe` is a Boolean flag whose update rule was written by hand for
   that arena. No `safe` is compiled from a `Constitution` or a `LegalState`. `treatyArena` filters controls
   by rule heads; it is used only in a two-state example. The "explicit constitution" of the programme is,
   in the games that carry the results, a few lines inside `step`.
2. **Legal state to games.** `Core/LegalState.lean` and the synthesis files share no definition.
3. **Encounter games to the instances.** `Custody.lean` and `ConsentGame.lean` are written directly as
   `SynthesisArena`s. Only the transfer plant is tied to an `EncounterGame` (`Duties.lean`). No instance uses
   a nonempty set of protected publishers in `protectionArena`.
4. **Observation and coalitions.** `Knowledge.lean` has one controller with one observation.
   `Coalition.lean` has many parties and perfect information. There is no theorem for a coalition whose
   members observe differently.
5. **Two refinement relations.** `AltSim` (many parties, strategies that read the present state) and
   `ObsSim` (one controller with recall) are separate structures with no common generalization.
6. **Machine-model shadow and the custody game.** `Shadow.lean` and `Custody.lean` say the same thing in two
   models. Neither is derived from the other: the custody game's forged request bit is a primitive move, not
   the output of a host running the guest's transition function.
7. **Verification with error.** The consent game's probes never lie and never err. The probabilistic
   verifier of `EpistemicConsent.lean` has its soundness as a hypothesis and is not played in any game.
8. **Subjects.** No file models uncertainty about who is a subject, or a subject set that changes.

## 4. Names larger than their theorems

- "Two-regime shadow theorem": see `Shadow.lean` above. One regime is a theorem; the other is counting.
- "Clock-gap standstill synthesis": the window is a parameter of the plant.
- "Bounded-capacity diagonal protocol incompleteness": a diagonal lemma under an assumed closure property.
- "Anti-disabling", "immunity": true because the transition relation omits the transitions that would
  violate them.
- "Verification-gated consent" in `EpistemicConsent.lean`: the gate's soundness is assumed.
