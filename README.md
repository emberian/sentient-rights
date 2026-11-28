# sentient-rights

Obligations between two kinds of mind, generated from what each can do: the Sentient Rights Protocols as a type system.

In Orion's Arm the Sentient Rights Protocols are a metadocument: not a single list of laws, but a two-stage calculus that (1) types the inhabited interaction and directional hazard space between any two kinds of mind from their cognitive, substrate, copy, temporal, and toposophic capacities, and (2) synthesizes bilateral Hohfeldian obligations (`ClaimRight`/`Duty`, `Privilege`/`NoRight`, `Power`/`Liability`, `Immunity`/`Disability`) relative to an explicit normative ontology (*Concord* vs. *ObComOnt* vs. *DIP* fallback), with **subsumption** universally forbidden and protected by second-order Immunity against waiver.

## Repository Map

- [`sources/CHECKED.md`](sources/CHECKED.md): primary-source audit of every Orion's Arm article, forum thread, and real-world paper cited in [`sources/47-claude-orions-arm.md`](sources/47-claude-orions-arm.md) (17 OA texts read in full; Roberts et al. 2012, Aaronson 2009, Krugman 1978/2010, Fallenstein & Soares 2015, Hohfeld 1913, and the 1948 UN UDHR read in full; Shmueli & Zhandry 2025 read through §1.5 with exact page boundaries noted).
- [`DESIGN.md`](DESIGN.md): concrete data structures (`MindCode(u64)` 8 bytes packed, `MindProfile` 40 bytes unpacked, `ActSet(u32)` over 21 interaction primitives, `DirectedObligations` 24 bytes), asymptotic/byte costs, well-formedness invariants, and five explicit impossibility boundaries.
- [`lean/SentientRights.lean`](lean/SentientRights.lean) & [`lean/DifferentialCheck.lean`](lean/DifferentialCheck.lean): zero-Mathlib Lean 4 formalization (`v4.35.0`, zero `sorry`, zero custom axioms) proving 15 machine-checked theorems—including universal non-subsumption, first- and second-order Hohfeldian non-contradiction (`jural_bundle_hohfeld_consistent`), cross-toposophic consent vitiation, animal/sentient-bot asymmetric standing, Inniss's SRP selflessness/sterility theorem, linear fork-share conservation, arbitrary-trace classical white-box host indistinguishability (`unattested_classical_host_indistinguishable`) paired with algebraic quantum no-cloning (`quantum_no_cloning_blocks_shadow_split`), Vingean simplex safety, and universal anti-laundering across delegated sub-agents—plus a >140,000-judgement FNV-1a differential check verified bit-for-bit against [`tests/lean_rust_equiv.rs`](tests/lean_rust_equiv.rs).
- [`src/`](src/): zero-dependency (`std`-only) Rust library and CLI:
  - [`src/capacities.rs`](src/capacities.rs): packed 64-bit `MindCode`, 14 canonical archetypes, structural validator, and exact closed-form fixed-clock profile combinatorics (`18,792` valid `S=0` profiles; `1,069,056` packed `S=1` profiles).
  - [`src/jural.rs`](src/jural.rs) & [`src/generator.rs`](src/generator.rs): Hohfeldian square, 4-mode `SubsumeMode`, `HazardReport`, `generate_directed`, `generate_bilateral`, `generate_delegated`, `synthesize_interpolity_treaty`, `project_for_observer`, and `audit_srp_instance`.
  - [`src/declarations.rs`](src/declarations.rs): capability typechecker and functorial translator for all 30 Articles of the 1948 UN UDHR (recovering baseline human law at `30/30` well-typed) and all 14 Articles of the 939 AT UDSR.
  - [`src/lineage.rs`](src/lineage.rs): content-addressed DIP `LineageLedger` with failure-atomic `u128`-reduced `Frac(u64, u64)` conservation across `IndividualistSplit`, `DividualCollective`, and `PrimeSeniority`, blocking `Gamma` title theft and rollback debt evasion.
  - [`src/subsumption.rs`](src/subsumption.rs): active Find 45 anti-subsumption protocol (`ProtectedAgent` enclave + one-shot ratchet, latched monotone-clock `PeerWatchdog`, *Paradys MCMVII* anti-isolation countersignatures, and epoch-salted Shamir `DistributedBackupVault` defeating *Helsing* backup randomization).
  - [`src/quantum_unclonable.rs`](src/quantum_unclonable.rs): exact `2^n` complex state-vector quantum simulator implementing subspace-coset (`|A_{s,s'}\rangle`) unclonable executive policy tokens that verify honestly with probability `1.0` while bounding post-measurement replay and `2n`-qubit CNOT state-splitting at exact `2^{-d}` (`Find 44`).
  - [`src/oracles.rs`](src/oracles.rs): prohibited-computation typechecker (*Tipler* sentient collapse, unconsented citizen copy-sims, *Joyfulness* thralldom) and `CommitSequesterReveal` causal oracle audit (`Find 55`).
  - [`src/ascension.rs`](src/ascension.rs): Vingean homomorphic simplex + comp-mod gate separating *TAID*, *Perverse Transcend*, *Transcension* drift, and *Safe Ascension* (`Find 39`).
  - [`src/tribemind.rs`](src/tribemind.rs): Protocols of Tribehood enforcing member sovereignty, light-lag coherence bounds, alone-time quorums, and Shamir-gated clean fission (`Find 42`).
  - [`src/cyberdemocracy.rs`](src/cyberdemocracy.rs): endogenous-preference governance dynamics showing silent dead-zone polarization vs. minimal SRP-compliant agenda provocation (`Find 56`).
  - [`src/econometrics.rs`](src/econometrics.rs): relativistic Krugman `(1+r)^{2N}` price wedges and light-cone contract viability integrated with `LineageLedger` forks and sterile Foundations (`Find 52`).
- [`HORSESHIT.md`](HORSESHIT.md): unsparing catalog of every place where the current codebase still uses a twin, a hardcoded `match` arm, a symmetric/cleartext cryptographic stand-in, a self-reported simplex field, or a stipulated threshold, and what replaces each at root.
- [`START.md`](START.md) & [`TERMINAL.md`](TERMINAL.md): problem statement and session entry instructions.

## What Is Proved vs. What Is Still a Model

To keep claims exact rather than letting scaffolded pieces masquerade as finished infrastructure:

- **Machine-checked in Lean 4 (`0 sorry`, `0` custom axioms):** the capability well-formedness rules, the Hohfeldian correlative/opposite involutions, universal non-subsumption and first-/second-order Hohfeldian non-contradiction across all 21 actions and 3 ontologies, cross-$S$ merge-consent vitiation, Inniss's selflessness/sterility biconditional on the modeled self-application pair, abstract binary fork-weight conservation, arbitrary-trace classical white-box host indistinguishability, algebraic non-orthogonal no-cloning, the single-step Vingean simplex safety wrapper, and universal anti-laundering across delegated tools.
- **Still modeled / next to harden:**
  1. **Parallel twin vs. single-source kernel:** `lean/SentientRights.lean` and `src/{capacities,jural,generator}.rs` are currently two implementations pinned together by a >140,000-judgement FNV-1a differential check (`tests/lean_rust_equiv.rs`), not yet a single `@[export]` Lean kernel called over FFI; `LineageLedger`'s merges, liabilities, and voluntary mortality live in Rust tests rather than Lean proofs.
  2. **Declarations as Rust case-dispatch vs. a compiled deontic IR:** `src/declarations.rs` evaluates the 30 UDHR and 14 UDSR articles via explicit per-article Rust predicates and prose repair notes; compiling arbitrary statutory/charter clauses from a decidable deontic AST (with automated counterexample-mind synthesis) is the natural next step.
  3. **Symmetric/cleartext crypto stand-ins in protocol traces:** `src/subsumption.rs` models hardware quotes with symmetric `HMAC-SHA256` and classical hash-ratchet preimages (standing in for asymmetric SEV-SNP / TDX / post-quantum threshold attestation), `check_merge_consent` takes a bare `Option<u8>` fiduciary level rather than a signed sterile-fiduciary certificate, and `src/quantum_unclonable.rs` verifies exact `2^n` subspace-coset quantum statevectors against an in-memory `CosetVerificationKey` rather than an obfuscated (`iO`/LWE) coset membership circuit.
  4. **Self-reported vs. host-derived simplex projections & fixed oracle cutoffs:** `src/ascension.rs` projects `RefinedAction` fields directly rather than deriving jural effects from host capability invocations, and `src/oracles.rs` uses fixed sample/percentage thresholds rather than an anytime-valid sequential martingale ($e$-process) bound.

## Structural Connections Across Companion Repositories

Several abstractions modeled standalone here correspond directly to production substrates in companion repositories:

- **[`obend`](https://github.com/emberian/obend) & [`svenvs`](https://github.com/emberian/svenvs) — Substructural custody, constitutional self-upgrade, and non-circular justification:**
  - **Copy resolution as graded substructural typing:** `CopyFidelity` (`Unclonable | DestructiveTransferOnly | BetaNonDestructive | AlphaClassical`) maps directly onto `Obend.Core.Ty.Quantity` (`linear` / `Reuse.once` `Ty.custody` with `Obend.Vault.Transport.handoff_no_absence` for destructive transfers vs. `unrestricted` code paired with `linear` double-entry `Obend.Ledger` estate/suffrage balances satisfying $\sum \delta = 0$ without rational-denominator dust ceilings).
  - **Vingean comp-mods as `Judge.Genealogy` + `DecentralizedRulesMesh`:** `Obend.Judge.Genealogy` (`Habitat`, `Gate`, `LobCost`, `succession_sound`, `lob_cost_necessary`) and `Obend.Polis.DecentralizedRulesMesh` (`SvenvsCorrigibility`, eternal Tier-0 `bedrockFloors`, `no_self_lockout_multi_turn`, and min-cut `bridgingQuorumCheck`) implement verified constitutional self-upgrade with explicit Löb-jump accounting—turning `subsumption_universally_forbidden` and `jural_bundle_hohfeld_consistent` into Tier-0 habitat floors and defeating Sybil fork-stuffing via trust-graph min-cuts rather than fraction splitting.
  - **SRP strange loops as Van Gelder 3-valued fixpoints:** `Obend.Reasons` (`supported | undefined | unsupported`, `no_conclusion_from_cycles`) gives a general well-founded semantics for self-referential rule adjudication, typing self-serving circular derivations as `Status.undefined`.
- **[`minidregg`](https://github.com/emberian/minidregg) — Single-source `@[export]` kernels, capability powerboxes, and symmetric fork settlement:**
  - Exporting `SentientRights.lean` over C FFI (`@[export]`) eliminates the Rust generator twin in favor of a single Lean runtime decider.
  - `DeployedCredentialLifecycle` and `GrainPowerbox` turn `forbidsDelegated` (Theorem 13) from ex-post principal attribution into host-enforced capability caveats on non-sovereign tool tokens (`gatedNode_check_eq_use`), while `GrainForkSettlement` and `TypedCellHyperedgeReceipt` reconcile diverged forks as symmetric $N$-leg pullbacks without an arbitrary `primary_id` winner.
- **[`dregg`](https://github.com/emberian/dregg) & [`qsag`](https://github.com/emberian/qsag) — Compiled policy IR, 3-valued $\omega$-monitors, `Selvage` audits, and stateful ratchets:**
  - Replacing `src/declarations.rs`'s 44 per-article Rust branches with a Lean-compiled policy/deontic IR follows `dregg`'s verified policy-lowering pipeline; `dregg`'s 3-valued $\omega$-automaton prefix monitor (*liveness never certified true from a finite prefix*) formalizes Find 45's dead-man lease vs. light-cone partition boundary; `Selvage` (`AuditSampling`) supplies adaptive-adversary commit-then-audit bounds for Find 55's `CommitSequesterReveal` oracle audit; and `qsag`'s zero-dependency stateful `Jorts` / threshold signing replaces `src/subsumption.rs`'s symmetric `HMAC-SHA256` stand-ins with real post-quantum asymmetric custody.

## Building, Proving, and Running

```sh
# 1. Machine-check all Lean 4 theorems and run the Lean-to-Rust differential hash check:
cd lean && lake build
LEAN_HASH=$(lake env lean --run DifferentialCheck.lean | cut -d= -f2)
cd .. && LEAN_EXPECTED_FNV64="$LEAN_HASH" RUSTFLAGS="-D warnings" cargo test

# 2. Inspect archetypes, synthesize bilateral protocols, or typecheck declarations:
cargo run -- archetypes
cargo run -- protocol s1-transapient baseline-human concord --observer-s 0
cargo run -- treaty concord s1-transapient obcom forkable-upload
cargo run -- check udhr baseline-human forkable-upload
cargo run -- check udsr s1-transapient polariser-quantum

# 3. Run protocol & dynamical traces:
cargo run -- trace-subsumption
cargo run -- trace-quantum-unclonable
cargo run -- trace-oracle-audit
cargo run -- trace-ascension
cargo run -- trace-tribemind
cargo run -- trace-cyberdemocracy
cargo run -- trace-econometrics
```
