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
- [`START.md`](START.md) & [`TERMINAL.md`](TERMINAL.md): problem statement and session entry instructions.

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
