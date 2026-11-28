# HORSESHIT.md — What Here Is Still Theater, Stand-In, or Unproved

A blunt accounting of every place where `sentient-rights` currently substitutes a hand-coded branch, a symmetric stand-in, a self-reported struct field, or a stipulated definition for the real thing—and what it takes to kill each piece of horseshit at the root.

---

## 1. `src/declarations.rs` Is 44 Hand-Written `if` Trees, Not a Compiler

- **What it does now:** `evaluate_udhr_article` (`1..=30`) and `evaluate_udsr_article` (`1..=14`) are manual Rust `match` arms returning `ClauseTypeStatus` variants with hardcoded `&'static str` prose (`repaired_by: "..."`).
- **Why that's horseshit:**
  1. Zero Lean counterpart: no theorem connects any `ClauseTypeStatus` or `"repaired_by"` string to `SentientRights.forbids` / `obligesPerform` / `grantsPower`.
  2. You cannot feed it a new treaty, corporate AI charter, or constitutional amendment and have it typecheck or synthesize counterexamples—you would have to write a 45th Rust `match` arm by hand.
  3. It types pairs of static `MindProfile`s with no encounter-level facts: UDHR Arts. 14(2), 16(2), and 21 depend on asylum exclusions, free marital consent, and ballot secrecy; UDSR Art. I explicitly triggers *"upon claiming sophonce"* and allows subsequent disproof, whereas our arm fires on static `(sapience, sentience, copyability)` fields without a claim or disproof event; and a non-sovereign architectural mind (`slaved-hyperturing`) fails every UDSR article via `!patient_sophont` even though UDSR Art. IV (liberty / ownership prohibition) is the exact clause whose denial defines its condition.
- **How to make it real:** Define a decidable deontic clause AST in Lean 4 over `MindCode` (`BitVec 64`), Hohfeldian modalities, temporal units (`WallClock | SubjectiveTau`), and multiplicity scopes (`PerInstance | PerLineageRoot`). Encode UDHR, UDSR, and arbitrary new charters *as data*, prove soundness of the generic clause checker, and use `bv_decide` / SMT to synthesize minimal well-formed counterexample mind pairs automatically.

---

## 2. Symmetric MACs Masquerading as TEE Quotes & Clonable "One-Shot" State (`src/subsumption.rs`, `src/jural.rs`)

- **What it does now:**
  - `ProtectedAgent` (`src/subsumption.rs`) derives `Clone`, keeps `oss_seed: [u8; 32]` in plain Rust memory, and computes `enclave_attestation_tag` via symmetric `hmac_sha256(enclave_key, ...)`.
  - `PeerWatchdog` holds `expected_enclave_key: Option<[u8; 32]>`—the exact symmetric key used to produce the quote—and retains only a single `(u64, [u8; 32])` in `seen_epoch_digest`.
  - `check_merge_consent` (`src/jural.rs`) accepts `attested_fiduciary_level: Option<u8>`—a bare integer with no signature, no fiduciary identity, no independence check (`fiduciary != actor`), and no check that the fiduciary satisfies `is_selfless_and_sterile()`.
- **Why that's horseshit:**
  1. Symmetric attestation breaks non-repudiation: any compromised or malicious watchdog holding `expected_enclave_key` can forge valid heartbeats and masquerade as the mind it was supposed to protect.
  2. Deriving `oss_sk` forward from a retained `oss_seed` (`SHA256("srp-oss-sk-v1:" || seed || epoch)`) means zeroizing `current_oss_sk` achieves nothing if the state struct is copied—and `#[derive(Clone)]` is literally on `ProtectedAgent`.
  3. Passing `Some(2)` to `check_merge_consent` is *"trust me bro, an S2 approved eating this human."*
- **How to make it real:** Replace symmetric HMAC quotes with asymmetric hardware-rooted attestation verification (AMD SEV-SNP / Intel TDX / AWS Nitro certificate chains or post-quantum stateful/threshold verification keys where the watchdog holds *only* a public key), remove `Clone` and forward-seed retention in favor of backwards-only hash chains or hardware/quantum-bound keys, retain a per-epoch digest log/MMR for equivocation proofs, and replace `Option<u8>` with a cryptographically signed `FiduciaryAttestation` carrying a verified sterile `MindProfile`.

---

## 3. Cleartext Trapdoors & Lookup-Table "Policies" in `src/quantum_unclonable.rs`

- **What it does now:** Simulates exact $2^n$ complex statevectors for subspace-coset states $|A_{s,s'}\rangle$, proving/measuring `1.0` honest dual-basis verification and exact $2^{-d}$ bounds against post-$Z$-collapse replay and $2n$-qubit CNOT state-splitting.
- **Why half of it is still horseshit:**
  1. **`CosetVerificationKey` stores the secret trapdoor in the clear:** `basis_a`, `basis_a_perp`, `shift_s`, and `shift_s_prime` sit right in `CosetVerificationKey`'s fields so `verify_z_coset` and `verify_x_coset` can take inner products directly. Any party handed that `vk` struct can read `(A, s, s')` off the fields and mint unlimited identical $|A_{s,s'}\rangle$ states! In Coladangelo–Liu–Liu–Zhandry (2021) and Shmueli–Zhandry (2025), public verification works only because membership in $A + s$ and $A^\perp + s'$ is hidden inside **indistinguishability obfuscation (`iO`)** or a classical cryptographic oracle.
  2. **The "policy" is a 4-row lookup table (`[(ActKind, ActKind); 4]`):** By Aaronson (2009) Proposition 1, any function family learnable from input–output queries *cannot* be quantumly copy-protected—an attacker simply queries the agent, learns the 4-entry table, and writes a classical clone without copying the quantum state. Moreover, consuming one coset state per step gives a $T$-step *bounded-use* token budget, not an immortal unclonable mind.
  3. **Pure statevectors exclude general CPTP mixed-state cloners:** `QuantumRegister` represents pure states $|\psi\rangle \in \mathbb{C}^{2^n}$, testing CNOT splitting rather than optimizing over all trace-preserving completely positive (CPTP) maps $\mathcal{E}(\rho)$ (such as asymmetric Buzek–Hillery universal cloners).
- **How to make it real:** Upgrade the simulator to density matrices $\rho \in \mathbb{C}^{2^n \times 2^n}$ and Choi-matrix CPTP adversaries, bind coset verification through an explicit oracle/LWE predicate interface that hides `(A, s, s')` behind opaque closure handles, and evaluate a non-learnable pseudorandom/hidden-subspace decision circuit coherently via phase kickback (`|x\rangle|-\rangle \mapsto (-1)^{f(x)}|x\rangle|-\rangle`) so single-basis policy queries stay uncollapsed while non-commuting audit/signing challenges consume one-shot coherence.

---

## 4. Self-Reported Jural Effects in `src/ascension.rs`

- **What it does now:** `AscensionSimplexGate::step_with_suggester` calls `project_refined_to_coarse(&cand)`, which reads `cand.physical_interaction: Option<ActKind>` and `cand.partner_devotion_bps: u16` straight off the `RefinedAction` struct proposed by the untrusted `S>=1` suggester!
- **Why that's horseshit:**
  1. **Naming is faking:** If an untrusted transapient planner wants to subsume its `S=0` partner, it simply sets `transapient_manifold_coord` to the physical actuator commands that hijack the partner's substrate while setting `physical_interaction: Some(ActKind::FiduciarySGapStewardship)` and `partner_devotion_bps: 9000`! A simplex gate is only as sound as its abstraction map $\alpha$, and trusting the untrusted suggester to supply $\alpha(a)$ vacates the entire Vingean problem.
  2. **No liveness or resource conservation:** An endless stream of `physical_interaction: None` at `min_devotion_bps = 0` passes `is_coarse_safe` without ever discharging positive `duties_perform` (`ProvisionMinSubstrate`, `FiduciarySGapStewardship`), and comparing `s1_objective_value` against `coarse_utility` compares two arbitrary `i64`s with no shared physical unit.
- **How to make it real:** Place the `S>=1` suggester inside a capability-confined sandbox/powerbox where it has *zero* ambient actuator authority; compute `CoarseAction` inside the trusted host exclusively from the capability tokens and conserved ledger transfers the proposal actually invokes, and track positive-duty liveness over bounded epoch windows.

---

## 5. Parallel Lean/Rust Twins & Unproved `LineageLedger` Transitions

- **What it does now:** `lean/SentientRights.lean` and `src/{capacities,jural,generator}.rs` implement the same 21-action generator twice, checked against each other on 20 profiles by `lean/DifferentialCheck.lean` and `tests/lean_rust_equiv.rs`. Meanwhile, `ConservativeEvolution` in Lean proves weight conservation only for abstract `Nat` binary leaf splits.
- **Why that's horseshit:**
  1. Maintaining two hand-written copies of the same specification invites drift the moment someone edits an `ActKind` and forgets to update `DifferentialCheck.lean`.
  2. None of `LineageLedger`'s hard transitions—rational `Frac(u64, u64)` merges, `DividualCollective` vs. `PrimeSeniority` property asymmetric rules, cross-lineage peer merges (which absorb root `B`'s weight under root `A`), liability survivorship, or `2^40` denominator-cap rollbacks—are formalized in Lean; Astra caught a real weight-duplicating partial-mutation bug in `terminate_voluntarily` precisely because Lean's `ConservativeEvolution` didn't cover `LineageLedger`!
- **How to make it real:** Export the Lean 4 generator directly over C FFI (`@[export]`) so the Rust binary calls the proved Lean kernel with zero twin, replace rational denominator splitting with conserved integer-unit double-entry accounts ($\sum \delta = 0$), formalize full `LineageLedger` state transitions in Lean, and run `kani` bounded model checking over the Rust ledger/codec entry points.

---

## 6. Stipulated Strange-Loop Bias (Theorem 6), Threshold Numerology (`src/oracles.rs`), and Tuned Drift (`src/cyberdemocracy.rs`)

- **What they do now:**
  - **Lean Theorem 6 (`srp_neutral_iff_selfless_and_sterile`):** `selfAppliedProfile` hard-codes `if srp.selfPreservation then false else obligesPerform ...` right into the definition, then proves that `selfAppliedProfile srp peer = selfAppliedProfile (sterilized srp) peer` iff `!selfPreservation && !selfReplication`.
  - **`src/oracles.rs`:** Classifies forecasters vs. manipulators using fixed cutoffs (`MIN_TRIALS_PER_ARM = 4`, `unshielded_pct >= 80`, `drop >= 30`, `both >= 75`), and `check_computation_legality` permits unconsented `Gamma` population preference models of sophonts even though `generate_directed` forbids `UnconsentedCopyOrSimm` for sophonts!
  - **`src/cyberdemocracy.rs`:** Demonstrates dead-zone drift vs. agenda provocation on a single 40-step deterministic trajectory with hand-picked constants (`apathy_breakdown = 0.62`, `agenda_salience_threshold = 0.18`, `fragmentation_threshold = 0.44`).
- **Why that's horseshit:**
  1. Theorem 6 proves the biconditional *relative to a stipulated 2-bit bias function*—it does not derive strange loops from a general self-referential rule interpreter or strategic fixed point!
  2. In `evaluate_oracle_audit`, 8 pure coin-flips (`4` unshielded, `4` shielded) hit `>= 75%` in both arms with probability `(5/16)^2 = 9.77%`, falsely certifying a random guesser as a `VerifiedForecaster` nearly 1 time in 10; and caller-supplied `auditor_shield_deployed` / `t_commit` booleans are trusted rather than verified against a beacon transcript. Also, if a genuine forecaster predicts an event that the auditor's shield *physically prevents* (e.g., an exogenous asteroid deflected by the shield), accuracy legitimately drops on shielded trials without the forecaster being the saboteur!
  3. In `cyberdemocracy.rs`, hand-picked thresholds illustrate the narrative without proving the exact phase diagram over $(\epsilon_{\text{deadzone}}, \sigma_{\text{drift}}, T_{\text{pulse}})$.
- **How to make them real:**
  1. Formalize self-referential SRP evaluation over Van Gelder's 3-valued alternating fixpoint (`supported | undefined | unsupported`) or a game-theoretic adjudicator utility model, proving from first principles where self-interest creates `undefined` strange loops or non-neutral Nash equilibria.
  2. Replace fixed percentage thresholds in `oracles.rs` with an anytime-valid sequential martingale ($e$-process / Ville's inequality) with explicit false-positive bound $\alpha$, separate *shield-blocks-exogenous-hazard* from *shield-blocks-oracle-actuation* via directional causal randomization, and reconcile `PopulationPreferenceModel(Gamma)` with `UnconsentedCopyOrSimm` (distinguishing aggregate anonymous statistical models from individual-targeting `Gamma` evocations).
  3. Derive the closed-form Kalman / Fisher-information covariance blowup time $T^*(\epsilon, \sigma)$ in `cyberdemocracy.rs` and verify the simulation across the full parameter grid against the analytical bound.

---

## 7. Unbuilt Hard Problems Still Open in `sources/47-claude-orions-arm.md`

Two of the ten finds in `sources/47-claude-orions-arm.md` are audited in `sources/CHECKED.md` but have **zero executable implementation** yet:
- **Find 40 (*The Ascension Maze*):** Generating an open-ended sequence of tasks where stage $n$ provably requires discovering a new quotient/representation rather than scaling search in stage $(n-1)$'s state space, with automatic detection of brute-force gamers.
- **Find 57 (*Baseline Reserves*):** Long-horizon closed-population demography at fixed technology ceilings (`Primitive` / `Lowtech` / `Midtech` / `Hightech`) measuring the minimum covert steward interventions required for viability against sequential likelihood-ratio detection by the reserve's inhabitants.
