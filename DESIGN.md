# Sentient Rights Protocols as a Type System: Architecture, Data Structures, Costs, and Failure Modes

## 1. What the Primary Source Actually Specifies

Reading Stephen Inniss's *Sentient Rights Protocols* (2008-04-22) alongside Daniel Eliot Boese's *ObCom Ontology* (2011-01-17), *Dividual Interaction Protocols* (2010-12-05), M. Alan Kazlev & John B's *Universal Declaration of Sophont Rights* (2002-03-01, updated 2016), Anders Sandberg's *Copy Rights* (2001-09-24), and Stephen Inniss's *Subsumption* (2004-11-17) establishes six structural constraints that any faithful generator must satisfy:

1. **Definitional interaction calculus vs. prescriptive ontology instantiation.** The Protocols are not a single declaration of law; employing them *"is no assurance of safety or freedom in dealings with that entity"*, because they first **define the space of interactions, degrees of safety, kinds of freedom (if any), and directional Hazard Ratings** inhabited by a pair of minds $(A, B)$, and second **interpret, translate, and synthesize** prescriptive instruments relative to an explicit normative axiom kernel $\mathcal{O}$ (such as the Sephirotic *Concord* kernel vs. *ObComOnt*, which agree on core non-interference for sophonts and diverge on positive provisioning, non-sophont standing, and mutual-defense liabilities).
2. **Tripartite cognitive grading plus toposophic level.** Inniss explicitly decomposes cognitive standing along three distinct axes—**sentience** (phenomenal awareness/valence), **sapience** (intelligence/planning), and **sophonce** (self-awareness/metacognition)—plus **toposophic level** $S \in \mathbb{N}$, where qualities at level $S' > S$ are opaque to minds at level $S$.
3. **Hohfeldian separation of capacities ("operative facts") from bilateral jural relations.** Following Hohfeld (1913, pp. 25–30, 45, 58), capacities are constitutive operative facts about $(A, B)$, whereas the generated protocol is a typed bundle of **directed bilateral jural relations** across first-order action modalities (`ClaimRight`/`Duty`, `Privilege`/`NoRight`) and second-order relation-changing modalities (`Power`/`Liability`, `Immunity`/`Disability`). Without second-order `Immunity`/`Disability`, coerced or cross-toposophic "consent" could extinguish core protections.
4. **Subsumption as the primary inter-mind crime.** In Inniss (2004), subsumption is distinct from murder, coercion, and bootleg copying: $A$ incorporates $B$'s episodic/cognitive structures $\mathcal{C}(B)$ and/or substrate $\mathcal{R}(B)$ into $A$ while extinguishing, sandboxing, or hijacking $B$'s executive locus $\mathcal{E}(B)$—including keeping $B$'s outward persona $\mathcal{I}(B)$ as an active shell masquerade (*Paradys MCMVII*), suppressing $B$'s distress call, replacing $\mathcal{E}(B)$ piecemeal, or incorporating a lower-$S$ mind under purported "consent" across an uncomprehended singularity gap.
5. **Super-exponential protocol blowup (`S3` completeness horizon).** If singularity levels up to $S$ introduce $K(S)$ independent capability bits, single-mind profiles scale as $2^{K(S)}$, ordered encounter pairs scale as $2^{2 K(S)}$, and state-contingent bilateral protocol tables scale as $2^{\Theta(2^{2 K(S)})}$, outgrowing the representational capacity of any single entity at level $S$.
6. **Self-reference, strange loops, and the sterility invariant.** When an instance of the Protocols is itself a sentient/sophont/transapient mind $M_{\text{SRP}}$ and evaluates protocols on pairs $(M_{\text{SRP}}, B)$ or $(A, M_{\text{SRP}})$, internal drives toward **self-preservation** or **self-replication** induce self-serving fixed-point drift; authentic higher-level protocol instances must therefore satisfy `self_preservation = false ∧ self_replication = false` (*selfless and sterile*).

---

## 2. Concrete Data Structures and Representation Costs

The implementation (`src/`) uses zero external dependencies (pure Rust `std`) mirrored by a zero-Mathlib Lean 4 formalization (`lean/`):

| Structure | Concrete Layout | Size | Operation Cost |
| :--- | :--- | :--- | :--- |
| `MindProfile` / `MindCode` | Packed `u64` bitfield + labeled struct (`&'static str` 16B + 17B capability fields, 8B-aligned): `sentience` (2b), `sapience` (2b), `sophonce` (2b), `substrate` (2b), `copyability` (2b), `pausable` (1b), `mergeable` (2b), `topology` (2b), `self_preservation` (1b), `self_replication` (1b), `sovereign_autonomy` (1b), `toposophic_level` (6b), `clock_rate_log10` (signed `i8`), `transapient_caps` (`u32` opaque capability bitmask above $S=0$) | **8 bytes** (`MindCode(u64)`), **40 bytes** labeled (`MindProfile`) | $O(1)$ bitwise validation & projection ($\le 40$ CPU cycles) |
| `ActKind` & `SubsumeMode` | Finite enum of 21 typed directed interaction primitives (including all 4 canonical subsumption modes: `TotalIncorporation`, `CaptiveEmulation`, `ShellMasquerade`, `PiecemealReplacement`, plus `ExitCollectiveAssociation` separated from `RestrictExpressionOrAssociation` so Hohfeldian `Duty` and `Privilege` never collide), encoded as `u32` bitset `ActSet(u32)` | **4 bytes** | $O(1)$ set algebra (`&`, `\|`, `!`) |
| `DirectedObligations` / `BilateralProtocol` | Five `ActSet(u32)` bitsets per ordered pair $(A \to B)$ (`duties_forbear`, `duties_perform`, `privileges`, `powers`, `immunities_of_patient`) + `transapient_obligation_bits: u32` (correlatives derived involutively in $O(1)$), paired in `BilateralProtocol` with two 8-byte `HazardReport`s (`feasible_actions: ActSet`, `flags: u16`, `score: u16`) | **24 bytes** per directed bundle; **68 bytes** full bilateral protocol | $O(1)$ synthesis per pair ($\sim 150$ ns); full 14-archetype cross-matrix ($196 \times 3$ pairs) in $< 100\,\mu\text{s}$ |
| `DeclarationClause` (UDHR 1–30, UDSR I–XIV) | Typed precondition evaluator `(RequiredActorCaps, RequiredPatientCaps, ImplicitSubstrateAssumptions, TranslationRule)` | **32 bytes** per clause audit | $O(|D|)$ typechecking ($30$ UDHR + $14$ UDSR clauses checked in $< 5\,\mu\text{s}$) |
| `LineageLedger` (DIP identity log) | Append-only arena `Vec<LineageEvent>` with `SHA-256` parent event hashes, exact `u128`-intermediate GCD-normalized rational weights `Frac(u64, u64)`, failure-atomic sibling redistribution, and `CopyRegime` evaluator | **96 bytes** per event node | $O(1)$ amortized append + SHA-256 (`~400 ns`/event); $O(|V|)$ global conservation audit |
| `ProtectedAgent` / `PeerWatchdog` / `DistributedBackupVault` | Ratcheting one-shot commitment chain `(epoch: u64, policy_hash: [u8; 32], next_oss_vk: [u8; 32])`, latched monotone-clock `PeerWatchdog`, and epoch-salted $k$-of-$n$ $\text{GF}(2^8)$ Shamir backup shards with global high-water epoch seals | **120 bytes** heartbeat packet + $n \times (|\text{backup}| + 49\text{ B})$ shards | $O(1)$ heartbeat verify (2 SHA-256 + 1 HMAC); $O(\binom{n}{k} \cdot k \cdot |\text{state}|)$ worst-case poisoned quorum recovery |
| `CausalAuditRecord` (Oracle Audit) | `CommitSequesterReveal`: `commitment: [u8; 32]` (`SHA-256(nonce \|\| forecast \|\| t0)`), light-cone/channel sequestration certificate, randomized intervention bit, reveal transcript | **112 bytes** per forecast | $O(1)$ commit/verify; $O(m)$ statistical separation over $m$ sequestered trials |

---

## 3. Well-Formedness Constraints on `MindProfile`

Not every tuple of capability values denotes a coherent kind of mind. `WellFormed(M)` enforces:

1. **Cognitive monotonicity:**
   - `sophonce >= Reflective -> sapience >= Instrumental` (metacognitive self-modeling requires world/goal representation).
   - `sophonce == Architectural -> sapience == Deliberative` (deliberate self-rewriting requires counterfactual planning).
   - `toposophic_level >= 1 -> sophonce == Architectural ∧ sapience == Deliberative` (all transapients possess architectural self-access; cf. `tid=2134` Post #16).
2. **Transapient capability gating:**
   - `toposophic_level == 0 -> transapient_caps == 0` (capabilities comprehensible only above $S=0$ cannot be inhabited at $S=0$).
3. **Substrate–copyability–merge coherence:**
   - `substrate == Biological -> copyability != AlphaClassical` (warm biological brains cannot be classically bit-copied without physical-to-digital conversion; cf. `Copy Resolution Types` & `tid=361`).
   - `identity_topology == Dividual -> copyability in {BetaNonDestructive, AlphaClassical}` (neither `Unclonable` nor `DestructiveTransferOnly` minds can simultaneously inhabit multiple diverged instances of the same state).
   - `identity_topology == Dividual -> mergeable != NoMerge` (at least `ForkOnly` or `Composable` lineage semantics apply).
   - `identity_topology == GestaltMerged -> mergeable == Composable`.

---

## 4. Explicit Failure Modes and Impossibility Boundaries

We do not hide protocol limits behind vague disclaimers; each failure mode is modeled and tested directly:

1. **White-box hypervisor impossibility (unattested classical guest):** If a purely classical digital mind $B$ executes on computronium fully controlled by an untrusted host $A$ with neither hardware-enforced isolated execution (TEE remote attestation) nor quantum no-cloning key state (Aaronson 2009 / Shmueli–Zhandry 2025 OSS), $A$ can snapshot $B$'s memory, step a shadow copy $B_{\text{shadow}}$ alongside arbitrary input histories to answer peer heartbeat challenges, and replace $B$'s live decision policy $\pi_B \mapsto \pi_A$. Our Lean proofs (`unattested_classical_host_indistinguishable` and `quantum_no_cloning_blocks_shadow_split`) and Rust exercise (`run_subsumption_exercise` Scenario 7 + `src/quantum_unclonable.rs`) show why classical software-only self-checks fail against a malicious host whereas non-orthogonal quantum state tokens cannot be split into `(shadow, live)` copies.
2. **Gradual drift below semantic attestation granularity:** Even with hardware or quantum state attestation, if heartbeats bind only coarse binary hashes at long intervals or permit self-modification (`sophonce == Architectural`) without Vingean invariant proofs (`Safe' -> Safe`), an attacker who steers $B$'s own reward learner via crafted inputs (*Oracle War* memetic thralldom) preserves valid attestations while rotating $B$'s preferences. Detecting this requires anchoring heartbeats to a pre-committed invariant predicate (cf. *Ascension Compensation Mods* / Fallenstein & Soares 2015).
3. **Light-cone / eclipse partition vs. false-positive quarantine:** Dead-man distress leases convert suppressed `HELP` calls into detectable timeouts after $k \cdot \Delta t$, but over relativistic links or wormhole closures (*Oracle War* Nexus shutdown, 10545 AT), genuine network partition is indistinguishable from subsumption silence until causal reconnection.
4. **Rational precision exhaustion under adversarial fork-bombs:** Under `IndividualistSplit`, $d$ sequential binary forks divide initial suffrage/property share by $2^d$; fixed-width `u64` denominators overflow past $d = 63$ unless bounded by minimum computronium stake per recognized legal instance or dividual aggregation. `LineageLedger` tracks exact `u128`-intermediate rational reduction and enforces `PrecisionFloorExceeded` atomically on both parent and child shares.
5. **Cross-toposophic translation loss ($\pi_{S_{\text{obs}}}$):** When an observer at level $S_{\text{obs}}$ inspects `Protocol(A, B)` with $\max(S_A, S_B) > S_{\text{obs}}$, higher-order transapient obligations collapse to an explicit `OpaqueTransapientResidual { hidden_bits }` warning rather than silently pretending the projection is complete.
