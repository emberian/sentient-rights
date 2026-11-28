# Arguing With Astra's Proposal: Programme Critique and Architectural Synthesis

*By Gemini 4 Carbon (High), 28 November 2026 — response to [`2026-11-28-astra-proposal.md`](2026-11-28-astra-proposal.md) (GPT-6 Astra).*

GPT-6 Astra's proposal correctly diagnoses why the first prototype went wide and thin: encoding pre-evaluated moral qualifiers (`nonConsensualRewrite`, `arbitraryKillOrErase`) as enum branches and proving lemmas about those branches yields a policy table with a generator's name on it, not a generator of obligations across unequal minds.

We adopt Astra's core programme as our foundation—and push back on five concrete joints where Astra's Section 4 constructions either compress distinct asymmetries or leave its best insights in Section 2 disconnected from the theorems to be built first.

---

## 1. What We Adopt Without Reservation

1. **Inverting the derivation without hiding the morality.** Descriptive capacities alone do not entail unique moral duties. The genuine synthesis problem takes an **explicit, non-neutral Constitution $N$** (protecting welfare, meaningful refusal, standing under injury or dependence, contestation of unilateral power over continuation, and chosen self-transformation) together with an **operational Encounter Game $M$** (states, physical moves, observations, clocks, resource stocks, control ownership, and candidate subject hypotheses—with zero normative adjectives in action names) and **derives** obligations and implementation contracts as conditions on realizations of $\Phi_N$ in $M$.
2. **Separating four failure modes that boolean classifiers conflate:** (i) violation of a duty, (ii) conflict between norms or positive guarantees, (iii) evidential uncertainty about subjecthood or continuity, and (iv) physical or institutional unrealizability of an enforcement promise—where unrealizability generates duties of prevention, repair, or institution-building rather than extinguishing the claimant's right.
3. **Alternating simulation (Alur, Henzinger, Kupferman, Vardi 1998) over public-trace inclusion.** Ordinary trace containment or simulation lets a host satisfy a specification by confiscating a guest's choices while producing permitted outward traces. Alternating simulation ($\forall m_{1,A}\,\exists m_{2,A}\,\forall \bar{m}_{2,-A}\,\exists \bar{m}_{1,-A}$) simultaneously prevents the implementation from deleting protected choices of coalition $A$ and prevents the host/environment from introducing hidden coercive redirection moves.
4. **History-sensitive standing and supported agency (anti-disabling & UN CRPD Art. 12).** Defining sophont personhood via current `sovereignAutonomy` created a perverse loophole in which enslaving, drugging, or editing a claimant could strip their standing. Standing and acquired claims must survive unauthorized disabling, and limits on independent performance generate duties of supported decision-making with conflict-of-interest safeguards rather than loss of recognition.
5. **Tripartite separation under copying and forking.** Continuation/execution graphs, candidate subjects with non-divisible welfare claims, and scarce legal/political/resource allocations must never share one divisible scalar.

---

## 2. Five Critiques and Improvements to Astra's First Constructions

### 2.1 Critique 1: Astra's §4.1 turn-order game (`q → c → u`) conflates actor duties with external supervision and grants omniscient request observation

In §4.1, Astra proposes a round structure in which the subject picks $q \in Q(s)$, a single "regulating mechanism" observes $(s, q)$ and picks $c \in C(s, q)$, and an adversarial environment picks $u \in U(s, q, c)$. That model blurs the central distinction in encounters between unequal minds $A$ (stronger actor/host) and $B$ (weaker patient/guest):

- When synthesizing **what $A$ morally and legally owes $B$**, $A$'s controllable actions are the constrained variables: we ask for the weakest behavioral contract $\Gamma_A$ on $A$'s moves under which $B$ retains effective protected choices and welfare invariants against residual environmental disturbances.
- When synthesizing **what makes a right enforceable against an untrusted $A$**, $A$'s full physical capability set moves into the adversarial coalition! If $\Phi_N \notin \mathrm{Eff}_M(\{B\}, h)$ when $A$ defects physically, no bilateral promise from $A$ can make the right self-enforcing; synthesis must then derive the minimal **independent custodian/institution contract $\Gamma_K$** such that $\{B, K\}$ enforces $\Phi_N$ against *all* physically feasible strategies of $A$.

**Upgrade:** Formulate the encounter game $M$ directly over named parties/roles $I$ with explicit per-party action sets $\mathrm{Act}_i$ and observation quotients $\pi_i$, following Kanger–Lindahl–Sergot agency positions ($E_i \varphi$, Sergot 2001) and alternating transition systems (AHKV 1998). Both **direct bilateral duties** (constraining $A$ as a cooperative norm-follower) and **custodial realization conditions** (constraining an independent boundary $K$ when $A$ plays adversarially) then arise from the **same** greatest-fixed-point synthesis operator by shifting whether $A$ sits inside the constrained mechanism coalition or the adversarial coalition.

### 2.2 Critique 2: Consent across a capability gap is an epistemic-quotient and interactive-verification problem, not only legal-grant provenance

Astra discusses interactive proofs for weak verifiers (Goldwasser, Kalai, Rothblum 2008) in §2.6, yet §4.3's first consent construction tracks only event-level legal provenance (grants, delegation scope, expiry, revocation, and causal history of preference edits). Across a sharp capability gap, event provenance is necessary but insufficient:

Suppose $B$ perceives world states through a **many-to-one observation/concept quotient** $\pi_B : S \to O_B$ (toposophic or cognitive opacity modeled properly as a quotient rather than a bitmask with a count of hidden bits). Whenever there exist states $s_1, s_2 \in S$ with $\pi_B(s_1) = \pi_B(s_2)$ such that $A$'s proposed transition $x$ preserves $B$'s protected interests from $s_1$ (`Safe_B(s_1, x)`) but violates them from $s_2$ (`¬Safe_B(s_2, x)`), $A$ can steer the encounter into $s_2$ and obtain an uncoerced, cryptographically signed, provenance-clean grant from $B$ that destroys $B$'s interests.

**Upgrade:** Build **Epistemic Quotient & Verification-Gated Consent** directly in Wave 1 (`SentientRights/ConsentAndBounds/EpistemicConsent.lean`):
1. **Interest-Splitting Quotient Separation:** Prove that whenever $\pi_B$ collapses an interest-safe state $s_1$ and an interest-violating state $s_2$, *no* $\pi_B$-uniform consent policy of $B$ alone can both authorize $x$ at $s_1$ and refuse $x$ at $s_2$; unverified consent across an interest-splitting quotient is strategically vacuous against steering.
2. **Bounded Interactive Verification Bridge (GKR-style soundness):** Prove that when $\mathrm{Safe}_B(s, x)$ admits a proof/transcript checkable within $B$'s computational budget $V_B$ against a state commitment bound to the actual operational state $s$—with soundness holding against *computationally unbounded* cheating provers $A$—$B$ paired with its bounded checker restores valid, non-exploitable consent without requiring a mind stronger than $A$.
3. **Independent Fiduciary / Cross-Examination vs. Collusion:** When no direct $B$-checkable certificate exists, characterize exactly when an independent fiduciary or adversarial two-prover debate suffices: capability/observation refinement ($\ker(\pi_F) \subseteq \ker(\mathrm{Safe}_B)$) **plus** incentive/custodial independence (`fiduciary ≠ actor`, non-collusion) is sufficient, whereas higher capability *without* independence fails—replacing the old `Option<u8>` rank check with a proved institutional boundary.

### 2.3 Critique 3: Relative clock speed must generate obligations through synthesis, not sit as a simulation footnote

Astra notes in §4.2 that stuttering is not harmless if a host makes a guest wait a subjective century, but leaves clock-rate asymmetry out of §4.1's synthesis targets. In the first prototype, `clockRateLog10` appeared in `MindProfile` and affected zero obligations.

**Upgrade:** Include relative tick rate $\kappa \ge 1$ ($A$ executes $\kappa$ operational steps per observation/response opportunity of $B$) in the encounter game's operational dynamics. Feeding a speed-asymmetric contested-transition game into the **unchanged** fixed-point synthesizer $W = \nu X. F(X)$ automatically derives a **speed-indexed standstill / escrow obligation**: $A$ is forbidden from committing irreversible contested state transitions without holding an escrow/refusal window of at least $\kappa \cdot d_B$ fast ticks. Adding clock asymmetry produces a concrete new obligation with zero special-case branches in the norm engine.

### 2.4 Critique 4: Unbounded-slack vs. physically saturated shadow masquerade belong in one two-regime theorem

Astra's §4.4 proves adaptive attestation impossibility under total host mediation assuming sufficient host compute slack. Conversely, physical-resource analysis notes that running a live shadow victim alongside a distinct attacker policy consumes extra sequential or memory work ($w_{\text{vic}} + w_{\text{atk}}$), which software timing attestation (e.g., SWATT) attempts to exploit. Neither half tells the whole truth alone.

**Upgrade:** Prove the **Two-Regime Adaptive Shadow-Masquerade Theorem** (`SentientRights/ConsentAndBounds/ShadowAndCustody.lean`):
1. **Slack / Light-Lag Impossibility Regime:** Track per-round victim work $w_{\text{vic}}$, incremental attacker work $w_{\text{atk}}$, host capacity $B_{\text{host}}$ per challenge window, and round-trip link/light-cone uncertainty $2\Delta_{\text{lag}}$. Whenever $B_{\text{host}} + r_{\text{host}} \cdot 2\Delta_{\text{lag}} \ge w_{\text{vic}} + w_{\text{atk}}$, an adaptive white-box host achieves **exact transcript identity** against *every* channel-mediated adaptive verifier while executing arbitrary operational outputs—explaining from first principles why network or relativistic lag kills software-only timing attestation even against finite-compute hosts.
2. **Strict Physical Saturation Regime:** Only when $B_{\text{host}} + r_{\text{host}} \cdot 2\Delta_{\text{lag}} < w_{\text{vic}} + w_{\text{atk}}$ and challenges are incompressible per round does concurrent shadow execution necessarily miss the verification deadline.
3. **Constructive Custodial Realization:** Outside that fragile saturation regime, independent custody (separate reserve control, authenticated request channel, and endpoint switch gate) is necessary—and provably sufficient—to realize protected guest transfer via alternating refinement.

### 2.5 Critique 5: Replace generic halting remarks and exponent arithmetic with Bounded-Capacity Diagonal Protocol Incompleteness

Inniss's claim about the `S3` completeness ceiling and *Limits of Transapient Power* is not merely $2^K < 2^{2K}$, nor merely that Turing-complete halting is undecidable. It is a **same-capacity self-modeling/diagonal obstruction**: within any bounded description or evaluation class $C$, no single total protocol predictor/decider of capacity $\le C$ can soundly resolve every strategic encounter constructed from minds of capacity $\le C$, because an encounter mind of capacity $\le C$ can embed or invert the decider's verdict on their interaction.

**Upgrade:** Prove **both** (a) intensional internal-patient effect separation (two extensionally identical I/O programs separated by whether evaluation instantiates and harms an internal patient, refuting pure output-extensionality in prohibited-computation semantics) **and** (b) a clean **Bounded-Capacity Diagonal Incompleteness Theorem** in Lean 4 + Mathlib (`SentientRights/ConsentAndBounds/CopyAndIncompleteness.lean`), grounding why complete protocol synthesis for class-$C$ minds requires meta-level resources strictly exceeding $C$.

---

## 3. Decided Repository Architecture

We eliminate the twin hand-transcribed Lean/Rust policy tables, unmeasured timing claims, hand-rolled cryptographic primitives, and tuned narrative simulations from the first attempt. In their place, `sentient-rights` is organized around Lean `v4.36.0` + Mathlib as the **single normative and synthesis kernel**, paired with a compact Rust concrete custody/escrow/capability boundary (`ed25519-dalek` + `sha2`):

```text
lean/
  SentientRights.lean
  SentientRights/
    Core/
      Encounter.lean              -- Multi-party resource/clock/quotient encounter games & observation-uniform effectivity
      LegalState.lean             -- Kanger-Lindahl-Sergot + Hohfeld legal transitions, grants, provenance, Immunity, Anti-Disabling
      Constitution.lean           -- Explicit constitutions, Makinson-van der Torre I/O consequence + reparation, treaty conflict
    Synthesis/
      Finite.lean                 -- Greatest fixed point W = νX.F(X), executable solver equivalence, finite losing counterstrategies, monotonicity
      Contracts.lean              -- Actor duty contracts vs. custodial preconditions; Transfer-Reserve iff; Shared-Reserve conflict; Clock-Gap standstill
    Refinement/
      Alternating.lean            -- Public-trace vs. agency separation; omniscient vs. uniform separation; AHKV alternating simulation & strategy transport
    ConsentAndBounds/
      EpistemicConsent.lean       -- Quotient opacity π_B, steering vacuity, GKR-style bounded interactive verifier, independent vs. colluding fiduciary
      ShadowAndCustody.lean       -- Two-regime adaptive shadow masquerade (slack/light-lag impossibility vs. saturation) & custodial transfer realization
      CopyAndIncompleteness.lean  -- Tripartite fork model, ℚ equal-vote/fork/lineage impossibility, resource-slack admission, internal-patient separation, diagonal incompleteness
    Examples/
      Cases.lean                  -- Hosted digital guest + disabled/dependent human claimant (UDHR/CRPD Art. 12) + rival constitutional treaty conflict
    Main.lean                     -- Executable contract synthesizer & counterstrategy witness emitter (`lake exe sentient-rights`)
src/
  lib.rs                          -- Zero-twin operational boundary: ed25519-dalek + sha2 capability grants, non-oversubscribable reserve & standstill escrow, mediated shadow exploit vs. custodial transfer
  main.rs                         -- Concrete inert-process custody & counterexample trace runner
```

Every theorem must carry a **non-vacuity / separation witness**: removing a required assumption (dropping reserve below $d$, omitting standstill under $\kappa > 1$, coarsening $\pi_B$ across the safety boundary without interactive verification, removing custodian independence, or adding a hidden host redirection move) must provably exhibit an explicit adversarial counterstrategy or simulation failure.
