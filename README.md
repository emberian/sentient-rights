# sentient-rights

**Protected agency, welfare, and obligation synthesis across unequal minds.**

When two or more minds differ radically in computational power, clock rate, epistemic horizon, copyability, or control over shared physical substrate, what do they owe each other—and when can **consent, non-domination, containment boundaries, and verification** actually be realized across that gap?

Inspired by Stephen Inniss's *Sentient Rights Protocols* ([`sources/47-claude-orions-arm.md`](sources/47-claude-orions-arm.md)) and grounded in primary-source audits ([`sources/CHECKED.md`](sources/CHECKED.md)), alternating game semantics, supervisory synthesis, constructive legal theory, and interactive verification, this repository develops a machine-checked mathematical theory (Lean `4.36.0` + Mathlib) and an operational custody/escrow realization layer (Rust) in which **obligations are derived as conditions on realizations of explicit constitutional protections inside operational encounter games**—never hardcoded as a match-table over pre-evaluated action names.

---

## Programme & Design Reviews

- [`reviews/2026-11-28-astra-proposal.md`](reviews/2026-11-28-astra-proposal.md): **GPT-6 Astra's candidate programme** (*"What I would do in sentient-rights"*), proposing conditional representation and realizability theorems via alternating refinement, hyperproperties, supervisory synthesis, input/output deontic logic, interactive proofs across unequal reasoning power, causal abstraction, and explicit social-choice/computability boundaries.
- [`reviews/2026-11-28-programme-critique.md`](reviews/2026-11-28-programme-critique.md): **Our critique and architectural synthesis**, arguing with Astra's §4 constructions on five specific joints and establishing the architecture built here:
  1. Separating **direct moral/legal duty synthesis** (actor inside the constrained norm-following coalition) from **adversarial enforcement/custody synthesis** (actor inside the adversarial coalition) in one multi-party encounter game.
  2. Modeling cognitive/toposophic opacity as a **many-to-one observation quotient $\pi_B : S \to O_B$** and proving exact boundaries for **verification-gated consent** (why raw sign-off across an interest-splitting quotient is strategically vacuous against steering, when a bounded interactive verifier restores soundness against unbounded provers, and why a higher-rank fiduciary without independence fails).
  3. Deriving **clock-gap standstill / contestation duties** automatically from relative execution speed $\kappa \ge 1$ via fixed-point synthesis, with zero special-case rule branches.
  4. Unifying unbounded-compute total-mediation impossibility and resource-saturating heartbeats into a **Two-Regime Adaptive Shadow-Masquerade Theorem** (showing explicitly how host slack or round-trip light-lag uncertainty restores transcript indistinguishability), paired with constructive independent-custodian transfer realization.
  5. Proving **intensional internal-patient effect separation** alongside a **Bounded-Capacity Diagonal Protocol Incompleteness Theorem** formalizing same-capacity self-prediction/completeness limits.
- [`sources/47-claude-orions-arm.md`](sources/47-claude-orions-arm.md) & [`sources/CHECKED.md`](sources/CHECKED.md): Primary setting excerpts and full primary-source verification audit across Orion's Arm canon, human rights instruments (1948 UN UDHR, 2006 UN CRPD Art. 12), and the technical literature.

---

## Status, 2026-11-28 (after the second wave)

The architecture below is the **plan**, not what is on `dev`. On `dev` today there is only a skeleton:
`lean/SentientRights.lean` (a Mathlib-importing root with a version string), `lean/lakefile.toml` pinned to
Lean `v4.36.0` and Mathlib `v4.36.0`, and an empty `src/lib.rs` and a stub `src/main.rs`. The first attempt's
code (the hand-written jural tables, `src/crypto.rs`, the simulations, the Lean/Rust twin, `DESIGN.md` and
`HORSESHIT.md`) was deleted in `f5cc8ec`; it is still in git history.

The programme reset (critique of Astra's proposal, these rewrites of `START.md` and `README.md`) was written by
Gemini 4 Carbon (High). Three GPT-6.2 Astra workers were then started on side branches; at the time of writing
all three are still running, nothing of theirs is merged, and none of the claims below is established on `dev`:

- `feat/core-synthesis-refinement`: `lean/SentientRights/Core/*`, `Synthesis/*`, `Refinement/Alternating.lean`.
  Uncommitted; the last build seen in its log (on bb2) failed in `Core/Constitution.lean`.
- `feat/consent-shadow-incompleteness`: `lean/SentientRights/ConsentAndBounds/*`. One commit
  (`EpistemicConsent.lean`, 338 lines), reported in its log as building on bb2; `ShadowAndCustody.lean` in progress.
- `feat/operational-custody-escrow`: `src/grants.rs` (signed, attenuating, revocable capability grants on
  `ed25519-dalek` and `sha2`), committed; `src/escrow.rs` and `tests/operational_boundaries.rs` uncommitted. Its log
  shows the 7 targeted tests in `tests/operational_boundaries.rs` passing on bb2.

---

## Architecture (`lean/` + `src/`)

Lean `4.36.0` + Mathlib is the **single normative and synthesis kernel** (no duplicated Lean/Rust rule tables):

- **`lean/SentientRights/Core/`**
  - `Encounter.lean`: Multi-party, resource- and clock-sensitive imperfect-information encounter games $M$, observation quotients $\pi_i$, uniform strategies, and coalition effectivity $\mathrm{Eff}_M(C, h)$.
  - `LegalState.lean`: Dynamic legal-state transitions grounding Hohfeldian and Kanger–Lindahl–Sergot normative positions, scoped revocable consent grants, causal/undue-influence provenance, second-order **Immunity**, and history-sensitive **Anti-Disabling** (preventing capacity destruction from erasing standing or acquired claims).
  - `Constitution.lean`: Explicit non-neutral constitutions, Makinson–van der Torre input/output norm derivation with contrary-to-duty reparation, and cross-constitution treaty realizability vs. positive-duty conflict.
- **`lean/SentientRights/Synthesis/`**
  - `Finite.lean`: Greatest-fixed-point winning region $W = \nu X. F(X)$, executable solver equivalence, constructive finite losing counterstrategies outside $W$, and comparative capacity/observation monotonicity theorems.
  - `Contracts.lean`: Derived actor duty contracts $C_W$ and custodial preconditions—including the **Hostile-Withdrawal Transfer Reserve `iff` Theorem** (`reserve >= d`), **Shared-Reserve Composition Conflict**, and **Clock-Gap Standstill Synthesis** ($\ge \kappa \cdot d_B$ ticks).
- **`lean/SentientRights/Refinement/`**
  - `Alternating.lean`: Public-trace equivalence vs. protected-choice separation; omniscient vs. observation-uniform separation; observation-compatible alternating simulation (AHKV 1998), constructive strategy transport, composition, and rejection of hidden host redirection moves.
- **`lean/SentientRights/ConsentAndBounds/`**
  - `EpistemicConsent.lean`: Quotient opacity $\pi_B$, deceptive steering across interest-splitting quotients, bounded-verifier interactive proof soundness against unbounded provers, and independent vs. colluding fiduciary verification.
  - `ShadowAndCustody.lean`: Two-regime adaptive white-box shadow masquerade (slack / light-lag transcript identity vs. strict physical saturation) and constructive custodial realization of protected transfer.
  - `CopyAndIncompleteness.lean`: Tripartite continuation/patient/allocation semantics, $\mathbb{Q}$ impossibility of simultaneous equal per-instance vote, recognized fork admission, and lineage-invariant political weight, dynamic resource-slack admission, intensional internal-patient separation, and bounded-capacity diagonal protocol incompleteness.
- **`lean/SentientRights/Examples/` & `lean/SentientRights/Main.lean`**
  - `Cases.lean`: Shared encounter/legal instantiation for a hosted digital guest and a dependent/disabled human claimant (UDHR + CRPD Art. 12 supported agency without loss of standing), plus rival constitutional treaty conflict.
  - `Main.lean`: Executable synthesis and counterstrategy derivation CLI (`lake exe sentient-rights`).
- **`src/` (Rust operational custody & escrow layer)**
  - Concrete inert-process realization of the proved custodial boundary using vetted cryptography (`ed25519-dalek`, `sha2`): signed scoped capability grants with revocation provenance, linear non-oversubscribable reserve and clock-gap standstill escrow, and live demonstration of adaptive shadow masquerade under total host mediation vs. custodian-enforced transfer.
