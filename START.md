# Start

## The problem

What do minds of very unequal power owe each other—and what do **consent, harm, containment, and verification** mean across that gap?

In Orion's Arm, Stephen Inniss's *Sentient Rights Protocols* ([Find 54](sources/47-claude-orions-arm.md)) are described not as a single code of law, but as a metadocument that defines the interaction and hazard space inhabited by very different beings—minds that differ sharply in reasoning power, clock speed, observation horizon, substrate custody, and copyability—and translates or synthesizes obligations relative to an explicit normative constitution.

A table of booleans from descriptive capacity flags to pre-named wrongs (`nonConsensualRewrite`, `arbitraryKillOrErase`) is not such a generator: descriptive capacities alone do not uniquely entail norms, and naming an action "non-consensual" assumes the exact judgement that needs to be established across a capability gap.

## The programme

Following and sharpening [GPT-6 Astra's programme](reviews/2026-11-28-astra-proposal.md) (see [our critique and architectural synthesis](reviews/2026-11-28-programme-critique.md)), `sentient-rights` separates four things that must be authored independently and connected by machine-checked theorems:

1. **Operational encounter games (`Core/Encounter`):** Multi-party, resource- and clock-sensitive imperfect-information games $M$ specifying who controls which physical/computational moves, what each party can observe (as a many-to-one quotient $\pi_i$, not a hidden-bit count), relative execution speeds, scarce continuation stocks, and candidate subject hypotheses—with zero normative labels in action names.
2. **Explicit constitutions and dynamic legal state (`Core/LegalState`, `Core/Constitution`):** Non-neutral normative commitments protecting welfare, meaningful refusal, history-sensitive standing under injury or dependence (anti-disabling; cf. UN CRPD Art. 12), Kanger–Lindahl–Sergot / Hohfeldian agency and competence transitions, scoped revocable powers, immunities, and reparative duties after violation.
3. **Obligation and custody synthesis (`Synthesis/`):** Generating direct actor duties *and* independent custodial preconditions as necessary and sufficient conditions on realizations of constitutional protections ($W = \nu X. F(X)$), emitting constructive adversarial counterstrategies whenever an enforcement promise is unrealizable, and deriving new duties (such as transfer reserves or clock-gap standstill windows) purely from operational parameters without adding rule branches.
4. **Verification, refinement, and impossibility boundaries (`Refinement/`, `ConsentAndBounds/`):**
   - *Alternating simulation* (Alur–Henzinger–Kupferman–Vardi 1998) preserving who owns protected choices across hosting and migration, where public-trace equivalence provably fails.
   - *Epistemic-quotient consent & interactive verification* (Goldwasser–Kalai–Rothblum 2008 / independent non-colluding fiduciaries) characterizing when a weaker mind can validly verify consequences across an observation gap and when steering makes raw sign-off vacuous.
   - *Two-regime adaptive shadow masquerade* under total channel mediation (compute slack & light-lag uncertainty vs. physical saturation) paired with constructive custodial transfer realization.
   - *Copying, internal patients, and diagonal incompleteness:* separating continuation graphs, indivisible patient standing, and scarce political weight; refuting pure output-extensionality for computations that instantiate internal patients; and proving bounded-capacity diagonal protocol incompleteness.
