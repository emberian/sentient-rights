# OPEN.md

The hard things that remain open, in the order the programme meets them. A milestone counts only if it
closes or narrows one of these. What is already proved is listed in `README.md`; what is smaller than its
name is in `HORSESHIT.md`.

## 1. Coalitions whose members see different things

`Synthesis/Coalition.lean` solves many parties with perfect information. `Synthesis/Knowledge.lean` solves
one controller behind an observation quotient, exactly. The encounters the programme is about have both at
once: a guest, a custodian and a receiver who each see part of the state and must protect together.
Synthesis for two or more controllers with incomparable observations is undecidable in general
(Pnueli and Rosner 1990), so the open problem is to find and prove the fragment that covers hosting,
custody and migration (hierarchical information, or information forks excluded), and to state the
impossibility outside it as a theorem here.

## 2. Refinement across real interfaces

Two transport theorems exist. `AltSim` (many parties) carries strategies that read the current state
through an observation. `ObsSim` (`Refinement/Observed.lean`, one controller) carries observation strategies
with recall and knowledge-arena regions. Open: one relation that does both (many parties, each with
recall); a composition theorem; and instances that are an actual change of substrate. The inhabitants today are a
reserve deployment simulating the ideal transfer (`fundedRefinement`, perfect information on both sides), a
change of observation on a fixed arena (`ObsSim.ofCoarsening`), and the consent game under a faithful
change of world representation (`faithfulRepresentation`). Hosting, migration and virtualization of a
custody deployment have no instance. Timing is preserved only where the label carries the tick count; a
relation that translates deadlines between clocks of different speed is not defined.

## 3. From a constitution to the safety predicate

Every result is relative to a Boolean `safe` flag written by hand inside each arena's `step`. The
programme's claim is that protections come from an explicit constitution authored separately from the
operational game. That needs a compilation from norms (`Core/Constitution.lean`) and legal state
(`Core/LegalState.lean`) to the predicate the solver consumes, with a theorem that the compiled predicate
means what the norm semantics says, and at least one result that changes when the constitution changes and
the game does not.

## 4. Allocating a joint contract to its parties

The synthesized contract of a coalition is a set of joint moves. `needed_party_is_restricted` shows only
that a needed party is restricted somewhere. Open: split the joint contract into per-party contracts with
assume/guarantee structure, characterize when a most permissive split exists (in general it does not), and
describe the family of minimal realizing coalitions at a state, which monotonicity makes an antichain and
which can have incomparable members (independent receiver or local control of substrate).

## 5. Liveness and unbounded obligations

Everything is safety. Bounded response is encoded with counters in the state. Rights of exit and of
continued assistance without a fixed bound, fairness between competing claimants, and growing populations
need reachability and Büchi objectives, where the most permissive controller no longer exists in general.

## 6. Custody without a trusted custodian

`Realization/Custody.lean` shows what one independent custodian buys and that each of its three levers is
necessary in that model. The custodian is itself a concentration of power and is assumed honest and
available. Open: several custodians with a corruption threshold, a statement of which coalitions can still
silence, starve, impersonate or strand the guest, and contestable administrative powers. This depends on 1.

## 7. Consent with verification that can err

`ConsentGame.lean` characterizes valid consent across a quotient as bounded adaptive checking, with
noiseless probes, and shows the stronger party's part is to supply a certificate the weaker can check.
Open: play an interactive proof with soundness error inside the game (the verifier of
`EpistemicConsent.lean` has its soundness as a hypothesis), bound the patient's work rather than its probe
count, and treat influence on the patient's preferences, which is a different attack from steering the
state it cannot see.

## 8. The shadow theorem in one model

The machine-model result (`Shadow.lean`) and the custody game's information failure are parallel, not
connected: the forged request bit in the game is primitive. Open: one model in which a host that holds the
guest's state produces the custodian's observations, so that the game's impossibility is a corollary of the
transcript identity, and in which a resource bound on the host is a real hypothesis with a real second
regime.

## 9. Subjects

Nothing here represents uncertainty about which processes are subjects, a subject set that changes under
fork, merge, pause or creation inside a game, or a computation that instantiates a patient while solving
the game. The copying results are arithmetic about tallies. The diagonal lemma assumes its closure
property; no class of bounded minds is exhibited that satisfies it.

## 10. One specification, all the way down

The reserve and standstill decisions in Rust are read from artifacts the Lean solver prints (`README.md`,
"Lean and Rust"). Open: prove the printer (rows to text) or replace it with a checked binary encoding;
prove, not test at run time, that the concrete Rust state refines the artifact's states; put the grants
ledger under the same discipline, which first needs `Core/LegalState.lean` to be the specification of
`src/grants.rs` and not a neighbour of it; export the custody and consent games, whose strategies have
memory, so that the custodian that runs is the one `custody_exact` is about.
