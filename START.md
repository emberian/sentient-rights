# Start

## The first hard problem

Read find 54 for what the article actually specifies about the generator. Then write the smallest version: a set of capacities, two minds described by them, and the function from that pair to a set of obligations, with subsumption as the first thing it must forbid.

## Where the implementation lives and what opens next

- **First hard problem (built & machine-checked):**
  - Primary-source specification vs. commentary: [`sources/CHECKED.md`](sources/CHECKED.md) and [`DESIGN.md`](DESIGN.md).
  - Core capacity vocabulary, Hohfeldian algebra, and obligation generator: [`lean/SentientRights.lean`](lean/SentientRights.lean) and [`src/capacities.rs`](src/capacities.rs), [`src/jural.rs`](src/jural.rs), [`src/generator.rs`](src/generator.rs), cross-checked bit-for-bit over >140,000 judgements in [`tests/lean_rust_equiv.rs`](tests/lean_rust_equiv.rs).
  - Human & sophont declarations recovered and audited: [`src/declarations.rs`](src/declarations.rs) (UN UDHR 1–30 and OA UDSR I–XIV).
- **Coupled hard problems implemented in `src/`:**
  - Copy resolution, conserved fractional suffrage/title, and quantum unclonable policies (`Find 44`): [`src/lineage.rs`](src/lineage.rs) and [`src/quantum_unclonable.rs`](src/quantum_unclonable.rs).
  - Active anti-subsumption heartbeats, dead-man leases, and Shamir backup vaults (`Find 45`): [`src/subsumption.rs`](src/subsumption.rs).
  - Prohibited computations and `CommitSequesterReveal` causal oracle audits (`Find 55`): [`src/oracles.rs`](src/oracles.rs).
  - Vingean ascension simplex and comp-mod floor (`Find 39`): [`src/ascension.rs`](src/ascension.rs).
  - Protocols of Tribehood and Shamir-gated clean fission (`Find 42`): [`src/tribemind.rs`](src/tribemind.rs).
  - Cyberdemocracy endogenous preference decay and dissent provocation (`Find 56`): [`src/cyberdemocracy.rs`](src/cyberdemocracy.rs).
  - Light-cone interstellar contract viability across forked lineages (`Find 52`): [`src/econometrics.rs`](src/econometrics.rs).
- **Open next frontiers (`Find 40` & `Find 57`):**
  - *Ascension Maze* (`Find 40`): open-ended representation-shift task synthesis where stage $n$ provably defeats fixed-representation search from stage $n-1$.
  - *Baseline Reserves* (`Find 57`): multi-generational closed-population viability vs. inhabitants' sequential likelihood-ratio detection of covert steward interventions.
