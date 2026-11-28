> **Credit:** Authored by **GPT-6 Astra** (`gpt-6-astra`) on 2026-11-28 in response to an open design brief on what `sentient-rights` should become after its first prototype. Preserved verbatim as the candidate programme from which the current architecture begins; see [`2026-11-28-programme-critique.md`](2026-11-28-programme-critique.md) for our critique, structural refinements, and concrete synthesis targets.

# What I would do in sentient-rights

Proposal by Astra, 28 November 2026. Based on source inspection and reading, with no builds or changes to `/Users/ember/dev/`. The new theorems below are proposed targets, not claims of completed formalization.

My starting position is that the interesting object is a **theory of protected agency and welfare under unequal powers**, with a semantics for translating that theory between implementations and institutions. A table from capacity records to prohibitions is one possible output of such a theory. It is not the theory.

The programme should distinguish three questions that the first attempt repeatedly compresses into one:

1. What can happen to these beings, including what one can make another want, believe, remember, or become?
2. Given explicit normative commitments, which interests, choices, and legal positions must be protected, and who owes what to whom?
3. Under which physical, informational, computational, and institutional assumptions can those protections actually be realized?

The strongest approach I currently see combines games of imperfect information, relational program semantics, constructive legal reasoning, and cryptographic realization. The central product would be a family of conditional representation and realizability theorems, accompanied by impossibility results that identify what institutions and independent resources a right needs. It would not promise to obtain morality from a vector of descriptive capacities.

The primary setting source itself says the Protocols “define interactions rather than prescribing them.” It describes their use in translating different normative systems and explicitly denies that their use guarantees safety. That supports separating an interaction semantics from a particular rights constitution. The project's ambition can be stronger than the fiction, but that strengthening should be ours to defend. [Stephen Inniss, *Sentient Rights Protocols*](https://www.orionsarm.com/eg-article/485acf5ed292b).

## 1. The object I think we should build

### 1.1 A conditional theory, with a non-neutral constitution

Descriptive capacities do not uniquely determine obligations. Two communities can agree completely about a mind's ability to suffer, copy itself, and threaten its neighbours, yet disagree about slavery or redistribution. There is no contradiction in that descriptive agreement. A purported derivation of a unique moral code must have hidden a normative premise, restricted its models to the preferred conclusion, or changed the meaning of “derive.” This is a simple underdetermination argument, not a reason to stop.

I would make the moral commitments prominent. My preferred starting constitution protects welfare, meaningful refusal, continued standing under injury, and the ability to contest someone else's power over one's continued existence. It regards biological origin and computing speed as insufficient reasons for inferior basic standing. It allows chosen transformation; it does not make preservation of today's preferences the definition of survival. These are my commitments, not conclusions of a Lean kernel.

The nontrivial derivation runs in the other direction: **given those general commitments, derive the institutional and technical duties required by a particular distribution of capacities.** If a host can suspend a dependent mind, and the constitution protects that mind's effective exit, what must the host, transport system, prospective receiving host, and adjudicator provide? Which guarantees can substitute for one another? Which cannot? When is the promise impossible? That is a serious synthesis problem.

A useful mathematical signature is

\[
 \mathcal G_N(\mathcal C,E,h,J)
   = (\mathcal D,\mathcal P,\mathcal K,\mathcal U).
\]

Here:

- \(N\) is the openly chosen normative theory, including conflict and amendment rules.
- \(\mathcal C\) specifies the capacities and interfaces of an encounter, including infrastructure and possible coalitions.
- \(E\) is evidence, with uncertainty and the provenance of assertions.
- \(h\) is the relevant history: consent, manipulation, dependence, debts, promises, injuries, forks, and transformations.
- \(J\) is the current institutional state: jurisdiction, legal positions, adjudication powers, available remedies.
- \(\mathcal D\) contains directed and collective duties, privileges, powers, immunities, and their conditions.
- \(\mathcal P\) contains derivations connecting those positions to the premises.
- \(\mathcal K\) describes implementations and environmental assumptions under which the promised protections are realizable.
- \(\mathcal U\) records unresolved factual questions, normative conflicts, and unrealizable guarantees.

This is a specification of the desired object, not a claim that a total algorithm computes it. It should have executable fragments and a general semantics in which incompleteness is explicit. A violation, a normative conflict, insufficient evidence, and an impossible enforcement promise are four different things. In particular, an unenforceable prohibition remains a prohibition. Failure to realize a right can create duties of repair and institution-building; it must not automatically extinguish the right.

The first repository already passes an `Ontology` argument to its generator. Its problem is therefore not simply that it forgot normative premises. Its problem is that the ontologies, capacities, interactions, and resulting duties are mostly simultaneous stipulations. There is almost no intermediate structure through which the consequence could turn out differently from what the author expected.

### 1.2 Encounters are games with changing subjects

Start with an open, resource-sensitive transition system, interpreted as a game:

\[
 M=(S,I,\mathrm{Act},\delta,\mathrm{Obs},\mathrm{Own},\mathrm{Res},\mathrm{Subj},J).
\]

States need not be finite in the general theory. `I` names parties and institutional roles. `Own` assigns control of actions and resources; `Obs` specifies who can distinguish which histories; `Res` tracks time, energy, memory, communication, and other scarce resources. `Subj(s)` identifies the candidate subjects at state \(s\), under explicit theories of individuation. It can change when a mind is created, divided, merged, paused, injured, or restored. The transition relation describes what actions actually do, rather than accepting their names as descriptions of their effects.

A capacity is a claim about this structure: access to an observation, control of an intervention, ability to run a computation within a budget, possession of a non-copyable resource, or availability of a strategy. It is usually relational. “Can overwrite this guest's memory” needs a guest and a deployment; “can understand this disclosure” needs a disclosure and a decision. A scalar intelligence rank is at most an index for a family of assumptions. It is not a substitute for them.

For a coalition \(A\), define its effectivity at history \(h\) by

\[
 \mathrm{Eff}_M(A,h)
 = \{X \mid \exists\sigma_A\in\mathrm{Adm}_A\;
               \forall\sigma_{-A}\in\mathrm{Adm}_{-A},
               \mathrm{Out}(M,h,\sigma_A,\sigma_{-A})\subseteq X\}.
\]

`Adm` constrains strategies by observations and, where relevant, computation and memory budgets. In a stochastic version, replace the inclusion by an explicit probability requirement. An observation-based strategy must choose the same action at histories the player cannot distinguish. Otherwise a proof can quietly grant the weak mind information it does not possess.

A right is not identical to membership in this effectivity set: someone can have a legal claim despite having no power to enforce it. But effectivity gives a semantics for what an institution promises when it says the right is *effective*. For example, an effective right of exit requires a subject-controlled strategy for reaching a suitable independent continuation, under specified resource and adversarial assumptions. “The host eventually releases the subject” is a different property.

Welfare protection does not depend on being able to issue a request. A non-sapient patient, an unconscious person, or a temporarily disconnected guest can have interests protected by constraints on other parties' actions. Representation of those interests introduces duties and potential conflicts for an advocate; it does not transfer ownership of the patient to that advocate. The strategic account is one part of the rights semantics, not a reduction of every interest to choice.

Bilateral legal positions remain useful, but the encounter cannot be only a pair of minds. Two hosts can jointly disable the only exit route; a majority can overcommit one shared substrate; a creator can produce a population whose needs exceed all available provision. Every pairwise contract may appear satisfiable while their combination is impossible. Coalitions, resource constraints, and population changes belong in the original semantics.

### 1.3 Obligations should be generated as conditions on realizations

Let \(\Phi_N\) express the protections chosen by the constitution. Let \(\mathsf{Impl}(\mathcal C)\) be the possible institutions or enforcement mechanisms available with the encounter's capacities. Consider

\[
 \mathsf{Real}_N(\mathcal C)
 =\{K\in\mathsf{Impl}(\mathcal C):
       \forall H\in\mathsf{AdmissibleContexts},\;K\parallel H\models\Phi_N\}.
\]

A useful generator does more than list this set. It derives contracts explaining which parties must provide which actions, resources, evidence, and limits on interference for a member of this set to exist. It distinguishes a requirement common to every realization from one possible design choice. Exit might require either a genuinely independent receiving host or local control of sufficient substrate; it need not always require the particular hardware product the author happened to think of.

This invites the methods of contract synthesis, weakest preconditions, game solving, and supervisory control. But “weakest sufficient obligation” is not guaranteed to exist as one convenient formula or one greatest permissive controller. Different realizations can be incomparable. Arbitrarily mixing two safe controllers can destroy their guarantees, especially for liveness and properties relating possible executions. The general answer may be a family of contracts and impossibility conditions.

The research target is a representation theorem: for a stated fragment, the generated contracts characterize exactly the implementations that realize the chosen protections. Soundness alone permits a generator that bans everything. Completeness alone permits one that promises everything. A useful theorem needs both, plus an account of whose choices the realization preserves.

### 1.4 Five meanings that cannot be left inside booleans

**Consent.** Consent is the exercise of a scoped legal power by a particular subject through a process. It is not agreement predicted by another mind, a signed bit, intelligence parity, or the approval of someone still more intelligent. Its validity depends on authority, information relevant to the decision, absence of specified coercion or unauthorized preference manipulation, the practical ability to refuse, and the scope and timing of revocation. These requirements must be indexed to the decision; no one understands every implication of ordinary human action either.

A proof that a disclosure is true is not a proof that it was understood. A proof of understood consequences is not a proof that refusal was affordable. A proof of a signature is not a proof that the signer was the unmanipulated subject whose legal power was at issue. Supporting comprehension, independent advice, staged commitments, and reversible trials can be obligations of a stronger party. Whether irreversible self-transformation may waive future protections remains a constitutional question, with actual arguments on both sides.

**Harm.** At least three different objects are needed: welfare losses to possible experiencers, destruction of protected opportunities or agency, and violation of legal positions. An induced state of contentment can coexist with domination; an authorized operation can hurt without constituting the same wrong as assault. I would initially use a vector of protected interests and thresholds rather than one universal utility scalar. Comparisons and aggregation across very different minds need separate premises. None of this supplies a consciousness detector.

**Containment.** Physical hosting, spatial enclosure, being represented by a predictive model, being an active simulated subject, and being a component of a larger mind are distinct relations. A predictive model may or may not instantiate another patient. If it does, that patient's claims do not disappear because the original person authorized modelling. A composite may have claims alongside its members; a mereological description does not decide whose rights prevail. Neither public behaviour nor a hash identifies these relationships adequately.

**Verification.** Distinguish understanding a proposition, verifying a derivation, verifying that a particular computation occurred, and verifying that the measured computation is the one controlling the world. Stronger reasoners can provide proofs to weaker checkers. They cannot thereby make an inadequate proposition adequate, certify facts disconnected from the evidence channel, or supply a missing physical enforcement boundary. Conversely, computational weakness does not itself disqualify someone from valid consent or reliable verification.

**Subsumption.** I would begin with a family of wrongs involving unauthorized transfer or destruction of effective control over a subject's continuation, cognitive change, communications, or legal agency. This includes preserving a convincing public shell while eliminating the subject's control. It does not identify all incorporation, merging, education, treatment, or chosen transformation with a crime. The setting's own *Subsumption* article distinguishes unwilling incorporation from voluntary participation and calls the latter's volition problematic. A blanket ban on an action name misses precisely that problem. [Inniss, *Subsumption*](https://www.orionsarm.com/eg-article/481145f0db9eb).

### 1.5 Conditions I would demand of the theory

1. **No advantage from disabling a claimant.** A wrongdoer must not erase relevant standing or acquired claims by destroying the capacities used to recognize them. This is a history-sensitive requirement. It does not prohibit every legitimate change in legal capacity.
2. **Preserve protected choices, not just successful histories.** A compliant translation cannot silently move the choice from the subject to its host while preserving the outward result.
3. **Compositional protection.** Guarantees say what happens under delegation, concurrency, shared resources, nested simulations, and coalitions. Assumptions travel with the guarantee.
4. **Non-vacuity.** Require inhabited legal alternatives and realizable positive duties under the advertised assumptions. A system that indefinitely pauses everyone does not realize a constitution promising agency and welfare.
5. **Substrate invariance where warranted.** If a representation change preserves all normatively relevant properties and the relevant intervention structure, it preserves the corresponding legal conclusions. This is a conditional theorem. Declaring two systems behaviourally equivalent is not enough to establish equal welfare or identical subjects.
6. **Evidential humility without a loophole.** Unsupported assertions about sentience, consent, or independence cannot become facts merely because a powerful operator signs them. Uncertainty must produce a specified procedure, provisional protection, or residual question—not automatic absence of standing.
7. **Institutional consistency.** A legal power changes legal state according to an authorized transition rule. An immunity constrains such transitions. The existence of an immunity is not established by adding a second prohibition bit.
8. **Human specialization with real interpretive content.** Recover selected human protections under human facts and institutional assumptions, including children, disabled people, prisoners, dependants, and unequal expertise. Do not call a profile with all convenient flags switched on “human rights recovered.”

These conditions may conflict in unrestricted settings. Discovering the conflicts, rather than quietly resolving them in a data representation, is part of the task.

## 2. The methods that can get purchase

Here is the wide search, followed by my judgement about priority. These methods attack different joints of the problem. Combining their names does not combine their guarantees.

### 2.1 Alternating refinement and strategic logics: preserve who can choose

This is my first choice of semantic foundation. Ordinary simulation can establish that every observed implementation behaviour is allowed by a specification while letting an implementation remove the environment's choices. Alternating refinement distinguishes the moves of a component from the moves of its environment. Its quantifier order expresses that a component must accommodate the other's permitted choices, rather than obtain correctness by preventing them. Alur, Henzinger, Kupferman, and Vardi develop this distinction and its relationship to alternating temporal logic. [*Alternating Refinement Relations*, 1998](https://www.cs.huji.ac.il/~ornak/publications/concur98.pdf).

**Application:** a hosted mind's refusal, ability to communicate, selection of a successor, and exit must remain its choices through virtualization, migration, or delegation. A host that makes the right decision on every observed occasion may nevertheless possess the power to confiscate those choices.

**Target theorem:** a locally checkable, observation-compatible alternating simulation between two encounter games transports strategies realizing a specified fragment of protected-choice formulas. The strategy translation must respect the subject's information and resource budget. Then prove a composition theorem for the interfaces actually used by hosting and migration.

**Hard part:** observations, clocks, and computational budgets change across substrates. A mathematical strategy that uses information the subject cannot possess is not a right made effective. A target with additional hidden coercive moves must not pass refinement just because its public trace looks right. One-way simulation preserves a selected polarity of formulas; it does not preserve arbitrary negation or every coalition's powers. Multiple subjects also have conflicting choices. The theorem must name its coalition and logical fragment.

I would start with finite games because their exact solutions expose these problems, and then expand the semantics. I would not rename finite-state game solving “transapient reasoning.”

### 2.2 Hyperproperties and robust compilation: protect relationships between possibilities

Some protections compare executions: confidentiality, whether refusing changes one's treatment, whether a host can impersonate a subject, whether two implementations preserve the same alternatives. A predicate on one successful run cannot express all of this. Clarkson and Schneider formalize hyperproperties as sets of sets of traces and identify useful safety fragments. Their account of refinement also explains why reducing possible behaviours need not preserve every hyperproperty. [*Hyperproperties*, 2010](https://www.cs.cornell.edu/fbs/publications/Hyperproperties.pdf).

**Application:** represent dependence on private mental state; distinguish genuine authorized decisions from a process that reproduces their public appearance; preserve relational guarantees across compilation and deployment.

**Target theorem:** compilation preserves a named class of rights properties against every target context satisfying an explicit physical interface. A useful form is

\[
 (\forall C_s,\ C_s[P]\models R)
 \Longrightarrow
 (\forall C_t,\ C_t[\operatorname{compile}(P)]\models R'),
\]

with a justified translation of observations and subjects. Abate and colleagues' taxonomy of robust property preservation gives considerably better targets than a blanket claim of full abstraction. [*Journey Beyond Full Abstraction*, 2019 version, especially the robust-preservation definitions](https://arxiv.org/pdf/1807.04603).

**Hard part:** an ordinary public trace records too little about choice ownership and internal patients. Hyperproperties are not intrinsically restricted to public outputs; one can enrich their semantic objects. But enrichment must be justified. “All public traces match” cannot settle whether a hidden suffering simulation was run. Nor is every right a two-run safety property amenable to self-composition. Unbounded exit and continued assistance introduce liveness; effective agency introduces strategic structure.

This is a complement to alternating refinement, not a replacement for it.

### 2.3 Supervisory control, games, and contract synthesis: actually generate obligations

The constructive heart is synthesis. Starting with independently specified protected interests, derive restrictions and positive provision requirements on controllable actions. Ramadge and Wonham distinguish controllable from uncontrollable events and study when a supervisor can realize a desired language; under suitable hypotheses there is a supremal controllable sublanguage. That is a real antecedent of a law generator. [*Supervisory Control of a Class of Discrete Event Processes*, 1987](https://www.me.psu.edu/ray/me597DESandSymbolicDyn/ramadgeWonhamJan1987.pdf).

**Application:** derive what a host must provide, what it must be unable to do unilaterally, which events need independent custody, and where a promised protection has no realization.

**Target theorem:** in a finite fragment, the derived contracts are sound and complete for realizability, while preserving every admissible request of the protected subject. Section 4.1 gives the exact first construction. Extend from one supervisor to contracts allocated among hosts, recipients, guardians, and adjudicators.

**Hard part:** some events are physically uncontrollable; distributed actors have different information; positive duties consume resources; arbitrary mixtures of individually safe strategies can fail. The supremal-controller theorem from a particular safety setting cannot be exported unchanged to all rights, fairness, or population growth.

Schneider's analysis of execution monitoring provides a useful boundary: a monitor that observes a run and may terminate it cannot enforce arbitrary policies. Its safety-oriented characterization does not prove that other mechanisms cannot enforce more. [*Enforceable Security Policies*, 2000](https://www.cs.cornell.edu/fbs/publications/EnfSecPols.pdf). For a subject whose continued execution is itself protected, “terminate on doubt” may be the violation. The generator must synthesize support, transfers, or adjudication as well as refusals.

### 2.4 Deontic logic and legal powers: derive positions without confusing facts and norms

Hohfeld is worth keeping, provided his distinctions become semantics. A liberty to act does not automatically give a claim against another's interference. A power to alter a legal relation differs from both. Hohfeld also distinguishes operative legal facts from evidence of those facts—highly relevant when the repository treats authenticated messages as established consent. [*Some Fundamental Legal Conceptions as Applied in Judicial Reasoning*, 1913](https://persweb.wabash.edu/facstaff/helmang/phi213-1314S/phi213-txtbrwsr/Hohfeld/Hohfeld1913.html).

For a normative consequence relation, Makinson and van der Torre's input/output logic is a serious starting point. Norms are pairs taking conditions to required outputs, not ordinary material implications. Different closure operations make different commitments about reuse and reasoning by cases. Their constrained extension addresses conflicts by selecting appropriate subsets of generating norms. [*Input/Output Logics*, 2000](https://icr.uni.lu/leonvandertorre/papers/jpl00.pdf); [*Constraints for Input/Output Logics*, 2001](https://icr.uni.lu/leonvandertorre/papers/jpl01.pdf).

**Application:** distinguish physical possibilities, evidence about them, normative rules, exceptions, reparations after violations, and authorized changes to those rules. A violated duty should generate the appropriate reparative question rather than explode the logic or vanish because compliance is now impossible.

**Target theorem:** soundness and completeness of a small proof system for a chosen normative semantics; conservativity of its human specialization; correspondence between powers in that proof system and authorized transitions of juridical state. Add a result showing that a change in descriptive capacity cannot retrospectively extinguish an already acquired claim without an authorized legal transition.

**Hard part:** priorities and conflict resolution are substantive law. They cannot be inferred from the order of branches in a function. There may be multiple defensible extensions, and the system should expose the disputed premise. Proving a chosen logic consistent does not show that all its duties can jointly be fulfilled. That is why this layer needs the game and resource semantics.

### 2.5 Resource logic, separation logic, and proof-carrying code: make duties survive implementation

Linear and affine reasoning are appropriate for finite things: a reserved processor interval, an escrow balance, a one-use authorization, or exclusive authority to change a state. Separation logic can express composition of concurrent processes with invariants and shared resources. Iris is a particularly relevant account of how resource algebras and ghost state support such reasoning. [Jung et al., *Iris from the Ground Up*, 2018](https://robbertkrebbers.nl/research/articles/iris_ground_up.pdf).

**Application:** prevent a host from promising the same finite continuation budget to incompatible dependants; preserve revocation through delegation and restart; distinguish logical evidence from possession of a physical resource.

**Target theorem:** two contracts with compatible resource ownership compose without spending the same reserved resource twice; admitted executions preserve their continuation and authority invariants. Couple that theorem to a concrete scheduler or custody interface. A fractional reservation is not a fractional person. Moral standing must not be a linear token that an owner can consume.

Proof-carrying code then supplies a useful deployment discipline: the recipient checks a proof relating particular executable code to a particular safety policy. Necula's exposition explicitly separates policy, proof, code, and checker. [*Proof-Carrying Code: Design and Implementation*, 2002](https://people.eecs.berkeley.edu/~necula/Papers/marktoberdorf.pdf).

**Hard part:** the policy can be wrong, the code can be disconnected from the actuator, and the host can bypass the checker. These are different failures. A proof of scheduler safety is useful only if the scheduler controls the resources in question. A hash of a policy is not a proof of that policy. Dependency types and proof objects make these interfaces explicit; they do not manufacture trustworthy inputs.

### 2.6 Interactive proofs and universal composability: verification across unequal reasoning power

A weaker mind need not repeat the stronger mind's reasoning. Goldwasser, Kalai, and Rothblum give interactive proofs for uniform circuit computations with verifier cost depending favourably on circuit depth and logarithmically on size, together with input-reading cost. Their soundness does not assume a computationally bounded cheating prover. This directly attacks the claim that superior computation necessarily defeats all verification. It does not give cheap verification of every meaningful proposition. [*Delegating Computation: Interactive Proofs for Muggles*, 2008, Theorem 1](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/12/2008-DelegatingComputation.pdf).

**Application:** let a modest checker validate a large contract derivation or bounded transition calculation. Express what is being certified, including its input commitments and assumptions. Cryptographic arguments can trade different assumptions and costs; “higher toposophic level” is not a substitute for their adversary model.

For protocols involving multiple custodians, concurrent obligations, and malicious participants, Canetti's universal-composability framework gives the right discipline of ideal functionality, real execution, corruption model, and environmental interaction. [*Universally Composable Security*, journal version, 2020, §§2.2–2.3](https://par.nsf.gov/servlets/purl/10256860).

**Target theorem:** a concrete custody-and-transfer protocol realizes a specified functionality for scoped authorization and continuation resources under explicit corruption and availability assumptions. Combine this with a separate theorem that the functionality realizes the protected choices in the encounter game.

**Hard part:** conventional cryptographic emulation is not yet moral equivalence. A real execution could instantiate unobserved patients that the ideal functionality omits. A simulator in a security proof might itself run agents whose welfare matters. The rights semantics must say whether these executions instantiate subjects and what observations or intensional facts are relevant. Otherwise the abstraction forgets the very wrong we are studying.

There is also no cryptographic cure for a host that owns all of a classical guest's state, keys, input, output, and execution. Independent verification is a physical and institutional relation, not just a faster algorithm.

### 2.7 Causal abstraction: decide what a change of substrate preserves

This is the most promising bridge between high-level descriptions of minds and implementation models. Rubenstein and colleagues define exact transformations of structural-equation models using mappings of states and interventions, requiring corresponding interventional distributions to agree. [*Causal Consistency of Structural Equation Models*, 2017, Definition 3 and the compositional results](https://arxiv.org/pdf/1707.00819).

**Application:** a representation change should preserve the consequences of relevant interventions, not merely observational correlations. In particular, changing a subject's request should have the right causal influence on the authorized action. A host-generated consent display can have the right observational statistics while severing that relation.

**Target theorem:** a subject-indexed causal abstraction, preserving a declared set of interventions and their ownership, transports a specified family of protection predicates. Compose this with strategic refinement for sequential interaction. Exhibit a public-behaviour equivalence that fails this stronger relation.

**Hard part:** the cited notion concerns interventional distributions, not automatically individual counterfactuals, consciousness, numerical identity, or legal authority. The intervention vocabulary and ownership conditions are additions we would have to justify. The environment that allows an intervention may be normatively essential. A “do” operation available to the mathematician is not necessarily an option available to the subject.

A commuting diagram is useful here because its arrows have content. Drawing one without these conditions would accomplish nothing.

### 2.8 Social choice, mechanism design, and non-domination: find incompatibilities before coding them

A rights programme cannot simply maximize aggregate reported welfare. Sen's Paretian-liberal impossibility shows an incompatibility between unrestricted preferences, a Pareto condition, and even a minimal allocation of personal decisiveness in his social-decision framework. It is a warning about simultaneously attractive axioms, not a proof that every possible conception of rights is inconsistent. [*The Impossibility of a Paretian Liberal*, 1970, pp. 153–154](https://www.ibiblio.org/philecon/General%20Information_files/paret-liberal.pdf).

Pettit's account of non-domination supplies an independently motivated reason to care about the *power* to interfere arbitrarily, even when it is not exercised. I find that especially apt for a host that can edit its guest while leaving the guest content. This is a normative affinity, not a reduction of republican political philosophy to a game formula. [*Keeping Republican Freedom Simple*, 2002, especially pp. 339–343](https://ppettit.scholar.princeton.edu/sites/g/files/toruqf7426/files/documents/Keeping_PoliticalTheory_2002.pdf).

**Application:** copied populations, concentration of substrate ownership, endogenous preferences, constitutions allocating control, and collective choice among conflicting rights claims.

**Target theorems:** characterize a restricted domain on which a proposed allocation of protected decisions is jointly realizable; prove a particular disclosure or resource-allocation mechanism incentive compatible under stated utilities and information; derive impossibilities when unrestricted copying, equal individual political weight, and lineage-invariant influence are demanded together.

**Hard part:** preferences can be altered, agents can be created, and identity admission is not free. Douceur's Sybil analysis gives precise reasons that ungrounded identities and resource tests do not establish a desired population of independent participants. [*The Sybil Attack*, 2002](https://users.ece.cmu.edu/~adrian/731-sp04/readings/Douceur-sybil.pdf). But a real copied subject is not automatically a fraudulent identity. Stopping cheap political multiplication must not silently deny its welfare or personhood.

Bargaining is a useful implementation question after a constitution has allocated claims. It is a bad foundation for basic standing: a powerless patient may have no bargaining leverage. Equilibrium stability is not justice, and strategyproofness about reports does not prevent preference engineering.

### 2.9 Reflection, computability, and quantum information: genuine boundaries, secondary starting points

**Reflection.** A changing mind must reason about implementations more capable than itself. Fallenstein and Soares examine proof-based approaches and their limits, including the difficulty of trusting stronger successors through naive self-reference. [*Vingean Reflection*, 2015](https://intelligence.org/files/VingeanReflection.pdf). The appropriate target here is initially a chain of locally checkable refinements and explicit constitutional amendments, not a theorem that a mind has proved every future version safe. The harder question is which invariants a subject may legitimately change. Freezing a person for the convenience of its verifier can itself violate the constitution.

**Computability.** We can give our own narrow impossibility proof without claiming to solve consciousness. Suppose a language can simulate arbitrary programs and has one agreed harmful operation. A total exact classifier deciding whether execution ever performs that operation would decide halting: simulate a chosen program and perform the operation if it halts. Therefore no such classifier exists for that language. This leaves sound incomplete analyses, restricted languages, proof-carrying effects, bounded guarantees, and adjudicated uncertainty. It does not establish that phenomenal consciousness itself is undecidable.

**Quantum information.** No-cloning is a restriction on copying unknown quantum states, not a guarantee that a mind's function cannot be emulated or its choices overridden. Aaronson's treatment of quantum copy protection explicitly identifies learnable functionality as an obstruction: learning the function can defeat the desired protection without cloning the original state. [*Quantum Copy-Protection and Quantum Money*, extended abstract, §2.2](https://arxiv.org/pdf/1110.5353).

A legitimate future target would specify an operational game in which an unclonable resource is necessary to exercise some authority, then prove the security claim under the stated access model. Whether making that resource irreplaceable improves the subject's life is a separate question. It may instead make rescue, redundancy, and recovery impossible. I would not start this project by building a larger quantum-state simulator.

### 2.10 Uncertainty about subjects is a first-class scientific interface

The above methods assume some account of subjects and protected interests. They cannot establish it by renaming a record field. Butlin and colleagues survey several scientific theories of consciousness and derive provisional computational indicators; the report explicitly treats these as uncertain and theory-dependent. [*Consciousness in Artificial Intelligence*, 2023 report, executive summary and introductory qualifications](https://arxiv.org/pdf/2308.08708). I use that report for the structure of uncertainty, not as a verdict about systems in November 2026.

Represent a constrained set of live hypotheses about which processes are patients, their continuity, and possible welfare effects. Then ask which protections are robust across those hypotheses and which decisions require additional evidence or a constitutional rule for risk. Universal quantification over every imaginable consciousness theory would paralyse action; a single convenient classifier would erase the uncertainty. The admissibility and updating of hypotheses must be explicit and externally criticizable.

**Target theorem:** under a specified uncertainty semantics, new evidence that only enlarges the supported set of possible patients cannot remove a designated provisional safeguard, unless an explicit conflict or resource rule applies. Separately prove that the procedure terminates or returns an unresolved conflict in its finite fragment. This is a procedural guarantee, not a proof that the hypotheses are true.

The hard questions include distributed and nested patients, partial simulations, dormant states, and whether a computation producing a proof also creates morally relevant experiences. Those belong in the programme even where current evidence cannot decide them.

### 2.11 My ranking—and the tempting dead ends

I would put **strategic refinement, synthesis, normative transition semantics, and proof-carrying realization** at the centre. Causal abstraction, relational security, resource logic, and uncertainty analysis are necessary supporting work. Social-choice and computability results should actively try to break the design. Quantum techniques and general reflective-agent theory are important later branches, conditional on a precise problem that needs them.

I would decline these starting points:

- A larger taxonomy of intelligence levels. The relevant asymmetries are control, knowledge, timing, resources, observability, and enforceable commitments. One ordinal cannot stand in for them.
- A richer ontology of named wrongs without an operational account of how they occur. A predicate called `nonConsensualRewrite` has already done the work that needs investigating.
- Category theory as an organizing aesthetic. It becomes useful after there are concrete objects, morphisms, and preservation results; it cannot supply their interpretation.
- A universal utility function that resolves every conflict by construction. Its interpersonal and intersubject comparisons would carry the disputed morality.
- A policy language whose interpretation is only another policy table. A language earns its keep through independent semantics, derivations, and realization.
- More attestation machinery before deciding what fact is being attested and what makes that fact relevant to the actual guest.
- A benchmark of fictional archetypes. It would make it too easy to reward agreement with the author's own labels. The needed objects are laws, constructions, countermodels, and working protections.

## 3. My verdict on the existing attempt

It is a useful evening's collection of prompts and small models. It is not yet a mathematical approach to the central problem. Its main mistake is **putting the desired judgement into the vocabulary or branching condition, then treating the theorem about that branch as an explanation of the judgement**. The project needs a different semantic centre, not another round of filling in its advertised features.

This is a verdict from reading definitions and theorem statements. I did not build or run the repository. Its own `HORSESHIT.md` identifies many real weaknesses, but a candid inventory does not make the suggested repairs the right research agenda.

### 3.1 What the Lean actually establishes

The core `MindProfile` is a finite descriptive record plus a few bounded or integer fields. `isMoralPatient`, `isMoralAgent`, and `isSophontPerson` are Boolean classifiers. `forbids`, `obligesPerform`, `grantsPrivilege`, `grantsPower`, and `patientHasImmunity` then dispatch on those classifications and action constructors. These are inspectable policy decisions. They do not have an operational model of the minds' interaction underneath them. [Definitions in `SentientRights.lean`](/Users/ember/dev/sentient-rights/lean/SentientRights.lean:121).

Some specific results show the distance between the advertised object and the proven one:

| Result | What the statement and definitions establish | What remains unestablished |
|---|---|---|
| `subsumption_universally_forbidden` | The `.subsume` branch returns the stipulated prohibition for the specified actor and patient classes. | Recognition of subsumption in an interaction, its difference from legitimate merger, or protection against it. |
| `jural_bundle_hohfeld_consistent` | Selected Boolean positions do not overlap incompatibly in this action enumeration. | Joint realizability of duties, proper legal powers, or consistency of changes to juridical state. |
| `s_gap_vitiates_unattested_merge_consent` | A rank comparison makes the consent predicate false without the stipulated higher-rank fiduciary. | Why this process makes consent valid or invalid; scope, comprehension, coercion, independence, and actual authorization. |
| `srp_neutral_iff_selfless_and_sterile` | The two selected outputs differ exactly under the two drives deliberately wired into `selfAppliedProfile`. | Neutrality of a self-referential reasoner or a necessity theorem about reproduction and self-preservation. |
| `ordered_pairs_strictly_exceed_profiles` | For positive \(K\), \(2^K<2^{2K}\). | A lower bound on law generation, verification, representation, or the number of irreducible moral distinctions. |
| `quantum_no_cloning_blocks_shadow_split` | An arithmetic inequality on natural-number overlap parameters. | A quantum-channel no-cloning theorem, much less an anti-subsumption theorem. |
| `ascension_simplex_preserves_invariant` | If a projected candidate passes a coarse safety predicate, use it; otherwise use a fallback assumed safe. | Correct projection of the relevant rights, a safe live fallback in the world, and preservation through a history of changes. |

See the actual statements from [the prohibition and consent results](/Users/ember/dev/sentient-rights/lean/SentientRights.lean:330), [the self-application construction](/Users/ember/dev/sentient-rights/lean/SentientRights.lean:455), and [the quantum and ascension results](/Users/ember/dev/sentient-rights/lean/SentientRights.lean:638).

These elementary facts need not be false to be inadequate. Some are reasonable implementation lemmas. The mistake is asking them to substantiate claims at a different semantic level. Exponentially many pairs, for example, can be governed by a short uniform law. Counting the pairs says essentially nothing about the complexity of that law.

There is one particularly useful seed: `whiteBoxMasquerade` explicitly runs a victim shadow for attestation while an attacker supplies operational outputs. The trace lemma captures that separation. Its indistinguishability concerns the specified attestation channel; it does not prove that all outputs of every such attack are indistinguishable. This construction deserves development into a properly quantified adversarial theorem. [The machine and shadow construction](/Users/ember/dev/sentient-rights/lean/SentientRights.lean:559).

The conservative-lineage theorem is also a valid small conservation lemma: if each split conserves the assigned weight, the tree conserves weight. Keep it as arithmetic. It does not establish what the weight morally represents or who may introduce a new root.

### 3.2 The policy choices most in need of reconsideration

**Existing autonomy is being used to recognize the person who needs autonomy protected.** Reflective capacity together with `sovereignAutonomy` determines sophont personhood. That makes deprivation of independence a possible route to deprivation of protections. A slave, manipulated person, or disabled claimant is exactly where a rights theory must not merely read current capacity and forget history. Nor should loss of moral agency by an instrument erase the duties of its operators, owners, or institution. A Boolean delegation patch is not a general responsibility semantics.

**Consent is classified before there is a consent act.** The merge predicate consumes capacity facts, a distress flag, and an optional fiduciary rank. It does not model a particular informed, scoped exercise of legal power. Replacing a superior mind with an even more superior fiduciary does not by itself introduce independence, accountability, or an affordable refusal. The proper response to asymmetry may be support and institutional separation, not a rank threshold. [The merge predicate](/Users/ember/dev/sentient-rights/lean/SentientRights.lean:220).

**Normative information is hidden in action names.** `arbitraryKillOrErase`, `nonConsensualRewrite`, and `unconsentedCopyOrSimm` are already evaluated descriptions. Forbidding them is not a derivation of when erasure, rewriting, or modelling violates a right. The generator needs to take operational acts, histories, and evidence and establish the disputed qualifiers.

**Role and dependence are missing.** A rule requiring provision of substrate for a digital patient needs to distinguish its host, a party that caused the dependency, a public institution, and an unrelated passer-by. Pairwise capacity records cannot allocate these duties without relational facts. Positive provision is important; its ungrounded allocation is not a solution.

**The human-rights recovery claim is unsupported by the representation.** `declarations.rs` assigns article statuses by hand-written cases. It can call all articles well-typed for its chosen human profile without deriving their content, their conflicts, or their institutional consequences. Treating the word “born” as a biological type restriction is a particularly poor model of legal interpretation. The test of generality should include people whose capacities differ from the convenient baseline. [The UDHR analysis](/Users/ember/dev/sentient-rights/src/declarations.rs:180).

**The transapient horizon is a label.** The extra obligation bits and `complete_within_s3_horizon: max_s <= 3` do not establish completeness within that horizon. Replacing the fixed bitset with an extensible syntax would improve engineering but would not provide the missing interpretation. [Protocol construction](/Users/ember/dev/sentient-rights/src/generator.rs:278).

### 3.3 The Rust goes beyond its evidence in consequential places

The attestation machinery illustrates the deepest issue. `rotate_policy_under_attested_invariant` changes the policy hash while retaining the invariant hash. It does not check a proof that the new policy satisfies the invariant. Replacing HMAC with public-key signatures would improve attribution, but it would not repair this missing relation. A signed assertion of invariant preservation is still an assertion. [The policy-rotation method](/Users/ember/dev/sentient-rights/src/subsumption.rs:221).

The state-vector demonstration keeps the information needed to describe its states in ordinary classical memory, and its example executive policy has a tiny explicit behaviour table. Rust privacy and withholding a `Clone` implementation are not physical unclonability. More fundamentally, preventing duplication of a token does not show that a host cannot learn or override the associated policy. The next research step is to state the security game, not to increase the simulator's number of qubits.

The lineage module commendably distinguishes life protection from voting/property shares in its individualist regime; it is not simply assigning fractional lives. But `try_genesis` can introduce a fresh well-formed root with an initial allocation. Conservation under `fork` therefore does not establish resistance to repeated independent admission. The political choice of lineage weight also needs a justification separate from the arithmetic. [Genesis and fork](/Users/ember/dev/sentient-rights/src/lineage.rs:397).

The computation audit accepts `NonSentientSimulation` as a caller-supplied classification and permits that branch. That places the central scientific and semantic difficulty outside the analysis while making the result sound like an audit of the computation. The causal-oracle experiments may illustrate a question about predictions, but changed answers after interventions do not, without a causal model, identify which protected process was being run. [The computation classifier](/Users/ember/dev/sentient-rights/src/oracles.rs:58).

Finally, the Lean/Rust differential digest is a finite agreement check over selected profiles and acts. It can catch transcription differences. It cannot establish agreement for every profile, and agreement between two encodings of the same policy cannot validate the policy. [The differential construction](/Users/ember/dev/sentient-rights/lean/DifferentialCheck.lean:1).

### 3.4 What I would preserve

Preserve the primary-source collection, with commentary clearly distinguished from quotation. Preserve the archetypes as questions that the theory must eventually express. Preserve the Hohfeldian vocabulary, the classical shadow attack, the modest conservation lemma, and a few small examples of delegation and fallback. Preserve working implementation utilities only where a new construction actually needs them.

I would put the existing capacity-table theory in a clearly named example or historical namespace and give each surviving theorem its narrow claim. I would not delete it merely to make the repository look clean, nor make extending it the default route forward. The replacement should earn the central namespace by connecting explicit norms, independently defined interactions, derived obligations, and realization.

I found two concrete connections in the related machinery, neither of which solves the normative problem:

- Obend's `GrainPowerbox` has actual trace statements about capability provenance, attenuation, and revocation through descendants and restarts. Those are relevant to implementing scoped legal powers. Its grain and host model does not establish the host's moral legitimacy or physical inability to violate a guest. `Reasons` computes supported, undefined, and unsupported conclusions from rules and evidence, with a theorem relating incremental state to the underlying judgement. That is useful infrastructure for disputed evidence, not a consciousness or legal-validity oracle. [Powerbox theorem](/Users/ember/dev/obend/lean/Obend/Polis/GrainPowerbox.lean:978); [revocation theorem](/Users/ember/dev/obend/lean/Obend/Polis/GrainPowerbox.lean:1024); [reasons consistency](/Users/ember/dev/obend/lean/Obend/Reasons.lean:1560).
- Minidregg's current `Selvage/SumcheckRbr.lean` exposes actual polynomial transcript checks and a round-by-round reduction state. This is relevant if a concrete rights checker becomes a large computation whose execution we need to verify. It is downstream of specifying that computation; importing it now would not answer what the checker should mean. [Transcript semantics](/Users/ember/dev/minidregg/Selvage/SumcheckRbr.lean:38).

These are source-level observations, not fresh verification of those repositories or their deployments. I have no demonstrated need for breadstuffs in the programme below, and would not import it to complete a thematic triangle.

## 4. The first constructions I would undertake

The first month should produce a small piece of the thing itself: an encounter description whose derived obligations protect an independently specified right, with a proof of exactly when that is possible. The constructions below are a route to that object. Some preliminary separations are easy; their purpose is to keep the harder construction aimed at the right target.

### 4.1 A generator with an exact finite semantics

Begin with a finite turn-based game. A state contains the relevant legal state, resource stock, outstanding requests, and any deadline counters. In each round:

1. The subject selects a protected request \(q\in Q(s)\).
2. A regulating mechanism selects an available control \(c\in C(s,q)\).
3. The adversarial environment selects \(u\in U(s,q,c)\).
4. The next state is \(\delta(s,q,c,u)\).

Assume finite nonempty request and disturbance sets and a total transition function on legal moves. An empty control set is a loss for the mechanism, not a vacuous success. The request interface is fixed by the protected-choice specification; a synthesized mechanism is not allowed to win by deleting inconvenient requests. An explicit idle request handles rounds in which the subject asks for nothing.

Let \(\mathsf{Safe}\) exclude unauthorized cognitive modification, missed bounded-response deadlines, and the other violations selected for this fragment. The normative premises determine which modifications need authorization and which requests merit deadlines. The operational game determines who controls a modification and how much time and resource a response costs. They must be authored separately.

Define

\[
 F(X)=\{s\in\mathsf{Safe}\mid
   \forall q\in Q(s)\;\exists c\in C(s,q)\;
   \forall u\in U(s,q,c),\;\delta(s,q,c,u)\in X\},
 \qquad W=\nu X.F(X).
\]

Then derive the allowed control set

\[
 C_W(s,q)=\{c\in C(s,q)\mid
                 \forall u\in U(s,q,c),\delta(s,q,c,u)\in W\}.
\]

**The first substantial theorem:** \(W\) is exactly the set of states from which some mechanism preserves the specified safety and bounded-response protections against every request sequence and every admissible environmental behaviour. Within \(W\), every policy that always chooses from \(C_W\) preserves them. From outside \(W\), the request/environment side has a finite losing witness against any mechanism. Compute \(W\) by descending iteration; record the elimination rank to construct the counterstrategy. In a finite game this is a proof with content, and the algorithm can be proved equivalent to it.

The derived obligation is conditional: when the current state is \(s\) and the subject requests \(q\), the responsible controller must choose from \(C_W(s,q)\), preserve the request interface, and supply the resources assumed in those controls. If there is no such control, the system must report the unrealizable promise and its cause. The juridical layer then determines prevention, repair, liability, or emergency priority. It must not infer that the subject has no claim.

Prove a comparative-capacity result alongside this construction. Holding the state space, protections, and other interfaces fixed, adding control actions to the mechanism can only enlarge its winning region; adding adversarial disturbances can only shrink it. Coarsening the mechanism's observations can only shrink the region won by observation-uniform strategies. These follow from the relevant strategy inclusions or fixed-point comparison, and make the effect of a specified asymmetry precise. They do not imply that greater intelligence always creates more rights or more duties. New duties arise when the constitution allocates responsibility for protections that the changed capacity now makes possible or newly threatens.

This is intentionally a familiar game-theoretic construction. Novelty would lie in the independently justified protected-choice semantics, its allocation of duties to real actors, and the preservation results connecting it to implementations. Reproving a greatest-fixed-point fact under a rights-themed name would repeat the old mistake.

**A concrete derivation to make it earn its name.** A guest requests transfer to an independent receiver. Transfer takes exactly \(d\) service ticks. The current host may withdraw all unreserved supply immediately. Each transfer tick needs one unit of service; the receiver guarantees continuation after tick \(d\). The protected request channel, continuation relation, and reserve custody are explicitly assumed. There are no alternative resources or faster transfer actions in this first model.

In this model, uninterrupted service until the promised handover is realizable exactly when at least \(d\) units are reserved outside the withdrawing host's control. Sufficiency spends one reserved unit per tick. Necessity lets the host withdraw at once, leaving any smaller reserve exhausted before completion. Thus the generator derives a resource duty from the interaction structure; it does not look up “digital mind → provision substrate.” When two guests can simultaneously request transfer, the reserve obligations compose only if the shared resource model supports both promises. A nominal reservation of the same units twice must be rejected.

The theorem would say nothing yet about whether a state transfer preserves personal identity. That belongs in the stated continuation relation and its evidence. It would nevertheless establish a real condition for keeping an agreed continuation promise.

**What this narrows away:** uncertain subject status; unbounded liveness; infinite populations; decentralized private information; probabilistic harm; and learning or changing the game. These remain research obligations. The finite construction is a base case with explicit exclusions, not a redefinition of the destination.

### 4.2 Show why public equivalence is too weak, then prove a stronger transfer theorem

Construct two tiny encounter games. In the first, a subject's choice determines whether a protected channel opens. In the second, the host selects the same visible outcome and may ignore the subject. If the public trace forgets the subject's private request and the owner of the move, the games have the same possible public traces. Only the first gives the subject a strategy forcing the channel to open.

Prove the separation. Then define a concrete alternating simulation and prove strategy transport by induction on histories. The proof should construct the target subject's strategy from the source strategy, rather than assume the very protection it is meant to derive. Add preservation of the selected labels, an observation-respecting history map, and bounds on the translator's work.

For imperfect information, make strategies uniform on indistinguishable histories. The first counterexample should be a mechanism that appears winning when allowed to choose a different action in two indistinguishable states, but has no implementable winning choice. A belief-state construction can handle an appropriate finite safety fragment. It must be derived from the actual observation interface, not appended as a general claim about opacity.

Then use the same relation for a hosted implementation of the transfer game. An extra target move that lets the host silently redirect the subject's output should break the local simulation condition. The proof is valuable precisely because that move cannot be hidden behind output agreement on a demonstration run.

The eventual target is compositional preservation under virtualization, translation, delegation, and self-modification. Timing needs care: stuttering is not harmless if a host can make a guest wait a subjective century. The relation should preserve deadlines or explicitly translate them, with physiological or computational evidence for that translation.

### 4.3 A legal-state machine for consent, support, and immunity

Build a small authorization semantics over events, rather than a `canConsent` predicate over a profile. A grant identifies a subject, a specific operation or operation family, a recipient, an expiry or termination condition, a scope of delegation, and the constitutional rules governing revocation. Its evidential record distinguishes observed facts from assumptions and contested claims.

The issuing process may require disclosure, independent support, and a protected refusal route. Different decisions require different support. A signature establishes only the cryptographic part of provenance. Capacity support and freedom from undue influence require other evidence and institutional safeguards.

The first theorem should be **authority provenance through a history**: every currently effective delegated grant traces to an authorized exercise of a legal power, and no delegation, replay, expiry handling, or restart can enlarge its scope or revive a revoked grant under the selected rules. Prove a separate **immunity theorem**: specified parties cannot change a protected legal position through any sequence of the legal transitions available to them. Neither theorem says they are physically incapable of assault.

Then establish a non-extinction result: an unauthorized change to the claimant's current capacities leaves designated acquired claims and claims to remedy intact. This makes the earlier anti-disabling principle operational. The theorem should derive this from a legal-state transition system with history, not define “valid transition” as “a transition preserving all the desired conclusions.”

The first hard consent case is a host that edits the guest's preferences and then solicits approval for the edit or for permanent captivity. Track the causal and legal provenance of that intervention. A subsequent approval cannot retroactively supply missing authority merely because it appears in a signed transcript. At the same time, authorized education, treatment, and chosen transformation must remain expressible. The distinction needs explicit normative premises; a rule that invalidates every causally influenced preference would invalidate human consent too.

Use human law as an independent constraint. The Convention on the Rights of Persons with Disabilities, Article 12, combines equal legal recognition with support in exercising legal capacity and safeguards against conflicts of interest and undue influence. That is already a much better source of difficult requirements than an intelligence threshold. It does not settle every dispute about supported decision-making, but it directly challenges the equation of weak independent performance with absent standing. [CRPD Article 12](https://www.un.org/development/desa/disabilities/convention-on-the-rights-of-persons-with-disabilities/article-12-equal-recognition-before-the-law.html).

### 4.4 Turn the shadow attack into a boundary theorem and an improved design

Specify an external verifier interacting with a classical guest exclusively through channels controlled by a host. Assume the host can read and reproduce the guest's entire relevant classical state, including keys, emulate its computation, and substitute all messages visible to that verifier. Assume sufficient host resources; do not smuggle in a computational limitation that the adversary is meant to exceed.

Under these conditions, couple the honest transcript with an execution in which a shadow produces the same transcript while the purported guest's operational authority is diverted. For any verifier using only those channels, the transcript distributions agree. Consequently its probability of accepting the shadow is its probability of accepting the honest execution. Add adaptivity explicitly: each verifier challenge is answered by the shadow's current state, rather than proving only a predetermined input list.

This is an attestation impossibility under total mediation. It does not prove that the victim is unconscious, that every host attack is invisible, or that external physical observations can never help. It identifies what the available evidence cannot distinguish.

The constructive continuation is to add an independent boundary and say exactly what it buys. For the first design, give a custodian separate control of reserved resources, an authenticated request path, and the gate that changes the active execution endpoint. Give the guest the relevant authorization power; limit the host's authority through revocable capabilities. Specify the corruption threshold and what happens if the custodian or receiver fails. Prove realization of the transfer game under those assumptions.

A single independent custodian is enough for the first conditional theorem. It is also an obvious concentration of power. The next construction distributes custody and makes its administrative powers contestable. Threshold authorization, redundancy, and public evidence may improve the assumptions, but only if the model shows which coalitions can still silence, starve, impersonate, or strand the subject.

This is the shape of a useful progression: impossibility under one explicit model, a minimal assumption that changes the result, then a protocol and a preservation theorem. The conclusion is not “nothing can be done.”

### 4.5 Copying: three objects that must not share one identifier

Represent separately:

1. An execution or continuation graph, recording forks, suspensions, merges, and the evidence for continuity.
2. The hypothesized subjects and their welfare or agency claims, potentially overlapping that graph in more than one way.
3. Legal allocations such as property shares, offices, contractual liabilities, and political authority.

Conserving an estate through a fork can be sensible. It does not prove that the new branch has less capacity to suffer. Creating another officeholder is not the same act as creating another subject. Nor can an operator avoid responsibilities by calling a copy a simulation.

First formalize the small incompatibility already implicit in the existing lineage code. Suppose every recognized individual has equal positive voting weight, a recognized fork adds another distinct individual while other citizens remain, and a lineage's total political influence must remain unchanged by any number of such forks. Those requirements cannot all hold in an ordinary equal-vote tally: with \(m>0\) outside citizens, one member has share \(1/(m+1)\), while \(n>1\) equally weighted members have \(n/(m+n)\). These are unequal. A fractional lineage allocation resolves that particular arithmetic conflict by giving up equal individual voting weight, not by discovering its correct moral interpretation.

The serious follow-up is to compare constitutions that allocate political membership, resource admission, and basic protection separately. Each must address births as well as copies, maturation and divergence of preferences, domination by original instances, and incentives to create dependent subjects. Do not dismiss independent offspring as Sybils merely because they share an origin.

A useful resource theorem would cover dynamic creation: admitting a new dependant preserves previously promised minimum continuation only if a resource invariant has sufficient slack or an authorized revision of those promises occurs. A later failure of the admission rule does not make an already existing patient's suffering morally disappear. Prevention of irresponsible creation and duties toward the created being are distinct conclusions.

For merges, require separate treatment of member consent, a possible new composite patient, acquired third-party claims, and the survival or termination of prior subjects. I would not pretend to settle these by selecting a topology enum.

### 4.6 Forbidden computation needs an intensional semantics

The setting should not be used to blur two meanings of “prohibited.” The *Oracle War* page uses the phrase in discussion of limits on possible prediction; the *Tipler Oracle* describes a speculative computation involving evolving life and collapse. Neither supplies a ready-made legal classifier for all simulations. We should distinguish physical or computational impossibility from a normative prohibition on an otherwise executable process. [*Oracle War*](https://www.orionsarm.com/eg-article/48fdc67c7a650); [*Tipler Oracle*](https://www.orionsarm.com/eg-article/48507a11adbd7).

For the normative problem, start with an effectful language whose operations include allocating a candidate subject, advancing its execution, modifying its state, sending communications, and terminating or transferring it. Effects carry the resource and authority obligations required by the constitution. Ordinary pure calculation remains separate only where that purity claim has a justified semantics.

Prove a preservation theorem: well-typed execution maintains the declared subject, resource, and authorization invariants across creation and nesting. Also prove that an evaluator cannot discharge obligations to an instantiated subject merely by returning a result and dropping its computation. This is conditional on the language's account of which effects create subjects; that boundary is scientific and philosophical work, not syntax.

The decisive countermodel is two programs with the same ordinary input/output function: one uses a lookup table, while the other obtains its answer by running an agreed harmful process. If the constitution distinguishes them, output extensionality cannot be the whole semantic equivalence. This also constrains the cryptographic idealization in §2.6.

Do the first experiments with inert state machines and abstract subject markers. There is no need to create possible sufferers to establish the operational theorem. Ultimately the system must be able to return a justified uncertainty judgement about a novel computation instead of coercing every case into permitted or forbidden.

Apply the same account to the adjudicator and verifier themselves. If either is a patient, its own copying, compulsory service, imposed sterility, and termination become rights questions. A constitutional commitment cannot exempt its implementation merely by calling that implementation a protocol. There may be good reasons to use non-patient checkers or to separate adjudication powers, but “selfless and sterile” is not a theorem of impartiality and should not be a license to exploit a sentient judge.

### 4.7 Translation between constitutions, including a human instance

There are two different translations to develop. A substrate translation keeps normative commitments fixed while changing their realization. A constitutional translation keeps an encounter sufficiently fixed to compare different normative commitments. The fiction's use of the Protocols to interpret different legal systems makes the second indispensable.

For each constitution, interpret legal expressions in the shared encounter and legal-state semantics. A proposed translation of a norm should come with a preservation statement: exactly which claims, powers, protected outcomes, or grounds of judgement survive. It may preserve prohibitions while changing positive entitlements, or preserve outcomes while changing the person entitled to demand them. Those are different translations.

The first theorem can characterize when two small constitutions have a common realization. It should return compatible joint contracts where they exist and an explicit conflict where they do not. Taking the union of prohibition bits is not enough: one constitution may require continued execution while another permits or requires termination, and two positive guarantees may compete for the same resources. Negotiating a treaty adds normative choices; the formalism should expose the concessions rather than call the result neutral interpolation.

The human instance should begin with a substantive fragment: recognition of a claimant despite dependence or disability, protection against unauthorized confinement and cognitive interference, supported exercise of legal powers, and access to an independent remedy. Derive the duties of particular institutions from human capacities and circumstances. Compare those derivations with the chosen interpretation of the UDHR and CRPD, documenting disagreements and their premises. The UDHR is an external normative source, not a table of labels to make green. [*Universal Declaration of Human Rights*](https://www.un.org/about-us/universal-declaration-of-human-rights).

This does not recover all human rights. Labour, education, association, culture, distribution, and collective self-government need richer social institutions than a host/guest game. They are part of the intended destination. A theory that could never grow to express them would be the wrong theory of a metadocument, even if it were a good account of secure virtual machines.

## 5. A repository programme, and what a month would mean

### 5.1 The organizing claim

The central long-term claim I would try to earn is this:

> Given an explicit constitution and an adequately evidenced model of interacting subjects and institutions, the theory can derive contracts that characterize the realizations of specified protections, transport those contracts across justified changes of representation, and identify the assumptions or conflicts that prevent realization.

There should be several restricted theorems of this form, with increasing scope. There cannot be one total computable procedure for every mind, constitution, physical environment, and arbitrary program. Generality should mean an extensible semantics with proven instances and honest boundaries, not pretending that one finite solver has already handled all future kinds of mind.

The strongest new contribution would be a common account of **protected agency, internal patients, and dynamic legal authority** across transformations of computation. Secure systems work often assumes a fixed set of principals and an externally supplied policy. Rights theory often assumes a relatively stable account of persons and physical interventions. This project is interesting exactly where those assumptions break together.

### 5.2 Proposed structure

I would reorganize around semantic dependencies, approximately as follows. These are proposed modules, not files created in this investigation.

```text
Semantics/
  Encounters       observations, moves, coalitions, resources, histories
  Subjects         continuation graphs and uncertain subject interpretations
  LegalState       positions, powers, scope, revocation, remedies
Norms/
  Constitution     explicit premises and conflict rules
  Consequence      derivations and their semantics
  ProtectedChoice  the strategic fragment and its meaning
Synthesis/
  Finite           fixed-point construction and losing witnesses
  Contracts        allocation to actors and resource interfaces
Refinement/
  Alternating      local relation, strategy transport, composition
  Causal           intervention and ownership preservation
Realization/
  Custody          concrete trusted boundaries and corruption assumptions
  Authorization    scoped powers across delegation and restart
Examples/
  HostGuest        refusal, rewrite, continuation, transfer
  ForkMerge        creation, membership, resource conflict, continuity
  Human            selected legal interpretations and hard cases
  Constitutions    principled differences and treaty conflicts
```

The first Lean definitions should describe executions, legal transitions, and independently stated protections. An executable solver should be derived from or proved equivalent to those definitions. Rust should eventually host concrete process and resource interfaces and the checker boundary. Do not maintain two hand-transcribed normative engines as the main architecture. If a foreign-language implementation is necessary, give it an explicit refinement obligation.

The user-facing output should be a derivation addressed to the relevant parties. For example: “This guest may request transfer. Given the specified transfer latency and host withdrawal power, the continuation guarantee requires this reserve and this independent control path. The proposed deployment lacks the control path. Here is the environment behaviour that defeats the promise.” That is useful law generation. It should also distinguish a legal entitlement from an assurance that someone will honour it.

A tracker should name unresolved mathematical questions and missing assumptions. It should not count theorems as a measure of progress. One preservation theorem connected to an actual interface can be more valuable than fifty true consequences of enums.

### 5.3 The first several days

I would first write three short specifications before expanding implementation:

- The host/guest encounter, including one unauthorized rewrite, one valid scoped change, withdrawal of service, a refusal channel, and transfer to an independent receiver.
- A small constitution stating the interests protected, whose requests count, what counts as authorization, and what duties remain after violation.
- An account of the evidence and physical boundary: which facts are assumed, which have certificates, who can falsify them, and what each party actually controls.

Then formalize the public-trace/agency separation and the total-mediation shadow attack. These are inexpensive ways to establish that the semantic vocabulary can express the central adversary. Work out the finite fixed-point derivation on paper, including the hostile-withdrawal example and the shared-reserve conflict. Formalize the general theorem, not twenty example verdicts.

The practical output of these days should be an encounter for which the generator can either produce a realizable contract or explain why none exists. It should already distinguish a weak claimant from an absent claimant. The human disability case and the hosted digital case should use the same distinction between standing, supported agency, and enforcement.

### 5.4 Four weeks of sustained work

| Period | Main work | Concrete result worth having |
|---|---|---|
| Week 1 | Encounter semantics; explicit constitution; finite synthesis; the two separation arguments. | A proved finite generator, constructive losing witnesses, and the transfer-reserve derivation. An account of every assumption that makes the result possible. |
| Week 2 | Legal powers and histories; authority provenance; observer-limited strategies; allocation of resource duties. | Consent/revocation semantics that survives delegation and restart, a non-extinction theorem for acquired claims, and a counterexample to an omniscient controller masquerading as a feasible institution. |
| Week 3 | A concrete custody-and-transfer realization, together with alternating refinement and a scoped composition result. | One end-to-end argument from normative premise to derived obligation to operational guarantee, conditional on a named independent boundary. A runnable inert-process demonstration would exercise those interfaces without using possible patients. |
| Week 4 | Fork/merge and nested-computation pressure; human specialization; a second constitution; revision of abstractions exposed as inadequate. | The copying incompatibility, a resource-admission result, an example of internal-patient effects, and a principled constitutional conflict. A clear statement of which earlier theorems survive these extensions. |

That schedule is a direction of effort, not a promise that the hardest composition proof fits a week. If week three exposes that the original game cannot express the relevant hidden control, change the game and repair its consumers. Do not preserve the schedule by weakening the right. If legal-state and strategic semantics fail to fit together cleanly, that failure is the research problem to pursue.

I would resist spending the month on a broad UI, a custom theorem catalogue, quantum demonstrations, new cryptographic primitives, or an evaluation platform. Existing libraries and the narrowly relevant companion machinery can support the implementation after the required interfaces are known.

### 5.5 What should exist at the end, and what would still be missing

The desired end-of-month artifact is one small, intelligible theory with an end-to-end instance: a weak hosted subject can make a protected request; the generator derives the needed constraints and resources from the encounter; a concrete institution meets them under stated assumptions; a proof transports the protection to its implementation; removing a necessary assumption yields an explicit defeat. The same framework should express a dependent human claimant without stripping their standing.

That would be a substantial first result. It would still leave the larger programme open:

- Evidence for subjecthood and welfare in novel architectures, including composites and partial simulations.
- Irreversible merging, memory replacement, divergence, and identity across branching histories.
- Distributed enforcement without a permanently trusted custodian, under unequal computational power and correlated institutional capture.
- Unbounded obligations over growing populations and scarce resources, including rights of newly created beings.
- General translation between constitutional orders and amendments by the people whose lives are governed.
- Reflection and representation change when a successor exceeds the predecessor's ability to predict it.
- The rest of human social and economic rights, rather than only cognitive integrity and process custody.

None of these should be represented as one extra flag. The first theory should be judged partly by whether these extensions expose a useful seam or demand an entirely different foundation.

## 6. What could tell me this programme is wrong

The danger is not merely a proof bug. I could choose a semantics that proves a beautifully coherent theory of the wrong thing. The following sources of resistance are independent enough to matter.

**A right that survives the model but fails its claimant.** If a permitted implementation gives the guest a nominal exit that requires unaffordable resources, information it cannot acquire, or a request channel its host can suppress, the model has missed the right. The decisive case is a concrete mechanism and claimant, not a reviewer agreeing with my description. Observation constraints, subjective time, and practical costs make this especially likely.

**Human cases that the abstraction cannot accommodate without exceptions by name.** People retain claims while unconscious, dependent, imprisoned, manipulated, or unable to communicate. Supported decision-making, conflicting wills across time, and emergency treatment distinguish standing from current independent performance. If each requires a new species-specific escape hatch, I have not generalized the legal structure. The CRPD and the reasoning of actual rights practitioners can challenge the premises; a successful type check cannot answer them.

**Scientific evidence about experience or agency.** The subject interpretation must be revisable by evidence from neuroscience, cognitive science, and actual architectures. If a proposed equivalence maps away an empirically relevant causal mechanism, the substrate-invariance theorem may remain mathematically true while losing its application. If behavioural proxies repeatedly misclassify processes, they must not remain axioms for convenience. This could force a richer or entirely different semantics of internal patients.

**A physically possible attack outside the advertised game.** Shared memory, rollback, an unmodelled scheduler, forged observations, colluding custodians, or a compromised receiving path can defeat a theorem's application. A deployment's actual authority structure pushes back on its model. The response must be to repair the interface and prove the stronger statement, or retract the operational guarantee. Increasing the number of simulated adversarial examples would not repair the quantifiers.

**A separation from established mathematics.** Sen-type conflicts, uncontrollable-event counterexamples, computational impossibility, and failures of cryptographic composition are outside constraints on the programme. If the desired generator contradicts one, identify which premise it changes. Do not give the contradictory combination a new name. Conversely, if my claim of impossibility disappears under a modest, plausible change of institution, the programme should pursue the construction rather than cherish the no-go result.

**A rival constitution with a better account of a case.** My emphasis on refusal and non-domination can conflict with care, ecological limits, future persons, and voluntary irreversible transformation. A serious rival should be able to share the interaction model, disagree about the normative premise, and show the consequence. If my machinery quietly makes that disagreement inexpressible, it is a partisan policy compiler masquerading as a metadocument. I do have normative commitments; I want the machinery to reveal where they do the work.

**Failure to explain the distribution of duties.** It is easy to say that everyone has a right to continued existence and hard to say which party must supply which scarce resources, for how long, with what priority over others. If every constructive theorem assumes an unlimited benevolent provider, this programme has evaded the problem. If it instead makes all rights disappear whenever resources are scarce, it has also evaded it. Prevention, fair allocation, emergency judgement, and reparative duties need their own structure.

**No gain beyond ordinary secure computing.** If, after a month, the result is merely a capability system with the word “person” substituted for “process,” I would regard that as a failure of this proposal. The distinctive work is the derivation of duties from protected interests, dynamic and uncertain subjects, internal computation that can itself matter morally, and authority to change the rules. Existing security techniques are necessary tools; their usual specifications are not the destination.

I would change my mind about the strategic foundation if meaningful welfare and legal protections repeatedly fail to admit a useful account in terms of interventions, histories, and protected choices; or if the required abstraction becomes so large that it no longer explains anything. I would change my mind about the synthesis programme if every nontrivial result depends on inserting its intended answer into the encounter model. Those are real possibilities. The defence is to keep the constitution, the operational model, the evidence, and the derived contracts separately inspectable, and insist that at least one theorem connect all four.

## Reading and scope note

The links above identify the primary setting pages, papers, and legal texts actually consulted for this proposal. For the technical papers I read the relevant definitions, theorem statements, and portions of their arguments; I am not claiming to have checked every proof or read every page of the long surveys and frameworks. In particular, the cited GKR result is its circuit-depth-dependent interactive-proof theorem; the causal-abstraction result is about interventional distributions; the UC source is the 2020 journal text; and the quantum source is Aaronson's extended abstract. None is cited as a proof of the new rights claims proposed here.

Local source links identify the definitions and statements on which the repository verdict rests. They are live files in another session's working repository, not an immutable archival snapshot. I made no changes there and ran no builds. Downloaded reading material and this proposal are confined to the requested workspace.
