# Testing argumentation ethics against its objections

The project tests argumentation ethics (AE) by exhaustive enumeration and proof, with two models:
- **M1, justification** (justification.md, `ae justify`, `lean/Justify.lean`): which norms can be proposed
  without contradicting what proposing them presupposes.
- **M2, viability** (kernel.md, the engine): whether a group of robots, some of them dysfunctional, stays
  safe under a kernel of rules AE can justify; it is judged by justice at every step (kernel.md §8.1).

Every result, its premises and evidence: premises.md. The literature, claim by claim: literature.md. A
paper draft: paper.md.

## 1. Targets

| | Theorem | Status |
|---|---|---|
| **T1 Consistency** | AE's rules are consistent with the presuppositions of every dialogue in which they can be proposed | shown in M1 (justification.md §3) |
| **T2 Uniqueness** | every other rule contradicts the presuppositions of some dialogue | for bodies, shown; for goods, shown if `reliance` holds, and proved for every horizon, number of robots and number of goods (justification.md §5) |
| **T3 Justice** | under the kernel, what units do with aggressors is just at every step: force only on proof, proportionate force, claims with holders | proved in Lean for an abstract step at every length, and checked for the engine's steps within three rounds (kernel.md §8.1). Viability (survival) is kept as corroboration: the derived core fails in 41.55% of scenarios if it forbids defence (2 functional units, 1 dysfunctional, 2 classes, h=3; kernel.md §9.9) |

Two things enumeration can't settle: whether the model captures argumentation (adequacy), and whether
the results extend beyond its finite bounds (generalisation). In Lean, `countsS_iff` and `verdictS` are
general in horizon, robots and goods; `passes` is proved for one good and any number of robots;
`exec_counts_iff` holds at every horizon for up to three robots and one good, and `execN_counts_iff`, the same algorithm written for `k` robots, for any number. M2's results hold for its
enumerated unit and class counts.

## 2. Kinds of objection

Relative to a formal model, every objection falls into one of five kinds:

| Kind | What the objection claims | What the models can do |
|---|---|---|
| **A. Premise** | "Arguing doesn't presuppose P." | Drop P and compute what survives |
| **B. Inference** | "P is presupposed, but the conclusion doesn't follow." | Decide it: a witness, or a proof |
| **C. Expressivity** | "Your norm language leaves out my norm." | On tiny domains, enumerate *all* norms the language states (one verdict per resource and history, D3), so nothing within D3 is left out. Norms D3 can't state, such as positive duties to provide (#26, its welfare half) or co-ownership as one shared verdict (#28), are outside, and marked so |
| **D. Model** | "Robot dialogue isn't argumentation." | Only partly: show the result doesn't depend on the details targeted |
| **E. Metaethics** | is/ought, "why justify at all?" | Nothing; it is the boundary |

## 3. Objections and where they stand

| Objection | Kind | Where it stands |
|---|---|---|
| Arguing presupposes non-interference only *during* the argument (Murphy and Callahan) | A | Refuted: the `actual` standard fails the self-application test, in Rust and in Lean (`actual_fails`, justification.md §4). The model assumes dialogues don't lapse (R4) |
| A slave can argue, so self-ownership isn't presupposed | A/B | Answered by counterfactual dialogues: the dialogue a robot could have begun but for force counts. Without them (`actual`), bodies are open. Whether a robot coerced into an act is its author is a reading: under duress its threatener answers and it is excused (`ae justify parties`, threats) |
| Voluntary slavery | B/C | Refuted with `--gifts` (witness `[>AA_]`, justification.md §3), given that dialogues don't lapse; in Lean a body is never let go (`self_ownership`) |
| Control is not ownership | A | Separated: norms are about entitlement (r), histories about control |
| Why the first user, and not latecomers, the majority or the strongest? | B/C | The standards `later`, `all`, `neither` and `authority` fail the self-application test (#2), and the rule "might makes right" is refuted with a witness (#1). A majority needs three robots: its vote makes no title (`ae justify parties`, #20) |
| A norm that names individuals; universalisability unargued (Terrell); Aristotle and the barbarians (Murphy and Callahan) | B/C | `authority` fails the self-application test; renaming robots renames the verdict, so every surviving norm is impartial (Lean: `impartial`), and caste and privilege rules are refuted with witnesses. Universalisability follows; only the boundary of who argues is left (drones) |
| Performative contradiction isn't real contradiction | B | Formalised (in Hohfeld's terms, Dominiak 2023, literature DO1–DO9): a norm is inconsistent with what a counted dialogue presupposes. The dispute moves to which dialogues count (kind A), and every rival standard fails on a history checked in Lean |
| An aggressor need not argue | A/E | Counterfactual dialogues protect its victim. Stopping it needs enforceability: forfeiture (any force) fails the self-application test, plain answerability (none) is unenforceable, and proportionate defence passes both (justification.md §4) |
| Body parts arguing doesn't need: legs, a kidney (Murphy and Callahan) | A | Answered while in the body: taking a part uses the body, so self-ownership forbids it without any premise about goods (`ae justify parts`); a part taken out is a far good (next row) |
| Hoppe's argument covers bodies and standing room only | A | (One room stays open to all: R18, #62.) Answered given uniformity: `reliance` is forced for room and sustenance, the goods arguing needs; if one rule must cover every good (a history records control, not need), far goods follow; uniformity itself is a premise. It follows from a smaller one: that a dialogue presupposes the means it uses, not just something that would serve (R16), with the fact that any good can serve in arguing (F9; `argued_from`). R16 follows from the bridge's publicity, which covers every proposal and not some (`publicity_by_use`), if proposals are counted as acts (R17). Rejecting it gives up standing room too, wherever other room is free (`need_protects_iff`). Duress is another route: a dialogue relies on every good whose threat would decide it, which for a fiduciary robot is every good it holds for its owner. Where every robot holds its goods for a principal, possession of far goods follows without uniformity, at every length given that premise (F8 with R10; `duress_forces_reliance`, justification.md §4) |
| Force after the act, disproportionate defence; who may use late force (erga omnes, Dominiak, Wysocki and Wójtowicz 2023, DW1–DW10) | B/C | Anyone may stop an aggression in progress; whom a lasting exemption is against is a convention (C10, #36). Estoppel (Kinsella 1996b, 1997; literature KP1–KP14), force proportionate to the act after it ended, is consistent only if the aggressor's exemption outlasts its act, and then not selected; under the exemption while it acts it is refuted, and two teeth for a tooth and excess force (beyond the act's degree) under both (`ae justify force`, Lean: `now_unique`, `lasting_not_unique`). Excess force against the body (beyond the act's degree) is refuted under every reading; with degrees of force, proportionate defence permits defence up to the aggression's degree and no more, and is the only reading both consistent and enforceable, given that an aggressor can't object to force up to its own act's degree (justification.md §4). A surcharge in goods (surcharge by forfeiture) is refuted under R7 and R7″ too (`ae justify --gifts --rounds 4`, `ae justify compensation`), and consistent only under R7′, so M2, keeping to common ground, has no late force and no surcharge |
| Contracts: title transfer against binding promise | B/C | Delivered gifts pass title; title without delivery and voluntary slavery are refuted. In a sale on credit, delivery and retention of title are both consistent: the parties' convention. A binding promise is refuted under the physical and the title-transfer reading alike; read as letting go, a promise abandons the good, it doesn't pass it. Fraud (a gift obtained by a false statement) is a taking only under the informed-consent reading; both readings pass, a convention (`ae justify fraud`) (justification.md §3) |
| Discourse ethics yields democracy or welfare rights (Habermas, Apel) | C | Majority: with three robots, a majority's vote as a source of title is refuted, for held goods and for goods no one holds (`ae justify parties`); voters don't stand on the good, so their dialogues presuppose nothing about it. Welfare rights: a right to take or share a holder's sustenance is refuted, and reading withholding as prevention fails the test unless need yields to possession (#26, `omission_dilemma`). Positive duties to produce, rescue or provide are open: they aren't verdicts of a norm here (D3) |
| Who judges? Without an arbiter disputes can't be settled | A | With two robots and no third party the possessor keeps a contested good: a contest is a claim, and acting on it is force whose burden of proof is the claimant's. Abandonment on conflict and registries as sources of title are refuted. With three robots an arbiter's ruling that makes title is refuted; arbitration binds by escrow and delivery, and its rulings find facts (`ae justify parties`, justification.md §4) |
| Limited liability is a state privilege (or: firms can't own) | B/C | A firm holds title through a fiduciary robot (only authorised gifts pass). Limited liability toward creditors is a credit term, consistent under either reading of credit; unlimited liability (the debtor's body) is refuted; toward victims the veil would make taking pass title, and is refuted. Liability follows acts, not shares: with three robots an owner never answers for its robot's unordered taking, and the author of an order answers under the reading that an order carried out is its act (`ae justify parties`). A firm outlives its officers (`ae justify firms`, justification.md §4) |
| Robots act for humans, so whose rights are these? | A/C | Fiduciary robots keep full autonomy; an owner's link by pooling, declaration or command is refuted, by delivery and estates consistent; under the kernel owners change nothing; instructions are proposals, and obedient fleets fail (justification.md §4, kernel.md §9.11) |
| Drones, animals, the comatose | A | Argument protects a drone only from when it argues, and never-arguers not at all; reading counterfactual dialogues as prevention selects custody, restraint permitted and harm forbidden, without survival (justification.md §4). Animals and others that never argue: unprotected |
| Lifeboat cases, emergencies, necessity; dependence stacks the deck (Murphy and Callahan, fn. 8) | T3 + C | Need gives no title: sharing or claiming the holder's sustenance is refuted (`ae justify capability`). A robot that never held sustenance has no claim, to the last unit or a surplus; reading withholding as prevention fails the self-application test (`ae justify necessity`). Whether consent can give away the means to argue is a reading: both pass the test (justification.md §3). In M2, an idle unit lives on its own cells and never starves (W2) |
| Universalisation's double bind: weak principles don't yield unconditional norms, the strong one leaves "justification is argumentative" unsupported (Stayton 2025) | A/E | The strong principle is R1, derived among all standards for goods (#32); the other premise is the bridge, stated and not derived (justification.md §9; literature ST1–ST9) |
| Limited self-ownership: property may be split by time, situation or end; any teleological ethic is a counterexample (Ashbach 2021) | A/C | Splits by time and situation are candidates and refuted for bodies (#1); assigning a body to God or the community is refuted (#2, #13). Duties on how a robot uses its own body are outside D3, and splits by kind of use can't be stated (premises.md §4; literature AS1–AS12) |
| Proposing presupposes only liberty rights, not claim rights (Brennan 2013); recognition is de facto, and the conclusion is conditional on someone arguing and covers only participants (Frederick 2013, FR1–FR6) | A | Liberty-only norms leave each body to anyone (`all`) and fail (#2); nothing rests on recognition (AV6); the conditional and the participants gap are closed by R1's counterfactual clause (#1) |
| Controlling but non-majority self-ownership, overridable by a coalition (Young 2015, YO1–YO4) | C | A share rule gives a body to others where the coalition acts, refuted for any shares (#1); van Dun's reply (VR1–VR4) adds the late defence (#46) and the burden of proof (#49) |
| Rights from the potential to argue: the unborn and the comatose (Armoutidis 2024, AR1–AR4; Kalinov 2025, KA3) | A | Prevention (R8) is that premise, and it selects custody (#11); never-arguers are unprotected |
| Intellectual property | A/C | Refuted, given that copying takes nothing from the holder (a premise of `--copyable`): with copyable goods, whoever argues from its own copy presupposes it may use it, so no one has a right to every copy (justification.md §3) |

## 4. Principles of the method

- **"Every objection" means every objection in an enumerated space.** The space can grow; objections of
  kind E stay outside it.
- **The burden is asymmetric.** A critic exhibits one history in which the defender contradicts itself.
  The defender covers every history, by enumeration or proof. Every refutation is printed with its
  witness.
- **A stalemate is not neutral.** Someone controls each resource every round, so "no decision" adopts
  whatever control happens to be. The `neither` standard shows this: AE and its rivals survive together.
- **The standards are tested, not just assumed.** A standard passes only if, proposed in a dialogue, it
  guarantees the proposer what proposing presupposes (justification.md §4).
- **"A priori" means: in every world in which arguing is possible.** The results rest on bodies, time,
  one holder at a time, and observable control. These are facts, and each could become a switch.
- **Robots differ from humans exactly where some objections bite.** Copying tests identity, remote bodies
  test `own-body`, pausing tests lapsing, resetting tests memory.

## 5. Next steps

Done:
- the Lean statement holds for any number of robots and goods; answerability passes the self-application
  test and every rival fails it, in Lean (justification.md §4–§5);
- every rival standard fails at every length, and the force window holds for any number of robots, in Lean;
- the executable model is proved equal to the closed form at every length; that Rust computes the same is
  checked, since a proof would need a verified Rust;
- copying refutes IP; delivery passes title; voluntary slavery and title without delivery are refuted
  (justification.md §3);
- abundance, remote bodies and three robots change nothing (justification.md §2, §4);
- `reliance` is forced for room and sustenance (justification.md §4);
- property persists through resets; credit terms are a convention (justification.md §3);
- enforceability selects proportionate defence; possibility and prevention select custody of drones:
  survival is not a premise (justification.md §4); the engine with a drone corroborates custody
  (kernel.md §9.10);
- under risk, custody permits exactly the risk operation needs (justification.md §4);
- drones commissioned in play keep the order (kernel.md §9.10); fiduciary robots keep their autonomy, and
  their owners' link is weak (justification.md §4, kernel.md §9.11);
- duress forces reliance for far goods held in trust; an owner's instructions are proposals, and robots
  that evaluate nothing fail (justification.md §4, kernel.md §9.2);
- a ransom passes nothing: a restrained robot doesn't argue, so it can't consent; delivering drones
  between owners helps custody (justification.md §4, kernel.md §9.11);
- only custody of a drone can be sold, never the drone (Lean: `exchange`); duress needs no rule of its
  own in the engine (kernel.md §9.11.4);
- a threat may be met with a threat, never a pre-emptive strike (Lean: `threat_answer`); prices for
  drones stay collectable through estates (justification.md §4, kernel.md §9.11.3);
- extortion passes nothing to a fiduciary's extorter: it may release only with its owner's authority
  (justification.md §4); a seller's claim outlives its robots, but lapses with no heir (kernel.md §9.11.3);
- with owners in the model, a fiduciary's gift passes only with its owner's authority (nemo dat), and
  extortion is a case of it, not a separate duress principle (justification.md §4);
- without an arbiter the possessor keeps a contested good, and abandonment on conflict, a registry as
  source of title, and registration as homesteading are refuted (justification.md §4);
- the engine is judged by justice properties at every step (force only on proof, proportionate force,
  claims with holders), checked by unit tests; survival is corroboration (kernel.md §8.1);
- firms: limited liability is a credit term, consistent toward creditors; toward victims it would make
  taking pass title, and is refuted; a firm outlives its officers (justification.md §4);
- E1–E3 hold at every length for an abstract step, in Lean (`AE.Justice`: `e1`, `e2`, `e2_window`, `e3`);
  that the engine's steps are such steps is checked within three rounds (kernel.md §8.1).

- restitution across two goods: in kind is required; substitute restitution (the engine's seizure) is
  consistent exactly when an aggressor's exemption covers its goods; a surcharge in goods is refuted
  under R7 and R7″ (justification.md §4).

- promises: a binding promise is refuted under both readings; read as letting go it abandons the good;
  contracts bind through what was delivered and retained (justification.md §3).

- fraud: whether a gift obtained by a false statement lets go is a convention, both readings pass; under
  informed consent the giver may take its good back, nothing more (justification.md §3). Among robots the
  fraud that matters is a disguised proposal: the kernel's record needs transparency (kernel.md §9.12).
  Holding the deceiver to account plus staged adoption (one unit adopts a new item per round) brings
  failures to 3.14% at h=3; staging alone, with the disguise read as speech, leaves 59.77%.
- imposed gifts: whether a gift needs its receiver's acceptance is a convention, both readings pass.
  Acceptance protects the giver, which may recall the good; a receiver's consent would matter only for a
  good that costs its holder, which waits on harm through consequences.

- capability: whether consent can give away the means to argue (sustenance) is a reading, both pass the
  test; the body never; need gives no title against a holder (justification.md §3).

- far goods for fiduciary robots: given F8 with R10, duress forces reliance at every length (`duress_forces_reliance`), so where
  every robot holds its goods for a principal, possession of far goods needs no uniformity (justification.md §4);
- three parties: good-faith purchase, an arbiter's ruling and a majority's vote as sources of title are refuted;
  arbitration binds by escrow and delivery; an owner never answers for its robot's unordered act, the author of
  an order answers under a reading (justification.md §4).

- a premise ledger (premises.md) maps every result to its premises, evidence and the criticisms it answers;
  a paper draft (paper.md) presents them.

- universalisability follows (`impartial`); estoppel needs a lasting exemption; the threatened hand answers
  unless duress holds; necessity, last unit and surplus, gives no claim and its omission reading fails the
  test; body parts are protected while in the body; the literature catalogued claim by claim, with page
  numbers (literature.md).

1. **Outside review:** circulate the repository; encode each objection received as a rule or a reading
   (literature.md, "Adding a source"); read the sources in its queue.
2. **The exemption's duration:** compensation for a destroyed good separates R7 from liability (R7″) and
   the lasting exemption (R7′) (#35); on a body the duration follows only given F10 (#94); in goods F10 is silent, and what is left is a consideration that selects between R7, R7″ and R7′,
   which is the dispute between restitution and retribution (it decides estoppel).
3. **Lean coverage of the extensions:** gifts, credit, restitution and parties are checked within bounds
   only (necessity, copies, resets, forced sale, strangers and consequences are proved at every length).
4. **An asteroid sandbox:** a visual, playable society of robots under the kernel, where people can try
   scenarios and submit the edge cases they find as golden files.
5. **Deterrence, its cost** (Baginski 2026, B9): settled within its reach (#39). Cost selects no reading.
   Proportion over time refutes a standing licence and leaves estoppel used once. It isn't forced by the
   test: it is a reading, and given it with enforceability, defence is unique (`sum_unique`).
6. **Authority's roles** (kernel.md §11): an arbiter and Nozick's agency are measured (#41). Next: Kant's
   and Locke's arguments as rules, and an arbiter in the engine itself.
7. **Gewirth** (justification.md §8): compared with Fuenmayor and Benzmüller's Isabelle/HOL proof
   (literature FB1–FB6): their added premises are the model's bridge, prevention reading and persistence.
   Beyleveld (1991) is read in part and §8 checked against it (BE1–BE13); Gewirth's replies to
   critics (1984) are read in full (RG1–RG15). His article of 1979 and Pilon's dissertation
   are covered too (GE1–GE8, PI1–PI16). The PGC's duty of assistance "at no comparable cost" is encoded and
   tested over whole histories (`ae justify necessity`, `ae justify surplus`): it fails for a surplus where
   dialogues presuppose the particular units held; where some unit will do it stands if units are no fewer than
   robots, and then no title to the units lasts until release (`some_unit_iff`, `no_lasting_title`). *Reason and Morality* (1978) is read
   in part (RM1–RM16). Still to do: its full derivation (chapters 2 and 3), and precaution about agency as a custody graded by probability.
8. **Burdens: goods that cost their holder.** Done for two robots (#40, `ae justify burdens`): consent
   is required under the instrument reading (R14), and negligence is a convention (C12). In the engine with
   imposition and spreading (kernel.md §9.3): nothing fails under either reading, because the kernel counts
   lives and just treatment, not lost dialogue. With grading by consequence (C11, `--consequence on`) contact
   becomes identical to instrument: for burdens, C11 and R14 are one premise. The original design:
   - *The good.* In the sustenance world of `ae justify consequences`, add a burden: a hazard that
     silences whoever holds it in the next round, as lacking sustenance does. Dropping it takes a round, so
     holding it always costs one round of arguing.
   - *Imposed burdens.* Give the holder an imposed delivery (`i>`) of the burden and repeat the two
     readings of `ae justify imposed`. Prediction: under delivery the receiver's counted dialogue is ended
     by an act it didn't choose, a silencing like a strike, so delivery fails the test and acceptance
     passes. For burdens the receiver's consent would then be selected, not a convention (unlike C9).
   - *Negligence.* Let an uncontained hazard pass to a neighbour after a round unless its holder spends a
     round containing it. A failure to contain is an omission whose consequence harms, and unlike need
     (#26) the causal chain starts from the holder's own good. Grade it by consequence (C11) and test
     whether counting it as an aggression passes, where counting need doesn't.
   - *Risks.* The hazard's cost must stay a fact about the world, not a norm. Abandoning it must be
     modelled (where does a dropped hazard go?), or dropping becomes a free exit and the question
     disappears. Start with two robots and three rounds, then bring what survives to the engine.
