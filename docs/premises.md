# Premise ledger

Every result of the project is a conditional: given these readings of what arguing presupposes, these facts
and these modelling choices, the norms that survive are these. This ledger names each premise once, and
for every result lists the premises it uses, the evidence (a Lean theorem at every length, or an exhaustive
check within stated bounds) and the criticisms it answers. A critic can reject a premise; the ledger says
what goes with it.

Sources: justification.md (the justification model), kernel.md (the kernel engine), `lean/Justify.lean`,
`ae justify …` and `ae variation …` (`rust/`). The criticisms, source by source, with page numbers: literature.md.

## 1. Premises

### Readings (what arguing presupposes)

| Id | Reading | Status |
|---|---|---|
| R1 | **Answerability.** A dialogue binds every dialogue begun later, actual or counterfactual (one that force prevented counts) | derived: the only standard of seven that passes the self-application test (Lean: `passes`, rivals: `rivals_every_length`), and among all standards the only verdict that passes it and starts afresh (R12) (Lean: `characterise`, `answerability_unique`; #32). Conditional on the test as formalised, `SelfApplication`: exclusive cover of the first holder until it lets go (justification.md §5). **Goods only:** #32 is stated for one good. For bodies, R1's counterfactual dialogue (one force prevented counts) is part of `self_ownership`'s definitions, not derived |
| R2 | **Exclusivity.** A participant's means are its alone while the dialogue goes on | part of R1, and part of the test's hypothesis: its rival `shared` fails the test (`shared_fails_every`), and without it the test admits every dialogue counting, whose verdict isn't possession (`covered_admits_every`). One robot holding a good at a time (F4) doesn't supply it; it is the test's demand that some rule survive, read with exclusive presuppositions: equivalent to no two counted dialogues conflicting, a condition on the standard (`covered_survives_alone`, `every_no_verdict`). For copies the presupposition isn't exclusive and two covering robots share the verdict "anyone" (`rivalry_vs_copies`), so the exclusive right lapses with it (#7) |
| R3 | **Performative contradiction.** A norm that forbids what a counted dialogue presupposes is refuted | the method's definition of refutation |
| R4 | **Dialogues don't lapse.** A dialogue goes on until its robot lets go | derived from R13 (openness) and R5, for every lapse rule (Lean: `openness`, `r4_unique`; #33). Without R13 the test leaves it open: all 256 local lapse rules pass it, "only while arguing" among them (`ae justify openness`) |
| R5 | **Letting go.** A robot lets a good go by dropping it or delivering it (a gift); a body is never let go | assumed; title by declaration, voluntary slavery refuted given it. Its labour variant (dropping a good one worked on lets nothing go) passes the test too: a convention, C7. Read as losing hold, possession as title meets openness and the other conditions (Lean: `r5_needed`) |
| R6 | **Enforceability.** One may resist being silenced | a reading; with R7 it selects proportionate defence |
| R7 | **The exemption.** An aggressor can't object to force up to its own act's degree, while it acts | a reading; no exemption: nothing passes; wider: not unique (`window`); while it acts: proportionate defence alone (`now_unique`). Against anyone, not the victim only: where the victim can't answer, nothing else is enforceable (#36) |
| R7′ | **The lasting exemption.** … up to the degree of its worst act, at any later time | a rival reading of R7: estoppel then passes too, and nothing selects between them (`lasting_not_unique`) |
| R7″ | **Liability.** … also, once it has destroyed a good its victim was entitled to, to the use of its goods at any later time, up to the damage | a rival reading of R7: compensation for a destroyed good passes, a surcharge in goods stays refuted (#35). On a body it is R7, since force restores nothing: the force window's verdicts hold unchanged, proportionate defence alone (`now_unique`, `estoppel_fails_now`). So R7″ and R7′ are equally consistent, and only compensation separates R7 from both. In goods the floor doesn't select: every exemption reading, none included, clears the goods analogue of the force window, since taking a good back uses none of the aggressor's means. The rules do differ: compensation for a destroyed good is refuted under R7 and consistent under R7″ and R7′ (`ae justify compensation`) |
| R8 | **Prevention.** An argument not yet begun may not be prevented by force | a reading; selects custody of drones. Its extension to withholding the means to argue (omission) fails the test, or else yields to possession wherever they meet, whatever settles ties (`omission_dilemma`) |
| R9 | **Possibility.** Making a drone autonomous must stay possible | a reading; rules out protection that forbids operation |
| R10 | **Duress.** A threat to a good one holds decides one's answer, so a dialogue relies on every such good | a reading for humans; for a fiduciary robot it follows from F8. Hoppe (1987, quoted by Slenzok 2022, fn. 10) makes validity what one can agree to "not under threat of violence": support for it |
| R11 | **Uniformity.** One rule covers every good, since a history records control, not need | a premise (Hoppe's universalisability applied to goods) |
| R12 | **Fresh start.** Once no dialogue counted before some round is in force, what counts from that round on is what the standard counts on the history from there: lapsed claims leave no trace | a premise. With the test it derives R1 among all standards (#32). Without it, "the first dialogue binds, then the later one wins" passes the test (`ae justify characterise`), and so does "only the first dialogue counts", which leaves a good taken up after its first holder dropped it to no one (Lean: `fresh_start_needed`) |
| R13 | **Openness.** A claim stays open to criticism until its proposer withdraws it, and the proposer answers with the means it argued from; with R5, letting go is the withdrawal | a premise, shared with discourse ethics (Apel, Habermas). With R5 it derives R4 (#33). Without it, "in force only where it begins" meets every other condition and gives possession as title (Lean: `openness_needed`) |
| R14 | **Instrument.** An act that leaves another's body unable to argue uses that body, as a strike does, whatever the instrument | a reading (against *contact*: only force applied to the body uses it). With it a burden's receiver must consent (#40); without it consent is a convention |

### Readings that are conventions (both pass the test; the parties choose)

| Id | Choice | Evidence |
|---|---|---|
| C1 | credit: title passes on delivery, or on payment (retention) | `ae justify --credit` |
| C2 | a promise: lets nothing go (physical), or lets go when due (title transfer) | `ae justify promises` |
| C3 | consent: a gift of the means to argue lets go, or lets nothing go | `ae justify capability` |
| C4 | restitution: the exemption covers the aggressor's body only, or its goods too (seizure) | `ae justify restitution` |
| C5 | authorship: an order carried out is, or isn't, its author's act | `ae justify parties` |
| C6 | a robot's status: principal, or fiduciary of an owner | `ae justify fiduciary` |
| C7 | abandonment: dropping a good lets it go, or, for a good one worked on, only delivery does (labour) | `ae justify labour` |
| C8 | fraud: a gift obtained by a false statement lets go (delivery), or lets nothing go (informed consent) | `ae justify fraud` |
| C9 | acceptance: a gift its receiver didn't choose lets go (delivery), or lets nothing go (acceptance) | `ae justify imposed` |
| C10 | after the act, a lasting exemption (R7′, R7″) is against anyone, or against the victim only | `ae justify strangers` |
| C11 | an aggression's degree: its act's, or its consequences' (a taking that silences its victim is a strike) | `ae justify consequences` |
| C12 | negligence: a hazard its holder didn't contain spreads by its holder's act, or by no one's | `ae justify burdens` |
| C13 | partnership: a common project's acts are, or aren't, each partner's | `ae justify parties` (projects) |

### Facts

| Id | Fact |
|---|---|
| F1 | A robot argues with its own body, and only while it controls it |
| F2 | Either robot may propose and criticise (role symmetry) |
| F3 | Arguing needs some goods: room now, sustenance to go on (reliance is forced for them) |
| F4 | One holder at a time, and control is observable |
| F5 | Copying a good takes nothing from its holder (for copyable goods) |
| F6 | A robot is its body (identity survives a reset) |
| F7 | A strike prevents a drone's future dialogue; operation (restraint) doesn't |
| F8 | Every good a robot holds, it holds for a principal (an owner, a firm, investors), to whom it answers |

### Design choices of the model (D)

| Id | Choice | What is general anyway |
|---|---|---|
| D1 | Small worlds: two robots (three in `parties`), one good (two in `restitution`), 2–4 rounds | the core is proved for every horizon, any number of robots and of goods |
| D2 | Possession as a function of history: taking up and letting go are built in | the counted dialogues are proved to track it, and the rivals other functions |
| D3 | Norms say who may use each resource after each history: a robot, anyone, no one | every such norm is a candidate (4^5652 at 3 rounds) |
| D4 | Degrees of force as a scale (nothing, restraint, threat, strike) | the window is proved at any scale |
| D5 | The engine: units, classes, a grammar of proposals | E1–E3 proved for an abstract step; the engine checked to take such steps, and to satisfy E4 and E5 |

## 2. Results

Evidence: **L** proved in Lean at every length (named theorems); **E** exhaustive check (bounds); **S**
engine studies (corroboration only).

| # | Result | Premises | Evidence | Criticisms answered |
|---|---|---|---|---|
| 1 | Self-ownership: each body its robot's, for every horizon and number of robots | R1–R3 (R1's counterfactual dialogue, by definition), F1, F2; not R4: a dialogue that could have begun at each round protects the body then | L `self_ownership`, `passes`; E 1–4 rounds | "a slave can argue"; Murphy and Callahan (only during argument); Godefridi (control isn't appropriation: the step is R1 with R4) |
| 2 | Every rival standard fails the self-application test | R1–R3, F1, F2 | L `rivals_every_length`, `*_fails_every` | "why the first user, not latecomers or a privileged robot?" (the strongest: "might makes right", #1; the majority: #20); Terrell (faith, not logic: logic, given R1–R3) |
| 3 | Possession of goods arguing needs (room, sustenance) | R1–R5, F3 | L `no_reliance_fails`, `counts_iff`, `verdict`; E `ae justify reliance` | "standing room only": answered for room and sustenance |
| 4 | Possession of far goods | 3 + R11, or 3 + R10 | L `duress_forces_reliance` (with R10); E `ae justify reliance` | "standing room only": answered given uniformity, or for fiduciary robots (F8) |
| 5 | Proportionate defence, unique while the aggressor acts; excess force (beyond the act's degree) refuted under every duration of the exemption. Force after the act up to its degree is #24 (estoppel: consistent only under R7′, not selected) | R1–R4, R6, R7 | L `window`, `windowN`, `proportionate_only(N)`, `forfeiture_fails`, `plain_not_enforceable`; E `ae justify force`, `--gifts --rounds 4` | Kinsella (estoppel); "an aggressor need not argue" |
| 6 | A threat may be met with a threat, never a pre-emptive strike; against a robot that did nothing, whatever it could do, no force | 5 | L `threat_answer`, `capability_refuted`; E `ae justify force` (threats); S `ae variation world` (strike first: every scenario fails; striking the armed: 12.69% fail with one honest mistake, none with stand-down) | pre-emption; strike-first under uncertainty (Baginski) |
| 7 | No intellectual property | R1–R5, F5 | E `ae justify --copyable`; L `copies_force_anyone`, `ip_refuted` (any length, any robots: F5 makes the presupposition non-exclusive, and the rest is immediate) | IP defenders |
| 8 | Transfers by delivery; title by declaration and voluntary slavery refuted | R1–R5, F2 | L `gift`; E `ae justify --gifts` | Rothbard and Kinsella (title transfer); voluntary slavery |
| 9 | Credit terms a convention | R1–R5, C1 | E `ae justify --credit` | contract theories |
| 10 | Property through resets | R1–R5, F6 | E `ae justify --resets`; L `resets_change_nothing` (every lapse rule meeting openness ignores resets), `reset_lapse_fails` (lapse at a reset fails openness, whatever counts) | memory views of identity (escapes only by rejecting F6) |
| 11 | Custody of drones: restraint permitted, harm forbidden; never-arguers unprotected | R1, R8, R9, F7 | L `commissioning`, `prevention_selects_custody`, `prevention_thresholds`; E `ae justify drones` | infants, animals, the comatose |
| 12 | Only custody of a drone can be sold; under risk, custody permits the risk operation needs | 11 | L `exchange`, `risk_necessary` | sale of persons |
| 13 | Fiduciary robots keep their autonomy; an owner's link is delivery and estates only; instructions are proposals | R1–R5, C6 | E `ae justify fiduciary`; S `ae variation fleets` | "whose rights are these?" |
| 14 | Duress voids coerced gifts; extortion passes nothing to a fiduciary's extorter | R1–R5, R10, C6 | E `ae justify fiduciary` | consent under threat |
| 15 | Disputes without an arbiter: the possessor keeps a contested good; registries record, don't make title | R1–R5 | E `ae justify disputes` | "who judges?" |
| 16 | Firms: limited liability a credit term toward creditors, refuted toward victims; a firm outlives its officers | R1–R5, C1, F6 | E `ae justify firms` | limited liability as privilege |
| 17 | Restitution in kind required; seizure consistent given C4; a surcharge in goods refuted | R1–R5, R7, C4 | E `ae justify restitution` | restitution theories |
| 18 | A binding promise refuted under both readings; read as letting go, it abandons | R1–R5, C2 | E `ae justify promises` | title-transfer theory of contract |
| 19 | Giving away the means to argue a convention; the body never; need gives no title | R1–R5, F3, C3 | E `ae justify capability` | necessity, lifeboat cases (see #26) |
| 20 | Three parties: good-faith purchase, an arbiter's ruling and a majority's vote make no title; arbitration binds by escrow; owners don't answer for unordered acts; authors answer given C5 | R1–R5, R7, C5 | E `ae justify parties` | Habermas and Apel (majority); vicarious liability; "who judges?" |
| 21 | The engine's acts are just at every step: force only on proof (E1), proportionate force (E2), claims with holders (E3), restitution and no more (E4), honest mistakes repaid and never surcharged (E5) | 5, D5 | L `e1`, `e2`, `e2_window`, `e3`, `engine_force_permitted`; E `cargo test --test justice` (3 rounds; E4 and E5 checked only, with no Lean counterpart) | "a framework needs enforcement" |
| 22 | Survival doesn't select rules: the community survives a rule refuted under R7 and R7″ (a surcharge closes with no failure) and, under a standard that passes the test but forbids defence, fails in 41.55% of scenarios at h=3 | D5 | S `ae reach --surcharge on`, `ae variation world`, `ae justify reflexive`; kernel.md §9.9, §9.12 | survival-based (prudential) defences of AE |
| 23 | Impartiality of the surviving norms: renaming robots renames the verdict (`r_rename`), so every norm that agrees with the counted dialogues is rename-invariant, and one that isn't disagrees with them somewhere (the contrapositive, `discrimination_refuted`); caste, privilege and sovereign rules are refuted with witnesses, a separate exhaustive check | R1–R5, F2 | L `r_rename`, `impartial`, `impartial_fixed`, `discrimination_refuted`; E `ae justify` (caste, privilege, sovereign: witnesses) | Murphy and Callahan (Aristotle, barbarians); Terrell (universalisability unargued); Eabrasu (criterion separate); Slenzok (conflict-freedom doesn't exclude one owner of all: the test does) |
| 24 | Estoppel (Kinsella) is consistent only under the lasting exemption, and not selected there; two teeth for a tooth and excess force (beyond the act's degree) refuted under both | R1–R4, R6, R7 or R7′ | L `now_unique`, `estoppel_fails_now`, `lasting_not_unique`, `excess_fails_lasting`; E `ae justify force` (3 rounds; an act read as a claim gives R7 if the claim lapses as a dialogue does, R7′ only if it never lapses) | Kinsella 1992, 1996b, 1997 (literature.md KP, KE); Rothbard (two teeth); Eabrasu (force after the act needs a separate theory) |
| 25 | A robot threatened into a taking answers for it unless duress holds; under duress its threatener answers and it is excused; the victim recovers its good either way | R1–R5, R7, R10 | E `ae justify parties` (threats, 2 rounds, 3 robots) | Eabrasu (the coerced slave isn't the author); the soldier under orders at gunpoint |
| 26 | Necessity: reading withholding as prevention fails the test, for the last unit and for a surplus, unless need yields to possession wherever they meet; need gives no title; a robot that never held sustenance has no claim, nor one whose own release left it in need (`[A _ B]`, under the readings that pass); a duty on the taker alone, read as prevention, fails the test | R1–R5, F3, R8 | L `never_held`, `omission_dilemma`, `guaranteed_excludes` (any length, robots, units, tie rule); E `ae justify necessity` (one and two units, 3 rounds) | Georgists; Murphy and Callahan (fn. 8, dependence); welfare rights; lifeboat cases |
| 27 | Body parts: taking a part out uses the body, so self-ownership protects it with no premise about goods; a part taken out is a far good | R1–R5, F1 (and R10/R11 once out) | E `ae justify parts` | Murphy and Callahan (legs, kidneys); Eabrasu (definition) |
| 28 | Joint ownership by agreement is no title: a co-owner's right to use, or take, the good its partner holds is refuted whether pooling lets the good go or not; sharing is delivery | R1–R5 | E `ae justify joint` (3 rounds) | Slenzok (kibbutz, marriage: joint ownership under harmony) |
| 29 | Labour or first possession: both pass the test, and differ only on abandonment; labour acquires nothing first possession doesn't, since working a good uses it | R1–R4, R5 or C7 | E `ae justify labour` (3 rounds) | Locke and the early Hoppe (labour-mixing); Slenzok (the later Hoppe's first possession) |
| 30 | Fraud: whether a gift obtained by a false statement lets go is a convention; both readings pass, and under informed consent the deceived giver may only take its good back. Fraud about payment is the credit convention | R1–R5, C8 (C1) | E `ae justify fraud` (3 rounds) | Rothbard and Kinsella (fraud as implicit theft); the Perimeter (fraud as predation) |
| 31 | Disguised proposals: the kernel's record of never failing needs transparency. Read as speech, a disguise defeats K2 (71.42% failing at h=3); read as its deceiver's act, failures fall to 13.44% (3.14% with staged adoption, one unit adopting a new item per round), all of them a deceiver no member is left to stop | W9, W10, R10 or C5 | S `ae variation world`, `ae report --disguise speech\|author` | malware; "proposing is speech" |
| 32 | Answerability characterised: every standard (any function from a history to the dialogues that count; no order, no pairwise rule, no neutrality) that passes the self-application test and starts afresh covers each point with `r`'s robot, and answerability does both. Without R12 or without the test, other verdicts survive | the test (R2 within it), R12, F4 | L `characterise`, `answerability_axioms`, `answerability_unique` (any length, any number of robots), each condition needed (`fresh_start_needed`, `test_needed`), the test's "alone" included (`covered_admits_every`); E `ae justify characterise` (every standard, 1–5 rounds, 2 and 3 robots) | "seven standards are a chosen family"; "R1 is assumed, not derived" (answered only given `SelfApplication`, whose content is exclusive first-holder cover: justification.md §5) |
| 33 | Persistence from openness: for any lapse rule in force where it begins and lapsed by letting go (R5), openness and fresh start give R4's verdict. The test without openness accepts every local lapse rule | R13, R5, R12 | L `openness`, `r4_unique`, `r4_conditions` (any lapse rule, length, robots), openness needed (`openness_needed`); E `ae justify openness` (256 lapse rules with pauses: 2 robots 1–4 rounds, 3 robots 1–3) | Murphy and Callahan (only while arguing); "R4 is assumed"; possession as title |
| 34 | Imposed gifts: whether a gift needs its receiver's acceptance is a convention; both readings pass. Acceptance protects the giver, not the receiver: it lets the giver recall the good. Under delivery an unwanted good is dropped, which lets it go. The receiver's consent matters for a good that costs its holder: see #40 | R1–R5, C9 | E `ae justify imposed` (3 rounds) | a gift needs acceptance (Towards Liberty 2026, T5) |
| 35 | Compensation for a destroyed good is refuted under R7, since the act is over and the aggressor argues anew from what it holds. It passes under liability (R7″), which still refutes a surcharge, and under the lasting exemption (R7′), which permits both. So compensation doesn't select estoppel: holding it owed rejects R7, and leaves restitution against retribution open | R1–R5, R7, R7″ or R7′ | E `ae justify --rounds 4 compensation` (2 goods, no force on bodies) | Devrim 2026 (`criterion_clash`); restitution theories (Barnett). The engine's seizure of a pledge for a consumed good is this compensation, capped by E4 (kernel.md §3.3) |
| 36 | While it acts, an aggressor's exemption is against anyone: where the victim can't answer, defence by the victim only is unenforceable, so anyone may stop an aggression in progress. After the act, whom a lasting exemption is against is a convention: against anyone (R7′), strangers may use late force; against the victim only, Rothbard's rule passes and theirs is refuted. If force adds up, defence by anyone lets several together exceed the act's degree; one responder at a time, the victim first, passes | R1–R4, R6, R7, C10 | E `ae justify strangers` (3 robots, 3 rounds, two worlds); L at every length and any number of robots: `one_responder_every` (passes, enforceable, bounded), `victim_only_fails_every`; one round: `enforceable_strangers`, `anyone_unbounded` | Rothbard (only the victim answers after the act); Devrim 2026 (agent-relative late force); Dominiak, Wysocki and Wójtowicz 2023 (erga omnes, DW1–DW10) |
| 37 | A forced sale (a taking paid for) is refuted given R5, whatever the price; its reading passes the test only by counting being paid as letting go, which gives up R5 | R1–R5 | E `ae justify sale` (3 rounds); L `forced_sale` (any length, any goods: the price never enters R5), `sale_not_r5` | Steiner (equal shares), land rent; Devrim 2026 (price rules left to the burden of proof) |
| 38 | Harm through consequences: an aggression's degree may count what it causes (a taking that silences its victim graded as a strike) or not; both pass. A need can't count: grading the entitled holder of what another lacks as an aggressor is refuted | R1–R5, R7, C11, #26 | E `ae justify --rounds 4 consequences`; L `consequences_window`, `consequences_every` (every length, any number of robots from two: a grading passes and is enforceable exactly when it is 0 without an aggression and at least the act's degree with one) | the Ultimate Law (proportion with consequences included); issue 002 |
| 39 | Deterrence: a passive defence (a wall) is never an aggression, and treating it as a threat is refuted. A counter-threat answers a threat while it stands. Kept up after the threat ends it is an aggression under R7; mutual standing threats alternate between aggression and answer under R7, and are just only under R7′. Whether an armed peace may last is the duration convention. Read as a bound over time, proportion refutes a standing response to one act (`[-r r- r-]`) and leaves R7 and estoppel used once. Proportion over time is a reading, not forced by the test; given it with enforceability, defence is unique and estoppel used once is defence deferred | R1–R4, R6, R7 or R7′, R10 | E `ae justify force` (deterrence); L `wall_never`, `armed_peace_lasting`, `armed_peace_now` (every length, any degrees), `sum_unique`, `estoppel_fails_sum` | the costly stalemate (Baginski 2026, B9); deterrence as peace |
| 40 | Burdens: under the instrument reading (R14) an imposed burden is refuted as a gift, so the receiver must consent, and may return it to its imposer; under contact, consent is a convention. Whether a holder answers for a hazard it didn't contain is a convention (C12); unlike need (#38), the harm comes from the holder's own good | R1–R5, R7, R14 or contact, C12 | E `ae justify burdens` (3 rounds); L `consent_test`, `consent_enf` (every length, either reading of a spread), `delivery_refuted`, `no_return_unenforceable`, `strict_refuted_omission`; S `ae variation world` (burdens in the engine, imposed or spreading: the imposer disabled in return, nothing fails, since the kernel doesn't count lost dialogue; contact graded by consequence, `--consequence on`, is identical to instrument) | a gift needs acceptance (Towards Liberty, T5); negligence (issue 008); Baginski 2026 |
| 41 | Authority is worth what it sees: an arbiter chosen in advance with no sight of its own adds no evidence (worse than own sight with everything observed, no better than counting testimony with nothing observed); one that sees every act is a complete record. Nozick's prohibition of independents' procedures has a ground only against those that stop innocents, which E1 already forbids | W3, W9, E1 | S `ae variation authority` (2F + D, h=3) | Nozick (dominant protective agency); Kant (a judge in one's own case); Hoppe (arbiters chosen in advance) |
| 42 | Coverage: failure grows from the first act the record misses (10% missed: 0.48–1.91% of D's strategies go free, by rule of proof; all missed: 9.27–59.14%), and the burden of proof never stops an innocent at any coverage. What coverage buys is stoppability, not deterrence | W3 (coverage), W9, E1 | S `ae variation coverage` (2F + D, h=3). Not a Lean statement: a share of an engine search, not a property of rules | the hidden murder; "certainty over severity" (Nagin 2013) |
| 43 | Deterrence by certainty: a D that weighs its gain against the cost of acting is deterred under the just response exactly when the chance it goes free is below that cost relative to the gain, so certainty is the only lever. Severity, the other lever, is force beyond return: refuted beyond the act's degree, and up to it consistent only under R7′, which common ground excludes (#24, #51) | W3, #24, #42 | S `ae variation deterrable` (2F + D, h=3) | "certainty over severity" (NIJ 2016, Nagin 2013) |
| 44 | Outlaws: forfeiting all protection for any aggression is excess force, refuted. For a killer it is estoppel at the top degree, since no force exceeds a strike: refuted under R7 (`[-S --]`), consistent under R7′ and not selected, refuted under proportion over time. Whether strangers may use it is C10 | R1–R4, R6, R7 or R7′, C10 | E `ae justify force` (estoppel); L `outlaw_fails_now`, `outlaw_lasting`, `outlaw_fails_sum` (every length) | the outlaw (Ultimate Law; issue 003); Rothbard |
| 45 | Revision: undoing a finding whose support fails (testimony of a stopped unit discounted, the stop an honest mistake) leaves an innocent still stopped at the end in 0.17–0.60% of D's strategies instead of 3.00–11.69%, and changes no D-free rate. Against two colluding Ds it undoes less (2.22–7.20% still stopped, out of
6.48–16.35%) and shifts D-free by at most 0.13 points either way, since a D stopped on a falsely stopped
unit's testimony is restored. It repairs harm to innocents, not the aggressors private acts let go | W3, W8, E1, E5 | L `AE.Revision` (`sight_kept`, `proves_antitone`, `never_undone`, `undone_only_on_testimony`: no aggressor proven at the start is freed, a stop on sight is never undone); S `ae variation revision` (2F + D, h=3); `ae revision 2 2 2` (two colluding Ds, h=2) | a judgment holds only while its facts stay proven (Ultimate Law; issue 006) |
| 46 | A dominant aggressor: with strength from goods, a D answered at once by all units is stopped in every scenario in which it acts iff it starts at most two below their joint strength (a taking moves the margin by two); each round of delay costs two more; defence by the victim only lets any D stronger than one unit pick them off. W4 and W5 are one condition: the defenders outweigh the D by more than it can take before they answer | W3, W4, W5, #36 | L `AE.Dominance` (`run_margin`, `held`, `dominant`, `at_once`, `victim_alone`; any strengths, takings and delay; the engine's gate `strongEnough_iff`, `strongEnough_cut`); S `ae variation dominance` (2–4 units, 1–2 goods, 6 rounds, every D strategy); S the kernel with `--strength` (2 and 3 units, h=3: the cut at joint strength − 2; with `--delay on`, a round late, at joint strength − 4; against two Ds one unit lower, since the second disables one: 3 units stop strength 2, not 3) | the singleton and the perimeter (Ultimate Law; issue 005); decentralised defence |
| 47 | Joint liability: a partner answers for a taking by the other that it didn't order only under C13 (a common project's acts are each partner's), and only for the round of the project; a standing partnership is refuted under both readings | R1–R5, R7, C13 | E `ae justify parties` (projects, 2 rounds) | group crime, joint and several liability (Graf 2011, GR8; Kinsella and Tinsley) |
| 48 | A failed accusation: a bare accusation is speech and nothing is owed for the time spent answering it, under every reading. One backed by a threat is force; the time it compels is a destroyed good, so compensation for it passes or fails as #35 (refuted under R7, consistent under R7″ and R7′) | #6, #35, R7, R7′, R7″, R10, E1 | L `bare_owes_nothing` (every reading, any number of accusations), `threat_after_now` (R7), `threat_after_lasting` (R7′: consistent, not selected), `bare_owes_nothing_liable` and `threat_after_liable` (R7″: compensation passes, a surcharge in goods fails); E in goods as #35 (`ae justify compensation`) | Hoppe 2016 (HO8): the failed accuser owes compensation for the defendant's time |
| 49 | Colluding Ds: with two, a rule of proof needs more testimonies than there are colluders. Two testimonies cascade (0.20% violence observed, 0.77% private), three or own sight never do; 28.01% fail under every rule because two Ds can strike both units at once (the evidence table, kernel.md §9.6: the same kind of failure as #46's margin of zero, but #46 and `AE.Dominance` have one aggressor and don't state two simultaneous strikes), and the burden of proof helps less than with one D | W3, W5, E1 | S `ae evidence 2 2 2` (2F + 2D, h=2); L `colluders_short` (fewer distinct colluders than the rule needs never prove a false reason, whatever is excluded), `colluders_enough` | Byzantine agreement (kernel.md §11); collusion against testimony (issue 006) |
| 50 | Deception: a robot deceived into a taking answers for it under every reading, since it used another's means, and a lie uses none of the deceived robot's means (the models have no belief state: literature AV4; E5); its deceiver answers too only under the authorship reading (C5). Unlike duress (#25), no reading moves the act off the hand | R1–R5, R7, #36, C5 | E `ae justify parties` (deceptions, 2 rounds, 3 robots) | the con man's tool; Rothbard (fraud as implicit theft) |
| 51 | Mixed conventions: robots that read one convention differently feud if each acts on its own reading (force between them in 82–97% of scenarios, from the first contested answer to the horizon when all act); force only on common ground (every reading present permits it) is just under every reading in every scenario. It loses nothing where a reading only permits more, which is where the stricter norm passes under the wider reading too (R7′, R7″, C4, C5, C10–C13); where the readings assign a good to different owners (C1–C3, C6–C9), the holder keeps it (#15) and that wrong stands under the other reading, unless the parties chose a reading beforehand | W3, C1–C13, R7/R7′/R7″, #15; that every reading leaves the parties' prior choice to them (premised) | L `AE.Mixed` (`common_never_grows`: on common ground no reading ever counts a new aggressor; `own_feud`: on their own readings, while both are held and all act, a disputed robot remains in every round; any number of robots and rounds); S `ae variation mixed` (2 and 3 robots, every mix, 4 rounds, every choice; `rust/src/mixed.rs` tests; in the engine, a victim surcharges in 39.50% of scenarios under `--surcharge on`, 2F h=3, each a feud beside an R7 reader, and the common-ground world fails in none); which kind each question is: E `ae justify` (compensation, restitution, strangers, parties, burdens; --credit, promises, capability, fiduciary, fraud, labour, imposed) | Friedman 1994 (DF9: violence where classifications differ); open question 009 |

### 2.1 The paper's items and the ledger

The paper (paper.md §3) numbers its core results 1–7; the ledger numbers every result. They differ, so the
paper cites its own items as §3.n and ledger results as #n.

| Paper | Ledger |
|---|---|
| §3.1 Self-ownership | #1 |
| §3.2 The rivals fail | #2 |
| §3.3 Possession | #3 |
| §3.4 Far goods | #4 |
| §3.5 Impartiality | #23 |
| §3.6 Answerability, characterised | #32 |
| §3.7 Persistence, from openness | #33 |

## 3. What rejecting a premise costs

| Rejected | Lost | Kept |
|---|---|---|
| R1 (answerability) | for goods: some rival standard decides instead, and it fails its own test; R1 is derived there (#32, one good), so rejecting it means rejecting the test as formalised or R12. For bodies: the counterfactual dialogue, which is definitional, so rejecting it loses self-ownership against force (`actual` fails, #2) | — |
| R4 (no lapse) | property in goods over time; "only while arguing" returns for goods. R4 is derived (#33), so rejecting it means rejecting R13 or R5 | self-ownership at each moment |
| R12 (fresh start) | the uniqueness among all standards: "only the first counts" passes the test (Lean `fresh_start_needed`), and so does "first then later" (Rust `first_then_later`, `ae justify characterise`) | the result among the seven (#2) |
| R13 (openness) | R4: the test then accepts every lapse rule, and property over time goes with it; possession as title meets every other condition (`openness_needed`) | self-ownership at each moment; R1 |
| R5 (letting go) | transfers; title by declaration and forced sale return (#37); read as losing hold, possession as title meets openness (Lean: `r5_needed`) | self-ownership, first possession |
| R6 or R7 | defence: no force passes (no exemption), or any within a window (wider) | the window theorem itself |
| R7 for R7′ | the uniqueness of proportionate defence: estoppel becomes consistent | excess force (beyond the act's degree) stays refuted |
| R7 for R7″ | nothing selects between them either; compensation for a destroyed good becomes consistent | a surcharge in goods stays refuted |
| R8, R9 | custody of drones; never-arguers were unprotected anyway | autonomous robots' rights |
| R10 and R11 | far goods: they become a convention | bodies, room, sustenance |
| F5 | the IP result (for goods whose copying harms the holder) | everything else |
| F6 | persistence through resets | everything else |
| F8 | the duress route to far goods: back to R11 | everything else |
| D2 | the claim that AE's possession function is the one the counted dialogues track is still proved; a different function of history would have to be proposed and tested | — |

## 4. What no premise here reaches

- **Is and ought, and why justify at all** (kind E): outside the model.
- **The test, fresh start and openness:** R1 and R4 are derived (#32, #33). What they rest on, the
  self-application test, R12 and R13, isn't. (The bridge, that a justified rule passes the test, is a
  separate premise: justification.md §9.) R13 fixes the proposer's horizon at "until it lets go", so the defence of
  persistence is a defence of openness.
- **Splits by kind of use** (D3): a norm gives each resource one verdict per history, so a right split by
  use (one robot may read a book, another may burn it) can't be stated. Splits by time and situation can
  (Ashbach, AS1).
- **Shared organs** (F1, F4): conjoined twins who use one heart at once, as in Wollen's case (WO1–WO4),
  break the assumptions that each robot argues with its own body and that a resource has one holder at a
  time. No result covers them; a tie rule would be a convention.
- **Adequacy:** whether robot dialogue as modelled is argumentation; the model shows only that results
  don't depend on the details a critic targets.
- **Which reading of the exemption's duration** (R7 or R7′) is the concept of arguing: the test passes both.
- **The engine's world** (kernel.md W1–W5): its assumptions that force works (W4) and that aggressors
  are few (W5) are one condition, a margin of joint strength over what an aggressor can take before the
  answer comes (#46). The model doesn't show that any society keeps that margin.
- **The Rust engine itself:** tested, not proved, against the Lean step.
