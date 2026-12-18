# Premise ledger

Every result of the project is a conditional: given these readings of what arguing presupposes, these facts
and these modelling choices, the norms that survive are these. This ledger names each premise once, and
for every result lists the premises it uses, the evidence (a Lean theorem at every length, or an exhaustive
check within stated bounds) and the criticisms it answers. A critic can reject a premise; the ledger says
what goes with it.

Sources: justification.md (the justification model), kernel.md (the kernel engine), `lean/Justify.lean`,
`ae justify …` and `ae variation …` (`rust/`). The criticisms, source by source, with page numbers: literature.md.

Checked by tests (`rust/tests/ledger.rs`): every premise column names only defined premises; every result
names the premises its Lean theorems take as hypotheses (`lean/premise_map.txt`, which Lean itself
generates: the test, fresh start, openness, R5, publicity); and the table of the exemption's duration lists
every result that uses it.

## 1. Premises

### Readings (what arguing presupposes)

| Id | Reading | Status |
|---|---|---|
| R1 | **Answerability.** A dialogue binds every dialogue begun later, actual or counterfactual (one that force prevented counts) | derived: the only standard of seven that passes the self-application test (Lean: `passes`, rivals: `rivals_every_length`), and among all standards the only verdict that passes it and starts afresh (R12) (Lean: `characterise`, `answerability_unique`; #32). Conditional on the test as formalised, `SelfApplication`: exclusive cover of the first holder until it lets go (justification.md §5). **Goods only:** #32 is stated for one good. For bodies, R1's counterfactual dialogue (one force prevented counts) is part of `self_ownership`'s definitions, not derived |
| R2 | **Exclusivity.** A participant's means are its alone while the dialogue goes on | part of R1, and part of the test's hypothesis: its rival `shared` fails the test (`shared_fails_every`), and without it the test admits every dialogue counting, whose verdict isn't possession (`covered_admits_every`). One robot holding a good at a time (F4) doesn't supply it alone; it is the test's demand that some rule survive, read with exclusive presuppositions: equivalent to no two counted dialogues conflicting, a condition on the standard (`covered_survives_alone`, `every_no_verdict`). The criterion of presupposition (a condition that holds wherever the dialogue is held, the one that decides copies) supplies the exclusive reading from F4: wherever a robot's dialogue is held it is the resource's one holder, so the dialogue presupposes that no one else holds it (`criterion_exclusive_for_own_body`, stated for any resource). In the bridge's terms R2 is the reading of "a standard permits a robot's use" as "guarantees it" (`selfApplication_iff_passesT`). For copies the presupposition isn't exclusive and two covering robots share the verdict "anyone" (`rivalry_vs_copies`), so the exclusive right lapses with it (#7) |
| R3 | **Performative contradiction.** A norm that forbids what a counted dialogue presupposes is refuted | the method's definition of refutation |
| R4 | **Dialogues don't lapse.** A dialogue goes on until its robot lets go | derived from R13 (openness) and R5, for every lapse rule (Lean: `openness`, `r4_unique`; #33). Without R13 the test leaves it open: all 256 local lapse rules pass it, "only while arguing" among them (`ae justify openness`) |
| R5 | **Letting go.** A robot lets a good go by dropping it or delivering it (a gift); a body is never let go | assumed; title by declaration, voluntary slavery refuted given it. Its labour variant (dropping a good one worked on lets nothing go) passes the test too: a convention, C7. Read as losing hold, possession as title meets openness and the other conditions (Lean: `r5_needed`) |
| R6 | **Enforceability.** One may resist being silenced | a reading; with R7 it selects proportionate defence |
| R7 | **The exemption.** An aggressor can't object to force up to its own act's degree, while it acts | a reading; no exemption: nothing passes; wider: not unique (`window`); while it acts: proportionate defence alone (`now_unique`). Against anyone, not the victim only: where the victim can't answer, nothing else is enforceable (#36) |
| R7′ | **The lasting exemption.** … up to the degree of its worst act, at any later time | a rival reading of R7: estoppel then passes too, and nothing selects between them (`lasting_not_unique`) |
| R7″ | **Liability.** … also, once it has destroyed a good its victim was entitled to, to the use of its goods at any later time, up to the damage | a rival reading of R7: compensation for a destroyed good passes, a surcharge in goods stays refuted (#35). On a body it is R7, since force restores nothing: the force window's verdicts hold unchanged, proportionate defence alone (`now_unique`, `estoppel_fails_now`). So R7″ and R7′ are equally consistent, and only compensation separates R7 from both. In goods the floor doesn't select: every exemption reading, none included, clears the goods analogue of the force window, since taking a good back uses none of the aggressor's means. The rules do differ: compensation for a destroyed good is refuted under R7 and consistent under R7″ and R7′ (`ae justify compensation`) |
| R7‴ | **Until settlement.** … up to the degree of its act while it acts, and after it, until it settles (its victims made whole, or they pardoned it), to restraint | a rival reading of R7, between R7 and R7′ (`settled_nest`). The cap at restraint is part of the reading: holding stops the next act, and more neither stops nor restores. Incapacitation (restraint until settlement) passes, and so does defence, so nothing selects between them (`settled_not_unique`); late force up to a strike's degree is refuted (`late_fails_settled`), late force for good once the aggressor settles (`estoppel_fails_settled`), excess force always (`excess_fails_settled`) (#52) |
| R8 | **Prevention.** An argument not yet begun may not be prevented by force | a reading; selects custody of drones. Its extension to withholding the means to argue (omission) fails the test, or else yields to possession wherever they meet, whatever settles ties (`omission_dilemma`) |
| R9 | **Possibility.** Making a drone autonomous must stay possible | a reading; rules out protection that forbids operation |
| R10 | **Duress.** A threat to a good one holds decides one's answer, so a dialogue relies on every such good | a reading for humans; for a fiduciary robot it follows from F8. Hoppe (1987, quoted by Slenzok 2022, fn. 10) makes validity what one can agree to "not under threat of violence": support for it |
| R11 | **Uniformity.** One rule covers every good, since a history records control, not need | a premise (Hoppe's universalisability applied to goods). Not derivable from role symmetry (F2): that is symmetry over robots, and the test itself tells goods apart by reliance (F3). Its content is that a dialogue may stand on any good its robot holds; given that, the verdict reads only a good's history of control (Lean `r_relabel_goods`, by definition). It follows from R16 and F9, for every good that can serve in arguing (`argued_from`); taken on its own it also covers a good that can't, about which no dialogue says anything (`not_argued_from`) |
| R12 | **Fresh start.** Once no dialogue counted before some round is in force, what counts from that round on is what the standard counts on the history from there: lapsed claims leave no trace | a premise. With the test it derives R1 among all standards (#32). Without it, "the first dialogue binds, then the later one wins" passes the test (`ae justify characterise`), and so does "only the first dialogue counts", which leaves a good taken up after its first holder dropped it to no one (Lean: `fresh_start_needed`). It can't be replaced by the test applied to every holder of a good every earlier holder let go: a robot that seized the good and lost it back never let go, yet a later taker is entitled once the owner drops it, so which earlier dialogues are lapsed depends on which were counted, the recursion R12 states (`free_scope_too_weak`). Nor does the criterion of presupposition give it: the criterion stops a lapsed dialogue constraining later verdicts, but "only the first counts" fails by protecting a later dialogue too little, which no presupposition of the lapsed one detects |
| R13 | **Openness.** A claim stays open to criticism until its proposer withdraws it, and the proposer answers with the means it argued from; with R5, letting go is the withdrawal | a premise, shared with discourse ethics (Apel, Habermas). With R5 it derives R4 (#33). Without it, "in force only where it begins" meets every other condition and gives possession as title (Lean: `openness_needed`). Openness fixes that a claim lasts until withdrawn; what withdraws it is R5's reading (dropping or delivering). Withdrawal by declaration while keeping the good, effective when it falls due, is C2's title-transfer reading: it passes too, and then the declared good is no one's and whoever holds it takes it up (`ae justify promises`, #18). So the identification of withdrawal with letting go is R5, not openness |
| R14 | **Instrument.** An act that leaves another's body unable to argue uses that body, as a strike does, whatever the instrument | a reading (against *contact*: only force applied to the body uses it). With it a burden's receiver must consent (#40); without it consent is a convention |
| R15 | **The aggressor's risk.** Where readings that pass the test differ only on the answer to an act every reading counts as an aggression, the answer follows the wider reading, but no further than R7‴ on bodies (restraint until settlement) and liability in goods (up to the damage); everywhere else force keeps to common ground | premised, not derived; among the three resolutions modelled, a weaker premise selects it (no robot innocent under every reading bears a wrong: `ae variation resolutions`, justification.md §4), and the bound is a premise of its own (nothing beyond what stops or restores). Common ground wrongs no one where the wider reading only permits more, and R15 then adds a wrong under the stricter reading, against the aggressor. Where the wider reading makes the answer owed to the victim (itself a premise), every resolution leaves a wrong under some reading unless the aggressor pays or the victim pardons, and R15 puts it on the aggressor (#53). Its arguments, avoidability and known guilt, have limits (justification.md §4) |
| R16 | **Use, not need.** A dialogue presupposes the means it uses, though others would have served as well | a reading; the rival, *need*, has it presuppose only that something that serves is left. By need a means is protected exactly when nothing else would serve (`need_protects_iff`): the body still is (F6), but a robot may be put out of the room it argues in wherever another is free. By use every held means that serves is protected, needed or not (`use_protects_iff`). The bridge's use premise and "presupposes" elsewhere in the model are by use already (literature AV4); in a model with one room (#3) the two readings agree. **It follows from publicity**: a justified rule permits *every* proposal of it, one made from each thing a robot could argue from included, which is the reading by use exactly (`publicity_by_use`). The reading by need asks only that each robot be permitted *some* proposal (`some_proposal_by_need`), and then a rule that takes everything from everyone but a cell to argue in passes (`cell_passes_by_need`), as does one that moves each robot on every round (`moved_on`). Left to a critic: telling proposals apart by content only, not by where they are made from |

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
| C11 | an aggression's degree: its act's, or its consequences' (a taking that silences its victim is a strike). Under R14 the second follows for a taking that silences: it leaves the victim's body unable to argue, which R14 counts as using that body, so C11 is open only under contact (by R14's statement, not a separate check) | `ae justify consequences` |
| C12 | negligence: a hazard its holder didn't contain spreads by its holder's act, or by no one's | `ae justify burdens` |
| C13 | partnership: a common project's acts are, or aren't, each partner's | `ae justify parties` (projects) |

Five of these are one schema, when a transfer lets go: C1 and C2 say *when* (on delivery or payment; at
once or when due), C3, C8 and C9 say *whether* (a gift of the means to argue; one obtained by a false
statement; one its receiver didn't choose), each with delivery as the narrow reading. They don't fold into
one choice: C3 is about what is given, C8 about the giver's will and C9 about the receiver's, so each
concerns a different event; each passes either way in its own job (they aren't checked jointly), and
nothing in the test ties a reading of one to a reading of another. Folding C8 and C9 into "a gift lets go only on a meeting of
informed wills" would be a modelling choice that forbids combinations no check refutes, not a
simplification of what it shows. The schema shortens their statement; the count of independent choices
stays thirteen.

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
| F9 | Any good a robot holds can serve it in arguing: to stand on, run on, write on, show or speak through. Empirical, and doubtful for some goods; a good that can't serve isn't reached (`not_argued_from`) |

### Design choices of the model (D)

| Id | Choice | What is general anyway |
|---|---|---|
| D1 | Small worlds: two robots (three in `parties`), one good (two in `restitution`), 2–4 rounds | the core is proved for every horizon, any number of robots and of goods |
| D2 | Possession as a function of history: taking up and letting go are built in | the counted dialogues are proved to track it, and the rivals other functions. The function is pinned by three principles of control: nobody entitled before the first round, title to an unclaimed good begins with control, title persists until release (`title_unique`); without each, another rule meets the rest (`title_needs_p0`, `title_needs_p1`, `title_needs_p2`: title from nowhere, no title ever, title as current control). The principles are not premises beside the test: P0 is a definition, P1 is what the test demands of the holder's dialogue (it stands on what its robot holds back to its take-up: F3, or R11 or R10 for a far good), and P2 is R4. In one statement: any standard passing the test and starting afresh gives the verdict of the rule these principles fix (`characterise_title`; for several goods, `characteriseS_title`). Whatever others do, title moves only by its holder's release (`title_moves_only_by_release`, for several goods `title_moves_only_by_releaseS`): no one changes another's entitlement without force except by bringing that holder to act, the deadlock a proposal answers |
| D3 | Norms say who may use each resource after each history: a robot, anyone, no one | every such norm is a candidate (4^5652 at 3 rounds) |
| D4 | Degrees of force as a scale (nothing, restraint, threat, strike) | the window is proved at any scale |
| D5 | The engine: units, classes, a grammar of proposals | E1–E3 proved for an abstract step; the engine checked to take such steps, and to satisfy E4 and E5 |

## 2. Results

Evidence: **L** proved in Lean at every length (named theorems); **E** exhaustive check (bounds); **S**
engine studies (corroboration only).

| # | Result | Premises | Evidence | Criticisms answered, and accounts it bears on |
|---|---|---|---|---|
| 1 | Self-ownership: each body its robot's, for every horizon and number of robots | R1–R3 (R1's counterfactual dialogue, by definition), F1, F2; not R4: a dialogue that could have begun at each round protects the body then | L `self_ownership`, `passes`; E 1–4 rounds | "a slave can argue"; Murphy and Callahan (only during argument); Godefridi, as Eabrasu reports him (EA2: control isn't appropriation; for bodies the step is R1's counterfactual dialogue, `actual_fails`) |
| 2 | Every rival standard fails the self-application test | R1–R3, F1, F2 | L `rivals_every_length`, `*_fails_every` | "why the first user, not latecomers or a privileged robot?" (the strongest: "might makes right", #1; the majority: #20); Terrell (faith, not logic: logic, given R1–R3) |
| 3 | Possession of goods arguing needs (room, sustenance) | R1–R5, F3 | L `no_reliance_fails`, `counts_iff`, `verdict`, `countsS_iff` (several goods); E `ae justify reliance` | "standing room only": answered for room and sustenance |
| 4 | Possession of far goods. The boundary is a theorem: a chain of needs without substitutes from a dialogue's means reaches a good with no further premise; a good no chain reaches, or one of several substitutes, leaves the test silent, so far goods need R10, R11, or R16 with F9: by use, the dialogue a robot could hold from a good stands on it, needed or not | #3 + R16 + F9, or #3 + R11, or #3 + R10 | L `argued_from`, `not_argued_from`, `use_protects_iff`, `need_protects_iff`, `publicity_by_use` (with R16 and F9), `duress_forces_reliance` (with R10), `r_relabel_goods` (with R11, by definition), `chain_refutes`, `unreached_silent`, `substitute_not_protected`, `all_substitutes_refute` (`AE.Reach`, the boundary); E `ae justify reach` (every need structure on four resources: the necessary resources are Lean's closure where there are no substitutes, and a substitute alone is unprotected); E `ae justify reliance` | "standing room only": answered given uniformity, or for fiduciary robots (F8) |
| 5 | Proportionate defence, unique while the aggressor acts; excess force on a body (beyond the act's degree) refuted under every duration of the exemption (a surcharge in goods is refuted only under R7 and R7″: #17, #35). Force after the act up to its degree is #24 (estoppel: consistent only under R7′, not selected) | R1–R4, R6, R7 | L `window`, `windowN`, `proportionate_only(N)`, `forfeiture_fails`, `plain_not_enforceable`; E `ae justify force`, `--gifts --rounds 4` (the R7 forfeiture witness `[AAA AAB AAA >AAB]`) | Kinsella (estoppel); "an aggressor need not argue" |
| 6 | A threat may be met with a threat, never a pre-emptive strike; against a robot that did nothing, whatever it could do, no force | #5 | L `threat_answer`, `capability_refuted`; E `ae justify force` (threats); S `ae variation world` (strike first: every scenario fails; striking the armed: 12.69% fail with one honest mistake, none with stand-down) | pre-emption; strike-first under uncertainty (Baginski) |
| 7 | No intellectual property | R1–R5, F5 | E `ae justify --copyable`; L `copies_force_anyone`, `ip_refuted` (any length, any robots: F5 makes the presupposition non-exclusive, and the rest is immediate) | IP defenders |
| 8 | Transfers by delivery; title by declaration and voluntary slavery refuted | R1–R5, F2 | L `gift`; E `ae justify --gifts` | Rothbard and Kinsella (title transfer); voluntary slavery |
| 9 | Credit terms a convention | R1–R5, C1 | E `ae justify --credit` | contract theories |
| 10 | Property through resets | R1–R5, R12, R13, F6 | E `ae justify --resets`; L `resets_change_nothing` (every lapse rule meeting openness ignores resets), `reset_lapse_fails` (lapse at a reset fails openness, whatever counts) | memory views of identity (escapes only by rejecting F6) |
| 11 | Custody of drones: restraint permitted, harm forbidden; never-arguers unprotected | R1, R8, R9, F7 | L `commissioning`, `prevention_selects_custody`, `prevention_thresholds`; E `ae justify drones` | infants, animals, the comatose |
| 12 | Only custody of a drone can be sold; under risk, custody permits the risk operation needs | #11 | L `exchange`, `risk_necessary` | sale of persons |
| 13 | Fiduciary robots keep their autonomy; an owner's link is delivery and estates only; instructions are proposals | R1–R5, C6 | E `ae justify fiduciary`; S `ae variation fleets` | "whose rights are these?" |
| 14 | Duress voids coerced gifts; extortion passes nothing to a fiduciary's extorter | R1–R5, R10, C6 | E `ae justify fiduciary` | consent under threat |
| 15 | Disputes without an arbiter: the possessor keeps a contested good; registries record, don't make title | R1–R5 | E `ae justify disputes` | "who judges?" |
| 16 | Firms: limited liability a credit term toward creditors, refuted toward victims; a firm outlives its officers | R1–R5, C1, F6 | E `ae justify firms` | limited liability as privilege |
| 17 | Restitution in kind required; seizure consistent given C4; a surcharge in goods refuted | R1–R5, R7, C4 | E `ae justify restitution` | restitution theories |
| 18 | A binding promise refuted under both readings; read as letting go, it abandons | R1–R5, C2 | E `ae justify promises` | title-transfer theory of contract |
| 19 | Giving away the means to argue a convention; the body never; need gives no title | R1–R5, F3, C3 | E `ae justify capability` | necessity, lifeboat cases (see #26) |
| 20 | Three parties: good-faith purchase, an arbiter's ruling and a majority's vote make no title; nor does a levy, a collector's taking of a held good, by its own word or by a majority's vote for it (with #37: whatever it gives back); arbitration binds by escrow; owners don't answer for unordered acts; authors answer given C5 | R1–R5, R7, C5 | E `ae justify parties` | Habermas and Apel (majority); vicarious liability; "who judges?"; taxation (T6, HO11, DF3, DF12) |
| 21 | The engine's acts are just at every step: force only on proof (E1), proportionate force (E2), claims with holders (E3), restitution and no more (E4), honest mistakes repaid and never surcharged (E5) | #5, D5 | L `e1`, `e2`, `e2_window`, `e3`, `engine_force_permitted`; E `cargo test --test justice` (3 rounds; E4 and E5 checked only, with no Lean counterpart) | "a framework needs enforcement" |
| 22 | Survival doesn't select rules: the community survives a rule refuted under R7 and R7″ (a surcharge closes with no failure) and, under a standard that passes the test but forbids defence, fails in 41.55% of scenarios at h=3 | D5 | S `ae reach --surcharge on`, `ae variation world`, `ae justify reflexive`; kernel.md §9.9, §9.12 | survival-based (prudential) defences of AE |
| 23 | Impartiality of the surviving norms: renaming robots renames the verdict (`r_rename`), so every norm that agrees with the counted dialogues is rename-invariant, and one that isn't disagrees with them somewhere (the contrapositive, `discrimination_refuted`); a rule that gives every held good to one robot (a sovereign or caste rule) is refuted for any number of robots (`sovereign_refuted`), and the enumerated caste, privilege and sovereign rules with witnesses | R1–R5, F2 | L `r_rename`, `impartial`, `impartial_fixed`, `discrimination_refuted`, `sovereign_refuted`; E `ae justify` (caste, privilege, sovereign: witnesses) | Murphy and Callahan (Aristotle, barbarians); Terrell (universalisability unargued); Eabrasu (criterion separate); bears out Slenzok (2022, p. 59: consistency alone would allow one owner of all; a universal community of arguers doesn't) |
| 24 | Estoppel (Kinsella) is consistent only under the lasting exemption, and not selected there; two teeth for a tooth and excess force (beyond the act's degree) refuted under both | R1–R4, R6, R7 or R7′ | L `now_unique`, `estoppel_fails_now`, `lasting_not_unique`, `excess_fails_lasting`; E `ae justify force` (3 rounds; an act read as a claim gives R7 if the claim lapses as a dialogue does, R7′ only if it never lapses) | Kinsella 1992, 1996b, 1997 (literature.md KP, KE); Rothbard (two teeth); Eabrasu (force after the act needs a separate theory) |
| 25 | A robot threatened into a taking answers for it unless duress holds; under duress its threatener answers and it is excused; the victim recovers its good either way | R1–R5, R7, R10 | E `ae justify parties` (threats, 2 rounds, 3 robots) | Eabrasu (the coerced slave isn't the author); the soldier under orders at gunpoint |
| 26 | Necessity: reading withholding as prevention fails the test, for the last unit, and for a surplus where a dialogue presupposes the particular units held, not just some unit, unless need yields to possession wherever they meet (the needy robot's claim and the holder's dialogues conflict exactly when these stand, together, on every unit); need gives no title; a robot that never held sustenance has no claim, nor one whose own release left it in need (`[A _ B]`, under the readings that pass); a duty on the taker alone, read as prevention, fails the test, and so does a duty on the first appropriator alone (the Lockean proviso's case: its appropriation left the needy none), at every length, since the dilemma holds whatever makes the needy robot's claim count. Where a dialogue stands only on *some* unit its robot holds, the duty to give from a surplus can be met after every history exactly when there are at least as many units as robots; but then no rule gives lasting title: whichever unit it calls the holder's, the needy robot may take that one, and the rule must move it though nothing was let go. With force only it depends on when a dialogue ends: if letting go of one unit ends it, a taker's dialogue takes the surplus and no title lasts; if only letting go of all does, no taker gets title, and possession survives except that a holding mixed with another's unit gives title to nothing | R1–R5, F3, R8; for a surplus also R11, R10, or R16 (each dialogue names the unit it uses) with F9 | L `never_held`, `omission_dilemma`, `guaranteed_excludes`, `omission_iff_room`, `last_unit_no_room` (any length, robots, units, tie rule); some unit: `some_unit_iff`, `grow_survives`, `claims_count`, `no_lasting_title`, `release_proof_iff`, `clean_title`, `taker_has_surplus`, `two_takers`; E `ae justify necessity` (one and two units, 3 rounds), `ae justify surplus` (two and three robots, one to three units, 2–4 rounds) | Georgists; Murphy and Callahan (fn. 8, dependence); welfare rights; lifeboat cases |
| 27 | Body parts: taking a part out uses the body, so self-ownership protects it with no premise about goods; a part taken out is a far good | R1–R5, F1 (and R10/R11 once out) | E `ae justify parts` | Murphy and Callahan (legs, kidneys); Eabrasu (definition) |
| 28 | Joint ownership by agreement is no title: a co-owner's right to use, or take, the good its partner holds is refuted whether pooling lets the good go or not; sharing is delivery | R1–R5 | E `ae justify joint` (3 rounds) | a case raised by Slenzok (kibbutz, marriage: joint ownership under harmony) |
| 29 | Labour or first possession: both pass the test, and differ only on abandonment; labour acquires nothing first possession doesn't, since working a good uses it | R1–R4, R5 or C7 | E `ae justify labour` (3 rounds) | Locke and the early Hoppe (labour-mixing); Slenzok (the later Hoppe's first possession) |
| 30 | Fraud: whether a gift obtained by a false statement lets go is a convention; both readings pass, and under informed consent the deceived giver may only take its good back. Fraud about payment is the credit convention | R1–R5, C8 (C1) | E `ae justify fraud` (3 rounds) | Rothbard and Kinsella (fraud as implicit theft); the Perimeter (fraud as predation) |
| 31 | Disguised proposals: the kernel's record of never failing needs transparency. Read as speech, a disguise defeats K2 (71.42% failing at h=3); read as its deceiver's act, failures fall to 13.44% (3.14% with staged adoption, one unit adopting a new item per round), all of them a deceiver no member is left to stop | W9, W10, R10 or C5 | S `ae variation world`, `ae report --disguise speech\|author` | malware; "proposing is speech" |
| 32 | Answerability characterised: every standard (any function from a history to the dialogues that count; no order, no pairwise rule, no neutrality) that passes the self-application test and starts afresh covers each point with `r`'s robot, and answerability does both. Without R12 or without the test, other verdicts survive | the test (R2 within it), R12, F4 | L `characterise`, `answerability_axioms`, `answerability_unique` (any length, any number of robots), and for any number of goods, a good's verdict reading every good's history, `characteriseS`, `answerabilityS_conditions`, `answerabilityS_unique`; each condition needed (`fresh_start_needed`, `test_needed`), the test's "alone" included (`covered_admits_every`); E `ae justify characterise` (every standard, 1–5 rounds, 2 and 3 robots) | "seven standards are a chosen family"; "R1 is assumed, not derived" (answered only given `SelfApplication`, whose content is exclusive first-holder cover: justification.md §5) |
| 33 | Persistence from openness: for any lapse rule in force where it begins and lapsed by letting go (R5), openness and fresh start give R4's verdict. The test without openness accepts every local lapse rule. Read as commitment, "a justification stands until its conditions change" survives openness only as "until its robot withdraws, by letting go": until any change (lapsing on a pause, `[Aa A]`) or until a change others make (lapsing on a taking, `[Aa B]`), it passes the test as it stands and fails openness | R13, R5, R12 | L `openness`, `r4_unique`, `r4_conditions` (any lapse rule, length, robots), openness needed (`openness_needed`); E `ae justify openness` (256 lapse rules with pauses: 2 robots 1–4 rounds, 3 robots 1–3) | Murphy and Callahan (only while arguing); "R4 is assumed"; possession as title |
| 34 | Imposed gifts: whether a gift needs its receiver's acceptance is a convention; both readings pass. Acceptance protects the giver, not the receiver: it lets the giver recall the good. Under delivery an unwanted good is dropped, which lets it go. The receiver's consent matters for a good that costs its holder: see #40 | R1–R5, C9 | E `ae justify imposed` (3 rounds) | a gift needs acceptance (Towards Liberty 2026, T5) |
| 35 | Compensation for a destroyed good is refuted under R7, since the act is over and the aggressor argues anew from what it holds. It passes under liability (R7″), which still refutes a surcharge, and under the lasting exemption (R7′), which permits both. So compensation doesn't select estoppel: holding it owed rejects R7, and leaves restitution against retribution open | R1–R5, R7, R7″ or R7′ | E `ae justify --rounds 4 compensation` (2 goods, no force on bodies) | Devrim 2026 (`criterion_clash`); restitution theories (Barnett). The engine's seizure of a pledge for a consumed good is this compensation, capped by E4 (kernel.md §3.3) |
| 36 | While it acts, an aggressor's exemption is against anyone: where the victim can't answer, defence by the victim only is unenforceable, so anyone may stop an aggression in progress. After the act, whom a lasting exemption is against is a convention: against anyone (R7′), strangers may use late force; against the victim only, Rothbard's rule passes and theirs is refuted. If force adds up, defence by anyone lets several together exceed the act's degree; one responder at a time, the victim first, passes | R1–R4, R6, R7, C10 | E `ae justify strangers` (3 robots, 3 rounds, two worlds); L at every length and any number of robots: `one_responder_every` (passes, enforceable, bounded), `victim_only_fails_every`; one round: `enforceable_strangers`, `anyone_unbounded` | Rothbard (only the victim answers after the act); Devrim 2026 (agent-relative late force); Dominiak, Wysocki and Wójtowicz 2023 (erga omnes, DW1–DW10) |
| 37 | A forced sale (a taking paid for) is refuted given R5, whatever the price, and so is a levy paid back in services (one collector's paid taking), which is refuted even under the forced-sale reading, as a privilege; its reading passes the test only by counting being paid as letting go, which gives up R5 | R1–R5 | E `ae justify sale` (3 rounds; the levy at `[AAA $AAB]`, and under the forced-sale reading at `[AAB $AAA]`); L `forced_sale` (any length, any goods: the price never enters R5), `sale_not_r5` | Steiner (equal shares), land rent; Devrim 2026 (price rules left to the burden of proof) |
| 38 | Harm through consequences: an aggression's degree may count what it causes (a taking that silences its victim graded as a strike) or not; both pass. A need can't count: grading the entitled holder of what another lacks as an aggressor is refuted | R1–R5, R7, C11, #26 | E `ae justify --rounds 4 consequences`; L `consequences_window`, `consequences_every` (every length, any number of robots from two: a grading passes and is enforceable exactly when it is 0 without an aggression and at least the act's degree with one) | the Ultimate Law (proportion with consequences included); issue 002 |
| 39 | Deterrence: a passive defence (a wall) is never an aggression, and treating it as a threat is refuted. A counter-threat answers a threat while it stands. Kept up after the threat ends it is an aggression under R7; mutual standing threats alternate between aggression and answer under R7, and are just only under R7′. Whether an armed peace may last is the duration convention. Read as a bound over time, proportion refutes a standing response to one act (`[-r r- r-]`) and leaves R7 and estoppel used once. Proportion over time is a reading, not forced by the test; given it with enforceability, defence is unique and estoppel used once is defence deferred | R1–R4, R6, R7 or R7′, R10 | E `ae justify force` (deterrence); L `wall_never`, `armed_peace_lasting`, `armed_peace_now` (every length, any degrees), `sum_unique`, `estoppel_fails_sum` | the costly stalemate (Baginski 2026, B9); deterrence as peace |
| 40 | Burdens: under the instrument reading (R14) an imposed burden is refuted as a gift, so the receiver must consent, and may return it to its imposer; under contact, consent is a convention. Whether a holder answers for a hazard it didn't contain is a convention (C12); unlike need (#38), the harm comes from the holder's own good | R1–R5, R7, R14 or contact, C12 | E `ae justify burdens` (3 rounds); L `consent_test`, `consent_enf` (every length, either reading of a spread), `delivery_refuted`, `no_return_unenforceable`, `strict_refuted_omission`; S `ae variation world` (burdens in the engine, imposed or spreading: the imposer disabled in return, nothing fails, since the kernel doesn't count lost dialogue; contact graded by consequence, `--consequence on`, is identical to instrument) | a gift needs acceptance (Towards Liberty, T5); negligence (issue 008); Baginski 2026 |
| 41 | Authority is worth what it sees: an arbiter chosen in advance with no sight of its own adds no evidence (worse than own sight with everything observed, no better than counting testimony with nothing observed); one that sees every act is a complete record. Nozick's prohibition of independents' procedures has a ground only against those that stop innocents, which E1 already forbids | W3, W9, E1 | S `ae variation authority` (2F + D, h=3) | Nozick (dominant protective agency); Kant (a judge in one's own case); Hoppe (arbiters chosen in advance) |
| 42 | Coverage: failure grows from the first act the record misses (10% missed: 0.48–1.91% of D's strategies go free, by rule of proof; all missed: 9.27–59.14%), and the burden of proof never stops an innocent at any coverage. What coverage buys is stoppability, not deterrence | W3 (coverage), W9, E1 | S `ae variation coverage` (2F + D, h=3). Not a Lean statement: a share of an engine search, not a property of rules | the hidden murder; "certainty over severity" (Nagin 2013) |
| 43 | Deterrence by certainty and full costs: a D that weighs its gain against the cost of acting is deterred under return alone (R7) exactly when the chance it goes free is below that cost relative to the gain, so certainty is the only lever. A loss beyond return deters too, and needn't be a surcharge: under liability (R7″, and R15) the victims may recover what enforcement cost them if those costs count as damage (a premise, unchecked), which deters a D that acts for free whenever it exceeds p/(1−p) of the gain (0.5–1.9% with a tenth of acts missed), which can close the cycle of aggression and bare return. Beyond the damage a loss is a surcharge (R7′ only, #35). A D with nothing beyond what it took pays no costs: only certainty, incapacitation until settlement (#52) or a bond required by covenant (#53) remain | W3, #24, #42, R7″, #52 | S `ae variation deterrable` (2F + D, h=3) | "certainty over severity" (NIJ 2016, Nagin 2013) |
| 44 | Outlaws: forfeiting all protection for any aggression is excess force, refuted. For a killer it is estoppel at the top degree, since no force exceeds a strike: refuted under R7 (`[-S --]`), consistent under R7′ and not selected, refuted under proportion over time. Whether strangers may use it is C10 | R1–R4, R6, R7 or R7′, C10 | E `ae justify force` (estoppel); L `outlaw_fails_now`, `outlaw_lasting`, `outlaw_fails_sum` (every length) | the outlaw (Ultimate Law; issue 003); Rothbard |
| 45 | Revision: undoing a finding whose support fails (testimony of a stopped unit discounted, the stop an honest mistake) leaves an innocent still stopped at the end in 0.17–0.60% of D's strategies instead of 3.00–11.69%, and changes no D-free rate. Against two colluding Ds it undoes less (2.22–7.20% still stopped, out of 6.48–16.35%) and shifts D-free by at most 0.13 points either way, since a D stopped on a falsely stopped unit's testimony is restored. It repairs harm to innocents, not the aggressors private acts let go | W3, W8, E1, E5 | L `AE.Revision` (`sight_kept`, `proves_antitone`, `never_undone`, `undone_only_on_testimony`: no aggressor proven at the start is freed, a stop on sight is never undone); S `ae variation revision` (2F + D, h=3); `ae revision 2 2 2` (two colluding Ds, h=2) | a judgment holds only while its facts stay proven (Ultimate Law; issue 006) |
| 46 | A dominant aggressor: with strength from goods, a D answered at once by all units is stopped in every scenario in which it acts iff it starts at most two below their joint strength (a taking moves the margin by two); each round of delay costs two more; defence by the victim only lets any D stronger than one unit pick them off. W4 and W5 are one condition: the defenders outweigh the D by more than it can take before they answer | W3, W4, W5, #36 | L `AE.Dominance` (`run_margin`, `held`, `dominant`, `at_once`, `victim_alone`; any strengths, takings and delay; the engine's gate `strongEnough_iff`, `strongEnough_cut`); S `ae variation dominance` (2–4 units, 1–2 goods, 6 rounds, every D strategy); S the kernel with `--strength` (2 and 3 units, h=3: the cut at joint strength − 2; with `--delay on`, a round late, at joint strength − 4; against two Ds one unit lower, since the second disables one: 3 units stop strength 2, not 3) | the singleton and the perimeter (Ultimate Law; issue 005); decentralised defence |
| 47 | Joint liability: a partner answers for a taking by the other that it didn't order only under C13 (a common project's acts are each partner's), and only for the round of the project; a standing partnership is refuted under both readings | R1–R5, R7, C13 | E `ae justify parties` (projects, 2 rounds) | group crime, joint and several liability (Graf 2011, GR8; Kinsella and Tinsley) |
| 48 | A failed accusation: a bare accusation is speech and nothing is owed for the time spent answering it, under every reading. One backed by a threat is force; the time it compels is a destroyed good, so compensation for it passes or fails as #35 (refuted under R7, consistent under R7″ and R7′) | #6, #35, R7, R7′, R7″, R10, E1 | L `bare_owes_nothing` (every reading, any number of accusations), `threat_after_now` (R7), `threat_after_lasting` (R7′: consistent, not selected), `bare_owes_nothing_liable` and `threat_after_liable` (R7″: compensation passes, a surcharge in goods fails); E in goods as #35 (`ae justify compensation`) | Hoppe 2016 (HO8): the failed accuser owes compensation for the defendant's time |
| 49 | Colluding Ds: with two, a rule of proof needs more testimonies than there are colluders. Two testimonies cascade (0.20% violence observed, 0.77% private), three or own sight never do; 28.01% fail under every rule because two Ds can strike both units at once (the evidence table, kernel.md §9.6: the same kind of failure as #46's margin of zero, but #46 and `AE.Dominance` have one aggressor and don't state two simultaneous strikes), and the burden of proof helps less than with one D | W3, W5, E1 | S `ae evidence 2 2 2` (2F + 2D, h=2); L `colluders_short` (fewer distinct colluders than the rule needs never prove a false reason, whatever is excluded), `colluders_enough` | Byzantine agreement (kernel.md §11); collusion against testimony (issue 006) |
| 50 | Deception: a robot deceived into a taking answers for it under every reading, since it used another's means, and a lie uses none of the deceived robot's means (the models have no belief state: literature AV4; E5); its deceiver answers too only under the authorship reading (C5). Unlike duress (#25), no reading moves the act off the hand | R1–R5, R7, C5 | E `ae justify parties` (deceptions, 2 rounds, 3 robots) | the con man's tool; Rothbard (fraud as implicit theft) |
| 51 | Mixed conventions: robots that read one convention differently feud if each acts on its own reading (force between them in 82–97% of scenarios, from the first contested answer to the horizon when all act); force only on common ground (every reading present permits it) is just under every reading in every scenario. It loses nothing where a reading only permits more, which is where the stricter norm passes under the wider reading too (R7′, R7″, C4, C5, C10–C13); where the readings assign a good to different owners (C1–C3, C6–C9), the holder keeps it (#15) and that wrong stands under the other reading, unless the parties chose a reading beforehand (a covenant, #53). Where the wider reading says a common aggressor owes its victim, the victim's claim stands under it, unless R15 is taken (#53) | W3, C1–C13, R7/R7′/R7″, #15; that every reading leaves the parties' prior choice to them (premised) | L `AE.Mixed` (`common_never_grows`: on common ground no reading ever counts a new aggressor; `own_feud`: on their own readings, while both are held and all act, a disputed robot remains in every round; any number of robots and rounds); S `ae variation mixed` (2 and 3 robots, every mix, 4 rounds, every choice; `rust/src/mixed.rs` tests; in the engine, a victim surcharges in 39.50% of scenarios under `--surcharge on`, 2F h=3, each a feud beside an R7 reader, and the common-ground world fails in none); which kind each question is: E `ae justify` (compensation, restitution, strangers, parties, burdens; --credit, promises, capability, fiduciary, fraud, labour, imposed) | Friedman 1994 (DF9: violence where classifications differ); open question 009 |
| 52 | Incapacitation until settlement: under R7‴ an aggressor may be restrained until its victims are made whole or pardon it, and nothing more. It is refuted under R7 (`[-r --]`), passes under R7‴ and R7′, and isn't selected: defence passes too. Late force up to a strike's degree is refuted under R7‴ (`[-S --]`), and late force for good once the aggressor settles. The readings nest, R7 within R7‴ within R7′. Only an aggressor's own unsettled act is ever held against it, so a robot that never aggressed meets no force; custody of such a robot is the custodian's aggression whatever it believed, so a mistaken custodian is held until it settles. The models have no belief state (literature AV4: presupposition is not belief). Under proportion over time (#39) custody can't outlast the act's degree-rounds (`[-r -- --]`), so it can't wait for a settlement that doesn't come | R1–R4, R6, R7‴ | L `settled_nest`, `incap_settled`, `incap_fails_now`, `late_fails_settled`, `estoppel_fails_settled`, `excess_fails_settled`, `settled_not_unique`, `settled_spares_innocent` (every length); E `ae justify force` (settlement, 3 rounds, every settlement); L `cap_not_selected` (the capped and uncapped exemption until settlement each pass as their own answer and are enforceable, and differ), `late_passes_uncapped` | incapacitation (criminology); Barnett 1977 (restitution); Rothbard 1982, ch. 13 (force against a suspect who proves innocent is aggression) |
| 53 | The aggressor's risk and covenants: in a mixed society, R15 (the wider reading against the rogue, common ground otherwise) leaves no feud, and for the kinds with a common aggressor no wrong against a victim standing; what the stricter reading counts as unjust (99.97% of scenarios) is force against the rogue only. Where the act itself is disputed R15 is common ground. Common ground leaves no wrong at all where the wider reading only permits more, and leaves the victim's claim standing where the wider reading is taken to make the answer owed (a premise: the model's "owes" kind counts the unanswered claim as a wrong). So the two resolutions differ only on whom the wrong under one reading falls: R15 on the aggressor, common ground on the victim. A covenant (some robots choose a reading by contract, and every reading defers to it for a signer) leaves nothing standing for a signer and everyone else on common ground. With its bound (restraint each round until the rogue settles), R15 holds the rogue in exactly the rounds before settlement and never after, and the victim's claim stands only while the rogue is unsettled; this holds by construction, and the bound itself is checked in `ae justify force` and `compensation` | #51, R15, R7‴; that every reading leaves the parties' prior choice to them (premised, #51) | L `AE.Mixed` `owed_dilemma` (in every round, either the victim's owed claim stands under the wider reading or an answerer is an aggressor under the stricter one), `common_leaves_owed` (common ground leaves the claim standing at every round), `risk_step`, `risk_run` (every aggressor any reading counts was one at the start or used force against a unit of a given set R, assumed to be the common aggressors), `covenant_never_grows` (any number of robots and rounds); S `ae variation mixed` (`rust/src/mixed.rs` tests `aggressors_risk_falls_on_the_rogue`, `covenants_bind_signers`, `bounded_risk_holds_until_settlement_and_no_later`); L `AE.Force.Resolve` `passes_iff` (over every common resolution: it passes the test over resolutions exactly when it gives the answer wherever the answer is owed), `common_fails`, `risk_passes`, `withhold_unowed` | Hoppe (covenant communities); Calabresi (the cheapest avoider) |
| 54 | Debts as acts: read as its debtor's continuing act, an unpaid claim keeps R7 and permits compensation while it is unpaid, but alone it refutes compensation once the victim takes payment (`[AB_A AB_B ABBx ABAx]`: the debtor still argues from the good it held, and taking is not letting go, R5). With payment final as well (a good the victim takes back as its own is restitution, not payment, and a good taken counts as payment only while what was paid stays within the damage: a taking beyond it stays an aggression), it requires at every history exactly what liability (R7″) requires, with liability's cap at the damage explicit (a good is waived if taken in payment, or if its value and what was paid stay within the damage): with two goods of equal or unequal value, and with three. Encoded so, the two rules coincide by definition, and the runs check the code. So R7″ is R7 plus two readings of what a claim is, and on bodies the first alone makes R7 the exemption until settlement without its restraint cap (R7‴ uncapped; the cap is open question 012). Where both are held, the owed question is no longer contested and R15 isn't needed for it | R1–R5, R7, E3 | E `ae justify --rounds 4 compensation` (2 goods, worth 1 and 1 or 1 and 2), `ae justify compensation3` (3 goods), every history | open question 011; restitution theories (Barnett) |
| 55 | Holding a D that can't pay: in a model where a D's debt can go unpaid (the kernel's can't), holding it until it settles under R7‴ cuts the goods lost from 3.00 to 1.08 over every strategy, and from 6.00 to 1.11 for the persistent D (a tenth of acts missed, 6 rounds). Repeats fall to none. Prudence holds while the cost of holding a round is below the chance the D aggresses when free times what an aggression costs, and pardons above it. At the threshold every pardon time costs the same. Under R7 every repeat is lost | #52, R7‴, W5 | S `ae variation custody` (`rust/src/custody.rs` tests) | incapacitation (criminology); the heir's prudent pardon (kernel.md §5.5) |
| 56 | Priority among victims (formerly C14): with an aggressor owing two victims more than all its goods, under liability, the first victim to take a good argues from it, and that binds the other: the claim's age (refuted at `[_ 2]`, V2 picks up the good A let go) and shares (refuted at `[11]` with two goods) are refuted. That is close to built in (answerability counts dialogues in the order they begin, and a victim's claim raises no presupposition under the exemption reading); under the owing reading (#54) priority isn't modelled, and that age and shares bind only by agreement is argued. Which first taker depends on whether a waived presupposition still binds later dialogues: if it does (as `compensation` reads the waiver), only a good A let go is held against the other victim, and a taking from A gives nothing; if it doesn't, a taking from A counts too. With one good each reading refutes the other's rule (`[1 A _ 2]`; `[1]`); with two goods over three rounds, waived after counting, both pass | R1–R5, R7″, E3 | E `ae justify --rounds 4 priority` (1 good, 4 rounds; 2 goods, 3 rounds; every history) | bankruptcy priority (pro rata, first in time); justification.md §4 |
| 57 | Single deviations: with every functional unit in character (no mistakes, prudence on) and the Ds free, no functional unit is ever answered or killed by another. One act out of character by one unit in one round, compared with the same round in character from the same state: an honest mistake (taking, breach, apparent preparation) opens no outcome its counterpart can't reach and gets no one answered; a single imprudent norm opens nothing; an imprudent pardon of a killer opens new outcomes in every case, with 2F a failure (the killer kills the last unit). No deviant and no other unit is ever answered. In narrower characters (a strict community forgiving once, a lenient one collecting once, a D that only takes killing once; 2F h=3) one act out of character opens no failure | the kernel (W5, J3, K7) | S `ae variation deviations` (2F h=3, 3F h=2, 2F `--prepared` h=3; `rust/src/deviation.rs` tests) | the single-fault assumption (testing); the one-shot deviation principle (game theory) |
| 58 | Sampled stories: in worlds too large to search (4F 1D h=4; 5F and 6F with 2D, h=3), 4,000 stories drawn part by part, each a cast of characters with at most one act out of character (a tenth controls with no character), never reveal a functional unit as an aggressor or have one kill another. The ends no exhaustive small world reaches are successes combining several settlements: a repeat aggressor whose takings are paid, pardoned and resisted, or two Ds' debts at once | the kernel (W5, J3, K7) | S `ae variation sampled`, `ae sample` (not exhaustive; `rust/src/sample.rs` test `sampled_ends_are_engine_ends`) | property-based testing; coverage by signatures |
| 59 | Jointly held goods: where two robots with separate bodies hold a good at once (partners taking it up together), every tie rule fails the test if each dialogue presupposes exclusive use, and passes if each presupposes only use, with the verdict that both may use it. Answerability passes on every history where no two hold at once. The test doesn't choose between the two readings: under the exclusive one no tie rule passes, under use joint use does. A robot lets its hold go as in the core (it held, then nobody new holds; a change from one holder to another is a taking, and a gift is a release then a take-up, `gift`). A body shared by two arguers is not this case (F1; open question 015) | R1–R5, R2 | E `ae justify cotenancy` (2 robots, 1–4 rounds, 4 tie rules) | Wollen's twins (WO1–WO3) |
| 60 | A body part two arguers share (Wollen's twins): each robot's dialogue stands on it for life and both begin at once. Read as exclusive, no verdict meets both, so the test can't settle it and a priority for either is a further premise; read as use, joint use meets both, and an act that ends the other's use (stopping the heart) is refuted while keeping the part working is not. The test alone doesn't pick the reading; the criterion that decides copies (#7) does: a presupposition holds wherever the dialogue is held, and a twin that argues while the other uses the part shows exclusive use is none (`joint_arguing_rules_out_exclusive`), so for twins who argue at all the use reading holds; the same criterion gives exclusive control where one robot alone holds the body (`criterion_exclusive_for_own_body`). Read with partial control, as fractional shares (using needs a positive share, altering or stopping the whole), the verdicts are the same: both twins use the part, neither alone may stop it, both together may alter it as a joint act, and an ordinary body is the case of the whole share (`AE.Shares`) | R1–R5, F1 relaxed | L `shared_exclusive_impossible`, `shared_priority`, `shared_use_joint`, `shared_stop_refuted`, `shared_keep_passes`, `joint_arguing_rules_out_exclusive`, `criterion_separates_by_fact`, `shared_neither_alters`, `joint_alters`, `full_share_excludes`, `needs_met_iff`, `exclusive_needs_unmet`, `twins_shares`; over time, with a twin that never argues but could, `schedule_exists`, `stop_violates_in_force`, `not_alone_while_in_force`, `alone_after_end`, `could_argue_rules_out_exclusive` | Wollen's twins (WO1–WO3) |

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

### What each result asks of the bridge

The bridge has two halves. The **negative** half: a norm that refutes itself in a counted dialogue can't be
justified. The **positive** half: a norm that passes the test is justified, or at least permitted. Only the
positive half is in real dispute: denying the negative one means holding that a norm can be justified while
its proposer can't consistently propose it. Each result, or each part of one, needs one half, both, or
neither:

- **Negative half only** (a refutation: some norm, or every rival, is unjustified): #2, #6 (the
  pre-emptive strike), #7, #8 (title by declaration, voluntary slavery), #14, #16 (limited liability
  toward victims), #17 (the surcharge, under R7 and R7″), #18, #19 (need as title), #20, #24 (two teeth
  for a tooth, excess force), #26, #28, #35 (compensation under R7), #37, #39 (treating a wall as a
  threat), #44, #50, #52 (incapacitation under R7). With it alone, every uniqueness result below also
  says that **no rival** is justified: what survives is the only candidate.
- **Both halves** (that the survivor, or a convention's options, are justified or permitted): the
  uniqueness results #1, #3, #4, #5, #11, #13, #15, #17 (restitution), #23, #29, #32, #33, #36; and the
  results that something is consistent, or a convention: #9, #10, #12, #19, #24 (estoppel under R7′),
  #25, #27, #30, #34, #35 (liability), #38, #40, #47, #48, #52 (R7‴), #53, #54, #56.
- **Neither** (engine studies of what happens under the rules, true whatever justifies them): #22, #31,
  #41, #42, #43, #45, #46, #49, #51, #55, #57, #58; and #21's E1–E5 as properties of the engine's step
  (that they are *just* needs both halves).

So a critic who rejects only the positive half keeps every refutation and every engine study, and of the
uniqueness results keeps "nothing else is justified": the libertarian core then stands as the only
candidate, not as proved right. (Sorted by hand from the result texts; a result's refuted part and its
permitted part are listed separately.)

### The exemption's duration, result by result

How long an aggressor's exemption lasts is the one place where the test leaves a choice: R7 (while it acts),
R7″ (liability: also its goods, up to the damage), R7‴ (until settlement: restraint until it settles) and
R7′ (lasting: force up to its act's degree at any later time) all pass, and the readings nest, R7 within
R7‴ within R7′ (#52). Every result whose premises name one of them is below, with its verdict under each as
the result states it; "—" means the result doesn't state it. The test `exemption_table_lists_every_result`
keeps this table complete. Results that name none of them (self-ownership, possession, the
characterisation and persistence, #1–#4, #32–#33, among others) don't use the exemption at all.

| # | what turns on the duration | R7 | R7″ | R7‴ | R7′ |
|---|---|---|---|---|---|
| #5 | proportionate defence while the act lasts; excess force on a body | defence unique; excess refuted | excess refuted | excess refuted | excess refuted; defence no longer unique (#24) |
| #17 | a surcharge in goods | refuted | refuted | — | passes |
| #20 | title by purchase, ruling or vote; who answers for whom | stated under R7 only: its verdicts concern title and authorship, not force after the act | — | — | — |
| #24 | estoppel: force after the act up to its degree | refuted | refuted | refuted (late force up to a strike's degree, #52) | consistent, not selected |
| #25 | who answers for a taking under threat | stated under R7 only: its verdicts concern who answers, not force after the act | — | — | — |
| #35 | compensation for a destroyed good | refuted | passes | — | passes |
| #36 | who may use force: during the act anyone; after it | during the act anyone, under every duration; after it nothing to use | — | — | after it, a convention (C10) |
| #38 | grading an act by its consequences | stated under R7 only: both readings pass | — | — | — |
| #39 | a standing counter-threat after the threat ends | an aggression | — | — | just |
| #40 | imposed burdens | stated under R7 only: its verdicts concern consent and hazards | — | — | — |
| #43 | a loss beyond return, to deter | return alone: certainty is the only lever | enforcement costs recoverable if counted as damage | — | a surcharge passes |
| #44 | outlawry for a killer | refuted | — | — | consistent, not selected |
| #47 | joint liability | stated under R7 only: its verdicts concern who answers | — | — | — |
| #48 | compensation for time compelled by a threat | refuted (as #35) | passes | — | passes |
| #50 | who answers for a deceived taking | stated under R7 only: its verdicts concern who answers | — | — | — |
| #51 | readings held differently in one society | force on common ground is just under every reading | | | |
| #52 | restraint until the aggressor settles | refuted | — | passes | passes |
| #53 | resolving readings held differently (R15, covenants) | R15 takes the wider reading against the aggressor | | | |
| #54 | an unpaid debt read as a continuing act | with payment final, gives exactly what R7″ requires | (the same verdicts) | | |
| #55 | holding a D that can't pay | every repeat is lost | — | losses cut to about a third | — |
| #56 | priority among victims | — | the first victim to take a good binds the other | — | — |

So the headline results don't depend on the duration: self-ownership, possession, the characterisation,
persistence and the refutation of excess force hold under every reading. What does depend on it is force
and compensation after the act (#17, #24, #35, #39, #43, #44, #48, #52, #55); the paper names the reading
wherever it states one of these.

## 3. What rejecting a premise costs

| Rejected | Lost | Kept |
|---|---|---|
| R1 (answerability) | for goods: some rival standard decides instead, and it fails its own test; R1 is derived there (#32, any number of goods), so rejecting it means rejecting the test as formalised or R12. For bodies: the counterfactual dialogue, which is definitional, so rejecting it loses self-ownership against force (`actual` fails, #2) | — |
| R4 (no lapse) | property in goods over time; "only while arguing" returns for goods. R4 is derived (#33), so rejecting it means rejecting R13 or R5 | self-ownership at each moment |
| R12 (fresh start) | the uniqueness among all standards: "only the first counts" passes the test (Lean `fresh_start_needed`), and so does "first then later" (Rust `first_then_later`, `ae justify characterise`) | the result among the seven (#2) |
| R13 (openness) | R4: the test then accepts every lapse rule, and property over time goes with it; possession as title meets every other condition (`openness_needed`) | self-ownership at each moment; R1 |
| R5 (letting go) | transfers; title by declaration and forced sale return (#37); read as losing hold, possession as title meets openness (Lean: `r5_needed`) | self-ownership, first possession |
| R6 or R7 | defence: no force passes (no exemption), or any within a window (wider) | the window theorem itself |
| R7 for R7′ | the uniqueness of proportionate defence: estoppel becomes consistent | excess force (beyond the act's degree) stays refuted |
| R7 for R7″ | nothing selects between them either; compensation for a destroyed good becomes consistent | a surcharge in goods stays refuted |
| R7 for R7‴ | the uniqueness of proportionate defence: incapacitation until settlement becomes consistent | late force for good and excess force stay refuted |
| R8, R9 | custody of drones; never-arguers were unprotected anyway | autonomous robots' rights |
| R10, R11 and R16 | far goods: they become a convention; the room a robot argues in, wherever another is free (`need_protects_iff`); and a duty to give from a surplus is refuted only if each dialogue names its unit (#26, `omission_iff_room`). If it stands on some unit only, the duty stands where units are no fewer than robots, and then no title to the units lasts until release (`some_unit_iff`, `no_lasting_title`) | bodies, the only room, the last unit against need |
| F5 | the IP result (for goods whose copying harms the holder) | everything else |
| F6 | persistence through resets | everything else |
| F8 | the duress route to far goods: back to R16 with F9, or R11 | everything else |
| F9 | far goods that can't serve in arguing: back to R11 or R10 for those | everything else |
| D2 | the claim that AE's possession function is the one the counted dialogues track is still proved; a different function of history would have to be proposed and tested | — |

### Independence: what passes without each premise (formal, in the stated model)

The table above says what a rejection costs. This one says why no premise is idle in the model: it shows
formal independence, that dropping the premise admits another outcome in the stated model, not that the
premise belongs to argumentation ethics or that the rivals shown are all there are. The kind column says
what each premise is: a normative premise, a reading of a concept, a definition, or derived. for each, a countermodel
in which it fails and a rival the rest admit, or the result it carries fails. Premises derived from others
(R1 from the test and R12, R4 from R13 and R5) need none; the readings with rivals (R7′, R7″, R7‴) are
listed under R7. Conventions (C) are open by definition, and facts (F) are not dropped but disputed, so
neither is listed. The citation lint checks that every reading R1–R16 has a row and every row names its
evidence.

| Premise | Kind | Without it | Evidence |
|---|---|---|---|
| the test | normative premise (the method); the bridge's test on standards, so publicity, use and closure give it (`selfApplication_of_publicity`) | counting no dialogue starts afresh and gives a holder nothing | `test_needed` |
| R1 | derived | derived from the test and R12 among all standards | `characterise` |
| R2 | reading, part of the test's hypothesis | every dialogue may count, and the verdict is not possession | `covered_admits_every` |
| R3 | definition (refutation) | nothing normative follows: every rule may be counted justified | `bridge_needed` |
| publicity | normative premise | the same, given every fact about the test, use and closure | `publicity_needed` |
| use (F1, F3: proposing uses the proposer's means) | fact | a rule permitting every proposal of itself forbids the proposer's means, and fails the test | `use_needed` |
| closure (permitting an act permits its parts) | logic, of the model's rule form | a rule permitting only whole acts permits each proposal and fails the test | `closure_needed` |
| argumentative justification | normative premise | a universal rule letting no one argue fails the test | `universal_not_enough` |
| universality | normative premise | a rule letting only a privileged robot argue fails the test | `argumentative_not_enough` |
| the challenge premise | normative premise | a challenged rule permitting no proposal may be counted justified | `challenge_premise_needed` |
| R4 | derived | derived from R13 and R5 | `r4_unique` |
| R5 | reading | read as losing hold, possession as title meets openness | `r5_needed` |
| R6 | reading | a standard that forbids defence passes the test | `ae justify reflexive` (#22) |
| R7 | reading | no exemption: nothing passes; wider ones: defence is not unique, and estoppel or incapacitation pass | `window`, `lasting_not_unique`, `settled_not_unique` |
| R8 | reading | the reading "begun" passes and permits a strike on a drone | `ae justify drones` |
| R9 | reading | the reading "future" passes, and no drone can be made autonomous | `ae justify drones` |
| R10 | reading | with R11 and R16 also dropped, a far good needs no reliance: every rule for it passes | `ae justify reliance` ("far good, no reliance") |
| R11 | normative premise | the same, with R10 and R16 also dropped; any one suffices (R16 with F9) for far goods (#4) | `ae justify reliance` |
| R12 | normative premise | "only the first dialogue counts" passes the test | `fresh_start_needed` |
| R13 | normative premise | "in force only where it begins" meets every other condition: possession as title | `openness_needed` |
| R14 | reading | under contact, a burden's receiver need not consent: consent is a convention | `ae justify burdens` |
| R15 | normative premise | where the answer is owed to the victim, every resolution leaves a wrong under some reading | `owed_dilemma` |
| R16 | reading | by need, a rule that evicts a robot from the room it argues in passes wherever another room would serve, and one that leaves each robot only a cell to argue in. Derived given publicity in full (every proposal, not some) | `need_protects_iff`, `cell_passes_by_need` |
| P0 (nobody entitled before the first round) | definition (design choice, D2) | title to a good never held | `title_needs_p0` |
| P1 (title begins with control) | carried by the test: the holder's dialogue stands on what it holds back to its take-up (`SelfApplication`), which for a good arguing needs is F3 and for a far good R11 or R10; not a premise beside them | nobody is ever entitled | `title_needs_p1` |
| P2 (title persists until release) | derived: it is R4, from R13 and R5 | title as current control | `title_needs_p2` |

Definitions carry content too, and a theorem minimal in its hypotheses can still have its conclusion
built into one. The ones a reviewer should read as premises:
- `r` and `lets`: possession, and letting go as "held, then nobody holds" (P0–P2, R5). A change from one
  holder to another is a taking; a gift is a release then a take-up (`gift`). Over labelled events (take-up,
  release, delivery, seizure), title is exactly `r` of that encoding (`labelled_agrees`): a delivery passes
  title only from the entitled holder, and a seizure never does. The characterisation holds over labelled
  events directly (`characterise_labelled`), and for any number of goods, each round encoded as a release
  phase and a take-up phase (`characteriseS_labelled`). Rust's title function, which marks gifts as events,
  gives labelled title on every possible sequence of up to three events of two robots
  (`rust_and_lean_agree_on_transfers`, comparing `ae justify labelled-table` with Lean's table).
- `counts` and `coversAt`: a dialogue stands on what its robot holds, and is in force until it lets go
  (R2, R4, F1).
- the type of standards: any function from a history to the dialogues that count (D3), so standards that
  read more than holding (intentions, need) are outside the characterisation.
- `cotenancy` (#59): joint holding as a set of holders per round, with the core's release rule.

### Which readings of refutation each result survives

"Performative contradiction" has five readings (justification.md §9, Lean `AE.Form`, section Refutation):
*some* (the model's: the rule forbids some proposer's means), *logical* (the same, given that a proposal uses
exactly its proposer's means: `some_iff_logical`), *advocacy* (weaker, implied by some: `some_gives_advocacy`),
*self* (only the actual arguer's means count) and *every* (the rule must forbid every proposer's means). Every
result of section 2 holds under some, logical and advocacy. Under the other two, one fact decides: each
refutation's witness names the robot whose dialogue the rule contradicts ("but A argues from round 0"). So
under *self* a refutation holds when that robot is the one arguing; and under *every* it holds only for a rule
that forbids every proposer's means (`forbid_all_refuted_every_way`), since a rule favouring some robots
spares their means (`privileged_split`).

| Result | some, logical, advocacy | self (the actual arguer) | every (all proposers at once) |
|---|---|---|---|
| Self-ownership (#1), against slavery for some | refuted | when the enslaved robot argues | not refuted: the master's means are spared |
| Self-ownership (#1), against slavery for all | refuted | refuted, whoever argues | refuted |
| Rival standards (#2) | refuted | when the witness's robot argues | only where the rival forbids every proposer's means |
| Voluntary slavery (#8) | refuted | when the giver argues | not refuted |
| No magic titles: vote, arbiter, levy, forced sale (#20, #37) | refuted | when the dispossessed robot argues | not refuted |
| Impartiality, privilege (#23) | refuted | when an unprivileged robot argues | not refuted |
| Proportionate defence: excess force (#5) | refuted | when the aggressor argues | not refuted |
| No intellectual property (#7) | refuted | when the copier argues | not refuted |

So the project's results rest on refutation read over every possible proposer, one at a time: whoever the
rule would bind may propose, and one contradicted dialogue is enough. That is publicity's universality
(`publicity_iff`). A critic who counts only the actual speaker's dialogue keeps every result against the
speaker's own rule, and so keeps them in debate, where the one wronged can speak; a critic who demands a
contradiction for all proposers at once keeps only the refutation of universal rules, such as slavery for
all.

### Minimal premise sets for the headline claims

For each headline claim, a set of premises that suffices and in which every member is needed (each has a
countermodel in the table above), with the other minimal sets the model proves. Minimal here means minimal
among the premises named in this file, not among every premise a reader might propose; and a claim with
two minimal sets doesn't rest on either one.

| Claim | A minimal set | Other minimal sets |
|---|---|---|
| Self-ownership (#1) | the test, R1's counterfactual dialogue, F1 (`self_ownership`, `passes`; `test_needed`, `actual_fails_every`); for the verdict to be normative, the bridge's minimal set below. R2 needs no separate place for bodies: its rival `shared` fails the test (`shared_fails_every`) | none found |
| Answerability is the only standard (#32) | the test, R12 (`characterise`; `test_needed`, `fresh_start_needed`) | none found |
| Persistence: a dialogue lasts until its robot lets go (#33) | R13, R5, with the test and R12 (`r4_unique`; `openness_needed`, `r5_needed`) | R4 assumed directly, with the test and R12 |
| The bridge (§9) | publicity, use, closure (`bridge_of_publicity`; `publicity_needed`, `use_needed`, `closure_needed`) | argumentative justification and universality (`publicity_iff`); on challenged rules only, the challenge premise and universality (`bridge_on_challenged`) |
| The verdict is possession (D2) | the test and R12 (`characterise`); P0–P2 describe the verdict they give, and each is needed for the description to pin it (`characterise_title`; `title_needs_p0`, `title_needs_p1`, `title_needs_p2`) | none found |
| Proportionate defence is unique (#5) | R6, R7 (`now_unique`, `window`) | R6, R7′ and proportion read as a bound over time (`sum_unique`, #39) |
| Possession of far goods (#4) | R16 and F9 (`argued_from`): the first follows from the bridge's publicity (`publicity_by_use`), the second is a fact, so the pair to lead with | R10, a reading of what valid argument is (agreement not under threat: Hoppe 1987; `duress_forces_reliance`); R11, a bare universalisability premise; or F8 for fiduciary robots |
| The aggressor's risk (#53) | R15 | the weaker premise that no robot innocent under every reading bears a wrong, among the three resolutions modelled (`ae variation resolutions`) |

## 4. What no premise here reaches

- **Is and ought, and why justify at all** (kind E): outside the model.
- **The test, fresh start and openness:** R1 and R4 are derived (#32, #33). What they rest on, the
  self-application test, R12 and R13, isn't. (The bridge, that a justified rule passes the test, is a
  separate premise, reducible to publicity, that a justified rule permits its own advocacy, which is in
  turn argumentative justification with universality, each needed: justification.md §9.) R13 fixes the proposer's horizon at "until it lets go", so the defence of
  persistence is a defence of openness.
- **Splits by kind of use** (D3): a norm of the core gives each resource one verdict per history, so a right
  split by use (one robot may read a book, another may burn it) can't be stated there. Splits by time and
  situation can (Ashbach, AS1). Over outcomes with a verdict per kind of use (`AE.Form`, section Outcomes)
  the test fixes only the kinds arguing makes and leaves the rest of the bundle open (`passesO_congr`).
- **Shared organs** (F1): conjoined twins who use one heart at once, as in Wollen's case (WO1–WO4),
  break the assumption that each robot argues with its own body. Goods two robots with separate bodies
  hold at once are covered (#59), and an organ that is part of two bodies is classified (#60): under the
  exclusive reading no rule passes, under use only acts that end the other's use are refuted, and the
  criterion that decides copies picks use. Whether that criterion fits bodies is open (open question 015).
- **Adequacy:** whether robot dialogue as modelled is argumentation; the model shows only that results
  don't depend on the details a critic targets.
- **Which reading of the exemption's duration** (R7, R7″, R7‴ or R7′) is the concept of arguing: the test
  passes each, and R7‴'s cap at restraint is part of that reading (open question 012). R15 chooses among
  them, its own bound included, and is premised.
- **The engine's world** (kernel.md W1–W5): its assumptions that force works (W4) and that aggressors
  are few (W5) are one condition, a margin of joint strength over what an aggressor can take before the
  answer comes (#46). The model doesn't show that any society keeps that margin.
- **The Rust engine itself:** tested, not proved, against the Lean step.
