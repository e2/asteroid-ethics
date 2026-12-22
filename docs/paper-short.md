# Which Rules Survive Their Own Proposal? Argumentation Ethics, Machine-Checked

*Short version, for submission. The full draft is paper.md; every formal result here is proved in
`lean/Justify.lean` or checked by the code in this repository, and premises.md maps each result to what it
rests on. Readings of the literature, and which premise a published claim targets, are the project's
editing (literature.md), not checked results. Names in code type are Lean theorems.*

## Abstract

Hoppe's argumentation ethics holds that whoever argues presupposes self-ownership and the property of first
users, so that a norm denying them is refuted by the act of proposing it. The debate has stalled on what
such a "performative contradiction" is, which dialogues it binds, and whether it reaches beyond the body. We
make the claim exact in a model of robots, their bodies and goods over discrete rounds, where a norm says
after every history who may use each resource, and a norm is refuted if it forbids what a counted dialogue
uses. A standard for which dialogues count must pass a self-application test: proposed in a dialogue, it
must leave the proposer what proposing uses. Four results follow; each says how far it is proved. (1) Under
answerability, where an earlier dialogue, actual or prevented by force, binds every later one, each body is
its robot's and no rival verdict survives, and every rival standard fails the test (Lean, at every horizon
and for any number of robots). (2) Among all standards, for any number of goods and even where one good's
verdict depends on the others' histories, those that pass the test and start afresh once their dialogues
lapse give first possession and nothing else (Lean, at every horizon); one room, and a reserve of what arguing uses up, are excepted, so that everyone has the means to argue. (3) The main normative premise, that a
justified rule passes the test, follows from publicity, that a justified rule permits its own advocacy by
everyone it applies to, together with two non-normative steps (Lean, for rules of the model's form), and, for exclusive claims, from security, that no one may stop such a proposal;
both stay normative premises. (4) Proportionate defence is the only reading
of the aggressor's exemption that is consistent and enforceable while the aggressor acts, and the exemption itself,
for force on a body, follows from the test given that force falls first on the act it stops; force on a body
beyond the act's degree is refuted however long the exemption lasts; and force after the act (Kinsella's
estoppel) and compensation for a destroyed good each need a named reading of that duration, which the test
does not select (Lean for degrees of force at any scale and any number of robots; compensation and the goods
cases checked exhaustively within stated bounds). The model also confirms, precisely, the objection that the
argument covers only the goods arguing needs. Beyond them title rests on further named premises, and reaches as far as an owner's uses
fill a thing, not to whatever it encloses or claims. The contradiction is between a rule and a dialogue it binds, which
needn't be the speaker's, so this is an argument from answerability rather than Hoppe's speaker's contradiction
made exact; and every result is conditional on the bridge from failing the test to being unjustified, which
is a premise, not a theorem.

## 1. The problem and the method

Argumentation ethics (Hoppe 1988, 1989) grounds libertarian rights in the presuppositions of argument: a
norm that contradicts what arguing presupposes can't be consistently proposed. Its critics press four kinds
of objection. The presupposition is not what Hoppe says (Murphy and Callahan 2006: non-interference is
presupposed only during the argument). The inference fails (a performative contradiction is not a logical
one). The norm language leaves out rivals. The argument doesn't reach beyond the body.

Prose hasn't settled these because each side reads the key terms its own way. We fix the terms in a model
small enough to enumerate and general enough to prove things about, and ask of each objection which kind
it is: a different reading (then we test the reading), a failed inference (then we exhibit a witness or a
proof), a missing norm (then we quantify over every norm the model can state), or a different model (then
we show the result doesn't depend on the detail). The model's agents are robots, which differ from humans
where objections bite: they can be copied, reset, paused, operated before they are autonomous, and owned
while acting for others.

"A priori" here means: true in every model of the premises. The premises include empirical facts (a robot
argues with its own body; one holder of a good at a time), so the results are conditionals, and the
repository's premise ledger lists, for each result, every premise it uses.

## 2. The model

**World and norms.** Robots with bodies and goods act over rounds. A history records who controls each body
and holds each good in each round. A norm says, after every history, who may use each resource: one robot,
anyone, or no one. Every such function is a candidate (at three rounds, 4^5652 of them).

**Dialogues.** A robot argues from some round, using its body and the goods it holds then (`reliance`).
Proposing presupposes that no one else may use these means while the dialogue goes on, which for a good is
until the robot lets it go, by dropping or delivering it (R5). A robot whose body another controls can't
argue, but the dialogue it could have begun counts: another controls a body only by force.

**Standards and refutation.** When two dialogues conflict, a standard says which counts: the earlier
(answerability), the later, both, neither, the one a privileged robot takes part in, only dialogues
actually under way, or all with shared means. A norm is refuted if it forbids, at some history, what a
counted dialogue uses there.

**The test.** A standard is itself proposed in a dialogue. It passes if, whoever proposes it, in any round
after any history, the norms that survive under it leave the proposer its body, and the goods it argues
from until it lets them go, and leave them to it alone.

**Evidence.** The model is enumerated in Rust and its central results are proved in Lean, using only Lean's
standard axioms. An executable transcription of the Rust in Lean is proved equal to the closed form at every
length and for any number of robots, and the two sides' verdicts of the test agree cell by cell, checked by
a test.

## 3. Self-ownership, and why the rivals fail

Under answerability, each body is its robot's, and no other verdict survives, at every horizon and for any
number of robots (`self_ownership`, `passes`). Every rival standard fails the test on a concrete history and
on an extension of it of every length (`rivals_every_length`). The failure of one rival carries Murphy and
Callahan's objection. The standard under which only dialogues actually in progress count fails, because its
proposer is not guaranteed its own body once its dialogue ends (`actual_fails_every`). The standard that
gives the later dialogue priority fails because a later taker overrides the proposer; the one that lets
both count leaves no norm standing; the one that privileges a robot fails when another robot proposes it.

Two features of the refutation matter for what follows. First, it is not the proposer's own consistency
that is at stake. "I may club you", argued, is a consistent act. The norm argued for is refuted by its
victim's counted dialogue, actual or prevented, so the silent coercer who proposes nothing is refuted the
same way. Second, every norm that agrees with the counted dialogues is impartial: renaming the robots
renames the verdict (`impartial`), and a norm that treats robots differently by name disagrees with a
counted dialogue somewhere (`discrimination_refuted`). Universalisability needs no premise of its own.

## 4. Uniqueness among all standards, and persistence

The seven standards are illustrations. The claim that matters is about every standard. Let a standard be
any function from a history to the dialogues that count: no order, no pairwise rule, no neutrality between
robots. Two conditions:

- **the test**, applied to every history: the robot that holds the good in the first round is covered,
  alone, by the counted dialogues at every later point until it lets go;
- **fresh start**: once every dialogue counted before some round has lapsed, counting proceeds from that
  round as if the history began there.

Every standard meeting both covers each point of each history with the robot that would hold the good
without force, which is first possession; answerability meets both (`characterise`,
`answerability_unique`). Neither condition can be dropped: without fresh start, "only the first dialogue
counts" passes the test (`fresh_start_needed`); without the test, "no dialogue counts" starts afresh
(`test_needed`). The result holds for any number of goods, including standards under which one good's
verdict depends on every good's history, such as "whoever holds more goods decides" (`characteriseS`,
`answerabilityS_unique`). For bodies the counterfactual dialogue is part of the definitions, and
self-ownership follows directly.

The hypothesis is not free: it states, for the first holder, what the proposer's dialogue presupposes. What
the theorem shows is that nothing further is needed: no ordering of dialogues, no neutrality, no premise
that earlier dialogues win. That earlier dialogues bind later ones (answerability, R1) is derived.

**Persistence.** That a dialogue stays in force until its robot lets go is not settled by the test as it
stands: with pauses in the model, all 256 local lapse rules pass it, among them "lapse when the robot stops
arguing", which is Murphy and Callahan's reading. It follows from openness, that a claim stays open to
criticism until withdrawn, with letting go as the withdrawal: for any lapse rule in force where it begins
and lapsed by letting go, openness and fresh start give first possession (`openness`, `r4_unique`).
Without openness, possession as title meets every other condition (`openness_needed`).

**Far goods.** For goods arguing doesn't need, the test doesn't force `reliance`, and possession follows
only from a further premise, that one rule covers every good. This confirms, exactly, the objection that
the argument reaches only the body and the room one stands on. A second route, through duress, applies to
robots that hold every good for a principal: a threat to any of them decides their answer, and the test
then forces possession of all of them. Dependence alone reaches exactly as far as need without
substitutes: a chain of such needs from a dialogue's means is protected, and a good with substitutes, or
beyond every chain, is not (`AE.Reach`). But need is a costly reading for the critic. If a dialogue presupposes
only that something that would serve is left, a robot may be evicted from the room it argues in wherever another is
free (`need_protects_iff`). If it presupposes the means it uses, every held good that can serve in arguing is
protected, needed or not (`argued_from`). Publicity (section 5) asks for the second: it permits every proposal of a
justified rule, not some (`publicity_by_use`). That counts proposals as acts, not by what they say, which is a premise (R17). Its
case is that a performative contradiction is with the act: where each act uses something of its own, under any coarser count some rule passes that an act of proposing it
breaks (`coarse_self_violation`). Bodies don't depend on it (`common_protected`).

**Rival first allocations.** The second route (section 9) takes as given that what nobody has used is open to all. Run
against its conditions, a lottery before anyone uses the thing fails only that, and isn't impartial (`lottery_meets`,
`lottery_partial`); greatest productive use fails security (`productive_insecure`); equal shares of what nobody has
used can't be finished with pauses (`equal_shares_cut`). An impartial rule admits all or none to a thing nobody has used
(`all_or_none`), so impartiality excludes every lottery but not "nobody may take it up", which meets every other condition
(`none_rival`). What excludes that is a presumption of liberty, that an act which takes nothing a justified rule protects
is permitted (R26); with impartiality it gives the open start (`open_start_derived`). R26 in turn is publicity read as
yielding only to security (R27), for every good a robot could argue from (`liberty_of_public`); where nobody could argue
from a thing, it gives nothing (`none_public`). The open start has a second ground, which names neither liberty nor security: a justified rule has no
idle prohibition, one whose lifting would leave its other conditions met (R30). With impartiality that makes title the only rule (`tight_unique`), though
only relative to those conditions: whoever holds the world to be owned in common adds one.

Two more rivals give way or turn out to be none. A lottery all have agreed to binds its signers only (`agreed_outsider`). "The needy first" breaks R25 where need
can't be told (`need_unseen`) and is title once everyone declares need (`declare_all`). Where need is plain to all, only one more premise excludes it, that a rule
look at what robots have done and not at what they lack (R31). An egalitarian who denies that isn't refuted here, for the first taking of an unused thing.

**How much one use takes.** The core's goods have one user at a time. Many things hold several: many may walk a path at once. Security (R19) refuses whatever would stop a standing use, and
R27 refuses nothing else, so a use bars exactly what would stop it (`bars_fixed`), and the wish that others stay out bars nothing. Title is then to uses. A robot alone in a thing owns the whole exactly when
every use by another would stop one of its own (`whole_iff`). Whoever has worked every place of it, one after another, and let none go, meets that (`work_fills`); whoever uses a corner owns the corner, and another may take
the rest (`corner`). A ring round unused land keeps out those who must cross it, and gives no title to what is inside (`ring_shuts`, `inside_open`). Earlier users keep their use, so a path walked before the land was
taken stays open to those who walked it (`never_closed`). Between an owner's acts others may use the thing exactly when no situation they can't rule out would then stop the owner (`gap_fixed`). If the owner may
come back at any moment, that means spoiling nothing and giving way at once (`any_time`). A use that gives way makes no claim, so it never grows into a right of way (`yield_no_claim`). Doubt counts for the owner: what might spoil its use is refused (`doubt_refuses`). This is less
than ownership of land is often taken to mean. What spoils a given use is a fact the model takes as given, and disputes over boundaries will turn on it.

## 5. The normative step

Every result above is a fact about a rule: that it passes or fails the test. None says what is justified.
The step from "fails the test" to "unjustified" needs one premise, the bridge: a justified rule passes the
test (`AE.Form.refuted`). It can't be dropped. Whatever the facts about the test, counting every rule
justified contradicts none of them (`bridge_needed`), a two-field analogue of Russell's (2022) barrier to
deriving normative from descriptive conclusions. Hume's law is met, not escaped.

The bridge decomposes into three parts, of which only one is normative (`AE.Form`, section Publicity):
- **publicity**: a justified rule permits its own advocacy; wherever anyone it applies to proposes it, the
  rule permits that proposal and everything it uses;
- **use**, a fact: proposing uses at least the proposer's means;
- **closure**, logic: a rule of the model's form permits an act exactly when it permits every use the act
  makes, so whatever permits an act permits what it needs (the RM rule of deontic logic).

Publicity with use and closure gives the bridge (`bridge_of_publicity`); without use, or without closure,
publicity holds and the test fails (`use_needed`, `closure_needed`). Every rule that fails the test
forbids some proposal of itself (`fails_forbids_advocacy`). A critic of the conclusions must now hold that
some justified rule forbids its own open advocacy by those it binds. That is still a premise a
metaethical critic may reject (`publicity_needed`), but it mentions no body, good or aggression. It is the
project's proposed premise: it is akin to the universalization principle of discourse ethics (literature.md,
Habermas), but no source cited here is shown to accept it at this exact strength.

Publicity gives permissions, and a permission forbids no one anything (`liberty_without_claim`). That the proposer has its means *alone* needs
a second normative premise, security: what a justified rule permits a proposal to use, it permits no one to stop (R19). Where one use stops
another, that is exactly exclusive permission (`secure_iff_exclusive`). It protects a use while it lasts. Title after a taking rests on
answerability instead (`security_not_title`).

Publicity splits further into two readings of "justified" (`publicity_iff`): **argumentative
justification**, some proposal of a justified rule is permitted (Stayton's P1, "whatever can be justified
can be argumentatively justified"), and **universality**, a justified rule that permits one proposal of
itself permits every one. Neither suffices alone, and the witnesses are two of the rivals: a rule only a
privileged robot may argue for is argumentative and fails the test (`argumentative_not_enough`), and a rule
no one may argue for is universal and fails it (`universal_not_enough`).

Formally, universality covers the proposals that robots can make from what they hold. A robot that comes when every room is taken
makes none, and lasting title in every room then bars it from arguing anywhere (`tenure_bars`). So we read universality as covering everyone
bound (R18), and some room must stay open to all, outside the test. One is enough: used by turns, it gives every robot, later arrivals included, a secure chance
to argue, and first possession holds in all the others (`forum_secure`, `forum_elsewhere`). The order of turns comes from outside, by lottery
or arrival, since a rule that treats robots alike can't choose (`impartial_bars`). With too little for all, as with fuel, no rule can be
faulted for leaving someone out (`scarce_unfaulted`).

"Publicity" also names weaker premises, and the refutations need only the weakest: that a justified rule
permits each proposer's means, which is the bridge itself (`means_refutes`). Permitting every proposal gives
it, given use, and is not given back by it (`means_not_advocacy`). A critic who asks "why argue?" demands a
justification, and on the premise that a challenge accepts argumentative justification for what it
challenges, the bridge holds on every challenged rule (`bridge_on_challenged`). The sceptic's "why argue at
all?" challenges every rule (`global_challenge_iff`). That premise is not derived (`challenge_premise_needed`).
Rival accounts of a performative contradiction differ in whose means a proposal must leave permitted: the
speakers arguing, the speaker and its challenger, or everyone who could argue. Refutations under a smaller
set hold under every larger one, and the model's uniqueness results belong to the largest
(`refutation_monotone`, `smaller_passes_more`).

## 6. Force, and how long an aggressor's exemption lasts

With degrees of force (none, restraint, threat, strike), the presupposition must say what an aggressor
can object to. Read it as: an aggressor can't object to force up to its own act's degree, while it acts
(R7). With enforceability (one may resist being silenced), proportionate defence is the unique reading that
passes the test and is enforceable, at any scale of force and for any number of robots (`window`,
`windowN`). Forfeiture of all protection fails the test; no force at all is unenforceable.

The exemption's duration is the one place where the test leaves a choice. Four readings pass: R7 (while
the aggressor acts), R7″ (liability: also the aggressor's goods, up to the damage), R7‴ (until settlement:
restraint until its victims are made whole or pardon it) and R7′ (lasting: force up to the act's degree at
any later time). The readings nest, R7 within R7‴ within R7′. The results divide cleanly:

| | R7 | R7″ | R7‴ | R7′ |
|---|---|---|---|---|
| force on a body beyond the act's degree | refuted | refuted | refuted | refuted |
| force after the act, up to its degree (estoppel) | refuted | refuted | refuted | consistent, not selected |
| a surcharge in goods, beyond the damage | refuted | refuted | — | consistent |
| compensation for a destroyed good | refuted | consistent | — | consistent |
| restraint until the aggressor settles | refuted | — | consistent | consistent |

("—": not stated by the results.) So Rothbard's "two teeth for a tooth" is refuted under every reading
(`excess_fails_lasting`, `excess_fails_settled`). Kinsella's estoppel (1996b, 1997) is consistent only
under the lasting exemption, and the test alone doesn't select that reading (`estoppel_fails_now`, `lasting_not_unique`).
Kinsella's own arguments for it (a change of mind, the purpose of sanctions, the irrelevance of time) each
rest on a step the model reads differently; the premise that would select it, that an act states its
author's view and binds it later, decides nothing alone, since an act's claim that lapses as a dialogue does
gives exactly R7. Compensation for a destroyed good doesn't need the lasting exemption: liability permits
it and still refutes a surcharge. The damage is what the victim lost however things would have gone: the thing with its growth and the use withheld, and not a gain that hung on another's choice
(`certain`, `hoped_sale`); a victim that would in fact have done better is left short, unless both have put the disputed part in an arbiter's hands, or it was insured. A wrongdoer has a reason to agree only as far as closing the matter is worth something to it (`agrees_upto`). And whose force an aggressor can't object to is settled while it acts:
anyone's, since otherwise an aggression on a robot that can't answer can't be stopped.

**A ground for the exemption.** R7 follows from the test given one claim about action. Suppose force against an act falls first on the act, and only what
goes beyond it falls on the rest of the actor's body (F10). The act uses the victim's means, so no dialogue of the
aggressor's presupposes it, and force that takes only the act takes nothing the test protects. A reading of defence then
passes exactly when it spills nothing beyond the act (`clean_iff`); the exemption is the act's degree while it acts
(`exemption_derived`); and the lasting and settlement readings fail, since after the act all their force falls on a body
doing nothing wrong (`lasting_spills`, `restraint_spills`). So F10 rules out late force and late restraint on a body; compensation in goods, R7 or R7″, it leaves open. Enforceability follows
too: R26 permits force that takes nothing protected, to anyone, and with the test that is proportionate defence alone
(`liberty_defence`). Proportion has moved from a normative reading into a claim about what force does, not been derived from arguing. Where the act shares
means with the aggressor's own dialogue, as it must if the whole body argues, a reading is still needed: what an aggression engages isn't
protected while it engages it (`whole_body`, `except_exact`). A narrower reading passes as well, necessity: only the least of that which stops the act (`need_stops`, `wide_spare`).
We adopt the narrower (R29), so the act's degree is a ceiling; in doubt a defender may take up to the least known to be enough, or else the least that might be (`doubt_widens`). And the claim about force
strains. Where force comes in steps, or a shove moves the whole body, nothing both stops the act and spills nothing
(`lumpy_conflict`, `shove_conflict`); through an innocent shield no defence passes (`shield_bars`); and F7's line, that
restraint only delays a dialogue, would pass any restraint while the act lasts (`restraint_any_degree`). For these cases
we adopt a reading, least sufficient force (R28): beyond the act, only what nothing finer would do, and only while it lasts.
With fine force it is proportionate defence (`least_exact`), and wherever anything stops the act it permits something
(`least_enforces`). A defender in doubt may use the least it knows to suffice, or, where it knows of nothing that does, the least that might
(`mixed_sure`, `mixed_enforces`); no choice made from what can be told is never too much and never too little (`no_observer_rule`).

Taking in answer to a wrong needs an earlier wrong by its target, and answers never come to more than the wrong, whoever gives them (`right_iff`, `never_over`). So where each side claims
only to answer the act before, the verdicts alternate, and a feud has a first wrongdoer (`feud`). Title, claims, answers and force hold together in one model, provided a debtor gives way while its creditor uses what it owes (`debtor_waits`, `title_moves`, `right_safe`).

Harm to a body is answered in goods, if liability is read to cover it: by the cost of the cheapest remedy that gives back or stands in for what was lost, not in kind (`no_body_answer`, `owed_exists`). What nothing gives
back, a life above all, has no price others can be sure of (`beyond_repair`, `no_price`), a hard consequence of owing only what is certain.

The headline results don't depend on the duration: self-ownership, possession, the characterisation and
the refutation of excess force hold under every reading. The repository lists every result's verdict under
each reading, and a test keeps that list complete.

## 7. Where objections land, and what defenders add

Because every result names its premises, each published objection lands at a premise or at a step.
- **Murphy and Callahan (2006)**: "only during the argument" is the standard `actual`, refuted by its own
  test, and the lapse rule "only while arguing", excluded by openness.
- **Frederick (2013)**: the conclusion is conditional on someone arguing, and covers participants rather
  than persons. Both gaps are closed by the counterfactual dialogue, a named premise.
- **Avalos (2026)**: no norm is a precondition of an act, so no performative contradiction refutes one. The
  model agrees: what a witness history refutes is a description of a rule, and the step to a norm is the
  bridge.
- **Stayton (2025)**: a weak universalisation principle yields too little, a strong one is unsupported. The
  strong principle is the counterfactual dialogue, which the model derives for goods (section 4); the
  unsupported premise is the bridge, which it states.

Defenders' accounts, and neighbouring theories, fit the same map.
- **Slenzok (2022, 2026)**, in a full recent defence, reads argumentation ethics as conflict-freedom within a universal community of
  arguers. Consistency alone, he notes, would let one person own all mankind; the community forbids it. The model
  proves that (a sovereign's rule is refuted for any number of robots). He also frees the argument
  from a circle, defining aggression and freedom without presupposing libertarian property, and the test has that form: it
  mentions neither. The uniqueness he asks for is proved here from what arguing uses, and also along his own
  route: for bodies from universality, for goods from conflict-freedom once freedom is added (a free good may be taken up, a holder may go
  on, no claim ends by another's act, all of them after wrongs too). The definition of conflict is the model's, not his. Peace alone leaves rivals, such as a ban on every use (`AE.Peace`).
- **Kinsella (1996b, 1997)**: estoppel has the test's form, and parts from it on what is presupposed, the
  view an act manifests rather than the means a dialogue uses. That difference is the whole dispute over
  force after the act (section 6).
- **Gewirth (1979)** starts from action, which no agent can avoid, and must show that whoever acts claims a
  right. His critics describe an egoist that keeps its principle to itself and an amoralist that only threatens
  (Kalin and Nielsen, in Regis 1984). Whoever proposes a norm addresses it to others, and has left both positions.
  The cost is scope: one that proposes nothing is judged by the norms that pass, not refuted.
- **Habermas** (as reconstructed in the *Stanford Encyclopedia*, 2023): performative contradiction
  identifies rules of discourse rather than justifying them, with a weak necessity resting on empirical
  premises. The model claims the same, and parts at his principle (U), validity by acceptable consequences,
  a test of another kind.

## 8. What is not shown

Whether dialogues as modelled are argumentation is a matter of fit, which the model can't prove; it can
show only that results don't depend on the details a critic targets. The readings it uses (openness, fresh start, publicity's
yielding only to security, no idle prohibition, a rule's looking at acts and not at needs, necessity, least sufficient force) are premises, and enforceability and the exemption are derived only
where force can be measured to the act (F10); and the model shows what follows from each, not which
is the concept of arguing. A norm gives each resource one verdict per history, so a right split by kind of
use can't be stated in the core; a richer layer states it, and directed duties, refuted only where
performing them crowds out arguing. The model's refutation is a logical inconsistency with publicity
(`some_iff_logical`); read as the actual speaker's only, it keeps slavery for all refuted and loses the
results against privilege when only the privileged speak (`privileged_split`). The core assumes one holder at
a time; a good two robots hold at once passes only as joint use (#59), and for a body part two arguers
share the criterion that decides copies picks the use reading, under which stopping it is refuted (#60).
Possession is fixed by three principles of control (`title_unique`). The first, that title to an
unclaimed good begins with control (homesteading), is no premise beside the test, but it rests on one for
goods arguing doesn't need: that a dialogue stands on any good its robot holds (R11, or R10's duress, or R16: that it
presupposes the means it uses, with the fact that any good can serve in arguing).
Extensions beyond the core (contracts, institutions, three parties) are checked exhaustively within stated
bounds rather than proved at every length. Why anyone should argue at all is outside the model.

## 9. Conclusion

Argumentation ethics, made exact, is neither refuted nor proved wholesale. Self-ownership and first
possession of what arguing uses follow from the self-application test and fresh start, among all standards
and for any number of goods, except for one room and a reserve of what arguing uses up, so that everyone, holder or not, has the means to argue. The test's wording gives the first holder tenure. A second
route doesn't: open access to what nobody has used, security of permitted use, that such a use may go on (R24), and the rule that a forbidden act changes nothing (R21) give
first possession too (`settled_unique`). R24 rests on how acts are counted. Each act of arguing must be finished unbroken (R17), which excludes a time limit (`term_cuts`).
A thing may still be its user's only until an act is over; that fails where others can't tell when that is, if permissions turn only on what they can tell (R25,
`unseen_title`), and where the end is plain it fails only if answering a criticism is part of the act of claiming (R13(b), `answers_belong`). So the microphone objection,
that a claim can stay open while its microphone passes on, is a different way of counting acts, and that is where the dispute over lasting title lies, unless others can't tell a use's end from a pause (F11): then title lasts without that premise, for as long as the user could come back (`able_iff`). Where the
defence of a claim needs the thing itself, as evidence does, tenure by the act can lose it (`evidence_lost`), but what that calls for is access, and that the thing not be altered while the
claim is open (`access_keeps`), and a true copy would do as well (`secure_iff`): it is no ground for title. A loan
doesn't move title (`own_stays`), and co-owners hold a thing together against the world (`stranger_barred`), admitting a partner only when each has agreed (`admitted_by_all`). One rule
handles title, gifts, loans and any number of co-owners, and is title where only use and giving up happen (`c_plain`);
bodies, force and the open room keep their conditions whatever the rule for rooms, and both this rule and title to uses
fit that frame (`f_chance`, `merged_frame`, `uses_fixed`). The open start this route assumes comes from R26, or from R30, with impartiality, and title reaches as far as an owner's uses fill a thing
(section 4). A silent robot's body is secure because seizing it stops its objection (`silent_body_protected`); for its goods, and for a
sleeper, the premise needed is that arguing finds out what is permitted and doesn't change it, or only that a permission to take a thing holds up when its user contests it (R23, `blind_secures`, `withstands_secures`). The conditions of this route are consistent in one model,
where none follows from the others (`independent`). Persistence follows from openness. Possession of the goods arguing doesn't
need rests on a further premise, as critics said. Where libertarians disagree among themselves about force
after a wrong, the model takes sides, with witnesses, under each reading of how long an aggressor's
exemption lasts, and names that reading as the one choice the test leaves. The step from all of this to
what is justified is one premise, publicity, in its weakest form: a justified rule permits each
proposer's means. Exclusive claims need a second, security: no one may stop a proposal the rule permits.

## References

- Avalos, T. (2026). "Dissecting Hoppe's Argumentation Ethics." *Journal of Libertarian Studies* 30(1):
  152–72.
- Frederick, D. (2013). "Hoppe's Derivation of Self-Ownership from Argumentation: Analysis and Critique."
  *Reason Papers* 35(1): 92–106.
- Gewirth, A. (1979). "The Basis and Content of Human Rights." *Georgia Law Review* 13: 1143–70.
- Hoppe, H.-H. (1988). "The Ultimate Justification of the Private Property Ethic." *Liberty* 2(1): 20–22.
- Hoppe, H.-H. (1989). *A Theory of Socialism and Capitalism.* Boston: Kluwer.
- Kinsella, N. S. (1996b). "Punishment and Proportionality: The Estoppel Approach." *Journal of Libertarian
  Studies* 12(1): 51–73.
- Kinsella, N. S. (1997). "A Libertarian Theory of Punishment and Rights." *Loyola of Los Angeles Law Review*
  30: 607–45.
- Murphy, R. P., and Callahan, G. (2006). "Hans-Hermann Hoppe's Argumentation Ethic: A Critique." *Journal of
  Libertarian Studies* 20(2): 53–64.
- Regis, E., Jr. (ed.) (1984). *Gewirth's Ethical Rationalism: Critical Essays with a Reply by Alan Gewirth.*
  University of Chicago Press.
- Russell, G. (2022). "How to Prove Hume's Law." *Journal of Philosophical Logic* 51: 603–32.
- Slenzok, N. (2022). "The Libertarian Argumentation Ethics, the Transcendental Pragmatics of Language, and
  the Conflict-Freedom Principle." *Analiza i Egzystencja* 58: 35–64.
- Slenzok, N. (2026). "Non-Aggression, Freedom, and Argumentation Ethics: Avoiding Circularity." In Ł. Dominiak et al. (eds.),
  *Reinterpreting Libertarianism*, 134–56. Routledge.
- Stayton, L. (2025). "Universalizability and Inescapability: Argumentation Ethic's Fatal Double Bind."
  PhilArchive, STAUAI-2.
- "Jürgen Habermas." (2023). *Stanford Encyclopedia of Philosophy.*

Details and how each was checked: references.md.
