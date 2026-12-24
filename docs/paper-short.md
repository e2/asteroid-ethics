# Which Rules Survive Their Own Proposal? Argumentation Ethics, Machine-Checked

*Short version, for submission. The full draft is paper.md, which also gives the details on force left out here; every formal result here is proved in
`lean/Justify.lean` or checked by the code in this repository, and premises.md maps each result to what it
rests on. Readings of the literature, and which premise a published claim targets, are the project's
editing (literature.md), not checked results. Names in code type are Lean theorems.*

## Abstract

Hoppe's argumentation ethics holds that whoever argues presupposes self-ownership and the property of first
users, so that a norm denying them is refuted by the act of proposing it. The debate has stalled on what
such a "performative contradiction" is, which dialogues it binds, and whether it reaches beyond the body. We
make the claim exact in a model of robots, bodies and goods over discrete rounds, where a norm says after
every history who may use each resource, and is refuted if it forbids what a counted dialogue uses. A
standard for which dialogues count must pass a self-application test: proposed in a dialogue, it must leave
the proposer what proposing uses. (1) Under answerability, where an earlier dialogue, actual or prevented by
force, binds every later one, each body is its robot's, and every rival standard we name fails the test. (2)
Among all standards, those that pass the test and start afresh once their dialogues lapse give first
possession and nothing else, given that claims begin by holding and end by letting go; nobody can then be deprived of the place it argues from, though none is provided. (3)
That a justified rule passes the test follows from publicity, that it permits its own advocacy by everyone it
applies to, with two non-normative steps; exclusive claims also need security, that no one may stop such a
proposal. (4) Proportionate defence is the only reading of an aggressor's exemption that is consistent and
enforceable while it acts; force after the act and compensation each need a further, named reading, which the test
doesn't select. The central results are proved in Lean for every length of history and any number of robots. The model
also confirms an objection: the argument covers only the goods arguing needs, and beyond them title rests on
further premises. The contradiction is between a rule and a dialogue it binds, which needn't be the speaker's, so this
is an argument from equal standing in argument; for an impartial rule it is also each speaker's own, in some history (`own_iff`), which is as near as it comes to Hoppe's. If objections count whoever raises them, a rule that lets somebody be silenced can be justified to nobody, those it favours included. Every result is conditional on the
step from failing the test to being unjustified, which is a premise, not a theorem.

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

**Robot, drone or good.** Everything in the world is one of three, by two facts others can tell: whether it can argue as it is, and whether it may some day (`only_three`). A *robot* can, awake or asleep: an adult. A *drone* can't yet: a child, or one that has
lost the faculty and may regain it. A *good* surely never will. Two kinds won't do: a drone may not be left without an operator, as a robot must be, nor be destroyed, as a good may (`two_fail`). So a drone has a guardian, who took that on, decides for
it, and answers for what it does. The guardian may not risk a lasting loss to it for nothing (`idle_harm`); a breach ends the guardianship, and whoever then takes the drone in has it (`rescuer`). Children aren't an exception to the argument, but a
case of it. Unless a drone is named, what follows is about robots and goods.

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

**Need and consent.** Histories here record only who holds what. Let them record need, agreement or anything else, and let a claim begin and end
as any account of claims says. Then the two conditions leave exactly one verdict for each account, and rule out no account
(`one_each`, `each_meets`). First possession is the verdict of the account on which a claim begins by holding and ends by letting go. One on which a claim yields to a taker in need
has its own, and passes too (`need_takes`). What excludes it isn't the test but a further premise: a claim ends only by its holder's own act (openness, below), or, on the second route, whoever has
begun a use may finish it (R24, `need_cuts`).

**Persistence.** That a dialogue stays in force until its robot lets go is not settled by the test as it
stands: with pauses in the model, all 256 local lapse rules pass it, among them "lapse when the robot stops
arguing", which is Murphy and Callahan's reading. It follows from openness, that a claim stays open to
criticism until withdrawn, with letting go as the withdrawal: for any lapse rule in force where it begins
and lapsed by letting go, openness and fresh start give first possession (`openness`, `r4_unique`).
Without openness, possession as title meets every other condition (`openness_needed`).

**Far goods.** For goods arguing doesn't need, possession follows only from a further premise, that one rule
covers every good. This confirms the objection that the argument reaches only the body and the room one
stands on. What it reaches depends on what a dialogue is said to presuppose. If only that something that would serve is
left, a robot may be evicted from the room it argues in wherever another is free (`need_protects_iff`). If the means it
uses, every held good that can serve in arguing is protected, needed or not (`argued_from`). Publicity (section 5) asks for the
second, if proposals are counted as acts and not by what they say (`publicity_by_use`), which is a premise (R17).

**Rival first allocations.** The second route to title (section 9) assumes that what nobody has used is open to all. Impartiality
excludes a lottery nobody agreed to, but not "nobody may take it up" (`all_or_none`, `none_rival`). Either of two
premises excludes that: an act that takes nothing a justified rule protects is permitted (R26, `open_start_derived`), or a justified rule has no idle
prohibition on goods, one whose lifting would leave its other conditions met (R30, `tight_unique`). "The needy first" is excluded, where need is plain to all,
only by a premise that a rule look at what robots have done and not at what they lack (R31). An egalitarian who denies that isn't refuted here, but
is left with a proviso: take what you like as long as enough is left for those in need at the taking (`enough_only`).

**How much one use takes.** Many things hold several users. If a rule refuses what would stop a standing use, and nothing
else, a use bars exactly what would stop it (`bars_fixed`), and the wish that others stay out bars nothing. Title is
then to uses: a robot owns the whole of a thing exactly when any use by another would stop one of its own (`whole_iff`). Whoever has worked all of it
meets that (`work_fills`); whoever uses a corner owns the corner (`corner`). This is less than ownership of land is often taken to mean.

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

A permission forbids no one anything (`liberty_without_claim`). That the proposer has its means *alone* needs a second
normative premise, security: what a justified rule permits a proposal to use, it permits no one to stop (R19, `secure_iff_exclusive`).

Which proposals does this cover? If only those robots can make from what they hold, a robot that comes when every room is taken makes none, and lasting
title in every room bars it from arguing anywhere (`tenure_bars`). But whoever comes was somewhere, and whoever is made has a place from its maker (`maker_supplies`). So we read it as asking that nobody be
deprived of a place to argue (R18), which the conditions for title already give (`place_kept`, `all_owned`). *The price:* one whose place is destroyed by nobody has no claim to another (`ruined`), since nobody owes anything over what it had no
part in (R31, `disaster`). Who is covered at all? Whoever others can't rule out will argue, asleep, ill or still growing.
One known never to argue isn't, a human no more than an animal: its body is a good, which others may own or protect by agreement (`never_good`). That verdict is
a cost of the approach, and Kinsella's comes close to it (2006). It changes when new means let such a being argue (`category_changes`).

The refutations need only the weakest form of publicity: that a justified rule permits each proposer's means, which is the
bridge itself (`means_refutes`). To a critic who asks "why argue?" the model offers one more premise, that a challenge accepts
argumentative justification for what it challenges; then the bridge holds of every challenged rule (`bridge_on_challenged`). That premise isn't
derived either (`challenge_premise_needed`). No reason against arguing stands, since it would be given by arguing (`no_standing_reason`); but one may still stop, and that is all that inescapability shows.

*A second road, from objections.* Publicity gives every robot equal standing. One can start instead from what it is to justify a rule *to somebody*: to answer whatever that one can object. An objection that may not be made hasn't been answered, so
a rule that fails the test can't be justified to its victim (`someone_left`). May it be justified to those it favours? Not if an objection counts for what it says, and not for who raises it. The slave's objection, that it may not even object, can be put by anyone, the master
too, and it hasn't been answered for the master either. So a rule justified to anybody passes the test (`one_then_all`), and one that fails is justified to nobody (`justified_to_nobody`). The premise is suggested by Korsgaard's argument that reasons, like meanings, are public (1992: 94–99), and isn't
proved by it: that a reason can be told to everyone doesn't make it count for everyone. An egoist who owes an answer only to what silences itself is consistent (`only_told`), as Geuss and Nagel object (in Korsgaard 1996: 198, 208). It is a kind of impartiality, asked of objections and not of robots. And whoever uses a rule without claiming that it is justified contradicts nothing (`still_used`); it
has no justification to offer, to itself or to anyone.

For the body, what an objection needs is enough. An objection is heard only if, whatever others may lawfully do, some way to make it is left. The body is in every way, so each body is its robot's alone (`body_secure`), and neither publicity nor security is supposed.
Taken without exception, this would shield an attacker's body too and forbid all defence (`defence_clash`). But an attacker can be heard by stopping. What must be left to somebody is therefore some lawful conduct of its own, from now on, under which it is heard. Force that ends when the attack does leaves that (`defence_open`), and force that goes on whatever its target does doesn't (`late_unheard`). This doesn't say which conduct may be asked for:
"pay or be seized" leaves a way as well, and is excluded only by what one may keep, which being heard doesn't settle. (One asleep has no way to object now; that its body is still its own takes the premise that the verdict doesn't turn on who is arguing, R23.) But whoever is put out of one room can object from another
(`from_elsewhere`). So the need to be heard gives no title to things.

*Goods* come in by another question. A rule answers to whoever it binds, and it binds whoever it forbids something, so "why may I not use this?" needs an answer too. A rule that has one for each of its prohibitions forbids nothing idly (`answered_iff_tight`). Which answers count? "Your use keeps me from it" is true of everybody's use, and would
shut the thing to all (`shut_out`). Suppose the one that counts is *you would stop a use that was begun when nothing told against it, and wasn't let go*. Then first possession is the only rule (`title_only`), and a taking changes nothing, where counting any use that is going on would let force answer an objection (`force_answers`). This is close to its conclusion, and we
don't call it a derivation of title. Three rivals contradict nothing: need, which only R31 leaves out; ownership by all in common, which R27 does; and a claim that ends when the act of using does, which gives tenure for the act by the same theorem. The third is the serious one, and it can be narrowed. Whoever ends another's claim has to be sure that the use is over, and short of its user's word whatever is seen might be a pause. So a sign that never calls a use over too soon shows only with that word
(`only_word`), and that is title; any other sign cuts off somebody who wasn't finished (`some_cut`). Nor need a thing lie idle: others may use it meanwhile, if they spoil nothing and give way, and then the rival permits more only when both would use it at once (`only_on_return`). What this supposes is that a pause doesn't end a use. A critic may say that whoever comes back begins a new one, and
that an argument can be finished elsewhere. That is consistent. So lasting title rests on this reading with the standard of proof, or, as before, on the count of proposals as acts or on openness (R13).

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
(`excess_fails_lasting`, `excess_fails_settled`), and Kinsella's estoppel (1996b, 1997) is consistent only
under the lasting exemption, which the test alone doesn't select (`estoppel_fails_now`, `lasting_not_unique`).

**A ground for the exemption.** Suppose force against an act falls first on the act, and only what goes beyond it on the rest of the actor's body (F10). No dialogue of the aggressor's presupposes its act, so a reading of defence passes exactly
when it spills nothing beyond it (`clean_iff`). That gives R7 (`exemption_derived`) and excludes late force and late restraint on a body (`lasting_spills`, `restraint_spills`). Where the act and the aggressor's own dialogue share means, a
further ground is needed: what must be taken to stop an act isn't protected while it goes on (R29). It follows from a premise title already needs, that a forbidden act changes no permitted use (R21), wherever the attacker could keep arguing by
stopping (`attack_unshielded`), and for lethal force against a grave wrong that nothing less stops (`lethal_only`). The road from objections (§5) reaches the same limit in time by asking whether the attacker can still be heard. That nobody be killed over goods follows from R18 and R20 (`lethal_ceiling`). Where nothing both stops the act and spills
nothing, we adopt least sufficient force (R28, `least_enforces`).

**Doubt.** Whoever acts against another has to be sure, unless the other made the doubt by its own wrong (`one_standard`), and no degree short of sure will do (`degree_fails`). The exception has the ground liability has: a wrong changes nobody's
entitlement but its doer's (`kept_iff`). So whoever attacked a life may be held while it is open whether the attack is over or only paused, and no longer (`hold_only`, `shown_ends`); and one may strike first only at one that is armed, was asked,
didn't stand down and can't be stopped by less (`stand_down_only`), except where waiting for the answer would clearly cost a life (`hurry_only`).

**The rules together.** Each of these rules was proved by itself, and put on one situation some of them clashed. Repaired, they come to five questions. Is nobody uninvolved left worse off? Is there surely something to stop, or, for a hold, may it
be only paused, by the attacker's own doing? Does the force take no kind of loss the danger wouldn't? Does nothing milder do as well? And is it not to be killed for what is surely not its own doing? Five yeses permit it, and none of the five is
idle (`bounds`, `none_idle`). Two hard consequences: an attacker in a crowd may often not be shot at, and one that a fault drives may be killed by mistake.

**Where nobody did wrong.** To wait until a danger is sure is to wait for the harm (`sure_waits`), and to act on any doubt stops everything (`any_doubt_stops_all`). We let the doubt fall where the loss can be made good: a thing may be stopped if
it may cost what can't be, in a way that can be, at the cost of whoever stops it (`stop_only`). Whoever keeps a danger that is no less can't object to it, since "mine may stay and yours must go" fits no impartial rule (`conduct_iff`). With the
five questions these rules clashed too. Once repaired, on a doubt nobody made by a wrong, no person is touched for being the danger, and whatever is done can be undone (`doubt_only_undoes`). A drone nobody operates may be held, as a car that rolls may be stopped, and is never killed (`drone_on_doubt`, `drone_never_killed`). The repairs were chosen so that the rules fit: they can
stand together, which doesn't show that they are right.

**What is owed.** Compensation needs liability (R7″). Its ground is that a loss falls on somebody, and on any other rule it falls on someone who did no wrong (`else_innocent`), if what is one's own includes what one is entitled to and not only the
thing. Owed is what the victim lost however things would have gone (`certain`), and no more than averting the loss would have cost it (`cap_least`), by everyone that chose the loss, once (`each_whole`, `both_cover`). Harm to a body is answered by
the cost of what gives back or stands in for what was lost; a life has no price others can be sure of (`no_price`), a hard consequence. The full draft treats threats in words, bystanders, lost evidence, pain, insolvency and helping one that can't be asked.

The headline results don't depend on the duration: self-ownership, possession, the characterisation and
the refutation of excess force hold under every reading, and the repository lists every result's verdict under each.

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

Whether dialogues as modelled are argumentation is a matter of fit, which the model can't prove; it can show only that results
don't depend on the details a critic targets. Its readings (openness, fresh start, security, no idle prohibition, acts and not
needs, necessity, least sufficient force, liability, what makes two dangers alike) are premises, and the model shows what follows from each, not which is the concept of
arguing. The refutation is a logical inconsistency with publicity (`some_iff_logical`); read as the actual
speaker's only, it keeps slavery for all refuted and loses the results against privilege when only the privileged speak
(`privileged_split`). For goods arguing doesn't need, that title begins with control rests on the premise that a dialogue
stands on any good its robot holds, or on the second route below. Extensions beyond the core (contracts,
institutions, three parties) are checked exhaustively within stated bounds rather than proved at every length. Ten conventions of contract and liability, each consistent alone, are consistent together within those
bounds only after three repairs, and only three kinds of fault were looked for. The definitions, the premises and the rivals
are one author's choice. Why anyone should argue at all is outside the model.

## 9. Conclusion

Argumentation ethics, made exact, is neither refuted nor proved wholesale. Self-ownership and first possession of what
arguing uses follow from the self-application test and fresh start, among all standards and for any number of goods.
Nobody can be deprived of the place it argues from; nobody has to provide one.

The test's wording gives the first holder tenure. A second route doesn't: open access to what nobody has used, security of
permitted use, that such a use may go on (R24), and that a forbidden act changes nothing (R21) give first possession too
(`settled_unique`). The dispute that is left is why title outlasts the act. A thing might be its user's only until the act is over. That fails where others can't
tell when it is, if permissions turn only on what they can tell (R25, `unseen_title`). Where the end is plain, it fails if answering a criticism is part of the act of claiming
(`answers_belong`), or as long as the user could, for all others can tell, be only pausing (F11, `able_iff`). On that last ground title ends with an owner that is gone for good, and
what it left without a will is open to all (`no_will_open`). The conditions of this route are consistent in one model, where none follows from the others (`independent`).

Where libertarians disagree about force after a wrong, the model says which reading each side needs. The step from all of this to what is justified is one
premise, publicity, in its weakest form: a justified rule permits each proposer's means. Exclusive claims need a second, security: no one may stop a proposal
the rule permits.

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
- Kinsella, N. S. (2006). "How We Come to Own Ourselves." Mises Daily, 7 September; revised as ch. 4 of *Legal Foundations of a Free Society* (2023).
- Kinsella, N. S. (1997). "A Libertarian Theory of Punishment and Rights." *Loyola of Los Angeles Law Review*
  30: 607–45.
- Korsgaard, C. M. (1992). "The Sources of Normativity." *The Tanner Lectures on Human Values* 12: 19–112.
- Korsgaard, C. M. (1996). *The Sources of Normativity.* With G. A. Cohen, R. Geuss, T. Nagel and B. Williams, ed. O. O'Neill. Cambridge: Cambridge University Press.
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
