# Which Rules Survive Their Own Proposal? Argumentation Ethics, Machine-Checked

*Short version, for submission. The full draft is paper.md; every formal result here is proved in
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
is an argument from equal standing in argument; for an impartial rule it is also each speaker's own, in some history (`own_iff`), which is as near as it comes to Hoppe's; and every result is conditional on the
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
is left with less than it seems: if a taking has to leave enough for those in need, and nothing is forbidden idly, the rule is "take what you like as long as
enough is left" (`enough_only`). First possession holds beyond that proviso on either view, and the proviso guards only against need present at the taking: made safe
against need that comes later or can't be told, it keeps back a unit for everyone without one (`all_without`, `untold_need`).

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
part in (R31, `disaster`). One aboard another's ship, stowaway or passenger, may not be put out where it can't live (`put_out_only`). The wider reading, that everyone be given a secure chance, costs title in one room, used by turns, and a reserve of what arguing uses up (`forum_secure`, `forum_elsewhere`); a community may adopt it. Who is covered at all? Whoever others can't rule out will argue, asleep, ill or still growing.
One known never to argue isn't, a human no more than an animal: its body is a good, which others may own or protect by agreement (`never_good`). That verdict is
a cost of the approach, and Kinsella's comes close to it (2006). It changes when new means let such a being argue (`category_changes`). To end that ability for good is to kill, and nothing the victim leaves goes to its killer, by any route (`follow_only`).

The refutations need only the weakest form of publicity: that a justified rule permits each proposer's means, which is the
bridge itself (`means_refutes`). To a critic who asks "why argue?" the model offers one more premise, that a challenge accepts
argumentative justification for what it challenges; then the bridge holds of every challenged rule (`bridge_on_challenged`). That premise isn't
derived either (`challenge_premise_needed`).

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

**A ground for the exemption.** Suppose force against an act falls first on the act, and only what goes beyond it on the rest of the
actor's body (F10). No dialogue of the aggressor's presupposes its act, so a reading of defence passes exactly when it spills nothing
beyond it (`clean_iff`). That gives R7 (`exemption_derived`) and excludes late force and late restraint on a body
(`lasting_spills`, `restraint_spills`). Proportion has then moved from a normative reading into a claim about what force does. Where the act and the
aggressor's own dialogue share means, as they must if the whole body argues, a premise is still needed: what must be taken to stop an act isn't
protected while it goes on (R29). It follows from a premise title already needs, that a forbidden act changes no permitted use (R21), wherever the attacker could keep arguing by stopping (`attack_unshielded`), and for lethal force too, against a grave wrong that nothing less stops (`lethal_only`). That nobody be killed over goods follows from R18 and R20 (`lethal_ceiling`, `goods`); that lesser force stay within the act's degree follows too, once it is said which kinds of loss count (`proportion`, `up_to_degree`). We read it narrowly, as necessity, so the act's degree is a ceiling. Where nothing both stops the act and spills nothing, as when a
shove moves the whole body, we adopt least sufficient force (R28, `least_enforces`), judged by what the defender could tell (`doubt_widens`). In doubt a milder means rules out a stronger one only if it does as well in every way
things may be, for the defender too (`sure_rules_out`, `never_undefended`). First of all, whoever has no part in it must surely be left no worse off than the attack would leave it (`must_be_sure`), so an attacker in a crowd may often not be shot at.

**Striking first.** A threat may be met with a threat. If whoever stands down when asked is to be safe and nobody is to be left helpless, one may strike only at one that is armed, was asked, didn't stand down and
can't be stopped by less (`stand_down_only`). We except the case where waiting for the answer would clearly cost a life, by what the other is itself about to do (`hurry_only`). If its mere permission to strike
counted, two that mean no harm might each strike (`fear_feeds`). For a threat in words, to take a life later unless something is handed over, one may be held while it is open that one will do it, and not struck (`held_while_open`, `later_isnt_now`). Strangers need no contract for this: a contract hands over what is owned already (`contract_needs_owner`).
Throughout, whoever acts against another has to be sure, unless the other made the doubt by its own wrong (`one_standard`), and no degree short of sure will do (`degree_fails`). The exception has the ground liability has: a wrong changes
nobody's entitlement but its doer's (`kept_iff`).

**Together.** Each of these rules was proved by itself, and put on one situation some of them clashed. Repaired, they come to five questions. Is nobody uninvolved left worse off? Is there surely something to stop, or, for a hold, may it be only
paused, by the attacker's own doing? Does the force take no kind of loss the danger wouldn't? Does nothing milder do as well? And is it not to be killed for what is surely not its own doing? Five yeses permit it, and none of the five is idle
(`bounds`, `none_idle`). The price of the last: whoever surely attacks a life is taken to do it itself, so one that a fault drives may be killed by mistake.

**Where nobody did wrong.** Some dangers have hurt nobody yet, such as explosives next door. To wait until the harm is sure is to wait for the harm (`sure_waits`), and to act on any doubt stops everything (`any_doubt_stops_all`). We let the doubt
fall where the loss can be made good: a thing may be stopped if it may cost what can't be made good, in a way that can be, at the cost of whoever stops it (`stop_only`). Whoever keeps a danger that is no less can't object to it, since "mine may
stay and yours must go" fits no impartial rule (`conduct_iff`). One that can't be asked may be helped if it hasn't refused and can't come out worse than if left alone. With the five questions these rules clashed too, and six repairs were
needed. Then, on a doubt nobody made by a wrong, no person is touched for being the danger, and whatever is done can be undone (`doubt_only_undoes`). So whoever may carry a deadly illness without knowing it can't be held for that. The repairs were
chosen so that the rules fit: they can stand together, which doesn't show that they are right.

**What is owed.** Compensation needs liability (R7″). Its ground is that a loss falls on somebody, and on any other rule it falls on
someone who did no wrong (`else_innocent`), if what is one's own includes what one is entitled to and not only the thing. Owed is what the victim lost however things would have gone, not a gain that hung on
another's choice (`certain`, `hoped_sale`), and no more than averting the loss would have cost it (`cap_least`). Harm to a body is answered in goods, by the cost
of what gives back or stands in for what was lost; a life has no price others can be sure of (`no_price`), a hard consequence. For pain, relief is owed for each round it hurt, or waiting would pay (`waiting_pays`, `waiting_never`). Everyone that chose a loss owes the whole of it, whoever gave the order as well as whoever obeyed, and the victim has it once (`each_whole`, `both_cover`). A debtor can't put its goods out of reach by passing them on
(`never_lost`), and claims on too few goods are met in the order they arose, the only full division in which a later claim takes nothing from an earlier (`turn_unique`). Where the wrong destroyed the evidence of what was lost, we take the victim's word as far as others can't rule it out: otherwise
to destroy more pays (`destroying_pays`), though so a liar gains (`liar_gains`).

**An attack on a life.** Whether such an attack is over or only paused can't be told. So whoever attacked a life may be held, until it is seen to be over (`shown_ends`), or its victim or heir agrees to let it go and nobody else
is put at risk unwarned (`release_fixed`). Read as restraint after the act this goes against F10's verdict, but while it is open whether the attack is over it is defence in a doubt the attacker made
(`hold_only`). The doubt by itself would hold every aggressor or none (`all_or_none`, in `AE.Limit`); what limits it to a life is that a hold the held can't end takes its body for good (`only_for_a_life`).
Whoever ties one up and goes away keeps its part in the hold, and has to see that it is let go in time (`going_frees_nobody`, `in_time`).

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
