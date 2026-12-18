---
title: "Strategic Reciprocity and the Transcendental Preservation of Rational Agency"
subtitle: "Reconstructing Argumentation Ethics Beyond the Is–Ought Divide"
author: "Cezary Baginski"
date: \today
---


# Strategic Reciprocity and the Transcendental Preservation of Rational Agency: Reconstructing Argumentation Ethics Beyond the Is–Ought Divide

**Abstract**

Critics of Hans-Hermann Hoppe's argumentation ethics (AE) contend that it fails to bridge Hume's is–ought
divide: it establishes no obligation to argue before acting, so the "silent coercer", who uses force and
offers no reasons, is untouched by any performative contradiction. This paper accepts the premise and
rejects the conclusion. AE does not need an obligation to argue. What it tests are *norms*, and a norm
permitting unprovoked coercion is refuted whoever proposes it (the coercer, a third party or a sceptic),
and whether or not the coercer ever speaks. The coercer's silence doesn't help it either: what makes its
act an aggression is the victim's presupposition, which counts even when force prevented the victim from
arguing. Justification is needed only in conflicts over scarce means. Within them, non-coercive interaction
takes the form of a symmetric `justify-first → respond` strategy whose response is bounded: force up to the
aggression's degree, while the aggression lasts. Radical uncertainty about others' intentions seems to
favour pre-emptive strikes. It doesn't. A rule permitting force against someone who has done nothing fails
the self-application test, whatever its consequences. Uncertainty is answered by proof, not by certainty:
a prepared strike (a threat) is itself an aggression, and may be met with a counter-threat or a demand to
stand down, never with a strike. Arguments from the preservation of agency, from escalation and
from focal points corroborate this but can't carry it: the first tells equally against defensive force,
the second is an empirical prediction, and the third defends whatever division happens to be focal. Every step is
checked in a machine model of arguing robots (Asteroid Ethics), by proofs or exhaustive checks. The claim
of a priori necessity is narrowed to what that model supports: excluding unprovoked force, and bounding the
response. How long an aggressor's exemption lasts, and who may use late force, remain conventions.

---

## 1. Introduction: The Metaethical Boundary Problem

A persistent critique of argumentation ethics (Hoppe 1988, 1989) is that it leaves the foundational
metaethical questions unresolved: Hume's is–ought problem, and the prior question of *why* an agent ought
to justify its actions at all. On this objection, showing that certain norms are presupposed *during*
argumentation yields at most a hypothetical imperative: *if* one argues, one must respect the
presuppositions of discourse. It yields no categorical obligation to argue rather than act unilaterally.

This paper grants the point and denies that it matters. Every result in the model this paper draws on is a
fact about a norm: that it passes or fails a test. The step from "fails" to "unjustified" is one premise,
stated as such (AE-M justification.md §9). Recent work on both sides converges on that premise.
Dominiak (2023) derives a duty not to interfere from the act of arguing only once its "ought" is read as
moral. Stayton (2025) shows that no reading of universalisation makes "every justification is
argumentative" both supported and strong enough. The model locates both at the same step and states it.
AE needs no obligation to argue, because its
object is not the agent but the norm. It answers one question: which norms can be proposed without
contradicting what proposing them presupposes? A norm is proposed whenever anyone claims that an act is
permitted, required or forbidden. So the answer binds every norm ever advanced, even though no one is
obliged to argue. In that sense the is–ought gap is not bridged but bounded. AE derives no "ought" from
facts. It shows that a certain class of "oughts" can't be consistently asserted, and that the class
includes every permission of unprovoked coercion.

Stayton's objection that one can justify privately, outside any argument, has less force than it seems.
In the model a dialogue is one robot's use of its own means, not an exchange (AE-M F1), so justifying in
private counts as arguing in the same way. Private justification also has argument's structure: a claim
and an objection to it, held by one mind, as when an agent weighs an option against its doubt, or tests
its reasoning with a tool or a machine. An agent cut off from every other still meets the conditions of
argument whenever it is in conflict with itself. That is a reason to accept that justification is
argumentative, not a proof of it: no facts about how justifying works yield the step from "fails" to
"unjustified" (AE-M `bridge_needed`).

The question "why argue?" has a further answer, which belongs to whoever asks it. To ask it is to demand a
justification, and so to accept, for what is challenged, that a justification would be an answer, an
argument. A critic who denies that justification is argumentative must argue for the denial, and that
argument is a challenge. Granting this step, the premise holds for every rule anyone challenges, and with
universality the bridge holds there (AE-M `bridge_on_challenged`). It reaches nothing unchallenged: with
no challenge, a rule that permits no proposal may be counted justified, and it fails the test (AE-M
`unchallenged_not_enough`). The step from asking to accepting is a premise, not a fact (AE-M
`challenge_premise_needed`). But the sceptic who asks "why argue at all?" challenges every rule, and so
accepts the whole of the premise it questions (AE-M `global_challenge_iff`). So the objection is answered for every critic who raises it. It isn't answered
for an agent that never asks, and none is needed: such an agent proposes nothing to be refuted. The answer
also creates no obligation to argue. Having argued before doesn't oblige anyone to argue again, and the
model offers no route from that fact to a duty.

Sections 2 and 3 delimit the scope of justification and answer the silent coercer. Sections 4 and 5 state
the strategy `justify-first → respond`, with its response bounded, and argue that symmetry needs no
equality of power. Section 6 takes up pre-emption under uncertainty. It replaces three strategic
arguments (from agency, escalation and focal points) with one that doesn't depend on outcomes, and keeps
them as corroboration. Section 7 states
what is not shown.

Throughout, claims are tied to a machine model, Asteroid Ethics, cited as AE-M with the result's number or
the proof's name. In it, robots' dialogues are uses of means, norms are assignments of who may use each
resource after each history, and a norm is refuted when it forbids what a counted dialogue presupposes. The
central results are proved in Lean for every history length and any number of robots, and the others are
checked exhaustively within stated bounds.

### 1.1 From body to argument

This subsection is motivation, not proof. It says why the model starts where it does.

A robot is built before it acts. Its body comes first, as means not yet used. Once switched on, it gains
control of the body by acting and seeing what works: control is attempted action that succeeds. Agency is
therefore control established by the agent's own acts, and arguing is one use of that control. In the
model, a robot argues with its own body (AE-M F1). An aggression undoes this order. It takes control of
what another's acts had established and, at the limit, returns the victim to a body without agency. That is
why the victim's dialogue counts even when force prevented it (AE-M #2, `actual_fails_every`).

Goods are the same in this respect. Control of an unclaimed good begins with one's own act of taking it
up, and lasts until one lets it go. The model's possession rule is the only rule that fits these
principles, and each one is needed (AE-M `title_unique`). They are not premises beside the test: that
title begins with control, homesteading, is what the test demands of a holder's dialogue, given that a
dialogue stands on what its robot holds; for goods arguing doesn't need, that is a premise of its own
(AE-M R10, R11, or R16 with F9). What is proved is that the test's verdict is the rule they fix. Any standard that passes the test and starts
afresh gives that rule's verdict (AE-M `characterise_title`).

Then a second robot arrives. Neither can justify taking what the other controls, and title moves only by
its holder's own release, whatever the other does (AE-M `title_moves_only_by_release`). So each is in a
deadlock that only the other's act can end. One move asks for that act without using the other's means: a
proposal. That is why argument is where conflicts over scarce means turn, and not because anyone is
obliged to argue.

---

## 2. Scope of Justification

A common misreading takes AE to require that every truth claim or solitary act be justified. Routine
assertions, private evaluations and acts that interfere with no one create no normative friction and need
no validation by others. Justification is needed only in **interpersonal conflict**: when an agent's act
interferes with another's body, excludes another from a scarce means, or imposes an enforceable rule.

Scarcity is essential, not incidental. Where a means can be copied without taking anything from its holder
(information, designs), one agent's use excludes no other's, and argument yields no right to exclude. In
the model, wherever two robots hold copies only "anyone may use it" meets both their dialogues. A rule
giving the first holder control of every copy (intellectual property) is refuted (AE-M #7,
`copies_force_anyone`, `ip_refuted`). The scope of AE is exactly the scope of rivalrous control.

Within a conflict, five ways of settling it are available:

1. **Unilateral coercion:** settling the conflict by force or a credible threat of it.
2. **Stalemate:** mutual deterrence, such as fortified positions or standing threats, which avoids active
   violence at an ongoing cost and with latent risk.
3. **Separation:** disengaging, with distance or a buffer zone between the sides, and leaving the contested
   means where it is.
4. **Consensual contest:** a fight both sides agreed to, as between boxers, whose outcome both accept in
   advance.
5. **Argumentation:** settling the conflict by an exchange of reasons, without physical interference.

These are not equally open to justification. Coercion, as a *permission*, is the subject of section 3.
Stalemate divides in two. A standing threat is a prepared strike, and so an aggression (section 6.3).
Passive defence that threatens no one, such as a wall around what one holds, uses only one's own means and
is not a threat. A counter-threat answers a threat while the threat stands. Kept up after the threat is
withdrawn, it becomes an aggression, unless an aggressor's exemption is read as lasting beyond its act. So
a mutual armed peace that never stands down is coercion on one reading and permitted on the other (AE-M
#39). Separation takes nothing from either side, but it settles nothing: whoever holds the contested means
keeps it, as in any dispute without an arbiter (AE-M #15). A consensual contest is no aggression, since
consented force is a delivery (AE-M #8); whether consent can give away the means to argue itself is a
convention (AE-M C3). So argumentation is not the only way that takes nothing. It is the only way to
*change* the status quo that takes from neither side anything its dialogue presupposes: an agreement
moves the contested means by delivery, where separation leaves it where it was. The same holds when the
sides disagree even on which convention applies. Force only where every reading permits it is just under
each, leaves the status quo in place, and only an agreement made before they deal changes it (AE-M #51).

---

## 3. The Silent Coercer

### 3.1 The concession, and why it is harmless

An aggressor who acts silently, using force while offering no reasons, commits no performative
contradiction, because it makes no claim. Considered alone, its act is a physical event without any claim
to legitimacy. The critic concludes that AE can't reach it.

The conclusion doesn't follow, for two reasons.

**First, any defence of the act is a proposal.** The moment anyone asserts that unprovoked coercion is
permissible, valid or exempt from justification, the assertion is a norm. It is tested like any other, and
the verdict doesn't depend on who asserts it: the aggressor afterwards, an observer, or a philosopher. The
model's standard is answerability: a dialogue binds every dialogue begun after it, including one that force
prevented. Under it, a norm letting another use a robot's body contradicts that robot's counted dialogue,
and only self-ownership and first possession survive (AE-M #1, `passes`, `self_ownership`).

**Second, and more strongly, the aggression doesn't need the aggressor's speech to be identified.** What
makes the silent act an aggression is nothing the aggressor said. It is the victim's presupposition. The
victim's dialogue counts even if the aggressor's force prevented it from ever being held. A standard that
counted only dialogues actually held would leave bodies open to whoever strikes first, and that standard
fails its own test (AE-M #2, `actual_fails_every`). So the silent act is the use of a means that a counted
dialogue reserves to another. Whether others may stop it is settled by the norms, which permit force
against the aggressor up to its act's degree, while it acts (section 5). The silent coercer is not refuted,
because coercers aren't the kind of thing that is refuted. Its act is *classified* and *answerable*, and
that is all a normative order needs.

The same answer covers the nihilist and the immoralist, who argue without assuming any right because
arguing is useful (Ashbach 2021). Their arguing commits them to nothing, and nothing here needs it to.
What is tested is what they propose. A proposal that some body may be used by another fails whoever makes
it, believer or not.

This is also why the paper starts from argument and not, as Gewirth (1979) does, from action. Action is harder
to avoid, but an agent can act and keep its principle to itself, or act on a bare threat and claim nothing. Two
of Gewirth's critics describe these agents, the private egoist and the amoralist (Kalin and Nielsen, in Regis
1984), and he has to show that acting already commits them to a claim on others. Nothing of the kind is needed here. To
propose a norm is to address it to others, so whoever proposes one has left both positions, and whoever proposes
none is the silent coercer: classified and answerable, not refuted.

Two older objections land on the same point. Frederick (2013) argues that the conclusion holds only if
someone is arguing, and only for those who take part. Both gaps are closed by counting the victim's
dialogue whether or not it was ever held: the verdict covers every point of every history, and every robot
that could argue (AE-M #1). Brennan (2013) argues that proposing presupposes only a liberty to speak, not a
claim that others must respect. A norm that grants only liberties over bodies leaves each body to anyone,
and it fails the test (AE-M #2). The claim is what survives among all norms, not what proposing
presupposes.

### 3.2 Third parties

A third party C who asserts that A may coerce B is also making a proposal. C's own body is not at stake,
so the self-application test doesn't refute the proposal through C's presupposition. Two other things
refute it:
- B's counted dialogue presupposes that no one else may use B's body.
- A norm that treats A and B differently in the same situation is discriminatory. Renaming the robots
  renames the verdict, so any rule that isn't impartial contradicts some robot's counted dialogue (AE-M
  #23, `discrimination_refuted`).

The impartial version, "anyone may coerce anyone", fails C's own test as well. An arbiter's ruling and a
majority's vote are refuted the same way when they claim to make title (AE-M #20). So is Young's (2015)
rival to full self-ownership, a controlling share that a coalition of others may override: wherever the
coalition acts, it gives a body to others, and it is refuted whatever the shares (AE-M #1).

A third party may also act through another without force, by deception. Unlike a threat, a lie uses none of
the deceived robot's means, so the deceived hand still answers for what it takes: aggression doesn't depend
on belief. The deceiver answers too only if an act done on a lie counts as its author's, a reading like
authorship, which the test leaves open (AE-M #50).

---

## 4. Symmetry Without Equality

It is sometimes conceded that a dominant party can decree a rule and enforce it without offering a reason,
and that AE's universalisability argument holds only between agents of equal power. The concession is
unnecessary. Universalisability concerns the norm's indifference to *who* is in a position, not the
agents' strength. Strength is a fact about a situation, and a rule that gives the stronger party the right
("might makes right") is a rule like any other. It is refuted with a concrete witness: a history in which
the stronger robot's use contradicts the weaker robot's counted dialogue (AE-M, the named rule "might makes
right" in `ae justify`). Inequality of power changes who *can* coerce, not what can be *justified*. A
dominant party that decrees without reasons is a silent coercer at scale (section 3). The moment its decree
claims validity, it is tested.

---

## 5. The `Justify-First → Respond` Strategy

Why should agents adopt non-coercive justification as their baseline when they face others whose
intentions are unknown?

An agent that opens with **`justify-first`**, offering reasons before acting in a conflict, accepts a real
exposure. It forgoes surprise and is open to a **`strike-first`** defector. A *conditional* posture,
`justify-first → respond → maybe-attack`, treats discourse as a prelude to violence if persuasion fails.
That makes it a truce, not an ethical constraint. The strategy that keeps AE's core is
`justify-first → respond`, and its terms can be stated exactly:

* **Opening (`justify-first`):** an agent settles a conflict by offering reasons, without interference.
* **Reciprocal move (`respond`):** the other answers with reasons, and both remain in a symmetric
  exchange.
* **Failure of discourse:** if no agreement is reached, neither side acquires a licence to initiate force.
  Disagreement is not a ground. Whoever holds a contested good keeps it, because a contest is a claim, and
  acting on a claim against the holder is a taking (AE-M #15). Nor does a failed proposal cost the
  proposer anything: an accusation that isn't proven is speech, and nothing is owed for the time spent
  answering it. Only one backed by a threat is force (AE-M #48, `bare_owes_nothing`, and under the liability reading
`bare_owes_nothing_liable`). Disengagement
  remains available.
* **Defection:** force is permitted only in response to an aggression, and it is bounded. The responder may
  use force **up to the aggression's degree, while the aggression lasts**. Among all readings of how much
  force an aggressor can't object to, this proportionate defence is the only one that both passes the
  self-application test and is enforceable, for any scale of force and any number of agents (AE-M
  `windowN`, `proportionate_onlyN`). Unlimited response (forfeiture, the aggressor made an outlaw) fails the
  test, and no response at all leaves aggression unstoppable (AE-M #44). Force after the act has ended is refuted under the reading that the
  exemption ends with the act (AE-M #24, `now_unique`, `estoppel_fails_now`).
* **Who responds:** while an aggression lasts, anyone may stop it. If only the victim could respond, an
  aggression against a victim that can't act would be unstoppable (AE-M #36, `victim_only_unenforceable`).
  But force adds up: several responders, each using the aggression's degree, together exceed it. So the
  response comes from one at a time, the victim first, otherwise another (AE-M `anyone_unbounded`,
  `one_responder`).

**Proposing is inviting.** The opening move is addressed to someone, and asks for an answer. An invitation
that blocks the answer it asks for undermines itself, so a claim stays open to criticism for as long as
it is asserted. The invitation also exposes the one who makes it: it puts the claim at stake, to be
withdrawn if the answer defeats it. That is conditional yielding, not submission. What the proposer yields
is its claim, never its body, since title over a body never passes (AE-M #8). Together these are the
model's premise of openness: a claim stays open to criticism until its proposer withdraws it, and the
proposer answers with the means it argued from (AE-M R13, shared with discourse ethics). Openness carries
real weight. With letting go (R5) it yields that dialogues don't lapse, and with that, property over time
(AE-M #33, `r4_unique`). Without it the test accepts every lapse rule, "only while arguing" among them.
The invitation reading doesn't derive openness, and the model keeps it a premise; it is the reason offered
here for accepting it: a proposer that denied it would be inviting an answer while refusing to hear one.

**Justifying is committing.** A second reason comes from what a justification is. A justification that
licenses an act, and leaves its author free to undo the act's result, is incomplete. It commits its author
to the state it justified, until the author changes its mind by its own act. It is tempting to say that a
justification stands until its conditions change. The model shows that this is too broad. If any change
ends the commitment, a pause in arguing ends it. If a change made by others ends it, another's taking the
good ends it, and that is possession as title. Both pass the test as it stands, and both fail openness
(AE-M #33, the lapse rules "any change" and "change by others" in `ae justify openness`). Only one reading
survives: the commitment stands until its author withdraws, by letting go. So the commitment reason,
stated exactly, is openness.

---

## 6. Pre-emption Under Uncertainty

### 6.1 The challenge

Under radical uncertainty no agent can be certain that another will never aggress. Every other agent
remains a latent threat, so purely instrumental reasoning can always present a pre-emptive strike as
prudent. If pre-emption could be justified, non-coercive norms would always yield to survival.

### 6.2 Three arguments that can't carry the conclusion

Three arguments are offered, and all are weaker than they look.

1. **The preservation of agency.** Violence impairs or destroys the faculties rational agency needs: in
   the target, and through retaliation in the initiator. A rule authorising it undermines the substrate of
   normative evaluation. But a *defensive* strike against an aggressor that is killing does the same, so
   the argument alone forbids defence as well as pre-emption. It also rests on an outcome, survival. A
   sceptic can deny that survival matters, or predict a world in which pre-emption preserves more agency
   than it destroys.
2. **Escalation under symmetry.** Positions are symmetric, so a principle authorising A to strike first
   authorises B too, and universal pre-emption brings mutual vulnerability and escalation. The symmetry is
   real, but "escalation" is an empirical prediction, not an a priori truth.
3. **Focal points.** The strongest strategic argument is Friedman's (1994), after Schelling (1960). Where
   no one enforces agreements, a division of goods holds because it is the one outcome both sides single
   out. Defending it is credible even at a cost above the good's value, and so is refusing a small
   tribute, since conceding any tribute gives up the only line with no natural limit beyond it. This
   argument, unlike the other two, does separate defence from aggression: defence restores the focal
   division, aggression moves away from it. But it separates them relative to whichever division is
   focal, and strategy can't say which one should be. Friedman draws the consequence himself: he takes
   the tax collector to be "morally equivalent to the thief", yet accepts the one and fights the other,
   because that is where the focal line runs. A levy that strategy stabilises is refuted by the
   self-application test (AE-M #27).

All three point in the right direction. None separates pre-emption from defence without appeal to
outcomes or to a division already accepted. The relation also runs the other way: a rule that is the only
one to survive the test, for every arguer, is a focal point that doesn't depend on a shared culture, which
is where Friedman expects focal points to fail.

### 6.3 The argument that does

The decisive argument concerns the norm, not its consequences. A rule permitting force against an agent
*that has done nothing* permits force against the rule's proposer at a point where the proposer has done
nothing. The proposer's own dialogue presupposes that no one else may use its body while it argues. So the
rule fails the self-application test for every proposer, on every history, whatever its effects. The test
draws exactly the line the agency argument couldn't:

* force against an aggressor up to its act's degree, while it acts, contradicts nothing the aggressor's
  dialogue may presuppose, because the aggressor is already using another's means;
* force against one that merely has the *capacity* to strike contradicts the dialogue of one that has done
  nothing (AE-M, the rule "strike whoever could strike" in `ae justify force`).

**Uncertainty is answered by proof, not by certainty.** Pre-emption looks prudent only when the choice
seems to lie between certainty and nothing. There is a middle case. An agent that *prepares* a strike, by
arming, aiming or threatening, is already using force against its target: a threat is a prepared strike,
an aggression between restraint and a strike. It may be met with a counter-threat, or with anything less,
never with a pre-emptive strike. A rule permitting the strike is refuted, and a rule permitting nothing
until the blow falls is unenforceable (AE-M #6, `threat_answer`).

In practice, the threatened party asks the armed one to stand down, and restrains it if it refuses. Force
is used only on proof: a unit is removed or disabled only if it is proven an aggressor, is armed and
refuses to stand down, or owes what it took (AE-M, justice property E1). An honest unit that complies is
never stopped, and one that made a mistake repays it and is never surcharged (E5).

What counts as proof is itself measured. Where acts are seen only by their parties, trusting one testimony
lets a liar stop an innocent and starts cascades. Two testimonies never do against a single liar, and in
every world checked they fail least, or tie. Against colluders the number must exceed theirs:
two colluding aggressors defeat "two testimonies", and three testimonies, or one's own sight, never stop
an innocent (AE-M #49). It is proved: a false accusation backed by fewer distinct colluders than the rule
needs is never proven, whatever else is excluded (`colluders_short`). A finding whose support fails can be revised, which undoes almost every mistaken
stop and frees no aggressor (AE-M #45, `never_undone`).

### 6.4 What the consequences add

Freed from carrying the argument, the agency and escalation arguments become checkable claims about
prudence. The model can run both orders: a society whose functional robots strike every unproven unit
first, and one that uses force only on proof. Pre-emption violates E1, which is the a priori verdict.
Whether it also costs survival is a separate question, which the model measures (AE-M, `ae variation
world`, the "strike first" world). In it, every functional robot in the first round strikes some unit that
nothing has proven an aggressor. Two functional robots and one dysfunctional one are checked over three
rounds, across every scenario. Every scenario fails, and in all but 0.01% no functional robot is left:
robots that can't tell an honest unit from a hostile one strike each other as often as the hostile one.
With three functional robots every scenario still fails, and 41% leave none.
The order that uses force only on proof fails in none. Striking down units *seen arming*, instead of
asking them to stand down, costs nothing where nobody errs. With one honest mistake that looks like arming,
it fails in 12.69% of scenarios, killing an honest robot. The demand to stand down fails in none. The agency argument's prediction holds in the model.
Still, the thesis doesn't depend on it: it is corroboration, not proof.

---

## 7. What Is Not Shown

* **No obligation to argue.** Nothing here makes anyone argue. The result binds norms, not agents.
* **Fit.** Whether the model's dialogues are argumentation is a judgment about the model. The model can
  only show that its conclusions don't depend on the details a critic targets.
* **Conventions remain.** Whether an aggressor's exemption ends with its act or lasts (so that force after it,
  estoppel, is consistent), and who may use late force after the act (the victim only, or anyone): both readings
  of each pass the test. Kinsella's own arguments for the lasting reading (1992, 1996) don't select it: a
  changed mind admits the act was wrong, not that force after it is permitted; a norm's sanction can be
  defence and restitution; and the exemption ends with the act, not at a moment (AE-M literature KE4–KE6).
  What would select it is the premise that an act states its author's view and binds the author later,
  and only if that claim, unlike an argument, never lapses: lapsing when its author lets go of what the
  act used, it gives the exemption while it acts (AE-M `ae justify force`). Dominiak, Wysocki and Wójtowicz (2023) argue from estoppel that anyone may use force against an aggressor after its act; the
  model agrees while the act lasts, on other grounds, and leaves the scope after it open. A third duration, until the
  aggressor settles (its victims made whole, or pardoning it) and covering restraint only, permits holding
  it meanwhile and nothing more (AE-M #52). An a priori model must still choose among the three. If the
  wider reading makes the answer owed to the victim, every choice leaves a wrong under some reading until
  the aggressor pays or is pardoned (AE-M `owed_dilemma`). Placing it on the aggressor, whose guilt every
  reading accepts, is a stated premise, not a theorem (AE-M R15, #53). The necessity claimed here covers excluding unprovoked force and bounding the
  response, not these.
* **The cost of stalemate.** Which acts of deterrence are aggressions is settled (section 2). Its cost
  makes no reading inconsistent, since the lasting exemption permits an armed peace without requiring one.
  If proportion is read as a bound over time, so that the force an aggressor meets, summed, is at most what
  it used, a standing licence fails and proportionate defence is again unique. That reading is a further
  premise, which the test doesn't force (AE-M #39, `sum_unique`).
* **The margin of strength.** Defence by all, which the test permits, is what keeps an aggressor that grows
  by taking from dominating. In the engine such an aggressor is stopped, when everyone answers at once,
  exactly when it starts no more than two below their joint strength, and each round of delay costs two more
  (AE-M #46, proved for any strengths and delay; in the engine, the cut falls at joint strength minus two
  when the answer comes at once and minus four when it comes a round late, `strongEnough_iff`). Against
two aggressors it falls by one defender more, since the second can disable one while the first is
answered. Two
  aggressors that strike every defender in the same round leave no one to answer, whatever the rule of
  proof (AE-M #49). So a stalemate is stable only while the defenders outweigh the aggressor by more than it
  can take before they answer. No argument secures that margin. It is a fact about a society, not a norm.
* **One holder at a time.** The model assumes each agent argues with its own body and each resource has
  one holder at a time. Conjoined twins who share one heart from the same moment (Wollen 2022) break both
  assumptions. The model checks a nearby case, a good two robots with separate bodies hold at once: no
  rule giving either exclusive control passes the test, whatever settles the tie, and joint use passes
  (AE-M #59). For a heart that is part of both bodies the model gives a split verdict (AE-M #60). If each
  twin presupposes the heart is its alone, no rule passes and any tie rule is a convention. If each
  presupposes only that it may use it, the twin who would stop it is refuted. The model's own criterion,
  the one that decides copies, picks the second: twins who argue while sharing the heart show that their
  arguing never needed it exclusively (AE-M `joint_arguing_rules_out_exclusive`).
* **Fault.** Honest mistakes are repaid and never surcharged. A burden imposed on another must be accepted,
  if an act that leaves another unable to argue uses its body. Whether a holder answers for a hazard it
  didn't contain is a convention (AE-M #40).

---

## 8. Conclusion

The metaethical critique is right that argumentation ethics establishes no obligation to argue, and wrong
that this leaves coercion untouched:

- AE tests norms, and every norm permitting unprovoked coercion fails the test, whoever asserts it.
- The silent coercer's act counts as aggression because of its victim's presupposition, which counts even
  when force prevented the victim from arguing.
- Within conflicts over scarce means, `justify-first → respond` is the strategy that respects this. Its
  response is bounded to the aggression's degree while the aggression lasts, comes from one responder at a
  time, and is never triggered by mere capacity: a threat may be answered with a threat, a capacity with
  nothing.
- Pre-emption is excluded by the self-application test, not by its consequences. Uncertainty is met by
  proof and by the demand to stand down.

Arguments from the preservation of agency, from escalation and from focal points corroborate this but
can't carry it. What remains open is stated, along with what it would take to settle it.

---

## References

* Apel, K.-O. (1973). *Transformation der Philosophie*. Suhrkamp.
* Ashbach, J. (2021). "Limited Self-Ownership: The Failure of Argumentation Ethics." *Journal of
  Libertarian Studies* 25(1): 272–98.
* Brennan, J. (2013). "Hoppe's Argumentation Ethics Argument Refuted in Under 60 Seconds." *Bleeding Heart
  Libertarians*, 12 December.
* Dominiak, Ł. (2023). "Argumentation Ethics, Self-Ownership, and Hohfeldian Analysis of Rights." *Journal
  of Libertarian Studies* 27(1): 19–37.
* Dominiak, Ł., Wysocki, I., and Wójtowicz, S. (2023). "Dialogical Estoppel, Erga Omnes Rights, and the
  Libertarian Theory of Punishment and Self-Defense." *Journal of Libertarian Studies* 27(1): 38–61.
* Frederick, D. (2013). "Hoppe's Derivation of Self-Ownership from Argumentation: Analysis and Critique."
  *Reason Papers* 35(1): 92–106.
* Friedman, D. D. (1994). "A Positive Account of Property Rights." *Social Philosophy & Policy* 11(2): 1–16.
* Gewirth, A. (1979). "The Basis and Content of Human Rights." *Georgia Law Review* 13: 1143–70.
* Habermas, J. (1983). *Moralbewußtsein und kommunikatives Handeln*. Suhrkamp.
* Hoppe, H.-H. (1988). "The Ultimate Justification of the Private Property Ethic." *Liberty* 2 (September 1988).
* Hoppe, H.-H. (1989). *A Theory of Socialism and Capitalism*. Kluwer.
* Kinsella, N. S. (1992). "Estoppel: A New Justification for Individual Rights." *Reason Papers* 17: 61–74.
* Kinsella, N. S. (1996). "Punishment and Proportionality: The Estoppel Approach." *Journal of
  Libertarian Studies* 12(1): 51–73.
* Murphy, R. P., and Callahan, G. (2006). "Hans-Hermann Hoppe's Argumentation Ethic: A Critique." *Journal
  of Libertarian Studies* 20(2): 53–64.
* Regis, E., Jr. (ed.) (1984). *Gewirth's Ethical Rationalism: Critical Essays with a Reply by Alan Gewirth*.
  University of Chicago Press.
* Rothbard, M. N. (1982). *The Ethics of Liberty*. Humanities Press.
* Schelling, T. C. (1960). *The Strategy of Conflict*. Harvard University Press.
* Stayton, L. (2025). "Universalizability and Inescapability: Argumentation Ethic's Fatal Double Bind."
  PhilArchive, STAUAI-2.
* Wollen, A. (2022). "Libertarianism and Conjoined Twins." *Philosophia* 50: 2183–92.
* Young, A. T. (2015). "Argumentation Ethics and the Question of Self-Ownership." *Journal of Private
  Enterprise* 30(3): 79–88.
* Asteroid Ethics (AE-M): github.com/e2/asteroid-ethics. Results are cited by their number in
  `docs/premises.md`, or by the name of the Lean theorem in `lean/Justify.lean`.
