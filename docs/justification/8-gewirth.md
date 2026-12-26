<!-- Part of the justification model: ../justification.md is the index. -->

## 8. Gewirth and dialectical necessity

Gewirth (1978) argues from action, not from argument. Every agent acts for purposes it regards as good, so
from its own standpoint it must regard its freedom and well-being, the generic features of agency, as
necessary goods. So it must claim rights to them. The sufficient reason for its claim is that it is a
prospective purposive agent, so it must grant the same rights to every such agent: the Principle of Generic
Consistency (PGC). Beyleveld (1991) defends the argument against its objections, and calls its method
*dialectically necessary*: each step is what an agent must accept from within its own standpoint, not an
assertion about the world. (The steps below are checked against Beyleveld's chs. 2 and 3, literature
BE1–BE13, and against Gewirth's article of 1979, GE1–GE8, and his replies to critics of 1984, RG1–RG15; *Reason and Morality*, RM1–RM26, is read in full for the derivation, chs. 2 and 3.)

**The derivation, and where it can be refused.** In his own text (1978: 48–135) it goes: *(1)* I act for a purpose, so it seems good to me. *(2)* So my freedom and well-being, without which I can't act, are necessary goods to me. *(3)* So others ought at least not to interfere,
and I have a right to that. *(4)* My reason for it is that I am an agent, so every agent has the right. *(5)* So I ought to respect it in others. Steps 1 and 2 report what an agent wants, and step 4 is only that a sufficient reason suffices for everybody it fits. Whether it is all proved
hangs on step 3. He has three arguments for it:
- *To deny the right is to accept interference* (80, RM18). But whoever says that no "ought" binds others hasn't said that it is content to be hindered. It may resist with all it has.
- *Whoever ought to act ought to be free to* (91–95, RM2). Kept to one criterion that follows, and he keeps it to one: it "would be conducive to my prudential purposes" that others hold back (94). So it would for a bank robber (92). It tells others nothing they have a reason to heed (RM21).
- *A demand without a reason is a gunman's* (104, RM22). True, and an amoralist can answer that it makes just such demands.

So the step from *I need it* to *it is due to me* is where the norm enters. He says himself that the principle can't be "completely severed" from what an agent must accept (158, RM8). **The model has nothing better for an agent that claims nothing.** It starts one step later, from somebody that already claims a rule to be right.
Whoever does has made the claim that step 3 has to win from the amoralist, and whoever doesn't has denied nothing (#265). That is a smaller result than his, on firmer ground. *Goods:* his argument reaches only what every act needs, and he says that nobody has to claim a motorcycle (82). So it gives no title to any one thing, and first use can't be got from it.

**A machine-checked Gewirth.** Fuenmayor and Benzmüller (2018) formalise the argument in Isabelle/HOL. They
use a dyadic deontic logic (Carmo and Jones), with Kaplan's contexts standing for an agent's standpoint, so
that dialectical necessity becomes truth in every context (indexical validity). Their proof follows
Beyleveld's steps:
1. I act for a purpose.
2. It is good for me.
3. Freedom and well-being (FWB) are needed for any purpose.
4. So they are necessary goods for me.
5. So I have a claim right to them.
13. So every agent has.

Between 5 and 13 stand two steps the list leaves out: that being an agent *suffices* for my claim, and that
what suffices for me suffices for anyone, reasoned inside my own standpoint (BE6, BE7). Beyleveld holds that
the argument can fail only at one of five inferences (1991, pp. 60–61), and each has a place here:

| Beyleveld's inference | In the model |
|---|---|
| from the need to an "ought" for myself | the bridge (§9) |
| being an agent suffices for the claim | every robot that argues has a counted dialogue (R1) |
| what suffices for me suffices for anyone | renaming (#23), and one verdict for all |
| ought implies can: others ought not to prevent it | the prevention reading (R1) |
| a strict "ought" on others is my claim right | the form of the verdict: no robot but x |

What he calls perhaps the most important issue, whether a criterion's prescriptions hold for anyone or only for
those who accept it (pp. 393–395), is the bridge's publicity. He argues for it; here it is a premise.

The formal proof goes through only with premises they had to add, and each has a counterpart in the model:
- *Necessary goods ground an instrumental "ought"* (their `explicationGoodness3`, which they call the
  weakest premise they could find). This is the prudential-to-deontic step, so it is the model's bridge
  (§9), and it is where both arguments meet the is–ought objection.
- *Ought implies ought-to-can* (`OIOAC`), in Gewirth's words: if I ought to do X, I ought "not to be
  prevented from doing X". This is the model's prevention reading. R1 counts a dialogue that force
  prevented, and such a dialogue presupposes that no one may prevent it. What they postulate, the model
  takes as a reading, and the test selects answerability, the standard that contains it: among seven
  (#2), and for goods among all standards, given the test as formalised (#32, §5).
- *Being an agent is essential* (`essentialPPA`): one is an agent even when not acting. Without it a right
  would last only while one acts, which is Murphy and Callahan's objection (MC2) in Gewirth's setting. The
  model derives the same persistence: the standard counting only dialogues in progress fails its own test
  (`actual_fails_every`), and openness gives R4 (#33).
- *A claim right is an obligation on everyone not to interfere* (`RightTo`), addressed to no one in
  particular ("other-directed"). That is the form of the model's verdict, "no robot but x may use x's
  body", and why anyone may stop an aggression (#36).

Their first theorem (`PGC_weak`) says that from each agent's own standpoint, that agent has the right. The
step Chitty disputes is that each agent must grant the right to *others* from its own standpoint. A
stronger theorem added in 2019 (`PGC_strong`) proves it: from every standpoint, every agent has the right. It
goes through because the a priori premises hold of every individual, not only of the speaker. So the step
Gewirth calls purely logical rests on how widely its premises are quantified. The model is in the same
position, and says so. A proposer's norm is tested against every robot's counted dialogue, its victim's
included, and renaming the robots renames the verdict (#23). In both, regard for others is a universally
quantified premise in plain view: there the explications, here the body argument, under which every
robot's dialogue counts, the one force prevented included. That argument is `self_ownership`, and the
counterfactual dialogue in it is part of its definitions, not the R1 that #32 derives for goods (premises.md
R1). Lean `regard_for_others` is a corollary of `self_ownership`: whoever proposes a norm, a norm that gives
another robot's body to the proposer contradicts that robot's counted dialogue at every point of its life.
The proposer's standpoint doesn't enter.

**The self-application test is a dialectically necessary method.** It asks what a proposer must be
guaranteed from its own standpoint, given what its proposing presupposes (§4). It doesn't ask what is true
of the world. So the model makes Beyleveld's method exact for one kind of act. Impartiality needs no
premise beyond agreeing with the counted dialogues (renaming, #23), and regard for others comes from the
body argument, as above.

**From argument to action changes nothing formal.** The model's dialogue is a use of means by a robot for a
purpose; nothing in it depends on the content of speech. Read "dialogue" as "purposive action" and the
results about which dialogues count stand: self-ownership, the rivals' failure, the closed form and the
characterisation. Results that use more than counting don't carry over unchanged: reliance and the goods
an act needs, fiduciary far goods (F8 with R10), and the force clocks, which turn on degrees of force and
how long an exemption lasts. That narrows the "why argue at all?" gap: any agent that acts uses means, as any arguer does.
It doesn't close it. Gewirth still needs the step from "I need my freedom" to "I must claim a right to it",
and the model has the same step in the test itself: a proposer must be guaranteed what proposing
presupposes. That shared step is where both arguments meet the is–ought objection: it is the bridge, that a justified
rule passes the test (§9 below; paper.md §9), which stays a premise.

**What arguing adds.** Two of Gewirth's critics describe agents his argument has trouble reaching. Kalin's
egoist keeps its principle to itself: believing it advocates nothing to anyone (1984, pp. 131–141). Nielsen's
amoralist makes no claim at all, only a threat (pp. 68–70). Gewirth has to show that acting already commits
them to an "ought" addressed to others. Gewirth himself says that a debate about rights would
be only "attempts at propagandistic manipulation" unless claims of right implied that reasons support them (1979,
p. 1147). An argument about norms needn't show that of its parties: to propose a
norm is to address it to others, so a proposer has left both positions. The cost is scope. The test refutes
what is proposed and says nothing to one that proposes nothing, though the norms that pass still judge what it
does. So starting from argument gives publicity of *address* for free. It doesn't give the bridge's publicity,
that a justification holds for anyone, which stays a premise (literature RG6–RG8).

**Where they part: positive rights.** The formalised core gives only a negative claim right: others must
not interfere with one's freedom and well-being. There the two arguments agree. Gewirth and Beyleveld hold
that the same argument gives positive rights too, beside the negative ones and not derived from them: I ought
to *have* my freedom and well-being, so others ought to help when I can't secure them unaided and they can help
at no comparable cost (Beyleveld 1991, pp. 334–336, 348). In Gewirth's words the argument is "parallel to, and
not derived from" the one for negative rights (1984, p. 229). Calling the omission a cause of harm applies the
principle; it isn't the ground.

In the model either route comes to the same thing: a needy robot's dialogue counts and presupposes that it
may use some unit. Whether that can be met depends on what the holder's counted dialogues stand on (#26, Lean
`omission_iff_room`): the two conflict exactly when the holder's stand, together, on every unit.
- *The last unit.* They always conflict (`last_unit_no_room`), so the holder isn't guaranteed what it stands
  on and the test fails, whatever settles which simultaneous dialogues count (`omission_dilemma`). The only
  escape is a rule under which need yields to possession, and then the duty adds nothing
  (`guaranteed_excludes`). Here Gewirth needn't disagree: giving up the last unit is a comparable cost.
- *A surplus.* They conflict only if the holder's dialogues presuppose each particular unit it holds: by
  uniformity (R11) or duress (R10), or because the holder could argue from any one of them and each such
  dialogue counts with its own unit named, the one it uses (R16) (the reading "what it needs" of `ae justify necessity`). Then "at
  no comparable cost" doesn't help, and the duty is refuted. But need alone doesn't name a unit where units
  are substitutes (#4). If a dialogue presupposes only that *some* unit stays its robot's, there is room, and
  at such a point the two dialogues don't refute the duty. This is the case Gewirth has in mind: others can
  provide "out of their surplus while still preserving the bulk of their property" (1984, p. 242).

**A surplus over whole histories.** Take the second case on Gewirth's terms: a dialogue presupposes that
*some* unit its robot stands on stays its own, and a robot in need has a claim to some unit (Lean at any
length; `ae justify surplus`, two and three robots). What counts then has a short statement, the *rule of
claims*: holding units gives a robot a claim to some one of them, if every claim can still be met beside it,
now and whatever is let go later; a claim ends as its robot lets go. It picks
the same dialogues as asking of every later point whether they can be met (`claims_count`). Three things follow:
- *The duty stands, if there is enough.* The claims of all robots can be met after every history exactly when
  there are at least as many units as robots (`some_unit_iff`), if dialogues begun at once that can't all be
  met don't count. "Met" is access: a robot in need may use some unit, and one unit open to anyone can serve several;
  it doesn't say that each has a unit to consume. The verdict is chosen after each history, so it needs no knowledge of what follows. Every surviving norm then gives a robot in need the use of a unit when another holds them
  all. With fewer units the duty fails as it does for the last unit.
- *The robot in need picks the unit.* Singer asks Gewirth who has the duty when several could rescue (1984, p.
  36). The test doesn't answer by choosing a holder and a unit: the claims say that there must be a way to
  meet them all, not which. Institutions, which Gewirth expects to run the duty (1979, p. 1155), can't settle
  it for good by naming the unit in advance.
- *No title lasts.* That is why every rule that fixes the unit fails. A rule must call some unit the holder's.
  The robot in need may take that very one. The holder's dialogue then stands on the other, the robot in need
  must have the use of something, and so the rule has to move the first unit, though its owner let nothing go
  (`no_lasting_title`). No function from histories to verdicts avoids this (Lean for two units; checked for
  two robots with two and three). Persistence until release, which openness gives (#33), is lost for
  whichever unit the rule names, so the loss isn't confined to a surplus.

Without the claim from need, with prevention read as by force only, the result depends on when a dialogue that
stands on several units ends:
- *When one of them is let go*, a robot that takes the holder's second unit and stands on it alone gets it
  (`taker_has_surplus`), no title lasts, and two takers at once can't both count beside the holder
  (`two_takers`).
- *When all of them are let go*, a claim may shrink to any one of its units, so two robots' claims can both
  count only if they share no unit (`release_proof_iff`). Then no taker gets title, and title can last
  (`clean_title`). The rule that passes is nearly possession: a robot that holds another's unit gets no title
  to the others it holds with it. The holder isn't guaranteed its second unit, since a norm that lets others
  use it survives too, but nobody else can come to own it.

So the question between Gewirth and the model is whether a dialogue presupposes each thing it stands on (by
use, R16; or R11; or R10 for duress), or only some of what would serve. The second makes room for the duty.
Its price isn't the surplus: it is lasting title to units that are substitutes, and standing room where other
room is free (`need_protects_iff`). Gewirth wants to keep "the bulk of their property" for the givers.
He needs a ground for property besides need for that. *Reason and Morality* gives one: property results from productive work
and makes more of it possible, and it is limited by others' well-being (1978, p. 241). That ground serves agency, so it yields to need by
design, down to stealing to keep from starving (p. 240). His position is therefore consistent. In the model's terms what it gives up
is title that lasts against need, and what he says of property suggests he would accept that; he doesn't discuss it in these terms. He reads by need from the start, since an agent that denied having rights to
other than the necessary goods would not contradict itself (p. 88).

He also sees the bridge. If the argument needs "what logically must be accepted by every agent is right", it rests
on a normative premise, as an advertiser's having to call its products good doesn't make them good (pp. 154–155). He answers that
"right" here means only what reasoning itself requires (p. 156). The model counts the step as a premise (§9).

Pilon (1979) builds libertarian rights on Gewirth's own argument, and is the nearest neighbour to the model
among Gewirth's readers. He rejects welfare rights as inconsistent with the right to be left alone (pp. 147–148). For
a duty to act with one's body the model agrees. For a duty to give a good, his argument takes the
holding as already wholly the holder's, and he assumes first possession rather than deriving it (pp. 162–163);
the model derives it (#2, #32), and finds that for a surplus this rests on R16, R11 or R10 (literature
PI1–PI16).

So the model takes Hoppe's side on positive rights, but for a surplus it does so on a premise a Gewirthian
can reject, at the price just given. Beyleveld grounds a right in the need for the means of agency, not in having them (pp. 341–342); the
model protects the units held, needed or not. The other difference is what a right has to be. Gewirth's are prima
facie, and yield to what is more needed for agency (p. 54); the model's test asks for a guarantee.

**Precaution about agency.** Beyleveld and Pattinson argue that a being that may be an agent should be
treated with a protection proportional to the chance that it is one. The model's drones are the case: a
robot that isn't yet autonomous is protected by custody (F7, R8). Under risk, custody permits exactly the
risk operation needs (`risk_necessary`). Both are precautionary in structure, though the model grounds them
in possibility and prevention, not probability of agency. Gewirth himself grades the rights of beings that only
approach agency by how far they have its abilities; Hill objects that being an agent has no degrees, or the
abler would have more rights (1984, pp. 181–191, 225–227). The model is on Hill's side here: a dialogue counts or it
doesn't. Grading protection by the probability that a
being is a robot that argues is not modelled.

**Scrutiny that carries over.** The standard objections to Gewirth bear on the model where it shares his
steps:
- from "I need X" to "others ought not interfere with X", the prudential-to-moral step: here, the test as a
  premise (kind E);
- whether the generic features are what every agent must value: here, whether every proposer relies on
  its body and the means it argues from, F1 and F3, facts of the model;
- whether a conflict of claims can be settled from one agent's standpoint: here the model's answer is that
  it can't: the dialogues of others begun at the same moment count as well. Beyleveld's is that such rights
  are prima facie.
