<!-- Part of the justification model: ../justification.md is the index. -->

## 4. The self-application test (`ae justify reflexive`)

A standard is itself proposed in a dialogue. It passes if, whenever either robot proposes it, in any
round after any history, its survivors guarantee the proposer its body, and the good if it holds it,
against everything begun later, until it lets go. With defence, the body needn't be guaranteed where
the proposer aggresses.

| Standard | Plain | With defence |
|---|---|---|
| answerability | passes | passes |
| `later`, `neither` | fails: proposed at `[AAA]`, a later taker (`[AAA AAB]`) overrides or neutralises the proposer's dialogue; Rust reports it at A's body, which the lost dialogue also covered | fails |
| `all` | fails: nothing survives, so nothing can be proposed | fails |
| `authority` | fails: B's body when B proposes, at `[ABB]` | fails |
| `actual` | fails: the proposer's body at `[AA_]` | fails |
| `shared` | fails: "anyone" may use the proposer's body | fails |

Only answerability passes. It passes with defence as well, so the test alone doesn't decide defence;
enforceability does (below).

**Testing `reliance`** (`ae justify reliance`). A critic who rejects `reliance` proposes its standard in a
dialogue like anyone. If the good is *room*, a robot argues only while it holds it, so the proposer argues
from the room it holds. If the good is *far*, arguing doesn't need it.

| Good | With `reliance` | Without `reliance` |
|---|---|---|
| room | passes | fails: A holds the room and proposes; a surviving norm gives it to B or anyone |
| sustenance (needed in the round before arguing; relied on from then) | passes | fails: A, sustained by it, proposes; it goes to B or anyone |
| far | passes | passes |
| far, under duress | passes | fails: A holds the good, B doesn't, A answers; it goes to B or anyone |
| far, argued from | passes | fails: A holds the good and argues from it; it goes to B or anyone |

The same holds with defence. So `reliance` is forced for every good arguing needs, now or to go on: a standard that
leaves the room unprotected lets its own proposer be evicted mid-argument. For far goods both pass, and
`reliance` stays a premise. In Lean: `no_reliance_fails` and `reliance_ok`.

**Far goods and the argument from latecomers.** Hoppe argues that if latecomers' claims counted, no one
could act at all. In the model that force is already captured: whoever rejects first use for the goods
arguing needs (room, sustenance) is refuted. It reaches far goods only through a further premise,
*uniformity*: one rule covers every good, since a history records who controls what, not which goods a
dialogue needs. Then the rule must survive where `reliance` is forced, so it is AE's:

| Rule for far goods | Verdict (3 rounds) |
|---|---|
| a rule of their own | undecided at every use (1,256 of 1,256) |
| one rule for every good (uniformity) | AE's verdict, and only it, everywhere (also with gifts) |

**Far goods by use.** Uniformity can be had from something smaller. Ask what a dialogue presupposes: the means
it uses, or only that something that would serve is left (R16)? The two agree where arguing needs the very
thing, such as one's body. They part over room. A robot argues from the room it holds, but another room would
usually do as well. By need, a rule that evicts it passes wherever another room is free: a means is protected
exactly when nothing else would serve (Lean `need_protects_iff`). By use the room is protected, and so is
every other held means a dialogue could be held from, needed or not (`use_protects_iff`). So whoever grants a
robot the room it argues in, with other rooms free, already reads by use, and "arguing doesn't need it" is no
longer a reason to leave a good out.

What remains is a fact: which goods can serve in arguing (F9). A robot can stand on a field, run on a fuel
cell, write on a hull plate, show a drill or speak through a relay. For each good that can serve, the
dialogues its holder could begin from it count (R1), and the verdict is possession, at every length and with
no premise of uniformity (`argued_from`; `ae justify reliance`, "far, argued from"). About a good that can't
serve, no dialogue says anything (`not_argued_from`). So R11 follows from R16 and F9 for the goods F9 covers,
and is a premise of its own only for the rest.

**Why use and not need.** Because of "every", if proposals are counted as acts (R17, below). Publicity, a normative premise of the bridge (§9), says that a
justified rule permits every proposal of it. A proposal made from one room uses that room, one made from another
uses the other, and both are proposals. So publicity asks that each held means a robot could argue from be left to
it, which is the reading by use and nothing more (Lean `publicity_by_use`). The reading by need weakens "every" to
"some": each robot must be permitted some proposal, from somewhere (`some_proposal_by_need`). Then the rule chooses
where each may argue. A rule that takes everything from everyone and leaves each a cell to argue in passes
(`cell_passes_by_need`). So does one that moves each robot on every round, so that it always has somewhere to
argue and never finishes an argument longer than a round (`moved_on`). Those aren't rules that permit their own
criticism; they permit it where it does no harm to them. So R16 follows from publicity, given how proposals are counted.

**Why acts and not contents (R17).** Told apart by content alone, "every proposal" is met when each content can be put
from somewhere, and need returns, cell included. The two counts agree for every rule exactly when no two acts count as
one proposal (Lean `count_agree_iff`, for acts that each use something of their own), so this is a choice, and publicity doesn't make it. Three things speak for acts:
- *The contradiction is with the act.* A performative contradiction is "between the propositional content of a claim and the very
  act of raising it" (Slenzok 2026, p. 143, after Apel; so too Dominiak, DO3). Where each act uses something of its own, count any more coarsely and some rule passes that
  an act of proposing it breaks (`coarse_self_violation`). That rule and that act are the case the test was made to catch.
- *The model's premises already count so.* R1 counts the dialogues a robot could begin, and R3 refutes a norm that forbids what *a*
  counted dialogue presupposes. To count by content is to rewrite R3 as "what every way of holding the dialogue presupposes".
- *Rules judge acts.* A rule here says who may use what after a history. A content uses nothing until someone puts it,
  somewhere; so what a rule permits or forbids is always an act.

Equal standing by itself asks only that each robot have some act of arguing (`not_acts`, #161). The first is an argument for whoever grounds the test in performative contradiction, as Hoppe, Apel and Slenzok do. Someone who takes
publicity from elsewhere, as a demand that a rule can be known and discussed, isn't bound by it.

*The cost.* Counted by acts, a rule that only limits when or where a holder may argue from what it holds is refuted: an hour of
silence for all, though everything can be said in the next (`quiet_hours`). Many such limits rest on someone's title: the
library's owner may ask for silence in it, and noise may be a burden on the neighbours (#40). One that rests on nobody's
title is refuted, and a critic who finds it plainly justified has a reason to reject R17.

*What doesn't turn on it.* Every act of arguing uses its robot's body, and what every act uses is protected under either count
(`common_protected`). So self-ownership stands without R17. Room does too where there is no other; far goods, and
room where other room is free, don't. Nor does R17 say which acts count. Arguing from a thing one has seized is an act
as well, and the rules that pass forbid it; it doesn't count because an earlier dialogue binds it (R1, R2).

A critic can reject R16, or R17 under it, at that price, or say that a robot rarely argues from its far goods. The second
doesn't help: the counted dialogues are those it could begin, for goods as for bodies. A critic can also say
that R16 should ask what arguing as such requires, not what one dialogue uses. That is the reading by need,
and it gives up standing room too.

**Far goods and duress.** Another route to far goods needs no uniformity. A threat to a good can decide
an argument: someone told their house will burn unless they agree doesn't argue freely, though arguing
doesn't need the house. So a dialogue presupposes not only the goods it argues from but every good whose
threat would decide its answer: a robot answers freely only while no one holds its good hostage. Under
that reading (`duress` in `ae justify reliance`), `reliance` is forced for a far good as it is for room
(Lean: `no_reliance_fails_duress`). For humans which goods a threat would reach is a matter of what each
cares about. For a fiduciary robot it isn't: it answers to its owner for every good it holds for the
owner, so a threat to any of them reaches its answer, and it may not accept the proposals of a robot that
holds one of them hostage. Fiduciary duty turns duress from a psychological fact into an institutional
one, and with it `reliance` covers every good a fiduciary holds. Where nothing is held for anyone, far
goods rest on R16 (publicity with R17) and F9, or on uniformity.

In Lean, given that premise (F8 with R10: the test demands every good a fiduciary holds), this holds at
every length: `duress_forces_reliance` proves that where the test demands the held good, the standard
without `reliance` fails on every history in which the proposer holds it at a point, and with it answerability passes
(`passes`) and the good's verdict is first use and delivery (`verdict`). So in an economy where every
robot holds what it holds for a principal (an owner, a firm, investors who sent it), possession of far
goods follows without uniformity (`ae justify reliance`: "every robot a fiduciary, no uniformity: AE's
verdict, and only it, everywhere"). The premise left is a fact about that economy: that every good is held
for someone. A robot that is its own principal fits it only if answering to itself for its goods counts
as a duty, which is where the human case was.

No test refutes a rule that names goods by their role in arguing, so uniformity is a premise: Hoppe's
universalisability, applied to goods. Possession in far goods has a price: uniformity, duress, or use (R16, which rests on R17) with F9.
Without any of them it is a convention. With copyable goods, uniformity gives the copyable verdict (open between the holder and
"anyone", §3).

**Degrees of force** (`ae justify force`, `rust/src/force.rs`). Each round each robot does nothing to the
other's body, restrains it, or strikes it. An act is an aggression if it uses more force than was
permitted against the other then. The readings differ in what an aggressor can't object to in the next
round: nothing (plain), anything (forfeiture), or force up to its own act's degree (proportionate defence: objecting
to that would contradict its own conduct). The test with degrees asks that the proposer be protected
against any force beyond the degree of its own aggression.

| Reading | Test | Defence | Community failing (h=3) | Surviving rules |
|---|---|---|---|---|
| plain | passes | forbidden | 41.55% | no defence |
| forfeiture | fails: B only restrains (`[-r]`), and a strike against B is permitted | permitted | 0 | no defence, proportionate, excessive |
| proportionate defence | passes | permitted, up to the aggression's degree | 0 | no defence, proportionate |

Late force for good (the aggressor's body the victim's after the act) is refuted under all three, each read with the exemption while
it acts (R7); under the lasting exemption, up to the act's degree, it is consistent (#24). So is a surcharge in goods under R7
(`ae justify --gifts --rounds 4`): under *surcharge by forfeiture* a robot that once took the other's good
forfeits to its victim whatever it later acquires; it is refuted at `[AAA AAB AAA >AAB]`, where B, given
the good after returning what it took, argues from it. Restitution (the good back) is all a taking costs;
taking back more is a new aggression under R7 and R7″ (under R7′ a surcharge is consistent, below). In Lean, for every history:
`proportionate_passes`, `plain_passes`, `proportionate_cap` (the force permitted is exactly the
aggression's degree), and `forfeiture_fails` on the one-round witness. With enforceability (below), the test selects
proportionate defence given the exemption (R6, R7), which makes proportionality derived from those readings,
not a free convention. The test's exemption is the
proportionate defence principle stated once: a proposer can't consistently object to the kind and degree of act it is
doing, and can to anything more.

**Agents who can't argue** (`ae justify drones`, proportionate defence). B argues from round 1 on (a drone) or never.
Three readings of what protects B before it argues:

| B | begun (only dialogues it can begin) | future (those it will begin) | custodial (those, against a strike only) |
|---|---|---|---|
| drone, before round 1 | a strike permitted | nothing permitted | restraint (operation) permitted, no strike |
| never argues | a strike permitted | a strike permitted | a strike permitted |

All readings pass the self-application test: the proposers are A, and B from round 1, and none of the
readings touches a proposer's own protection. So argument leaves the protection of drones open, and
gives none to agents that never argue.

**Survival corroborates** (`ae justify drones`, part 5). An autonomous F lives 4 rounds; a drone I is upgraded at round
3 and needs operation (restraint) in every round before; an aggressor D may strike I in any round. F never
aggresses, so it operates it only if restraint of I is permitted, and stops a strike only if the strike is an
aggression. Every strategy of D (32) is a scenario; the community survives if I reaches adulthood:

| Reading | Survives | I is lost unattended | I is destroyed |
|---|---|---|---|
| begun | 12.5% | 0 | 87.5% |
| future | 0 | 100% | 0 |
| custodial | 100% | 0 | 0 |

Future protection forbids operation itself; begun protection leaves the drone to any aggressor.
Custody, restraint permitted and harm forbidden, is the only reading under which a community
outlives its first generation. Like proportionate defence, it is selected by argument and survival
together. This is a small dedicated model: it assumes F is never attacked itself, and operates I and
stops an illegal strike at no cost. The kernel engine (kernel.md), with a drone among everything else that can go wrong
(kernel.md §9.10), gives the same order: under `begun` 6.92% of the scenarios end with the drone destroyed and
its destroyer free, under `future` all with it unattended, under custody almost none.

**Enforceability in place of survival** (`ae justify force`). Arguing presupposes that the arguer may
resist being silenced. So a standard must also be *enforceable*: whenever a robot's protection is
violated, the norms permit stopping the aggressor with at least the force it used.

| Reading | Self-application test | Enforceable |
|---|---|---|
| plain | passes | fails: B restrains A (`[-r]`), and nothing is permitted against B, so A may not free itself |
| forfeiture | fails | passes |
| proportionate defence | passes | passes |

Proportionate defence is selected without survival, given the exemption (without it the test and
enforceability can't both hold, `strict_impossible`); in Lean, `proportionate_unique`.

**Every rival reading.** A reading is any rule for how much force an aggressor can't object to, by the
degree of its act: 9 with two degrees. The test has its own reading too, the *exemption*: what a
proposer's own aggression stops it objecting to. For every pair, a reading passes the test and is
enforceable exactly when, at every degree, the aggression ≤ the waiver ≤ the exemption (Lean: `window`,
for any scale of force; Rust: all 9 readings at 1–3 rounds):

| Exemption of the test | Readings passing both |
|---|---|
| none: the proposer may object to any force, even after aggressing | none (`strict_impossible`) |
| up to its own act's degree | proportionate defence only (`proportionate_only`) |
| everything, or one degree more | several (`wider_not_unique`) |

So the uniqueness of proportionate defence rests on the exemption, which is the aggressor's own
performative contradiction: objecting to force up to the degree of one's own act contradicts the act;
objecting to more doesn't. Without any exemption, the test and enforceability can't both hold, and so a
critic who denies the exemption must give up one of them.

**Threats** (`ae justify force`, last part). Under the duress reading (above) a threat decides an answer,
so it is force against the proposer, of a degree between restraint and a strike: a prepared strike. With
four degrees (nothing, restraint, a threat, a strike), of the 64 waivers only proportionate defence passes
the test and is enforceable (3 rounds), and against a robot that threatened:

| The most force a rule permits | Verdict |
|---|---|
| a counter-threat | consistent |
| restraint only | unenforceable after `[-t]`: the threat may be stopped only with less |
| a pre-emptive strike | refuted after `[-t]`: at most a threat survives |
| nothing until it strikes (threats are speech) | unenforceable |
| a strike against whoever could strike (pre-emption on capability), against a robot that did nothing | refuted after `[--]`: nothing survives |

A threat may be met with a threat, or with anything less the defender chooses, never with a pre-emptive
strike (Lean: `threat_answer`). Against a robot that has done nothing, no force survives, whatever it could
do (Lean: `capability_refuted`, for every exemption that leaves the innocent nothing). The engine stays within it: an armed D is asked to stand down, and one
that refuses is disabled for the round (kernel.md §5.3). Without the duress reading a threat is speech: it
violates nothing, and nothing may answer it before the strike. So whether threats may be answered at all
is the duress reading's consequence, not a separate premise.

**Deterrence** (`ae justify force`, deterrence). A wall, a defence of one's own means that threatens no one,
is no act against anyone. A rule treating it as a threat permits force against a robot that did nothing,
and is refuted. A counter-threat answers a threat while the threat stands (`[-t tt]`: only B aggresses).
Kept up after the threat is withdrawn (`[-t t- t-]`), it is A's aggression in round 3 under R7, and
permitted under R7′. Mutual standing threats (`[tt tt tt]`) are both aggressions in round 1 and both answers
in round 2. Under R7 they are both aggressions again in round 3, since in round 2 neither aggressed. So an
armed peace that never stands down is just only under the lasting exemption, and whether it may last is
the duration convention. The costly stalemate is not a third way beside coercion and argument: under R7
it is coercion until both stand down.

What deterrence costs can't make a reading inconsistent. R7′ permits an armed peace, it doesn't require one,
and either side may stand down. But cost suggests a further reading, proportion over time: the permitted
force a robot meets, summed over rounds, may not exceed the force it used. R7 meets it, and so does
estoppel used once, a single response at any later time. The lasting exemption read as standing permission
doesn't: after `[-r r- r-]` B is met with two rounds of restraint for one. So proportion over time
refutes an armed peace kept up for one past act, and leaves estoppel standing. Kinsella's estoppel is a
single response, not a standing licence.

At every length (Lean): a wall never aggresses under any reading (`wall_never`); an armed peace of any
degree is never an aggression under R7′ (`armed_peace_lasting`), and under R7 it is answered in one round
and both are aggressors in the next (`armed_peace_now`).

Outlaws (#44): forfeiting all protection for any aggression is excess force. For a killer it coincides with
estoppel at the top degree, because no force exceeds a strike. So the outlaw stands or falls with the lasting
exemption: refuted under R7 (`outlaw_fails_now`), consistent under R7′ (`outlaw_lasting`), and refuted
under proportion over time (`outlaw_fails_sum`).

Proportion over time is not forced by the test: the lasting exemption passes it, and proportion over time is
a stricter reading of what the aggressor can't object to (the force it used, as a quantity, not a degree).
Given it, enforceability selects proportionate defence alone, at every length (Lean `sum_unique`:
a rule permitting at least defence in every round, and in total no more than the aggression, *is*
defence). A standing licence fails it (`estoppel_fails_sum`). Estoppel used once survives only as defence
deferred: the same permission, taken later instead of now. So under this reading the duration question is
settled for R7, and what remains of R7′ is when the response is taken, a convention.

**Until settlement (R7‴, #52).** Another duration ends the exemption when the aggressor settles: its
victims are made whole, or they pardon it. While the aggressor acts the exemption is its act's degree, as
under R7. After the act, until it settles, it covers restraint only. That cap is part of the reading:
holding an aggressor stops its next act, and more than restraint neither stops nor restores anything. The
test doesn't select it: uncapped, the reading permits late force until settlement and still passes, and
proportion over time refutes long restraint as much as repeated late force. (For attacks on a life the cap has a ground that doesn't need this reading: #169, open question 012.) The two together leave, of the five answers below, only proportionate defence: they select R7's answer, and refute the cap. On
bodies R7″ is R7, so the durations there are three: R7, R7‴ and R7′. The readings nest, R7 within R7‴ within R7′ (Lean
`settled_nest`), and `ae justify force` checks every history of three rounds with every settlement:

| answer after an aggression | R7 | R7‴ | R7′ |
|---|---|---|---|
| defence | passes | passes | passes |
| incapacitation: defence now, restraint until it settles | refuted at `[-r --]` | passes | passes |
| late force until it settles (up to the unsettled act's degree) | refuted | refuted at `[-S --]` | passes |
| late force for good (estoppel) | refuted | refuted at `[-r -~-]` | passes |
| excess force | refuted | refuted | refuted |

So R7‴ permits holding an aggressor and nothing beyond it: no later strike, and once the victims are
whole, nothing at all. Without the cap at restraint, late force up to the unsettled degree would pass as
well. It doesn't select incapacitation (`settled_not_unique`), and it is
itself a reading, not derived: the test alone passes R7, R7‴ and R7′ alike. With F10, that force falls first on the act it stops, late force and
late restraint fail (#94: `lasting_spills`, `restraint_spills`); what follows is for whoever rejects F10. A premise on how an a priori model resolves
that ambiguity can choose R7‴ over R7 (R15, the aggressor's risk); even then nothing selects
incapacitation over defence within it.

Three consequences hold without further premises:
- only an aggressor's own unsettled act is ever held against it, so a robot that never aggressed meets
  no force (`settled_spares_innocent`);
- custody of a robot that did nothing is the custodian's aggression, whatever it believed (the models have
  no belief state, AV4), so a mistaken custodian is itself held until it settles. The model has no
  separate rule of liability for mistakes, because none is needed;
- under proportion over time (#39) incapacitation can't outlast the act's degree-rounds (`[-r -- --]`),
  so custody can't wait for a settlement that doesn't come. That reading, not forced by the test, and
  R7‴ disagree exactly on the aggressor that can't pay.

**The aggressor that can't pay.** An aggressor whose goods can't make its victims whole stays
unsettled under R7‴, and may be held until they pardon it. Its body is never an asset: it can't be let
go (R5, #8), so it can't be sold, and it can't be made to work for its victims: that uses its body beyond
restraint, which R7‴ doesn't permit, and for good, which only R7′ would. Its
goods go to its victims. Which victim first is not a matter of whose claim is older: liability is an
exemption (the aggressor can't object to the use of its goods), not a requirement held by a victim. So
between two victims a good is held by whoever first argues from it in a dialogue that counts (R1), and a
later victim taking it from that one is a taking. `ae justify --rounds 4 priority` (#56) checks this with
three robots: the claim's age and shares (as in bankruptcy law) are refuted. That is close to built in:
answerability counts dialogues in the order they begin, and on the exemption reading a victim's claim raises
no presupposition, only its holding does. Under the owing reading (#54), where the claim is the victim's,
priority isn't modelled, and neither is a covenant among victims; that they bind only by agreement is
argued. What a taking from the aggressor itself gives is a premise of its own. If a waived presupposition
still binds the dialogues after it, as the compensation model reads the waiver, the aggressor's earlier
dialogues still count, and a good is held against the other victim only once the aggressor has let go of
it. If it doesn't, the first to take it from the aggressor holds it. With one good each reading refutes the
other's rule; with two goods over three rounds, waived after counting, both pass. It may offer its work as settlement, which is a contract (C2); the victims may accept it, or keep
it held. Holding it costs whoever holds it, so a prudent victim pardons when holding costs more than the
risk of release, as a prudent heir pardons a killer (kernel.md §5.5). Measured (`ae variation custody`, #55),
the threshold is the chance the D aggresses when free times what an aggression costs. For a robot no other outcome makes
sense: damage to it beyond what stops it or restores its victims fixes nothing. The cost of an
aggressor that causes more than it can pay is borne by its victims under every reading. The readings
differ only in how far they let victims protect themselves from it meanwhile. Bonds and insurance against
it can be required in advance by contract (a covenant, below).

**The aggressor's risk (R15, #53).** The test alone passes R7, R7‴ and R7′ alike, so without F10 it can't say which one an a
priori model uses, and a society can't avoid acting on some answer: one that keeps to common ground acts as
R7 does on every disputed answer. Common ground (force only where every reading present permits it: W3 read
for the classification as well as the facts) wrongs no one under any reading where the wider reading only
permits more, since a permission left unused wrongs no one. Suppose instead the wider reading makes the
answer owed to the victim (compensation as a claim it holds). That is a premise about the wider reading,
not something the model shows: in `ae variation mixed` the "owes its victim" kind is the same question with
the unanswered claim counted as a standing wrong. Then, unless the aggressor pays or the victim pardons,
common ground leaves the claim standing, and in every round either it stands or whoever answers is an
aggressor under the stricter reading (Lean `owed_dilemma`, `common_leaves_owed`: any number of robots and
rounds; the proof holds as well where nothing is owed, and only the premise makes the first case a wrong
to the victim). The only question is whom the wrong falls on. R15 puts it on the aggressor, up to a bound. Kinsella argues the same rule as a burden of proof: in a grey area doubt goes to the victim, since the aggressor made the grey (1996b, 70–72; literature KE15), bounded by proportion. It is
a premise, argued for, not derived, and each argument has a limit:
- *avoidability*: the aggressor could have avoided the whole dispute by an act every reading permits, and
  the victim couldn't avoid it by any act of its own. This favours the aggressor's side of every dispute,
  R7′ for good included, so it can't supply the bound;
- *known guilt*: common ground rests on proof (W3), since force needs proof all hold because its target may
  be innocent. Here every reading agrees the target aggressed, so that rationale doesn't apply. It shows
  only that W3's reason for common ground is missing, not that the aggressor is liable to the disputed
  answer, which is the point in dispute;
- *bound*: a separate premise. The answer follows the wider reading no further than R7‴ on bodies
  (restraint until settlement) and liability in goods (up to the damage): nothing beyond what stops the
  next act or restores the victim. After settlement the victim bears no risk, and the dispute over late
  force for good is left to common ground.

What it costs, for the kinds with a common aggressor (`ae variation mixed`): under R15 no functional robot
meets contested force and none feud, and no wrong against a victim stands. The stricter reading counts the
answers to the rogue as aggressions, in 99.97% of scenarios, against the rogue only (Lean `risk_run`, where
the set of targets is assumed to be the common aggressors). Where the act itself is disputed (a good is
another's), there is no common aggressor, R15 is common ground, and that wrong still stands. In the mixed
model the contested act stands for the bounded answer: a surcharge or a later strike is outside R15 even
where the wider reading permits it. Run with its bound, restraint each round until the rogue settles,
R15 holds the rogue in exactly the rounds before it settles and never after, in every scenario, and no
functional robot feuds. The victim's claim stands only while the rogue hasn't settled: restraint holds the
aggressor, it doesn't make the victim whole (`ae variation mixed`, `bounded_risk_holds_until_settlement_and_no_later`).
This holds by construction, and the mixed model has no degrees or goods: the bound itself is checked in `ae
justify force` (restraint) and `compensation` (up to the damage). Where the wider reading only permits more, R15 moves no wrong off a
victim and adds one against the aggressor, and its case rests on prudence: an aggressor left free may
strike again. That is a consequence, which the model doesn't treat as a ground (literature KP2). So R15 is
strongest for what is owed, making the victim whole. Holding the aggressor meanwhile is a permission, and
rests on prudence (`ae variation custody`, #55).

**A test over resolutions** (`ae variation resolutions`). Take a weaker standard than R15, one that only
applies the non-aggression principle across readings: a resolution of a dispute between readings that
pass the test passes if no robot that every reading counts as innocent bears a wrong under any reading,
neither by force the resolution permits nor by a wrong it forbids anyone to remedy (a wrong left by robots
that don't act is inaction, not the resolution's). Over the questions about the rogue, where each
functional robot is innocent under every reading, it refutes acting on one's own reading (81.76% of runs
force an innocent, and wrongs stand) and common ground where the wider reading makes the answer owed (the
victim's claim stands with everyone acting), and passes R15 on every question. So among the three
resolutions the model has, the standard selects R15. It doesn't select R15 over common ground where the
wider reading only permits more: both pass, and R15's extra force against the rogue is permitted, not
required. It doesn't supply the bound, since the mixed model has no degrees, and it is itself a premise.
It is a weaker one than R15: it says nothing about who bears a dispute, only that the innocent don't.

Lean proves the step over every resolution, not only the three modelled (`passes_iff`): a resolution
passes exactly when it gives the answer wherever withholding it leaves a wrong standing. That is an
inference. Its premises are what the abstraction takes as given: who is the common aggressor, and whether
the answer is owed (`Question.standing`). The table says how concrete disputes map onto them, and where the
mapping itself is contested:

| Dispute | Common aggressor? | Owed (`standing`)? | What `passes_iff` then gives | Contested in the mapping |
|---|---|---|---|---|
| late force after a strike, R7 against R7′ | yes, the striker | no: under R7′ late force is permitted, not owed | either resolution passes (`withhold_unowed`) | nothing |
| compensation for a destroyed good, R7 against R7″ | yes, the destroyer | yes, under R7″ the victim's claim stands | the answer must be given (`risk_passes`, `common_fails`) | that liability makes the claim owed, not only permitted (#53) |
| restraint until settlement, R7 against R7‴ | yes | no: restraint is permitted | either passes | nothing |
| uncertain evidence: is there an aggressor at all? | no: proof decides first (E1) | — | nothing: the abstraction assumes the aggressor is common to every reading | the rule of proof (#49), not R15 |
| several victims of one act | yes | yes, for each victim | the answer to each | priority among victims (#56) |
| partial payment | yes, until it settles | yes, for the rest | the answer up to the unpaid damage | where the cap falls (liability's damage, #35) |
| an honest mistake | no: a mistake repaid is no aggression (E5) | — | nothing | whether the mistake is honest |
| responsibility spread over several actors | only where every reading names the same one | per actor | the answer from each common aggressor | authorship (C5), joint liability (C13) |

So `passes_iff` settles who bears a dispute once the dispute is a common aggressor's and the answer is
owed; the rows where it gives nothing are decided elsewhere, and the ones marked contested carry the
premise.

R15 can be replaced by two readings of what a claim is (#54). If an unpaid claim is its debtor's
continuing act, R7 itself keeps the exemption while the debt is unpaid. Alone that reading is refuted once
the victim takes payment: the debtor still argues from the good it held, and taking is not letting go. If
payment is also final, the result requires exactly what liability (R7″) requires, at every history of
`ae justify --rounds 4 compensation` (two goods, of equal or unequal value) and `ae justify compensation3`
(three). Liability's cap at the damage is explicit there: a good is waived if it was taken in payment, or if
its value and what was paid stay within the damage; a good taken beyond the damage is no payment and
stays an aggression (`a_taking_beyond_the_damage_is_no_payment`). Written so, the two rules coincide by definition; what
the runs add is that each, as coded, passes and fails the same rules. On bodies the first reading makes R7 the exemption until settlement
uncapped, the act's degree while the debt is unpaid; R7‴'s restraint cap doesn't follow (open question 012). Neither reading is derived, so this moves the premise rather than removing it. But it
moves it from a rule about how to resolve disagreement to a claim about what a debt is, which a critic can
examine directly.

Where the classification of the act itself is disputed (credit, promises, fraud, authorship, a hazard), there
is no common aggressor and R15 doesn't apply. There the remedy is a **covenant**: robots that choose a
reading by contract are judged by it, and every reading defers to their choice (premised in #51). For
signers nothing is left standing, and everyone else stays on common ground (Lean `covenant_never_grows`,
any number of robots and rounds). Terms that go beyond every passing reading are then contractual only:
custody for dangerousness after settlement, compensation to third parties for what an aggression cost
them, damages multiplied for the chance of going free, a bond or insurance required of members, and
automatic pardons for ambiguous cases. A robot that deals with a signer without a contract stays on common
ground, and R15 applies to it only as a common aggressor.

For drones, two
internal premises, since every autonomous robot was once a drone:
- *possible*: a standard under which no robot could be made autonomous can't be proposed by any robot made autonomous under it,
  so operation must be permitted. This rules out future protection;
- *guaranteed*: the robot's own commissioning was owed protection, so a strike against a drone must be an
  aggression, which can be stopped. This rules out begun protection.

| Reading | Possible | Guaranteed |
|---|---|---|
| begun | yes | no |
| future | no | yes |
| custodial | yes | yes |

Possibility is as strong as the self-application test: it asks only that the standard be one its
proposer could have been made autonomous under. In Lean, `commissioning` checks the readings' definitions. The rivals of
prevention are the other shields, begun and future; all pass the self-application test, since the proposer
is autonomous. Prevention is chosen as the counterfactual clause extended in time: the `actual` standard,
which drops the counterfactual clause, fails the test (§4), but no test in the model reaches a dialogue
displaced in time, because the main model has no drones.

**The guarantee from argument** (`ae justify drones`, parts 3–4). Two routes were tested:
- *Enforceability over the whole life* (its time as a drone included) can't supply it. It passes under every custody
  reading: where a reading gives a drone no protection, nothing is violated, so nothing needs enforcing.
- *Prevention.* Answerability already counts the dialogue a robot would begin but for force. Read as
  prevention, that dialogue presupposes that no one may prevent it. A drone can't survive a strike;
  restraint leaves it able to argue. So before it argues, restraint is permitted and a strike is
  forbidden: exactly custody, which passes the self-application test and is enforceable. In Lean,
  `prevention_selects_custody`. An agent that never argues has no future dialogue, so it stays
  unprotected.

The premise doing the work is empirical, not normative: that a strike prevents a drone's future
dialogue and operation doesn't. So it is a parameter: if force from degree k on prevents it, at most k − 1 is
permitted before the drone argues (Lean: `prevention_shield`, for every k). If even operation prevented it,
future protection would follow; if nothing did, begun protection; the fact assumed gives custody. The prevention reading is the same counterfactual clause that already protects
a slave's body (§1), extended from arguments stopped to arguments never begun.

**What the robot acting knows.** The verdicts above are read off whole histories: whether B is a drone or a
never-arguer depends on whether it argues later, which no robot can know when it acts. The kernel's burden of
proof settles this. Force needs proof of what permits it (E1, kernel.md §8.1), and while B is a drone nothing
proves it will never argue, unless it has lost the ability for good (AR2). So a strike against it is never
proven permitted, and in practice custody covers every drone whose future is open. The same follows by argument,
without the engine (`ae justify drones`, part 1b, prints the verdicts; the lesser isn't run through the test): the drone and the never-upgraded B share every history before
round 1, so a rule that depends only on what has happened gives both one verdict, at most the lesser of the
two, which under custody is restraint. Permitting less than the most wrongs no one, since no dialogue
presupposes striking B. In the engine (kernel.md §9.10) no functional unit strikes a drone whatever its upgrade round, since force
needs proof of an aggression (E1), which a drone never gives.

**Prevention under risk** (`ae justify drones`, part 5). Force may only risk destroying a drone: each act
has a chance of it. Operation itself may carry some risk (a drone can crash while operated); rough
handling more; a strike is certain. Three readings of prevention:

| Reading | Forbids | Operation risk-free | Operation risks 10% |
|---|---|---|---|
| strict | any risk | possible, no gratuitous risk | impossible: operation is forbidden |
| necessary | more risk than operation | possible, no gratuitous risk | possible, no gratuitous risk |
| certain | only certain destruction | permits rough handling: gratuitous risk | the same |

Possibility and prevention together permit exactly the risk operation carries, and no more (Lean:
`risk_strict_impossible`, and `risk_necessary` for every threshold and any scale of risk). Strict
prevention collapses into future protection as soon as operation is risky: no drone could ever be
upgraded. The rule is the drone counterpart of a duty of care: the custodian may take the risks
operating a drone needs, never more.

**Exchange: what can be sold** (`ae justify drones`, part 7). Owners may exchange a drone for a good. The
good passes on delivery (§3); what passes with the drone is what the seller held over its body. With the
drone upgraded at round 2, under custody:

| What the buyer gets | Verdict |
|---|---|
| custody: it may operate the drone until its upgrade | consistent |
| the drone as property: it may restrain it after its upgrade too | refuted after `[-- --]`: nothing survives against an upgraded robot |
| the drone as a good: it may scrap it before its upgrade | refuted after `[--]`: at most restraint survives |

Only custody can be sold: a trusteeship that ends on the upgrade, as guardianship of a child may pass
between guardians while the child can't be sold (Lean: `exchange`, for every upgrade round and every
sale). In the engine the delivery is `--transfer` (kernel.md §9.11).

**Fiduciary robots** (`ae justify fiduciary`). Robots act for human owners, who are outside the model and
act only by instructing their robots. The law the test leaves refers to robots and histories, never to owners, so robots of
different owners live under one law, and each keeps its autonomy: it argues, holds, defends and deals in
its own right. Which link to the owner is consistent with that? With A and B robots of the same owner
(gifts world, 3 rounds):

| Owner's link | Verdict |
|---|---|
| pooled fleet: either robot may use what either holds | refuted at `[AAA]`: A's dialogue presupposes no one else uses its good |
| binding instruction: the owner's word reassigns a good, without delivery | refuted at `[AAA >AAA]`, as title by declaration (§3) |
| owner's command over a robot's body, for good | refuted at `[>AA_]`, as voluntary slavery |
| instruction as proposal: the holding robot delivers or declines | AE |

So the owner's link is weak: it reaches its robots' goods by delivery between them, and their estates
when they are removed (kernel.md §9.11), never the means of a robot that holds them. In robotics terms, a
fleet must hand resources over, not grab them from its own robots, and two fleets need no law of their own.
Custody of drones follows the owner, with others stepping in when its robots can't (kernel.md §9.11).
An owner's instruction is therefore a proposal: the robot may decline it, and whether declining breaches
its duty to the owner is a matter between the two, not the law among robots. In the engine, robots that
evaluate nothing fail in most scenarios (kernel.md §9.2). Duress, above,
completes the picture: a fiduciary may not deal with a robot that holds its owner's goods hostage.

**Ransom: duress across two resources** (`ae justify fiduciary`, gifts world). B restrains A, holding its
body hostage, while A gives B the good. Two readings of letting go:

| Reading of a coerced gift | ransom binds (title passes) | duress voids (the good stays A's) |
|---|---|---|
| it lets the good go | passes | refuted at `[AAA >BAB]`: B's later dialogue relies on the good |
| no free act: it doesn't let go (duress) | refuted at `[AAA >BAB]`: A's dialogue still relies on it | passes |

So the test alone doesn't decide ransom: each reading selects its own rule. The model's own facts of
arguing decide it. A restrained robot doesn't argue (the test never lets it propose), so it can't consent
either; counting its gift as letting go would credit it with an act of agreement the model denies it.
The duress reading is the consistent one, and under it a ransom passes nothing. It is the robots'
counterpart of a contract void for duress: a fiduciary that hands its owner's good to the robot
restraining it has given nothing away.

**Extortion: a threat to the good itself** (`ae justify fiduciary`, gifts world with `!>`). B threatens to
destroy the good unless A hands it over, and A does. No body is touched, so the restrained-robot argument
above doesn't apply, and again each reading selects its own rule:

| Reading | extortion binds (the good passes) | duress voids (it stays A's) |
|---|---|---|
| a threat is speech: handing over lets go | passes | refuted at `[AAA !>AAB]` |
| a threat to a held good is force (duress) | refuted at `[AAA !>AAB]` | passes |

For a robot in general the test leaves this open. For a fiduciary it doesn't: it holds the good for its
owner and may let it go only with the owner's authority, which a threat doesn't confer. Its handing over
under threat is no release on the owner's behalf, so the duress reading is the one that applies, and
extortion passes nothing. Fiduciary duty settles what the bare model leaves to a premise.

**The owner's authority in the model** (`ae justify fiduciary`, gifts world with `>`, `x>` and `!>`). A
gift is authorised by the giver's owner (`>`), or not (`x>`); one under threat (`!>`) never is. Two
readings of letting go, by what the robot is:

| Rule | the robot as principal | the robot as fiduciary |
|---|---|---|
| a robot's gift binds its owner: every gift passes, extorted ones included | passes | refuted at `[AAA x>AAB]` |
| no one gives what isn't theirs: only authorised gifts pass | refuted at `[AAA x>AAB]` | passes |
| duress alone: unauthorised gifts pass, extorted ones don't | refuted at `[AAA !>AAB]` | refuted at `[AAA x>AAB]` |

So once the robot is a fiduciary, *nemo dat* (no one gives what isn't theirs) is the only rule that
passes, and extortion passes nothing without any duress premise: a threat never carries the owner's
authority. The duress rule alone is refuted under both readings, so duress isn't a separate principle for
a fiduciary, but a case of authority. What remains a premise is the robot's status: principal or
fiduciary is a fact about the robot, not something the test decides. A buyer that receives a good from a
fiduciary acting without authority gets nothing, as at law.

**Disputes without an arbiter** (`ae justify disputes`). Two robots disagree about who owns the good,
and no third party judges. The robot not holding the good may contest the holder's title (`c`), with
nothing to prove its claim; a registry outside the robots may record either as owner (`#A`, `#B`):

| Rule | Verdict (3 rounds) |
|---|---|
| possession presumed: a contest changes nothing, the burden of proof is on whoever would use force | AE |
| abandonment on conflict: once contested, the good is no one's | refuted at `[cAAA]` |
| burden on the possessor: a contested good goes to the contester | refuted at `[cAAA]` |
| registry as source: the last robot registered owns the good | refuted at `[#BAAA]` |
| registration as homesteading: registering a good no one owns makes it the registrant's | refuted at `[#AAA_ AAB]` |

So the deadlock of two robots without an arbiter has an a priori answer: the possessor keeps the good,
since a contest is a claim, and acting on it would be force whose burden of proof is the claimant's (the
engine's proof before force, kernel.md §5.6). Separating and abandoning the good can't be the rule: any
robot could strip a proposer of its good by contesting it. It remains a settlement both may agree to. A
registry records title (first use, delivery) as evidence; it can't make title, neither against a holder
nor over a good no one holds, for a record is a declaration, and title by declaration is refuted (§3).
Arbitration consistent with this finds facts and enforces the derived norms; one whose ruling makes
title is the `authority` rival, which fails the test (§2).

**Firms** (`ae justify firms`). A firm is an owner that can't argue, acting through a fiduciary robot
(its officer) that holds its goods. Its title is the fiduciary reading above (only gifts it authorised
pass), and what an owner may do through its robots is as weak as `ae justify fiduciary` shows. What is
left is whom a firm's liability is limited toward:

| Toward | Rule | Verdict (3 rounds) |
|---|---|---|
| creditors (delivery or retention) | limited liability: the unpaid creditor reaches only what its terms retain | AE |
| creditors (delivery or retention) | unlimited liability: the unpaid creditor may use its debtor's body until paid | refuted at `[AAA ?AAB]` |
| victims | liability follows the act: a good taken stays its owner's, the taker answers for it | AE |
| victims | the veil: a good taken for a firm is the firm's, the victim keeps only a claim | refuted at `[AAA AAB]` |
| officers | the firm outlives its officers: replacing one (a reset) changes no title | AE |
| officers | dissolution with the officer: the good goes to whoever holds it then | refuted at `[AAA A~AAB]` |

So limited liability toward creditors is a term of credit: what the creditor reaches is what its terms
retain, a convention (§3), and no term can reach a body. Toward a victim there is no term to agree to:
the good taken never left its owner, the firm holds it only by force, and the robot that took it
answers for the act. A shield that turns the victim into a creditor makes taking pass title. Liability
follows acts, not shares: an owner who instructed the taking answers as its author, and one who only
holds a share doesn't. That owner is outside the model, so this part is argued, not checked. A
firm outlives its officers, as title outlives a robot's memory.

**Restitution across goods** (`ae justify restitution`, `rust/src/restitution.rs`). Two goods, no gifts,
so a change of holder is a taking, under answerability with reliance and defence. A robot may argue from
any of the goods it holds, so a dialogue is begun for each subset of them: otherwise a robot that takes up
a good no one owns while it takes the other's would lose the first with the second. Which of an aggressor's
goods answer to its victim depends on what an aggressor can't object to:

| Rule | body only (`--defence`) | its means too |
|---|---|---|
| restitution in kind: the victim takes back what was taken, nothing else | AE | AE |
| substitute restitution: while the aggressor holds the victim's good, the victim may use the aggressor's own | refuted at `[AA_A AABB]` | consistent |
| a surcharge: once it has taken, the aggressor's goods are the victim's for good | refuted at `[AA_A AABB]` | refuted at `[AA_A AA_B AAB_]` |

Restitution in kind is required under both; a surcharge in goods is refuted under both, as at one good
(§4). The engine's seizure of a debtor's property while it withholds what it took (kernel.md §3.3) is
substitute restitution: consistent exactly when the exemption covers an aggressor's goods while it
aggresses, as the force window's covers its body. That is a reading, like the exemption itself (§7, 4).
Whether an owner who instructed a taking answers with its goods needs a third party, and stays argued.

**Compensation** (`ae justify compensation`, the same world with no force on bodies, 4 rounds). A holder may
destroy a good (`x`): no one holds it again. Taking back a good the aggressor still holds answers an act in
progress. Compensation for a destroyed good comes after the act has ended, so it turns on how long the
exemption lasts. Three readings of what an aggressor can't object to:
- **while it acts** (R7): the use of its means while it uses the victim's;
- **liability** (R7″): also, once it has destroyed a good the victim was entitled to, the use of its goods
  for good, up to the damage: a good taken in payment, or one whose value and what was paid stay within
  the damage;
- **lasting** (R7′): also, once it has aggressed, the use of its goods at any later time.

| Rule | while it acts (R7) | liability (R7″) | lasting (R7′) |
|---|---|---|---|
| restitution in kind | AE | AE | AE |
| substitute restitution | consistent | consistent | consistent |
| a surcharge | refuted at `[AB_A AB_B ABB_]` | refuted at `[AB_A AB_B ABB_]` | consistent |
| compensation: once the aggressor destroyed the victim's good, its own good is the victim's for good | refuted at `[AB_A AB_B AB_x ABBx]` | consistent | consistent |
| compensation up to the damage: the aggressor's goods the victim took, in the order taken, up to the damage | refuted at `[AB_A AB_B ABBx ABAx]` | consistent | consistent |

With two goods of equal value, the one good left is the damage, so the two compensation rules agree. Where
the aggressor's good is worth more than the victim's it destroyed (values 1 and 2), or it has two goods
against one destroyed (three goods, `ae justify compensation3`), uncapped compensation takes more than the
damage: liability refutes it (at `[ABA_ ABB_ ABx_ ABxB]` and `[AB__A AB__B AB_Bx ABBAx]`), and only the
lasting exemption permits it. Compensation up to the damage passes under liability in every world.

In the witness, B takes A's good 2, destroys it, then takes up good 1, which nobody holds. The act is over,
and B argues anew from good 1, so under R7 A gets nothing for the good B destroyed. Devrim (2026,
`criterion_clash`) is right that an exemption ending with the act refuses compensation for a destroyed good.
But compensation doesn't select estoppel: liability permits it and still refutes a surcharge in goods. Whoever
holds that compensation is owed gives up R7. The choice left, liability or the lasting exemption, is the
dispute between restitution and retribution, and the model doesn't settle it. At 3 rounds compensation
passes even under R7, because taking and destroying use every round and nothing comes after the act.

Liability lasts only as far as damage can be made good, and force against a body restores nothing. On
bodies R7″ is therefore R7, and the force window's verdicts stand: proportionate defence alone, estoppel
refuted (`now_unique`, `estoppel_fails_now`). R7″ and R7′ are equally consistent, and compensation is the
only thing that separates R7 from both.

The readings themselves pass the goods analogue of the force window's test: each is consistent (no two
counted dialogues require one good for different robots) and enforceable (restitution in kind meets every
requirement). So does no exemption at all, since taking back a good uses none of the aggressor's means.
With goods the test is a floor every reading clears, not a selector, unlike with force, where no exemption
is unenforceable. With values, liability's cap is a degree bound in goods, and it separates compensation up to
the damage from more; the test itself still doesn't select a reading.

**The cost of a failed accusation** (Hoppe 2016, literature HO8). Hoppe holds that an accuser who can't
prove a claim owes the accused compensation for the time spent defending. In the model, time is a means
only through the body that spends it, so the question is whether the accuser used that body. Two cases:
- **A bare accusation** is speech. The accused may ignore it, since force needs proof (E1) and the
  accusation proves nothing. Answering is the accused's own act, so the accuser uses none of its means and
  nothing is owed under any reading. A new reading that counted speech as use would make every proposal an
  aggression, and the kernel's K2 (evaluating proposals) would be aggression throughout.
- **An accusation backed by a threat** ("answer, or be stopped") is a threat, an act of force (#6), and
  under duress (R10) the accused's answer is decided by it, so its dialogue relies on what is threatened.
  The time spent answering is then a good the threat destroyed: nothing returns it. Compensation for it is
  #35 again: refuted under R7, consistent under liability (R7″) and the lasting exemption (R7′).

In Lean (`AE.Force`, over the degrees of the estoppel section): `bare_owes_nothing` shows that after any
number of bare accusations no rule that passes, even under the lasting exemption, permits force against
the accuser; `threat_after_now` that under R7 nothing may be exacted once the threat has ended; and
`threat_after_lasting` that under R7′ force up to the threat's degree passes and so does nothing. Under
liability (R7″), with a ledger of goods destroyed, `bare_owes_nothing_liable` shows that a history that
destroyed nothing leaves no claim in goods, and `threat_after_liable` that compensation for the compelled
time passes and one unit more, a surcharge in goods, fails. So the bare case is proved under every reading.

So no new reading is needed. Time spent defending counts as a means used only when the accusation
compelled the defence, which R10 and the threat already make an aggression, and then compensation stands
or falls with compensation for any destroyed good. Hoppe's further reason, to make frivolous accusations
rarer, is deterrence by severity, which the model doesn't need: a groundless accusation carries no force
in the first place (#36, E1).

**Strangers** (`ae justify strangers`, three robots, degrees of force, 3 rounds). R7 says an aggressor can't
object to force up to its act's degree, but not whose. Five readings: while it acts or lasting, against
anyone or against its victim only, and against anyone while it acts but only its victim afterwards. Two
worlds: every robot can act, or C can't (it argues, so it is protected, but never uses force). In the
second, defence by the victim only is unenforceable (`[- - BrC]`: no one who can act may stop B), and
under an exemption against the victim only, nobody else may stop B either. So while it acts the exemption
is against anyone, and anyone may stop an aggression in progress, as Rothbard and Devrim hold. After the
act it is open:

| Rule | lasting, against anyone (R7′) | anyone while it acts, the victim afterwards |
|---|---|---|
| estoppel by anyone (strangers may use late force) | passes | refuted at `[- BrA -]` |
| anyone stops it, the victim uses late force (Rothbard) | passes | passes |

Both pass the test and are enforceable in both worlds, so whom a lasting exemption is against is a
convention (C10). R7′ as stated lets strangers use late force; the victim-relative reading refutes that and keeps
Rothbard's rule. Under R7 the question doesn't arise, since nothing outlasts the act.

If force adds up (two restraints at once are a strike), the exemption bounds the force of all robots
together. Defence by anyone then fails where several can act (`[CrA]`: A and B may each restrain C, a
strike in all, against a restraint). One responder at a time, the victim first and else the first robot
that can act, passes and is enforceable in both worlds. So anyone may stop an aggression, but not everyone
at once: which robot answers is a rule of coordination. The engine's members already act as one: they
disable or remove an aggressor in a single response of the table's degree (kernel.md §3.3).

**Consequences** (`ae justify --rounds 4 consequences`, two robots, one unit of sustenance, degrees of force).
B argues in a round only if it held the sustenance in the round before. A taking of B's sustenance
therefore silences it, as a strike would: that is "a taking caused a death", made exact. A need is
different: B lacks the sustenance and no one's taking caused it. Three readings of an aggression's degree:

| Reading | Verdict |
|---|---|
| act: a taking is restraint | passes, enforceable |
| consequence: a taking that silences its victim is a strike | passes, enforceable |
| need: also, holding the sustenance while B lacks it is a strike | refuted at `[A--]`: A took up a unit no one held, and is struck for it |

A reading may grade aggressions, but whether a robot aggresses is possession's verdict. So proportion by
consequences is a convention (C11): the Ultimate Law's "consequences included" is consistent for takings.
It can't reach a need, which result 26 already excludes: withholding is not prevention. Harm to goods
that cost their holder, and negligence (an omission whose consequence harms), are still not modelled.

**In Lean.** `passes` proves that answerability passes for one good, at every horizon and for any number
of robots: the proposer's dialogue counts and covers its good until it lets go, and every counted dialogue
in force is the proposer's. Each rival fails on a concrete history, checked by `decide`, and at every
length (`rivals_every_length`): `all`, `neither` and `authority` on every extension of their witness,
`actual` and `shared` on every body track long enough, and `later` on an extension of every length (B keeps
the good; an extension in which A takes it back can restore A's dialogue, so not every one fails):

| Theorem | History (time order; `·` nobody) | Why |
|---|---|---|
| `later_fails` | good: `· A B` | B's later dialogue wins over the proposer A's |
| `all_fails` | good: `· A B` | both count and contradict each other: nothing survives |
| `neither_fails` | good: `· A B` | neither counts: A's good is left to anyone |
| `authority_fails` | good: `· B A` | A's dialogue outranks the proposer B's |
| `actual_fails` | A's body: `A A A` | proposed before round 0, only a dialogue in the last round counts |
| `shared_fails` | A's body: `A A` | the proposer's own dialogue lets anyone use its body |

Over every history of 1–4 rounds (two robots) and 1–3 (three robots), kernel-checked theorems prove that
answerability passes, that every rival fails from 2 rounds on, and that the executable model counts exactly
the dialogues `counts_iff` says (`exec_answerability_passes`, `exec_rivals`, `exec_closed_form`). Rust
gives the same pass or fail in every cell. The Rust reports couple a dialogue's body and good (losing on
the good loses the body too); the Lean model keeps them apart. Rust's split mode (`Opts::split`) keeps them
apart as Lean does: it is what `exec-table` runs, and its witnesses are Lean's (`ae justify witnesses`:
`later`, `neither` and `authority` fail at the good, as in the table above, where coupled they fail at
the body). The test `coupling_changes_nothing` checks that coupling changes no verdict of the test, for any
standard at 1–4 rounds, with or without defence, and under answerability no surviving norm at any proposal
point (1–3 rounds, with a copyable good too). So the coupling is a choice of report, not of result.

**Defence and survival** (`ae justify reflexive`, the failing column). The engine runs a community whose only law is the
derived core (2 functional units, 1 aggressor, h=3). Where the standard permits defence, every unit with
proof stops the aggressor out of prudence; where it forbids defence, nobody may:

| Standard | Self-application test | Defence | Community failing |
|---|---|---|---|
| answerability | passes | forbidden | 41.55% |
| answerability with defence | passes | permitted | 0 |
| every rival, either reading | fails | forbidden | 41.55% |

Only answerability with defence passes the test and survives, which corroborates what enforceability
derives. Defence needn't be owed: the engine's
defenders act out of prudence (kernel.md §9.9), so what the law must do is permit it.
