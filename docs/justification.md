# The justification model

kernel.md's engine asks whether a group of robots survives under a kernel of rules. This model asks which
rules can be proposed at all without contradicting what proposing them presupposes. It is `ae justify`
(`rust/src/justify.rs`). Its central theorems, and the failure of every rival standard, are proved in
`lean/Justify.lean`.

**Names.** *Reliance*: a dialogue relies on the goods it argues from (earlier: `standing`). *Forfeiture*:
an aggressor loses its body's protection while it aggresses (earlier: clean hands). *Proportionate
defence*: an aggressor can't object to force up to the degree of its own act, while it acts. It differs
from Kinsella's estoppel, which permits such force after the act too: estoppel passes the test only under
the lasting exemption (R7′), and isn't selected there (§4). *Drones* play the part human infants play in argumentation ethics: a drone
isn't autonomous, so it can't argue, but it will be upgraded to an autonomous robot that can. *Operating*
a drone (controlling its body) is a restraint; destroying it is a strike. A drone never upgraded plays the
part of an agent that never argues. Readings of a drone's protection: *begun*, *future* and *custodial*
(earlier, for infants: actual, prospective, guardian).

## 1. The claim

**Its form.** Every result is a conditional: *if* arguing presupposes the readings R and the facts F hold,
*then* the norms that survive are N. The conditionals are proved in Lean or checked exhaustively, so they
hold a priori in one precise sense: in every model where R and F hold, whatever else is true there. That
is not independence from experience: the facts F (bodies, scarcity, one holder at a time) are empirical,
and some readings are conventions. Whether R is part of the concept of arguing, and whether F holds, is not settled by the
model (§7).

| Result | Readings R | Facts F |
|---|---|---|
| self-ownership | answerability, counterfactual dialogues, performative contradiction | a robot argues with its own body |
| possession | the same; for far goods, uniformity (one rule for every good) | reliance: forced for room and sustenance |
| proportionate defence | the same, and enforceability | — |
| no intellectual property | the same | copying takes nothing from the holder |
| transfers by delivery | the same | a gift counts as letting go |
| property through resets | the same | a robot is its body |
| custody of drones | the same, prevention, and possibility | force from a strike on prevents a drone's future dialogue, operation doesn't (with other facts, other readings follow: §4) |

1. **Self-ownership** follows from three things:
   - answerability: a dialogue binds every dialogue begun later, actual or counterfactual, and a
     participant's means are its alone while the dialogue goes on;
   - performative contradiction: a norm that forbids what a counted dialogue presupposes is refuted;
   - the facts of arguing: a robot argues with its own body, and either robot may propose.
2. **Possession of a good** (by its first peaceful holder, until it lets go) follows from the same, **if
   `reliance` holds**: arguing uses the good the arguer holds. Without `reliance`, nothing about goods
   follows. `reliance` is itself forced for the goods arguing needs, now (room) or to go on arguing
   (sustenance): a critic who rejects it can be deprived of them mid-argument, so its standard fails the
   self-application test (§4). For goods arguing doesn't need, it follows if one rule must cover every good
   (uniformity), itself a premise.

In both parts the result is AE's rule, and only it, wherever a resource is in use. Every rival standard
and every named rival rule is refuted by a concrete history.

3. **Proportionate defence, from the test and enforceability.** With degrees of force, an aggressor can't object to
   force up to the degree of its own act (proportionate defence), and can object to more. Forfeiture (any force against
   an aggressor) fails the self-application test; plain answerability (no force at all) passes it but is
   unenforceable: the arguer may not even free itself from a robot silencing it. Proportionate defence is the only
   reading that passes both, and it is also the one that survives (§4). Force beyond the act's degree
   on a body (excess force, excessive defence) is refuted under every duration of the exemption; a surcharge in
   goods is refuted under R7 and R7″ and passes under R7′ (#17, #35). Force after the act
   up to its degree (Kinsella's estoppel) is consistent only if the exemption outlasts the act (R7′), which
   nothing selects (§4). The kernel's two clocks follow: removing a killer in the round after the kill is
   defence; removing it later, once a weaker record's proof completes, rests on R7′ (kernel.md §5.3).
4. **No intellectual property.** Where a good can be copied, an exclusive right to every copy is refuted:
   whoever argues from its own copy presupposes that it may use it (§3).
5. **Transfers by delivery.** If a gift counts as letting go, a delivered gift passes title; title
   without delivery and voluntary slavery are refuted (§3).
6. **Property survives a reset.** A standard under which a reset (lost memory) ends a robot's dialogues
   fails the self-application test, given that the robot is its body (§3).

**Not derived:**
- sales on credit: whether title passes on delivery or on payment. Both readings pass the test, and under
  each the verdict is unique, so it is the parties' convention (§3);
- protection of agents who can't argue yet, such as drones: argument rules out protection that forbids
  operation (no robot could be made autonomous under it); custody over no protection follows if counterfactual
  dialogues are read as prevention, given that a strike prevents a drone's future dialogue and operation
  doesn't (§4). Agents that never argue stay unprotected;
- property in far goods: it follows from uniformity, one rule for every good, which is a premise (§4).

They are consistent with the claim (§6), and kernel.md treats them as conventions.

## 2. The model

**World.** Two robots, A and B, each with a body, and one good. A history records, round by round, who
controls A's body, who controls B's body and who holds the good. `[AB_ BBA]` means: first each robot
controls its own body and nobody holds the good; then B controls both bodies and A holds the good.

**Norms.** A norm says who may use each resource after each history: A, B, anyone, or no one. (In the
kernel engine, kernel.md §2, a "norm" is something else: a directed promise between units.) Every
such norm is a candidate. With 3 rounds there are 1,884 histories and 4^5652 norms.

**Dialogues.**
- Robot x argues from some round, or from before the first round.
- It uses its body and, under `reliance`, the good it holds then.
- Proposing presupposes that no one else may use these means while the dialogue goes on, which is
  until x lets the good go. A body is never let go.
- A robot whose body another controls can't argue, but under answerability the dialogue it *could* have
  begun counts: another controls a body only by force.

**Refutation.** A norm is refuted if it forbids, at some history, what a counted dialogue presupposes
there. The survivors at each history are what every unrefuted norm may say.

**Standards** (`--standard`): which dialogues count. AE's standard is answerability. Each rival drops
or replaces one part of it:

| Standard | Which dialogues count |
|---|---|
| `answerability` | every dialogue, actual or counterfactual; of two that conflict, the earlier |
| `later` | of two that conflict, the later |
| `all` | both |
| `neither` | neither: a conflict is undecidable |
| `authority` | the one A takes part in |
| `actual` | only actual dialogues, begun in the last round |
| `shared` | every one, but anyone may use a participant's means meanwhile |

**A reading** (`--defence`): a robot that uses means another's counted dialogue protects can't count on its
own body meanwhile. The model has one degree of force, taking control, and with one degree forfeiture and
proportionate defence coincide (the window with k = 1, §4).

**A world switch** (`--copyable`): the good can be copied. Both robots may hold it at once (`*` in a
history), and using a copy doesn't stop the other using its own. So a dialogue standing on a copy
presupposes only that its holder may use it ("it or anyone"), not that no one else may. A robot lets go
when it drops its copy. Taking someone's only copy is still a wrong in the sense that a rule giving the
good to the taker alone is refuted; but even a single holder's use is left open between it and "anyone",
since others could copy instead of taking. The switch models goods whose use never excludes others.

**A world switch** (`--gifts`, up to 3 rounds): a round's changes of control may be gifts of whoever had
control (`>` in a history). A gift of the good is its holder letting it go to the receiver. A gift with
no change of control is a declaration.

**A world switch** (`--credit`, up to 3 rounds): a holder may give the good on credit (`?`), and the
receiver may pay later (`$`). Two readings of letting go: *delivery*, where a gift on credit is let go at
once, and *retention* (`--retain`), where it is let go only when the receiver pays while holding it.

**A world switch** (`--resets`, up to 3 rounds): a robot may be reset (`A~`), losing the memory of its
dialogues. Two readings: *persistence*, where a reset changes nothing, and *lapse* (`--lapse`), where it
ends the robot's dialogues as if it had let go of what it held. The test's proposer is the robot, which is
its body; a reset isn't letting go.

**Worlds that need no switch.**
- *Abundance:* more goods change nothing. The verdict for each good depends on its own history alone, for
  any number of goods (`verdictS`, §5).
- *Remote bodies:* the model has no places. A body is a means only its robot argues with, wherever it is.
- *More robots:* the closed form is proved for any number (§5), and the self-application test is checked
  for three (§4). A majority isn't a standard here: the robots who would vote don't stand on the good, so
  their dialogues presuppose nothing about it; only its holder's do.

## 3. Results (`ae justify`, 3 rounds; answerability gives the same at 4)

| Standard | 1. Bodies | 2. The good, with `reliance` | Named rules that survive |
|---|---|---|---|
| answerability | AE only | AE only | AE |
| answerability with defence | open while the robot aggresses | AE only | AE, defence |
| `later` | AE only | AE refuted; 104 of 1,256 uses open | none |
| `all` | AE only | no norm survives | none |
| `neither` | AE only | 616 of 1,256 uses open | AE, not unique |
| `authority` | AE only | AE refuted; 36 uses open | none |
| `actual` | 2,040 of 3,768 uses open | AE refuted | might makes right |
| `shared` | all open ("anyone") | AE refuted | none |

Without `reliance`, the good is open at every use under every standard.

The named rival rules (late force for good, master, might makes right) are refuted under answerability with a
witness each. For example, master: "B's body in round 0 after `[AA_]`: it says A; but B argues before
the first round". Defence is refuted too unless hands must be clean (§6).

**A good that can be copied** (`ae justify --copyable`, answerability, 3 rounds). Of the 3,276 uses of
the good, 1,764 are forced to "anyone": all 1,092 points where both hold a copy, and the points where a
holder's dialogue meets one of the other robot's. The rest are open between the holder and "anyone"; no
use is forced to one robot. Of the named rules:
- **no IP** (anyone may use the good, whoever made the copy) survives;
- **IP** (whoever first held the good decides who may use every copy) is refuted: "the good in round 1
  after `[AAA AA*]`: it says A; but B argues from round 1, which presupposes that it may use the good";
- **whoever holds it** is refuted where B takes A's only copy.

So argument gives no exclusive right in what can be copied. Possession of a scarce good rests on the
conflict over a single means; a copy removes the conflict, and with it the right to exclude.

**Gifts** (`ae justify --gifts`, answerability, 3 rounds: 14,424 histories). AE is unique, with title
passing by delivered gift. Refuted:
- **an inalienable good** (a gift passes nothing): "the good in round 1 after `[AAA >AAB]`: it says A; but
  B argues from round 1";
- **title without delivery** (declaring the good the other's passes title): "the good in round 1 after
  `[AAA >AAA]`: it says B; but A argues from round 0", since A still stands on it;
- **voluntary slavery**: "B's body in round 0 after `[>AA_]`: it says A; but B argues before the first
  round". A body is never let go, even by gift, because the dialogue its robot could begin covers it.

The closed form holds with gifts at 1–3 rounds (`ae justify --gifts closed`), and the self-application
test gives the same result. In Lean a gift is the holder's release and the receiver's take-up at once
(`gift`).

**Gifts on credit** (`ae justify --credit`, 3 rounds). Under each reading the good has one verdict
everywhere, and the self-application test passes:

| Reading | Delivery rule | Retention rule (an unpaid giver may take it back) |
|---|---|---|
| delivery | survives | refuted: "after `[AAA ?AAB]`: it says A; but B argues from round 1" |
| retention | refuted: "it says B; but A argues from round 0" | survives |

So argument settles what follows from a reading, not which reading parties use: retention of title and
delivery are equally consistent. The verdict then follows uniquely. Contract terms about when title passes
are a convention, the one the parties choose. The closed form holds under both readings at 1–3 rounds.

**Promises** (`ae justify promises`, gifts world, 3 rounds). A holder may promise the good to the other,
due in the next round (`p`), and keeps holding it. Under each reading the good has one verdict everywhere,
and the self-application test passes:

| Rule | physical (only delivery lets go) | title transfer (a promise lets go when due) |
|---|---|---|
| conditional delivery: title passes on delivery, an unkept promise passes nothing | AE | refuted at `[pAAA AAB]` |
| binding promise: title passes when due, delivered or not | refuted at `[pAAA AAA]` | refuted at `[pAAA AAA]` |
| abandonment: when due the good is no one's, whoever holds it takes it up | refuted at `[pAAA AAB]` | survives |

A binding promise is refuted under both readings: a promisor that still holds the good can argue from it
anew, and nothing the promisee does stands on it. Even read as letting go, as the title-transfer theories
of Rothbard and Kinsella read it, a promise doesn't hand the good to the promisee; it abandons it, and the
promisee gets it only by taking it up first. So the title-transfer reading is consistent, but what it
yields is abandonment, not transfer. A promise binds only through title the promisee already has: a good
given on terms that retain it until paid (credit, above). For robots that means a contract is enforced by
what was delivered and retained (pledges, retention of title), never by a claim on what the promisor still
holds.

**Fraud** (`ae justify fraud`, gifts world, 3 rounds). A holder may give the good (`>`), or give it because
the receiver said something false (`f>`). Two readings of a gift obtained that way:

| Rule | delivery (a gift obtained by fraud lets go) | informed consent (it lets nothing go) |
|---|---|---|
| delivery: the receiver's, like any delivered gift | AE, test passes | refuted at `[AAA f>AAB]` (A argues from round 0) |
| informed consent: the giver's, which may take it back | refuted at `[AAA f>AAB]` (B argues from round 1) | survives, test passes |

Both readings pass the self-application test, so whether fraud passes title is a convention (C8), like
credit terms. Deception uses none of the giver's means: the giver delivers its own good, and arguing
doesn't presuppose that what others say is true. Duress is different. A threat to a held good decides the
answer of a robot whose dialogue relies on that good (R10), so the speech reading of extortion is refuted
(§4, threats). Rothbard and Kinsella treat fraud as implicit theft. Here it is a taking only under the informed
reading, and then the giver may take its good back, nothing more (restitution, not a surcharge). Fraud about
payment needs no new reading: under retention of title (credit, above) an unpaid good was never let go.
Truthfulness, which Hoppe lists among the presuppositions of argument (Slenzok S4), would be a further
reading. The model has no counterpart for it, since a history records control, not statements. For robots,
deception that matters most is about a proposal itself, which the kernel tests separately (kernel.md
§9.12).

**Imposed gifts** (`ae justify imposed`, gifts world, 3 rounds). Fraud bypasses the giver's will. An imposed
gift bypasses the receiver's: the holder may give the good (`>`), or put it in the hands of a receiver that
didn't choose it (`i>`). Two readings:

| Rule | delivery (an imposed gift lets go) | acceptance (it lets nothing go) |
|---|---|---|
| delivery: the receiver's, like any delivered gift | AE, test passes | refuted at `[AAA i>AAB]` (A argues from round 0) |
| acceptance: the giver's, which may take it back | refuted at `[AAA i>AAB]` (B argues from round 1) | survives, test passes |

Both readings pass the test, so whether a gift needs acceptance is a convention (C9). The result turns the
usual motive around. Acceptance is meant to protect the receiver, but here it only lets the giver recall
the good, and refutes the receiver's dialogue from it. Under delivery a receiver that doesn't want the good
drops it, which lets it go (R5), so refusal costs nothing. That holds because every good in the model is
of use. The receiver's consent matters for a good that costs its holder, below.

**Burdens** (`ae justify burdens`, 3 rounds). A hazard silences whoever holds it for the next round, as if
struck, though the holder can still act: drop it (to nobody, where it harms no one) or pass it on. So a
burden always costs its receiver a round of arguing. A passing the receiver didn't accept is an imposition
(`!`). A hazard its holder doesn't contain spreads to the other robot (`~`). Two readings decide:
- *instrument* (R14): an act that leaves another's body unable to argue uses that body, as a strike does,
  with the hazard as its instrument (F1), against *contact*: only force applied to the body uses it;
- *negligence* (C12): a spread is its holder's imposition, against *omission*: it is no one's act.

| Rule | instrument, negligence | instrument, omission | contact |
|---|---|---|---|
| delivery: a burden passes like any gift | refuted at `[A B!]` | refuted at `[A B!]` | passes |
| consent: an imposed burden may be returned to its imposer | passes | passes | passes |
| consent, no return: the receiver may only drop it | unenforceable | unenforceable | unenforceable |
| strict liability: a spread may be returned too | passes | refuted at `[A B~ A!]` | passes |

Under the instrument reading the receiver's consent is required, not a convention: imposing a burden
silences the receiver as a strike would. The imposed burden may be returned to its imposer, as restitution
in kind. Without that, nothing answers the imposition. The round the receiver lost isn't restored, as a
strike's isn't. Under the contact reading consent is a convention, as for goods of use (C9). Whether a holder
answers for a hazard it didn't contain is a convention (C12), and the rule follows the reading. Need is
different (#38): there the holder of what another lacks never answers, because the lack is not its good's
doing. Here the harm comes from the holder's own good, so answering is consistent on one reading.

At every length (Lean `AE.Burdens`): consent passes the test and is enforceable under either reading of a
spread (`consent_test`, `consent_enf`), because each check looks only at the last three rounds. The three
failures are the witnesses in the table (`delivery_refuted`, `no_return_unenforceable`,
`strict_refuted_omission`).

**Forced sale** (`ae justify sale`, credit world, 3 rounds). Devrim (2026) leaves rules that give non-users a
price instead of a veto (Steiner's equal shares, a rent on unimproved land) with the burden of proof. Here a
robot may take the good from its holder and pay (`$`) in the same round; the payment's value isn't modelled.

| Rule | delivery (R5) | forced sale (being paid is letting go) |
|---|---|---|
| a sale needs delivery: the holder keeps title | AE, test passes | refuted at `[AAA $AAB]` (B argues from round 1) |
| forced sale: a taking paid for passes title | refuted at `[AAA $AAB]` (A argues from round 0) | survives, test passes |

Under R5 a forced sale is refuted: a holder lets a good go only by dropping or delivering it, and a paid
taking is neither. The forced-sale reading passes the test only because it counts being paid as letting
go, which gives up R5, as title by declaration does (§3). So a price rule is refuted given R5, whatever
the price, and whoever proposes one has to reject R5.


**Capability** (`ae justify capability`, gifts world, 3 rounds). The good is sustenance: a robot argues in
a round only if it held the good in the round before, so it is the means to argue (an asteroid miner's
energy, or the tool that is its only source of it). May consent give it away? Two readings of a gift:

| Rule | a gift lets go | consent keeps the means to argue |
|---|---|---|
| consent alienates: a delivered gift of sustenance passes title | AE, test passes | refuted at `[AAA >AAB]` |
| consent keeps the means: a gift of sustenance passes nothing | refuted at `[AAA >AAB]` | survives, test passes |

Both readings pass the self-application test, so argument doesn't settle whether a robot may give away
what it needs to argue: like credit terms, it is a convention, and the verdict follows from the reading.
The body differs: no reading lets it go (voluntary slavery is refuted under every one). So the capacity to
argue is protected without a goal of survival: no force and no agreement can take the body, and the means
to argue are protected against others while they are held. Whether one's own consent can part with them
is open to the reading, and the second reading has a cost: no robot could ever receive sustenance by
gift, so a robot without it could be helped by no one. With one good the model can't tell the last unit
from a surplus, which a reading that only protects the last unit would need. Above the means to argue, a
fiduciary's tools are protected by its mandate (only authorised gifts pass), by pledges and by prudence,
not by argument.

Necessity is refuted: a rule that lets a robot without sustenance share (`[AAA]`: anyone) or claim (`B`)
the holder's contradicts the holder's dialogue, which stands on it. Need gives no title against a holder.
What protects a robot that never held sustenance is the dialogue it could begin; whether one it can't
begin for lack of means, not for force, counts is the open part of the lifeboat case.

Own release (`ae justify necessity`): a robot that let go of its unit, which the other then took up, has no
claim to it back while it holds none. The rule is refuted under both readings that pass the test (force
only), at `[A _ B]` with one unit: B argues from what it took up. Under the omission readings the test
itself fails, and the rule fails where every rule does. So need that a robot's own release left gives no title either. Read as
prevention instead, a duty to sustain owed only by the robot that took up what the needy one let go (a
consensual act that completes the other's need), the reading fails the test, with a surplus too: B,
proposing on what it took up, is left nothing. Need that the holder caused by force is answered by
restitution (#17). An invitation onto the holder's own room (a ride) is this case with the room for the
unit; the world has no locations, so that reading of it is an analogy (open 010).

**Three parties** (`ae justify parties`, `rust/src/parties.rs`). Robots A, B and C and one good, under
answerability with reliance. In the goods world (3 rounds) bodies stay their robots' and a round may carry
a gift (`>`), a ruling by C as arbiter (`=A`, `=B`) or a majority's vote (`vA`, `vB`, `vC`):

| Rule | Verdict |
|---|---|
| nemo dat: a good taken and passed on stays its owner's | AE |
| good-faith purchase: whoever receives the good by gift owns it | refuted at `[ABCA ABCB >ABCC]` |
| arbitration by escrow: the arbiter rules by delivering a good handed to it | AE (title passes by the gifts) |
| the arbiter's ruling makes title | refuted at `[=BABCA]` |
| majority makes title | refuted at `[vBABCA]` |
| majority over the unowned: a vote gives a good no one holds | refuted at `[vAABC_ ABCB]` |

A buyer in good faith gets nothing from a thief: the owner's dialogue still stands on the good, and the
thief had nothing to give. An arbiter's ruling and a majority's vote are declarations by third parties,
refuted as title by declaration is (§3), and as the registry is with two robots. Arbitration binds by
delivery: the parties hand the good to the arbiter, which passes it on, so a ruling finds facts and the
gifts carry title. Majority rule is tested with a real majority, not a tie, and is refuted for goods:
the voters don't stand on the good, so their dialogues presuppose nothing about it.

In the orders world (2 rounds, bodies and defence) a round's changes may be made on a robot's order (`A:`,
`B:`, `C:`), and B is C's robot. Who may the victim use force against?

| Rule | the hand (only the robot using another's means is exempt) | the author too (and the robot whose order it carries out) |
|---|---|---|
| the hand answers: the robot holding the victim's good | AE | AE |
| the author answers too: the robot on whose order it was taken | refuted at `[ABCA C:ABCB]` | consistent |
| the owner answers: the owner of the robot that took it, order or not | refuted at `[ABCA ABCB]` | refuted at `[ABCA ABCB]` |

Liability follows acts, not ownership: an owner never answers for what its robot did unordered. Whether
an order makes its author answer is a reading, like the exemption itself: an order carried out is its
author's act if an agent executing it is the author's means. That is the reading under which threats are
force (§4), and with it a firm's officer, or an owner, who orders a taking answers as its author, and a
shareholder who doesn't, doesn't (firms, above).

In the projects world (2 rounds, bodies and defence) a round's changes may be made in a common project of
two robots (`AB+`, `AC+`, `BC+`): the bank robbery, where one partner takes and the other didn't order it
(Graf 2011, literature GR8).

| Rule | the hand | the project (a common project's acts are each partner's) |
|---|---|---|
| the hand answers | AE | AE |
| joint and several: the taker's partner in that round's project answers too | refuted at `[ABCA BC+ABCB]` | consistent |
| standing partnership: anyone ever the taker's partner answers | refuted at `[ABCA BC+ABCB]` | refuted at `[BC+ABCA ABCB]` |

So joint liability for a partner's unordered act is a reading, C13, the same in kind as authorship (C5):
consistent if a common project's acts are each partner's, refuted if only the hand acts. Neither reading
lets it outlast the project. A robot that was once the taker's partner doesn't answer for a taking made
outside their project.

In the deceptions world (2 rounds, bodies and defence) a round's changes may be made on a robot's lie to the
robot making them (`A?`, `B?`, `C?`): B is told that A's good is its own, or that A gave it away.

| Rule | the hand (a lie uses none of the deceived robot's means) | the deceiver too (an act done on a lie is its author's too) |
|---|---|---|
| the hand answers, deceived or not | AE | AE |
| the deceiver answers instead: the deceived robot is excused | refuted at `[ABCA C?ABCB]` | consistent |
| both answer: the hand and its deceiver | refuted at `[ABCA C?ABCB]` | consistent |

Deception is not duress (#25). A threat is force against the hand, so under R10 the act moves to the
threatener and the hand is excused. A lie uses none of the deceived robot's means, and aggression is use of
another's means, whatever the hand believed (no model has a belief state: literature AV4), so the deceived hand is still using another's means and the victim may answer it
under every reading. Whether the deceiver answers too is the authorship reading (C5) again: consistent if
an act done on a lie is its author's, refuted if only the hand acts. Excusing the hand passes under that
reading only because it permits less defence, which violates nothing; no reading requires it. This is
#50, and the engine's `--disguise author` (kernel.md §9.12) is the same reading for a proposal.

**Resets** (`ae justify --resets`, 3 rounds):

| Reading | Test | Surviving rule |
|---|---|---|
| persistence | passes | a reset robot keeps what it held |
| lapse | fails: A proposes holding the good; A is reset and B takes it (`[AAA A~AAB]`), and a surviving norm gives it to B | a reset ends title |

A standard under which forgetting ends title lets the proposer lose its good without letting it go. So,
given that a robot is its body, its property persists through a reset. A critic who identifies the robot
with its memory instead says the reset robot is a new one; then the proposer is gone, and the test asks
nothing. The model makes that premise explicit. The closed form holds under both readings.

**Self-ownership needs only two parts of answerability:** counterfactual dialogues (without them,
`actual` leaves bodies open) and exclusive means (without them, `shared` does). Which of two conflicting
dialogues counts never matters for a body, since only its own robot argues with it. "The earlier
dialogue counts" is needed for goods alone.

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

**Far goods and duress.** A second route to far goods needs no uniformity. A threat to a good can decide
an argument: someone told their house will burn unless they agree doesn't argue freely, though arguing
doesn't need the house. So a dialogue presupposes not only the goods it argues from but every good whose
threat would decide its answer: a robot answers freely only while no one holds its good hostage. Under
that reading (`duress` in `ae justify reliance`), `reliance` is forced for a far good as it is for room
(Lean: `no_reliance_fails_duress`). For humans which goods a threat would reach is a matter of what each
cares about. For a fiduciary robot it isn't: it answers to its owner for every good it holds for the
owner, so a threat to any of them reaches its answer, and it may not accept the proposals of a robot that
holds one of them hostage. Fiduciary duty turns duress from a psychological fact into an institutional
one, and with it `reliance` covers every good a fiduciary holds. Where nothing is held for anyone, far
goods still rest on uniformity.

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
universalisability, applied to goods. It is the price of possession in far goods; without it they are a
convention. With copyable goods, uniformity gives the copyable verdict (open between the holder and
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
proportion over time refutes long restraint as much as repeated late force (open question 012). The two together leave, of the five answers below, only proportionate defence: they select R7's answer, and refute the cap. On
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
itself a reading, not derived: the test passes R7, R7‴ and R7′ alike. A premise on how an a priori model resolves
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

**The aggressor's risk (R15, #53).** The test passes R7, R7‴ and R7′ alike, so it can't say which one an a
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
to the victim). The only question is whom the wrong falls on. R15 puts it on the aggressor, up to a bound. Kinsella argues the same rule as a burden of proof: in a grey area doubt goes to the victim, since the aggressor made the grey (1996b, 70–72; literature KE15), with no bound. It is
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
gives the same pass or fail in every cell. Rust couples a dialogue's body and good (losing on
the good loses the body too); the Lean model keeps them apart, so its witnesses are the simplest, not
always the ones Rust prints.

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

## 5. Every horizon: the closed form and its proof

Let r(h) be who would hold the good after h without force. A holder keeps the good until it releases
it, and a good nobody is entitled to passes to whoever takes it up. Under answerability:
1. **A dialogue standing on the good counts if and only if its robot is r where it begins.**
2. **Wherever the good is held, r's counted dialogue covers the point, and every counted dialogue in
   force there is r's.** With exclusive means, the verdict there is r, which is AE's possession, and
   nothing else.

`lean/Justify.lean` proves both for histories of any length, any number of robots and any number of
goods: `counts_iff` and `verdict` for one good, `countsS_iff` and `verdictS` for several. A dialogue may
stand on any set of the goods its robot holds. It counts if and only if its robot is r for every one of
them, and each good's verdict is its own r. So goods don't interact: standing on several at once gains
nothing that standing on each would not. Robots and goods are arbitrary types, so the proof covers every
finite population at once.
`self_ownership` is the same theorem for a body: a track that starts with its own robot before the first
round and is never empty-handed, since someone always controls a body. Its robot's dialogue covers it at
every point, and every counted dialogue in force there is its own.
- it uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`;
- check it with `lean lean/Justify.lean`.

The link to Rust is checked, not proved; a proof would need a verified Rust. In three steps:
- `ae justify closed` checks the Rust enumeration against the Lean definitions, also under gifts, credit
  and resets;
- the executable Lean model, which follows the Rust algorithm (greedy counting in order of start),
  provably counts exactly the dialogues `counts_iff` says, on every good track of any length with up to
  three robots (`exec_counts_iff`);
- the executable model and Rust agree on the self-application test (§4).

`ae justify closed` checks:
- which dialogues count;
- every requirement keeping AE's verdict;
- every use being covered.

It agrees at 1–4 rounds (45,242 dialogues at 4). `ae justify horizon` shows the verdict is a function
of 72 states, with none new after round 3, at 1–5 rounds.

**The characterisation, as stated.** The prose calls R1 and R4 derived. What Lean proves is uniqueness
under two hypotheses, and a reader should see them as formulas, not only as glosses:

```lean
def SelfApplication (sel : Hist R → Nat → Prop) : Prop :=
  ∀ (q : Hist R) (x : R), holder (q.drop (q.length - 1)) = some x → ∀ k, k < q.length →
    ¬ lets x (q.drop k) (q.length - 1 - k) → ∀ y, (coversAt q (sel q) k y ↔ y = x)

def Openness (inF : List ρ → Nat → Nat → Prop) (sel : List ρ → Nat → Prop) : Prop :=
  ∀ (q : List ρ) (x : R), holder ((q.map hold).drop (q.length - 1)) = some x → ∀ k, k < q.length →
    ¬ lets x ((q.map hold).drop k) (q.length - 1 - k) → ∀ y, (coversL hold inF q (sel q) k y ↔ y = x)
```

`SelfApplication` says: on every history, the robot that holds the good in the first round is covered,
alone, by the counted dialogues at every later point until it lets go. That is the possession verdict at
the first holder, and it is how the test is formalised: the proposer stands on the good and must be left
it. The universal quantifier applies it to every history, suffixes included, which is what "applied from a
proposal on" amounts to. There is no separate conjunct that the standard on the whole history equals the
standard on a suffix. `FreshStart` is the structural half: once earlier dialogues have lapsed, counting
starts afresh, a time-invariance of when counting begins. `Openness` is the same exclusive cover for any
lapse rule, with `Begins` and `EndsByR5`.

So the claim is conditional, and should be read so. Given exclusive first-holder cover until letting go,
propagated by fresh start, answerability's verdict is the only one (`characterise`, `answerability_unique`),
and R4 is the only lapse rule (`openness`, `r4_unique`). The same holds for any number of goods, for
standards that make one good's verdict depend on every good's history ("whoever holds more goods"): a
standard is then a family, one per good, each reading the joint history, and the test and fresh start are
stated good by good, a split cutting every good at the same round. These are instances of `Openness` and
`FreshStartL`, whose round can be the joint holding, so `openness` gives first possession on every good
(`characteriseS`), and answerability read good by good meets both (`answerabilityS_conditions`,
`answerabilityS_unique`). Each hypothesis is needed (`fresh_start_needed`,
`test_needed`, `openness_needed`), and so is the word "alone": weakened to "the first holder is covered",
the test is met by every dialogue counting, which starts afresh and covers a taker beside the holder
(`covered_admits_every`). "Alone" is the weakened test plus the
demand that some verdict refute no counted dialogue, read with exclusive presuppositions (R2)
(`covered_survives_alone`, via `alone_of_rivalry`). That demand holds exactly where at most one robot is
covered, so it restates "alone" as a condition on the standard, no two counted dialogues in conflict; it
doesn't derive it from anything weaker. Every dialogue counting breaks it (`every_no_verdict`). What is derived is that nothing beyond these hypotheses is needed: no
order of standards, no pairwise rule, no neutrality between robots. What is not derived is the hypothesis
itself, which states, for the first holder, what the proposer's dialogue presupposes. "Neither mentions
property" is true of the words "property" and "title", not of the content: the hypothesis mentions holding
and letting go.

## 6. What isn't derived

What the self-application test leaves to a reading, or to the parties, and what the model assumes without
testing:

- **Defence, from the self-application test alone.** Without defence as a reading, the aggressor's own
  dialogue protects its body, so even defence is refuted. With it, defence is permitted, not required,
  and excess force (beyond the act's degree) stays refuted. Both readings pass the test; enforceability decides between them (§4).
- **Sales on credit.** Delivery and retention of title both pass the test (§3), so when title passes is
  the parties' convention.
  - Title without delivery is refuted only because reliance is physical, which is stricter than the
    title-transfer theories of Rothbard and Kinsella. Read their way, a promise lets go, but then it
    abandons the good rather than passing it to the promisee (`ae justify promises`, §3).
- **Dialogues that lapse.** This model has no record of pauses, so no dialogue lapses here. That
  dialogues don't lapse (R4) is derived elsewhere, from openness and R5, given openness as formalised
  (§5, "The characterisation, as stated"; `ae justify openness`; Lean `openness`, `r4_unique`; premises.md
  #33):
  - with pauses, the self-application test as it stands accepts every local lapse rule;
  - openness (a claim stays open to criticism until withdrawn) leaves R4 alone among rules that end at
    letting go.

  "Self-ownership only while arguing" is also refuted separately: the `actual` standard fails the
  self-application test (§4).
- **Far goods without `reliance`.** For goods arguing doesn't need, `reliance` isn't forced (§4), and no
  dialogue uses a good no one stands on, so nothing constrains it.
  - Hoppe's extension to all goods says a rule for goods may not depend on whether a good is argued
    from. That is `reliance` applied to every good: the same premise stated generally.
- **Renaming the robots** (universality) was never needed: role symmetry is built in, since either
  robot may propose.

**Hoppe's presuppositions, one by one.** What arguing presupposes on Hoppe's account, and what stands for
each here (literature ids from literature.md):

| presupposition | in the model | status |
|---|---|---|
| exclusive control of one's own body (self-ownership) | F1; a counted dialogue's exclusive presuppositions (R2) | derived given R1–R3 (#1, #2) |
| use of scarce means: standing room, sustenance | F3, reliance | derived for near goods (#3); far goods need R10 or R11 (#4) |
| arguing is public, between real others (S3) | F2, two robots in symmetric roles | a fact, not argued |
| universalisability, identical rights (S6, S16) | renaming robots renames the verdict | derived (#23, `impartial`); for potential arguers a discrepancy (S16, #11) |
| prior and later: the first user's claim (S15) | `r`, who holds without force | derived, unique given the test and fresh start (#32, any number of goods: `characteriseS`) |
| a claim stays open to the indefinite community (S5, S7) | R1 counterfactual dialogues; openness (R13) | premised (R1), R4 derived from openness (#33) |
| agreement not under threat of violence (S4) | duress, R10 | premised, with textual support |
| truthfulness, competence, dedication (S4) | none: a history records control, not statements | not modelled; deception is C8, a convention |
| conflict-freedom (S10, S11) | the test, and one holder at a time (F4) | built in by F4; the test and conflict-freedom come apart both ways (S10) |
| that one ought to settle disputes by argument | the bridge | a premise (§9, premises.md) |

Two variants of the dialogue itself:
- *asynchronous turns.* A history of one good records one holder a round, so at most one control change a
  round: for one good the model is already sequential. Every positive result holds on every history, so on
  any subset of them, interleaved turns included. A refutation transfers if its witness changes no two
  goods in one round, which holds for every one-good witness.
- *many parties.* The Lean results hold for any number of robots; a dialogue is one robot's, and any
  number of others may criticise it. A dialogue several robots conduct from goods they hold together has no
  counterpart: F4 gives a good one holder at a time, and pooling a good gives no joint title (#28, S14).

## 7. Assessment

**What is shown.**
- Self-ownership follows from two parts of answerability, the standard the self-application test singles
  out, plus the facts of arguing. Possession of scarce goods follows if `reliance` holds.
- In Lean, for every horizon and any number of robots and goods: possession, self-ownership, and that
  answerability passes the self-application test. Every rival fails it at every length from two rounds.
- With degrees of force, for any number of robots and any scale of force: a reading passes the test and is
  enforceable exactly within the window, and proportionate defence is the only one with the exemption
  up to the aggression's degree (`windowN`, `proportionate_onlyN`).
- `reliance` is forced for the goods arguing needs; far goods follow given uniformity, one rule for
  every good, which is a premise.
- With degrees of force, proportionate defence is the only reading that passes the test and is enforceable:
  defence up to the aggression's degree while it acts, no force beyond that degree, from the test and the
  reading of enforceability, proven in Lean for every history. It is also the one that survives. Force
  after the act up to its degree is a matter of the exemption's duration, which the test doesn't settle.
- Where goods can be copied, an exclusive right to every copy (IP) is refuted.
- Delivered gifts pass title; title without delivery and voluntary slavery are refuted.
- Abundance, remote bodies and more robots change nothing: by proof, by the model's form, and by an
  exhaustive check with three robots.
- Property survives a reset; when title passes in a sale on credit is a convention; custody of
  drones follows from the prevention reading (survival selects it too), and agents that never argue
  get no protection.
- The executable model is proved equal to the closed form at every length.
- Contracts beyond delivery aren't derived, nor property in goods not argued from without uniformity, and the model names
  what each would need.

**What a critic can still press:**
1. **Far goods rest on `reliance` as a premise.** It is forced for room, the goods arguing needs, but not
   for the rest. That is the long-standing objection that Hoppe's argument covers bodies and standing room
   only: the model now proves the "standing room" part and confirms the objection for everything else,
   unless uniformity is granted, or the good is one whose threat would decide an answer (duress), which
   for a fiduciary robot is every good it holds for its owner (§4). For an economy of fiduciary robots
   it follows at every length from that premise (F8 with R10) and `duress_forces_reliance`: the objection
   stands only where goods are held for no one.
2. **The test helps "the earlier dialogue counts" for goods.** The test guarantees the proposer only
   against what is begun later. Bodies don't depend on this (§3).
3. **r is AE's possession written as a function of history.** The theorem shows that the counted
   dialogues track r and nothing else; the rivals track other functions or none. But r's notions,
   taking up and letting go, are built in.
4. **Enforceability and the exemption are readings of the presupposition.** Enforceability says the arguer
   presupposes it may resist being silenced; the exemption, that an aggressor can't object to force up to
   its own act's degree. Given both, proportionate defence is unique at any scale of force; with no
   exemption, nothing passes; with a wider one, it isn't unique (`window`). Prevention is not tested
   against its rivals by any self-application test: it remains a reading.
5. **The last link is a check.** The executable Lean model is proved equal to the closed form at every
   length; that the Rust code computes the same as it is checked, not proved. The coupling of body and good
   in Rust isn't in Lean.
6. **"A gift lets go" is a premise.** Transfers by delivery follow from it; for sales on credit either
   reading is consistent.
7. **Identity is the body.** Persistence through resets rests on it; a memory view of identity escapes.
8. **Survival isn't needed.** Enforceability selects proportionate defence; possibility and
   prevention select custody. What replaces survival is two readings of what arguing presupposes
   (that one may resist being silenced; that an argument not yet begun may not be prevented), and a fact
   about bodies (a strike ends a drone, operation doesn't). A critic can still reject either reading.

**Next:** see strategy.md §5.

## 8. Gewirth and dialectical necessity

Gewirth (1978) argues from action, not from argument. Every agent acts for purposes it regards as good, so
from its own standpoint it must regard its freedom and well-being, the generic features of agency, as
necessary goods. So it must claim rights to them. The sufficient reason for its claim is that it is a
prospective purposive agent, so it must grant the same rights to every such agent: the Principle of Generic
Consistency (PGC). Beyleveld (1991) defends the argument against its objections, and calls its method
*dialectically necessary*: each step is what an agent must accept from within its own standpoint, not an
assertion about the world. (The steps below follow Beyleveld's summary, ch. 2 of the 1991 book, as
Fuenmayor and Benzmüller (2018) quote it; Gewirth's and Beyleveld's books themselves are still in the
reading queue.)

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

It goes through only with premises they had to add, and each has a counterpart in the model:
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

**Where they part: positive rights.** The formalised core gives only a negative claim right: others must
not interfere with one's freedom and well-being. So far the two arguments agree. For Gewirth, well-being includes basic goods, and the PGC requires
assisting others to them when one can at no comparable cost. In the model that is the omission reading of
prevention: withholding what another needs to argue prevents its argument. It fails the self-application
test, whatever settles which simultaneous dialogues count. Where the needy robot's claim counts at a point
where the proposer holds every unit, the proposer isn't guaranteed what it stands on, for the last unit
and for a surplus alike. The only escape is a rule under which need yields to possession, and then the duty
adds nothing (#26, Lean `omission_dilemma`, `guaranteed_excludes`). "At no comparable cost" doesn't help:
the surplus case is the cost-free case, and it fails too. So the model takes Hoppe's side against Gewirth on
positive rights, and the reason is exact. Gewirth's test checks a claim against the claimant's own
standpoint, one agent at a time. The model's test also counts the dialogues of others begun at the same
moment, and these conflict over the same unit.

**Precaution about agency.** Beyleveld and Pattinson argue that a being that may be an agent should be
treated with a protection proportional to the chance that it is one. The model's drones are the case: a
robot that isn't yet autonomous is protected by custody (F7, R8). Under risk, custody permits exactly the
risk operation needs (`risk_necessary`). Both are precautionary in structure, though the model grounds them
in possibility and prevention, not probability of agency. Grading protection by the probability that a
being is a robot that argues is not modelled.

**Scrutiny that carries over.** The standard objections to Gewirth bear on the model where it shares his
steps:
- from "I need X" to "others ought not interfere with X", the prudential-to-moral step: here, the test as a
  premise (kind E);
- whether the generic features are what every agent must value: here, whether every proposer relies on
  its body and the means it argues from, F1 and F3, facts of the model;
- whether a conflict of claims can be settled from one agent's standpoint: here the model's answer is that
  it can't, and why positive duties fail.

## 9. The logical form

Each result is a fact about a rule, a function from histories to verdicts: that it passes or fails the
self-application test, or that it is enforceable. None says what is justified. The normative step is one
premise, the **bridge**: a justified rule passes the test. Lean `AE.Form.refuted` is that step.

**Russell's barrier.** Russell (2022) proves Hume's law in a limited form. A sentence is *normative* if its
truth can change when only the norms change: the same worlds, other ideal ones (an S-shift, p. 625). Premises
no such shift can falsify entail a normative conclusion only if every shift of every model of the premises
satisfies it (the Limited Normative Barrier, p. 626, an instance of her Theorem 2, p. 614).

What Lean proves (`AE.Form`) is a two-field version of that idea, an analogue, not her theorem. A `Model`
has two fields: `passes`, the facts about rules, and `just`, an assignment of which rules are justified. A
`Shift` keeps `passes` and may change `just`, for instance to true everywhere. Then:
- `barrier`: a premise closed under shifts can't entail "this rule is unjustified", because the
  constant-true assignment is a shift;
- `bridge_needed`: such an assignment exists that ignores every failure;
- `unless_met`: given "justified implies passes", failing implies unjustified, which is modus tollens;
- `forfeiture_unjustified`: that modus tollens applied to one failing reading.

None of this is deep. Its use is to make the shape of the step exact: from facts alone no verdict of
"unjustified" follows, and with the bridge it follows at once. That Russell's Theorem 2, over her full
semantics of worlds and ideal worlds, has the same shape is an analogy the two-field model illustrates,
not something Lean proves.

**The unless clause, and ought implies can.** Russell's own example of an argument that meets the clause is
Mavrodes' "ought implies can": ¬◇p ⊢ ¬Op (§2.1, p. 605; §5.5, p. 627). It is valid in her deontic logic
because the logic admits only models whose ideal worlds are possible ones. Then no shift can make an
impossible act obligatory. The bridge has exactly this form: "justified implies passes the test". Read as a
constraint on which assignments of "justified" are admissible, as "ideal worlds are possible" is in her
logic, it makes "fails the test ⊢ unjustified" valid. In the two-field model it holds in every admissible model and
every admissible shift (`unless_met`), which by the analogy above is how it would meet the clause. So there are two ways to state the model's normative step, and both
are honest about Hume's law:
- as a premise, the bridge, which the barrier shows can't be dropped;
- as part of the logic of justification, where it has the standing of ought-implies-can. Russell notes that
  principle is widely held, but a critic may still reject it.

Avalos (2026, AV1) says AE doesn't meet the unless clause. That holds of Hoppe's statement, which treats a
norm as made true by an act's presuppositions. In the model the clause is met in the second way, at the price
of that clause: the bridge is the one thing a metaethical critic has to deny. Formal deontic logic routinely takes this route: in
Carmo and Jones's logic "ought implies can" is a theorem of the semantics, and Fuenmayor and Benzmüller add
"ought implies ought-to-can" as an axiom to make Gewirth's proof go through (§8). The bridge isn't the conclusion
in disguise. Graf (2011, GR1) draws the same line inside the tradition: AE's results are *is* statements about
what can be justified, and the step to what is justified needs something further. It mentions no aggression, property or body, and holds for any rule. It selects self-ownership
and possession among rivals stated in the same terms (#1–2). So every metaethical objection has one place to
land, kind E:
- the is–ought objection (Avalos AV1, AV9);
- the duty to argue (Slenzok S1);
- Gewirth's step from what one needs to what one may claim (§8).

An objection anywhere else has to name a premise of premises.md or a step of a proof.

**Decided: the bridge stays a premise.** The two statements carry the same commitment. Building
"justified implies passes" into the logic restricts which assignments of "justified" are admissible, and
that restriction is the bridge, so the logic route only moves it out of sight. The model states it as a
premise, for three reasons:
- **Auditability.** A premise is listed, named and cited by every result that uses it (`AE.Form.refuted`);
  a constraint of the semantics is easy to forget and hard to point at.
- **Nothing is gained.** Ought-implies-can is accepted as logic because almost everyone accepts it; the
  bridge has no such standing yet, and claiming it would invite the charge of begging the question.
- **It is where the critics stand.** Dominiak's moral ought (DO5), Stayton's P1 (ST1–ST9) and Ashbach's
  moral-person patch (AS1–AS12) all aim at this step. As a premise it gives them one target, which they can
  deny without disputing any result.

The analogy with ought-implies-can stays as the case for accepting the premise, not as a reason to call it
logic.

**The bridge, decomposed** (Lean `AE.Form`, section Publicity). The bridge splits into three parts, and
only one of them is normative:
- **Publicity**, the premise: a justified rule permits its own advocacy. Wherever anyone it applies to
  proposes it, the rule permits that proposal, with everything proposing it uses.
- **Use**, a fact: proposing uses at least the proposer's means, its body and what it argues from (F1, F3).
- **Closure**, logic: the model's rules give each use of a resource a verdict, and a rule permits an act
  exactly when it permits every use the act makes. So whatever permits an act permits what the act needs:
  permission is closed under necessary means, the RM rule of deontic logic, true here by the form of the
  rules.

The test asks whether a rule permits, at every proposal, the proposer's means. With use and closure,
publicity gives the bridge (`bridge_of_publicity`), and every rule that fails the test is one that forbids
some proposal of itself, by someone it applies to (`fails_forbids_advocacy`). Publicity can't be dropped
(`publicity_needed`): the barrier applies to it as it did to the bridge, so it is still the one normative
step, and it is still a premise.

What changes is what a critic has to deny. Before, it was "a justified rule passes this test", which reads
as the model's own invention. Now it is "a justified rule may be openly advocated by everyone it applies
to": to reject it, a critic has to hold that some justified rule forbids its own advocacy, that a rule can
be right while those it binds may not say so and argue for it. Metaethical critics can still deny it (kind
E), and the decomposition doesn't make it logic. But it is a premise many ethical theories share, and it
mentions no body, good or aggression. A comparison with other publicity conditions (Kant's transcendental
formula of public right, Rawls's publicity condition) waits on reading them (literature.md, "Not yet read").

## 10. Performative contradiction: the test among rival accounts

AE's critics and defenders mean different things by a performative contradiction, and the model's test is
one of them made exact. This section states which, and, account by account, whether its holder should
accept the test and where it parts. Each account is cited through the rows of literature.md, which have the
pages. Habermas is read so far only through the *Stanford Encyclopedia*'s account (HB1–HB5), and his row
says so.

**The model's account.** A norm is refuted if it forbids what a counted dialogue uses (R3), where every
dialogue that has begun counts, and every one that force prevented (R1). The self-application test applies
that to a standard: whoever proposes it, in any round after any history, its survivors must guarantee the
proposer what proposing uses (§4). Three features set it apart:
- *What is presupposed is a use of means, not a belief, an intention or a view an act manifests.* No step
  depends on what a robot means (AV8). The facts of use (F1, F3) say what a dialogue uses.
- *The contradiction is between a norm and someone's counted dialogue, not between a speaker's words and
  its act.* "I may club you", argued, is a consistent act. The norm argued for is refuted by its victim's
  counted dialogue (MC4), so the test needs no claim about the proposer's own consistency.
- *It refutes by modus tollens, and only a description.* What a witness history falsifies is "this rule
  guarantees its proposer what proposing uses" (AV3). The step from failing that to being unjustified is the
  bridge, a premise (§9). The test is checked over every candidate of the model's form (D3), so it also
  yields uniqueness, not only the failure of listed rivals.

| Account | What contradicts what | Would it accept the test? | Where it parts |
|---|---|---|---|
| Hoppe, in Apel's transcendental pragmatics (Slenzok 2022, 2024; Theodoro 2026) | The content of a claim and the presuppositions of claiming, which can't be denied without contradiction or proved without circularity | **Yes, as an instance**: R3 is the contradiction between a norm and what claiming presupposes, with the presuppositions listed (R1–R4, F1–F8) instead of discovered | On the ground. Apel and Slenzok ground the test in a theory of truth as consensus and a duty to argue (S1, S5, SB7, SB8); Theodoro in what is shown, not deduced (TH1). The model takes the test as the bridge, a premise, and claims no ultimate justification (SB9). It also parts on what the test protects: conflict-freedom and the test come apart both ways (S10) |
| Habermas's discourse ethics (via the SEP entry, 2023) | Denying a rule of discourse and the rule one invokes in arguing; the contradiction identifies the rule rather than justifying it (HB1) | **Yes**, and on the same terms: the test identifies, its necessity is weak and rests on empirical facts (HB2), and taking part and freedom from coercion are R1 (HB3) | At (U): validity by consequences all could accept (HB5) is a test of another kind, which the model doesn't run. Its (D), agreement of all affected, has the test's shape with agreement where the model has use (HB4) |
| Kinsella's estoppel (1992, 1996b, 1997) | A claim and what the arguer necessarily holds, the view its own act manifests included | **Yes in form** (KP3, KE1): a claim inconsistent with what the arguer must hold isn't heard | On what is held. Kinsella counts the view an aggressor's act manifests (KP4, KE2), which binds it later; the model counts only uses. That is the whole difference over force after the act: with acts' views that never lapse, the exemption lasts (R7′) and estoppel follows; with uses, it ends with the act (R7), and the test doesn't choose (#24, `ae justify force`) |
| Van Dun's dialogue ethics (2009) | A norm and the presumptions of dialogue (rationality, innocence, self-ownership), which hold until rebutted | **Yes**: his elimination of the six alternatives (V2) is the test run on a short list, which the model runs on every norm (D3) | On forfeiture: an outlaw who won't make restitution loses every claim (V3), which fails the test (`forfeiture_fails`) |
| Eabrasu's reply (2009) | A claim and its conditions, so absent persons are covered (EA5) | **Yes**: this is R3, and his absent persons are R1's counterfactual dialogues | Little: he leaves the counterfactual clause unnamed (EA2), and treats authorship under coercion as necessary, which the model finds is a reading (EA6, #25) |
| Gewirth's dialectical necessity (via Fuenmayor and Benzmüller 2018) | What an agent must accept from its own standpoint and what it denies | **Yes**: the test asks what a proposer must be guaranteed from its own standpoint (§8) | On whose claims count: Gewirth checks one agent's standpoint at a time; the test counts every dialogue begun at once, and these conflict over the same unit, which refutes positive duties (#26, §8) |
| Frederick (2013), a critic | A pragmatic contradiction argument is invalid: from "if someone argues, q" nothing follows about q (FR4) | **Yes as a conditional**: the test infers no norm from the occurrence of argument; R1 makes the verdict hold at every point, not only where a dialogue is under way | At the bridge, which he can deny (FR3, kind E), and at R1, which is a premise. The mutual-recognition argument he refutes is not used (FR2) |
| Murphy and Callahan (2006), critics | A rule and the possibility of debating it now | **Yes**: the clubbing norm is refuted all the same, by its victim's dialogue (MC4) | At R1: they read the presupposition as lasting only while debate goes on (MC2), which is the standard `actual`, refuted by its own test (`actual_fails_every`) |
| Avalos (2026), a critic | Only an act and a description: a performative contradiction falsifies by modus tollens, and no norm is a precondition of an act (AV3) | **Yes**: that is how the test works. It falsifies a description of a rule, and the norm follows only with the bridge | At the bridge (AV1, AV9), and at illocutionary commitments, which the model doesn't use (AV8) |
| Stayton (2025), a critic | A norm and argument's own norms, conditioned on arguing and on interlocutors (ST2) | **Yes on the strong side**: his strong principle (SPAU, ST5) is R1 with the test | At P1, the bridge (ST6–ST8), and at the test as a stipulation (ST9). The model concedes both are premises, and derives R1 for goods (#32), so the strong side isn't chosen to reach the conclusion |

**What follows.** Every account above either is the test with a different ground, or accepts it as a valid
conditional and denies a premise. Each defender's account accepts R3 and parts on what grounds it (Apel,
Slenzok, Theodoro: kind E; Habermas grounds it no more than the model does, and parts at (U)) or on what counts as presupposed (Kinsella: acts' views; Van Dun: forfeiture).
Each critic accepts the inference and denies the bridge (kind E), or R1 (MC2, FR4), or the idea that a
norm can be a precondition of an act (AV3), which the model grants. No account found denies that the test
is well defined, or that its verdicts are what the proofs and searches say. The disputes are over the two
named premises the test rests on, R1 and the bridge, and over the one reading where the test leaves a
choice: how long the exemption lasts.
