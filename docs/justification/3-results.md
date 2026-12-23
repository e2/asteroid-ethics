<!-- Part of the justification model: ../justification.md is the index. -->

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
| a levy: C, the collector, owns a good it takes from the robot entitled to it | refuted at `[ABCA ABCC]` |
| a levy by vote: a majority's vote for the collector makes the good C's | refuted at `[vCABCA]` |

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
shareholder who doesn't, doesn't (firms, above). The table's test can't choose between the two readings. #180 does,
from the premise that carries liability and one more reading: everyone that chose the loss owes the whole, whoever's hand did it.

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
