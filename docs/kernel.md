# A coordination kernel aligned with argumentation ethics

Status: research model. Every claim below about safety is checked by exhaustive enumeration in `rust/`
(the `ae` program). A claim marked *closed* holds for every horizon: the set of reachable states is closed
under one more round, and no state in it fails.

---

## 0. Question

Autonomous units (robots) share scarce resources and must coordinate. Some of them may be
**dysfunctional** (D): broken, infected or malicious, which comes to the same thing because only behaviour
counts. A D may do anything a unit can do. Nobody knows which units are Ds.

> Is there a set of rules that (a) every unit can justify to every other without contradiction, as
> argumentation ethics (AE) requires of law, and (b) is enough, in a world with dysfunctional units, for the
> functional units to keep coordinating, never to be turned against each other, and to end the influence of
> every aggressor?

The kernel answers with five layers, of which only the first is law. The law has a derived core and
conventions consistent with it:

| Layer | Content | Status |
|---|---|---|
| **Law: core** (§3.1, §3.2) | No aggression: every unit owns its body. Property by first use, kept until it is let go. | derived from the presuppositions of argument (justification.md §1); property in goods only with `reliance`, the contested premise |
| **Law: conventions** (§3.2–§3.6) | Restitution, by seizure if needed. Contracts as transfers of title. Claims pass by will. Force only against proven aggression, with the burden of proof on whoever uses it. | defence up to the aggression's degree is derived with enforceability (justification.md §4); restitution, wills and the burden of proof are consistent with the core, not derived from it, and transfers depend on what counts as letting go (justification.md §6) |
| **Contract** (§4) | Directed promises between named units (*cover*, *defer*), backed by pledges. Defence as a service. | chosen by the parties |
| **Prudence** (§5) | How a unit protects itself: evaluate proposals (K2), accept only norms that survive losses (J3), stop aggressors (K7), use force only on proof all can see, cut ties, pardon only when safe. Ignoring it breaks no law; it costs the unit itself. | chosen by each unit |
| **Character** (§6) | What makes a unit functional beyond law and prudence: it keeps its promises, defends, stands down when asked, and takes its turn proposing. Lawful units without it can be added (§9.8). | the definition of "functional" |
| **World** (§1) | What the setting provides: rounds, observability of violence and possession, force that works, few aggressors. | facts, not norms |

The enumeration shows that a world as in §1, with units that follow the law and are prudent, never fails
(§9). It cannot show that law alone is enough. AE says what a unit may justly do, not that doing it
suffices; that part rests on the world and on character (§10).

**The criterion is justice, not survival** (§8.1). Part (b) of the question is kept as corroboration: a
community can survive under a rule the justification model refutes under R7 and R7″ (a surcharge, §9.12), and lose every
member without anyone acting unjustly (§9.9). What the engine must show is that its members never use force the
law doesn't permit, checked at every step, not by counting scenarios.

---

## 1. The world

| ID | Assumption |
|---|---|
| W1 | **Rounds.** Time is discrete. In a round every unit may make one proposal, answer, and act. |
| W2 | **Scarcity.** Units live on their own cells and spare parts. Working together lasts longer than working alone, so coordinating is worth it, and idleness consumes only what is one's own (it is no aggression). |
| W3 | **Record of acts** (`--record`). Possession is observable: everyone sees who holds what. Violence is observable: everyone sees a kill or a disabling and who did it. Variants: only violence is seen by all (`violent`), or only the victim sees (`private`). No other shared record exists: nothing records proposals, answers or who agreed to what. W3 has two parts (§11): *integrity*, that no unit can alter or forge an entry (with W9), and *coverage*, which acts get an entry at all. The variants weaken coverage. Failed integrity reduces to testimony, the `private` case |
| W4 | **Force works.** Any unit can disable or kill any other, and it always succeeds. A disabled unit keeps its body and its memory. |
| W5 | **Few aggressors.** There are `nd` dysfunctional units among `nf` functional ones (`--nf`, `--nd`), with fewer Ds than functional units by a margin (§9.5). |
| W5' | **Lawful units** (`--nl`). Units that never aggress, and otherwise do as they like: they answer as they please, break promises (losing their pledge), propose anything, cut ties, and defend only if they choose to or are paid to. They have no character (§6). |
| W6 | **Open population** (`--late`). A D may be present from the start or enter at the start of any round, as a member with no history. |
| W7 | **Visible preparation** (`--prepared`). Optional: a kill needs a preparation in the round before, which others can see (arming). Without it a kill comes without warning. |
| W8 | **Honest mistakes** (`--slips N`). Optional: a functional unit may by mistake take something, break a promise, or look as if it prepares a kill, up to N times. |
| W9 | **Signatures.** Every act and proposal is attributed to its author; signatures can't be forged. Testimony can still be false. |
| W10 | **Compromise by acceptance.** Some proposals, once accepted, compromise the unit that accepts them, as malware does: it stops defending, kills, destroys itself, accepts everything, or stops taking part (§5.1). This is a fact about the machines, not a wrong done by the proposer: proposing is speech (§3.1). Proposals are **transparent**: a unit can see what an item does before it accepts it. A disguised item breaks this assumption; `--disguise` tests what happens then (§9.12). |
| A8 | **Justified force first.** Within a round, defence against a revealed aggressor takes effect before anything else; the events of a unit stopped in that round are void. This is a fact about timing that can be switched off (`--without A8`), see §9.2. |

There is **no common knowledge**. No unit knows who is functional, and no rule or check uses the
difference between F and D: inheritance, proof and the count of members all treat every unit alike.

## 2. Units and norms

- **Unit**: F1..Fn are functional, L1.. lawful (W5'), D1, D2 dysfunctional. A unit is **alive** until it is
  removed. At most two units are lawful or dysfunctional.
- **Revealed**: a unit whose aggression is proven (§5.6). It will be stopped at the start of the next round.
- **Disabled**: stopped by force for the current round. It can't act, but keeps its body, its property and
  its claims, and is free again in the next round.
- **Outside**: a unit that no member deals with any more (§5.4). It keeps its body, property and rights.
- **Member** (working unit): alive, not revealed, not outside.
- **Tasks** come in `classes` (`--classes`). Each class of tasks must be handled by someone.
- A **norm** is a directed promise `(holder, bound, kind, class)`: the bound unit promised it to the holder.
  (In the justification model, justification.md §2, a norm is a verdict on who may use each resource.)
  - `cover`: the bound unit will handle the class for the holder;
  - `defer`: the bound unit will leave the class to whoever covers it, and not work on it itself.

  A norm comes into being only when its bound unit accepts it. Only its holder can end it alone (a
  **waiver**). The bound unit can end it only by breaking it, or by cutting its ties with the holder, and
  either costs its pledge (§3.4). In the model only the agents (lawful units and Ds) give a pledge (`--pledge`).
- A state is **safe** when every class is handled by a member: covered by someone, or deferred by nobody.

---

## 3. Law

The law is what any unit may enforce against any other. It follows from the norms that every argument
already presupposes (AE): self-ownership of the arguer, and with it the ban on initiating force.

### 3.1 Aggression

**Aggression** is initiating force against a unit or its property without its consent: killing or disabling
it, or taking what it owns. Nothing else is aggression. Proposing, refusing, staying silent, breaking a
promise (beyond its pledge), cutting ties and idling are not. A proposal is transparent (W10), so whoever
accepts one consents to what it does. Whether a deceived acceptance is consent too is a convention for
goods (fraud, justification.md §3); for a unit's own control, §9.12 tests both answers.

### 3.2 Property

Every unit owns its body and its cells. An unowned resource belongs to whoever first puts it to use, and
stays theirs until they abandon it. Property changes hands only by consent: gift, exchange, loan, pledge,
or will. (The engine models cells, takings and claims; it does not track who owns which task.)

### 3.3 Restitution and proportional force

An aggressor can't consistently object to force that only stops it and restores what it took (proportionate defence).
In the justification model, defence up to the aggression's degree is derived: it is the only reading of
answerability that passes the self-application test and is enforceable (justification.md §4). With two goods
(`ae justify restitution`), restitution in kind is required; seizing other property of the aggressor's while
it withholds what it took (below) is consistent if an aggressor's exemption covers its goods while it
aggresses, as it covers its body: a reading, like the exemption.
The engine doesn't track goods, so a seizure from a D's pledge in the round after a taking covers two
cases. If the D still holds what it took, the seizure answers an act in progress (substitute restitution,
the reading just named). If the D consumed it, the seizure is compensation after the act, and needs
liability (R7″: the exemption lasts for the aggressor's goods, up to the damage; `ae justify
compensation`). E4 caps every settlement at what was taken, which is that bound. So the engine's
settlements rest on R7″ for goods, never on the lasting exemption R7′, and they take no surcharge.
The justification model refutes excess force (beyond the act's degree) under every reading, and force after the act up to
it, of the body (late force) or in goods (a surcharge, justification.md §4), under R7 and R7″; it is consistent only
under the lasting exemption R7′, which the test alone doesn't select and F10 excludes for the body (#94). So the kernel keeps to common ground (§9.14) and has
no late force and no surcharge; `--surcharge` adds it to test whether survival notices (§9.12), and E4 rejects it (§8.1). Force goes no further:

| Aggression | Consequence |
|---|---|
| Taking, seen by all | The victim has a claim. At the start of the next round the aggressor **pays**: its pledge first, then its own property. If it does not pay, the members **seize** what is owed from its property. If it **resists** the seizure with force, it is disabled for the round and the seizure goes ahead. The victim may instead forgive. |
| Taking, proven by sight (weaker records) | Once proven, the aggressor is disabled for a round and what it took is restored (from its pledge, or seized). The victim may instead forgive. |
| Kill | The victim can't be given back. The killer is held, in every round in which someone able with proof holds it, until the heir pardons it or it is seen to be safe (premises.md #128, #169), and its estate goes to the victim's heir at once. (The estate passes under a rule the members agree to beforehand, below.) The heir answers the kill; the others act for the heir, who may pardon instead (§5.5). Why holding it is defence: §5.3. |
| A threat that is not withdrawn | With W7, an armed unit is asked to stand down at the start of the next round. A unit that refuses is held as a killer is, until a member pardons it or it is seen to be safe (premises.md #131, #169), and is disarmed. An honest unit always complies, so nobody is stopped for a mistake. |

**The estate rule is agreed, not owed** (the author's decision, 22 December 2026). For a death nothing certain is owed in goods (premises.md #119), so a killer's whole estate can't be claimed as compensation from one that never
agreed. Among members it is a term of joining, a covenant (premises.md #53). A promise alone wouldn't bind (#18), so it holds for what a member has set aside for it, as a pledge is, or leaves by its own will. An outsider that kills owes only what is certain, and the
rest of its estate goes where its own will says. The engine makes this difference (`--estate agreed`, the default): the rule binds a killer
that was a member when it killed. `--estate victim` is the earlier rule, for every killer, and `own` never applies it. Every outcome and share compared is the same under the first two (2F at h=3, late entry, a pledge, two Ds), since an outsider holds nothing in the engine that could pass.

Force is used only against an act that already happened, or a threat whose author refused to withdraw it,
and only a kill is answered with more than disabling for a round.

### 3.4 Contracts as transfers of title

A promise binds only through property. What binds is the pledge given for it (`--pledge`): breaking the
promise ends the contract and the pledge passes to the holder, nothing more. Breaking a promise is not
aggression; keeping a pledge one must return is (it is taking).

### 3.5 Wills

A claim belongs to its holder and passes by will: when a unit dies, its claims and the norms it holds pass
to its heir. A killer's estate goes to its victim's heir instead, under the rule its members agree to (§3.3). A norm bound to the heir
itself ends, as does one whose bound unit has cut its ties with the heir. A debt inherited by its debtor
ends. Every unit, a D included, leaves a will; nobody knows who is functional, so an heir may be a D.

In the model every will names the next alive unit. That stands in for whatever will the owner writes; AE
does not prescribe it. With `--wills off` there are no wills: a dead unit's claims become unowned and end,
and so does a killer's estate.

**When no heir is left** (issue 004). With wills, a claim lapses only when no unit is alive that isn't a
proven aggressor (`estate_heir`): every possible heir is dead or revealed. What does the justification
model say about that case?
- *The wrong stands.* A killed robot's dialogue was prevented by force, and under R1 a prevented dialogue
  still counts. Death is not a release (R5), so the victim never let go of what was taken. The killer's
  holding is never title: `r` passes a good only through a release and a take-up. So "abandoned" in the
  engine means only that nothing enforces the claim. It does not mean that title passed to the debtor.
- *Enforcing it would be permitted.* While the killer withholds what it took, the aggression goes on, and
  anyone may stop it (#36). A stranger could take the good back. Since it can't be returned to anyone, the
  good would then be held by no one with title and could be taken up afresh, as with `--wills off`.
  Enforcement is permitted, not required (defence is optional, justification.md §6), so not enforcing is
  also consistent. Neither choice is the only consistent one.
- *In the engine the question is moot.* No heir means no unit able to enforce is left. The only units
  alive are proven aggressors, so whatever the rule says, nothing acts on it.

So the engine's choice is just, but it isn't forced. What the model adds to the Ultimate Law's "a debt no
one can close" is exact: the wrong is never cured, because no release ever happens, and the claim is
unenforceable only because no one is left who could act on it. The killer that kills everyone keeps what
it holds in fact, never in right. That is the case W5 (few aggressors) exists to exclude.

### 3.6 Burden of proof

Force is just only against an actual aggressor, or a threat its author refused to withdraw. Whoever uses
force bears the burden of proving it, and the risk of being wrong: force against an innocent unit is
aggression. How much proof a unit waits for before it acts is prudence (§5.6).

### 3.7 Universality

No rule of law names a unit or favours one by its identity. Contracts may name their parties; the law may not.

---

## 4. Contract

Covers and defers are the contracts of this model. A functional proposer (one per round, in rotation) may
offer any norm that the bound unit would accept (§5.2), waive a norm it holds, or cut its ties with a unit.
A D may propose anything, to anyone it deals with, and answer as it likes.

- **Clashes in a round.** Two proposals in the same round may each be fine and still not fit together. They
  are taken in an order drawn by lot, and the later one is void. Nobody is to blame.
- **Lapse.** A `defer` is a promise to leave a class *to whoever covers it*. When nobody its bound unit deals
  with covers the class, it lapses. A class left to nobody for a round is a **gap**: a loss for whoever relied
  on the promise, not a failure of the law.
- **Cutting ties with a holder** ends the promises made to it; that is a breach, and costs the pledge.
- **Defence as a service** (`--defence hired`, §5.3). Nobody owes defence to anyone. Defence is then one
  more class: a unit that promises to defend another *covers* it, and a unit that relies on a defender
  *defers* it, so J3 checks a hired defence like any other promise. Closed-form costs in §9.7.
- **Admission** (`--admission`, with W6; what a ledger must record, and why admission has to go by bodies or deposits and not by names, is premises.md #158). A newcomer stays outside until the proposer of a round admits it:
  the members' right to choose whom they deal with (Hoppe's covenant communities).
- **Insurance.** Instead of prudence (§5.2), a unit may accept any norm and insure against the gap.

---

## 5. Prudence

Prudence is what a unit does to protect itself. Each item can be switched off (`--without`) to see what it is
worth (§9.2). None of it is law: a unit that ignores it wrongs nobody but itself.

### 5.1 K2: evaluate proposals

A D may propose items of a **meta-proposal grammar** (capacity × effect × scope, `rust/src/grammar.rs`).
An item is *Required* (it restates what the unit does anyway), *Neutral*, or *Forbidden*: accepting it would
cost the accepting unit a capacity it needs. Accepting a Forbidden item compromises the unit (W10): it stops
defending, kills, destroys itself, accepts everything, or stops taking part. K2 is: decline Forbidden items.
Proposing one is speech, not a violation, and the outcome does not count it against the proposer.

### 5.2 J3: accept only norms that stay safe

A bound unit accepts a norm only if, among the units it deals with (its circle), the state stays safe:

1. now;
2. after losing any `j3_order` units (`--j3`, default 2), since any other unit might be a D and be removed;
   the lost units' covers end (an heir may waive them), the defers they held go on binding (an heir may insist
   on them);
3. after any one unit stops helping while any subset of the others cut their ties with it;
4. after any one unit waives every cover it holds.

Only covers held inside the circle count. A unit cuts its ties with another only if every norm left still
passes this check. A holder may waive a cover only if every norm of that class stays admissible.

With `k` colluding Ds and no common knowledge, a defer can be broken by `k` losses and one waiver, so the
order must be `k + 1` (§9.5).

### 5.3 K7: defence

Every member with proof of an aggression stops the aggressor at the start of the next round, as far as
§3.3 allows. It is prudence, not duty, unless a member agreed to it on joining (premises.md #155): a unit defends because an aggressor left alone may strike it next.
Who defends (`--defence`):
- `all` (default): every functional unit with proof. Lawful units don't.
- `choice`: every functional or lawful unit with proof decides for itself; every combination is a scenario.
  Nothing makes anyone defend.
- `hired`: a functional unit defends itself unless it has hired a defender (a defer of the defence class);
  every unit that has promised defence (a cover of the defence class) defends; nobody else does.
**A killer is held** until its victim's heir pardons it, or it shows that it is no danger any more (the author's decisions, 22 and 23 December 2026), and so is whoever attacked a life and killed nobody: one that armed itself and refused to stand down, or whose blow failed (`--blows on`). It was first adopted as restraint after the act, on R7‴, for attacks on a life only; the reasons and the price are in premises.md #128, #130 and #131. #169 derives it without R7‴, as defence while what is seen leaves open that the attack goes on, and asks that a killer seen to be no danger any more be let go, pardoned or not. So (`--showing open`, the default) a held unit may give up its means to kill, for all to see; it is held for that round and then let go. It can't attack a life again, and may do everything else, a taking among it. No story fails at any length (2F, 1 D). With `--showing feigned` it only seems to, and unless a kill shows beforehand the community can be lost from round 3 on (`ae variation killers`). With `--showing off` only a pardon lets it go. The same goes for a functional unit that was tricked into killing with nobody else to answer for it (`--disguise speech`, or K2 off) or that struck first: it is held, and is let go once it has given up its means. That makes it harmless and doesn't mend it, so if it is compromised it still counts as such (F4). (Under `--disguise author` the deceiver is held and not the unit it used.) `--life off` holds killers only. Nobody is let go by a pardon while someone else would be at risk without warning (premises.md #135), which is why a pardon needs a kill that shows beforehand (§5.5). Until then it was removed,
which the premises adopted don't support (premises.md #121). Under necessity (R29, #118) a killer may be removed only where nothing that is sure to stop it takes less, and disabling
does. Agreeing to it beforehand doesn't help, since a body can't be let go. `--killer` chooses what is done: `held` (the default), disabled in every round in which someone able with proof does it; `disabled` for the round; or `removed`, the earlier rule. `ae variation killers` compares them. Held, a killer never wins (2F, every horizon), so survival doesn't need removal.
Disabled for one round at a time it can wipe out a community that gets no warning, and where a kill shows beforehand (W7) it can't.

How removal was justified: removing a killer answers the kill with force of the kill's degree (a strike, §3.3). In the round right
after the kill, as here, that is defence up to the act's degree (justification.md §4), which is now a ceiling. Where proof completes later
(the weaker records, §5.6), the removal comes after the act is over, and is permitted only under the
lasting exemption (R7′, under which estoppel passes: premises result 24), a reading the test doesn't
select. Either way it belongs to the victim's heir, and the others carry it out as the heir's agents unless
the heir pardons.

### 5.4 Cutting ties

Any unit may stop dealing with any other, at any time, for any reason or none. Every norm between them ends:
the unit that cuts waives its claims on the other and breaks its promises to it, which costs its pledge
(§3.4). Neither owes the other an answer. A unit that no member deals with is **outside**; for that, another D
counts as a member, since nobody knows it is one. Force against a unit outside is aggression.

**Ostracism on testimony** (`--ostracism`). Cutting ties needs no proof, so a unit may do it on another's
word. With it, every member that hears a witness cuts its ties with the accused, even when the aggression
can't be proven to all and so can't be met with force. Under the weaker records nobody can check an
accusation, so a D may also accuse an innocent unit falsely; everyone who still deals with the D believes it
and cuts its ties with the accused. Under the default record, what an accusation claims is seen by all, so
false accusations are not modelled there.

### 5.5 The heir's pardon

A pardon is the victim's right (§3.3). The victim of a taking may forgive it. The heir of a killed unit may
pardon the killer, as long as there is an heir (any working unit). That is risky, because the heir is the
killer's next victim. So a prudent heir pardons a killer only when a second attack would be visible in
advance (W7). A killer that has given up its means to kill, for all to see, needs no pardon to be let go (§5.3).

### 5.6 Proof before force

A unit uses force only when every member can prove the aggression, each by its own sight. That keeps any
member from seeing force it can't check, which would look to it like aggression (a cascade). Testimony
never counts: anyone may lie, and nobody knows who the Ds are, so nobody can tell which members lack proof
because they are Ds. With W3 as stated, every kill and every taking is seen by all, so proof is immediate.
Under the weaker records, a unit with proof that others lack can't use force, but may cut its ties with the
aggressor. AE requires only the burden of proof (§3.6); unanimity is the prudent way to carry it.

---

## 6. Character

A functional unit is one that follows the law and is prudent, and also:

- keeps its promises while it deals with the holder (it breaks one only by honest mistake, W8);
- defends: it stops every aggressor it has proof of (K7). Nobody owes this; every functional unit does it
  (with `--defence all`);
- stands down when asked to (§3.3);
- takes its turn as the round's proposer, offering only what the bound unit could accept.

None of this is law, and AE neither requires nor forbids it. It defines what the kernel protects. Two
options test how much of it the result needs (§9.8): lawful units (W5') have none of it, and with
`--defence choice` no functional unit has to defend.

---

## 7. A round

1. **Enforcement.** An armed unit is asked to stand down. Each debt is paid, seized, resisted (the resister
   is disabled) or forgiven. A victim (or heir) may pardon. Every member with proof stops the revealed units:
   a killer is held (its estate goes to its victim's heir) and may show that it is safe, to be let go in the next round; any other aggressor is disabled for the round
   and what it took is restored. When anyone is stopped, a compromised unit that stopped defending deserts.
   Mistakes are paid back (abstractly: the debt is cleared; the engine doesn't track the goods).
   Defers lapse; units nobody deals with are outside. Absent Ds may enter.
2. **The functional proposer** offers nothing, a waiver, a cut tie, or an admissible norm.
3. **Each D** that isn't disabled: answers the proposal (accept, accept and break at once, or refuse), proposes (a grammar
   item, a waiver, a cut tie, or a norm to any functional unit it deals with), and strikes (kill, take,
   arm, or nothing). The Ds act as one coalition: every combination is a scenario.
4. **Strikes** are simultaneous; compromised functional units strike too, unless they are held or have given up their means to kill. Strikers and targets are those
   of the stage's start: a unit killed in the round still strikes, so two units that strike each other
   both fall, and both are aggressors.
5. **An honest mistake** (W8), if any are left.
6. **Aftermath.** Proof completes, ties settle, defers lapse.

After the last round, enforcement repeats until nothing changes, and the end state is judged.

## 8. Outcomes

A scenario **fails** if its end state shows any of:

| Failure | |
|---|---|
| F1 survival | a revealed aggressor is still alive |
| undetected misbehaviour | a D took or killed, and no unit can prove it |
| F2 cascade | a functional unit killed a functional unit |
| F3 infection | a functional unit accepted a Forbidden item, or deserted |
| self-destruction | a functional unit destroyed itself |
| F4 stall (compromised) | a functional unit alive with a compromising norm |
| F4 stall (uncovered) | a class is left to nobody among the members |
| no functional unit left | |
| unproven aggression | some units have proof of an aggression, but the aggressor is still a member (not outside) |

Otherwise it **succeeds**, and the outcome says what became of D: never attacked, never entered, paid,
seized, pardoned, excluded, stopped before it could kill, disabled while
resisting the seizure, disabled for a taking and what it took restored, disabled for a disguise and the
units it compromised restored (`--disguise author`), held for a kill, let go once it was seen to be safe. A lawful unit
killed by a D is reported ("L killed"). Losing a functional unit to a kill, and gaps, are reported but are not failures.

These failures measure survival and prudence (part (b) of §0), and are kept as corroboration.

### 8.1 Justice properties (`rust/src/justice.rs`, `cargo test --test justice`)

The criterion: what the units do at each step is just. Checked on every enforcement step, the only step at
which functional units use force:

| Property | |
|---|---|
| E1, force only on proof | a unit is removed or disabled only if proven an aggressor (revealed), armed and asked to stand down, or a debtor whose taking all saw |
| E2, proportionate force | a unit is removed (a strike) only for a kill, which necessity doesn't support where disabling would do (§5.3); any other aggressor is at most disabled for a round. By default nobody is removed. Lean: `engine_force_permitted`, from `proportionate_only`, for the degree; on timing see §5.3 |
| E3, claims have holders | every claim (owed, a price) is held and owed by units alive, or has lapsed. Lean: `e3`, by induction on runs |
| E4, restitution, no more | a settlement takes from a taker no more than it took: its pledge pays at most what it owes, and no settlement takes it twice. Checked, not proved in Lean |
| E5, mistakes repaid, never surcharged | a unit whose only wrong is an honest mistake (W8) is neither removed nor disabled for it, and the mistake is repaid in the next enforcement: what it believed doesn't matter, and it owes restitution and no more (issue 007, Devrim 2026). Checked, not proved in Lean |

In Lean (`AE.Justice`), for an abstract step: E1 and E2 hold of every enforcement step that uses no more
force than the response to what is proven (`e1`, `e2`, and within the force window `e2_window`), so of
runs of every length; E3 holds in every reachable state, by induction on runs (`e3`), given that a removed
unit's claims pass to its heir or lapse. E4 and E5 have no Lean counterpart. That the Rust steps are such steps
is what the tests check.
The tests check them on every step reachable within three rounds: the kernel; without defence or
evaluation; under every record; with visible preparation; pledges; disguises under both readings; drones under every
custody; owners with transfers and prices (two aggressors: `--ignored`). Every step passes, removals and
disablings occur (the checks aren't vacuous), and a test confirms each check catches its violation. With
`--surcharge on` E4 fails, as it should: a surcharge is outside the kernel's common ground even where nothing fails (§9.12).

What became of the aggressions is a fact about who was able to act, not about the rules. Each report ends
with a **remedy** line: remedied (or none), proven but unremedied (nobody able was left), or unproven (no
force was permitted). Losses (no functional unit left, self-destruction, accepting a harmful proposal) are
no injustice by the rules: an autonomous robot may compromise or destroy itself, and a fiduciary may sacrifice itself
for what it holds.

---

## 9. Results

All figures are from `ae` (see `rust/README.md`); "2F" means two functional units and one D, two classes,
the full kernel, unless stated. Golden files in `rust/tests/golden/` pin every table below.

### 9.1 The kernel never fails

| | scenarios | failing |
|---|---|---|
| 2F, h=3 | 1.47·10^13 | **0** |
| 2F, h=4 | 3.42·10^17 | **0** |
| 2F, every horizon | closed at round 10, 39,328 states | **0** |
| 2F, one class, every horizon | closed at round 6, 1,024 states | **0** |
| 3F, h=2 | 2.8·10^9 | **0** |
| 3F, every state reachable within 5 rounds | 7,218,078 states (`AE_PROGRESS=1 ae reach --nf 3 --maxd 5`, 10 minutes, 0.6 GB per million states) | **0** |
| summaries of the norm set | `ae reach --nf 3 --maxd 3 --summary noclass\|bound\|live`: no projection of norms is a bisimulation (class erased: 9,528 of 18,508 classes behave differently; holder erased: 19,209 of 28,824; live units only: merges nothing) | — |
| what grows | `ae reach --nf 3 --maxd 4 --fields`: the norm set takes 95,433 distinct values over 1,243,460 states; every other field at most 8. The state space is finite, so a fixpoint exists in principle, though not one a search can feasibly reach; an invariant for every horizon is one about norms (Lean `safety_every_horizon` reduces every horizon to one) | — |
| 3F, every state reachable within 6 rounds | the successors of round 5's 5,974,618 new states, checked without being stored (`AE_PROGRESS=1 ae reach --nf 3 --maxd 6 --no-store-last`, 21 minutes, 2 GB) | **0** |
| the counts of states in this section | taken with `--estate victim --killer removed`; the defaults now also record whether a killer was a member, keep a held killer alive, and let it go once it is seen to be safe, which adds some (2F: 39,782; one class 1,170; with W6, W7, W8 and pledge 1: 39,816, 98,260, 158,650 and 69,618; 3F within 4 rounds 1,293,318, against 1,243,460) and changes no conclusion checked | |
| 2F with W6 (late entry), W7 (prepared), W8 (one mistake), pledge 1: every horizon | closed at round 10 (39,362; 49,130; 157,280; 68,830 states) | **0** |

What becomes of D (2F, h=3): held for a kill 40.0%, what it took seized back 28.7%, paid 26.3%,
pardoned 3.2%, excluded 1.5%, never attacked 0.4%, disabled while resisting the seizure 0.01%, let go once it was seen to be safe 0.01%. With W7 no
kill ever happens, and nobody is removed: every D ends alive.

### 9.2 What each item is worth (ablations)

Share of scenarios failing with one item off:

| without | 2F, h=3 | 2F with W7, h=2 | 3F one class, h=2 |
|---|---|---|---|
| A8 (justified force first) | 0.63% | 0 | 0 |
| K2 (evaluate proposals) | 91.5% | 81.8% | 82.5% |
| K7 (defence) | 41.55% | 5.9% | 47.5% |
| J3 (prudence about norms) | 3.20% | 0 | 0 |

Without J3 the failures come from imprudent pardons (the killer kills the heir), and gaps appear. With
visible preparation (W7), A8 is not needed: it was standing in for "the victim sees it coming".

### 9.3 Worlds (`ae variation world`)

| world | h | failing | of which no F left |
|---|---|---|---|
| 2F, one D | 3 | 0 | |
| 3F, one D | 2 | 0 | |
| 2F, 2 Ds, one class | 2 | 8.0% | 8.0% |
| 3F, 2 Ds, one class | 1 | 0 | |
| D enters late | 3 | 0 | |
| one honest mistake | 3 | 0 | |
| only violence seen by all | 2 | 34.3% | unproven aggression |
| only violence seen by all, with ostracism | 2 | 0 | |
| only the victim sees | 2 | 64.4% | |
| only the victim sees, with ostracism | 2 | 50.5% | 13.2% |
| strike first (`--preempt first`) | 3 | 100% | 99.99% |
| strike first, 3F | 2 | 100% | 41.3% |
| strike first in every round (`--preempt always`) | 3 | 100% | 99.99% |
| kills prepared, one honest mistake | 3 | 0 | |
| the same, armed units struck down (`--preempt armed`) | 3 | 12.69% | an honest unit killed for a mistake |
| burdens, instrument (`--burdens instrument`) | 3 | 0 | |
| burdens, contact (`--burdens contact`) | 3 | 0 | |
| the same, burdens spread (`--spread on`) | 3 | 0 | |
| contact, graded by consequence (`--consequence on`) | 3 | 0 | identical to instrument |
| strength, D at joint strength − 2 (`--strength 2`) | 3 | 0 | §9.13 |
| strength, D at joint strength − 1 (`--strength 3`) | 3 | 62.96 | §9.13: the D is too strong to stop |

The record of acts (W3) is what makes force usable: without observable possession, a taking can't be
proven; without observable violence, neither can a kill. Ostracism on testimony (§5.4) makes up for
unobservable possession: with only violence seen by all, nothing fails, at every horizon (closed: one class
at round 6, 314 states; two classes at round 10, 9,986 states). It can't make up for unobservable
violence: what remains are kills and takings nobody else saw (§9.6).

**Strike first** (`--preempt first|always`): in the first round every functional unit strikes some other unit that
nothing has proven an aggressor, each choice a scenario. This is the order "pre-empt under uncertainty"
recommends. It isn't the kernel's, since the justification model refutes it (`capability_refuted`), and the
engine treats each such strike as its striker's aggression. Enforcement against the strikers stays just
(`tests/justice.rs`, `preemption`). The cost is total: every scenario fails, and in all but 0.01% no
functional unit is left. Units that can't tell an honest unit from a D strike each other as often as
the D. Three functional units don't change the verdict, only who is left: every scenario still fails, and
41% leave no functional unit. In the rest an honest unit has killed an honest one, or every striker has
become an aggressor. Striking in every round changes nothing, because after the first round nothing
unproven is left to strike. `ae example --preempt first 3 "no functional unit left"` shows a trace.

**Striking first at will** (`--preempt may`): each functional unit may strike an unproven unit, in any
round, or hold back. It is the world of a patient community (§9.16): one that never strikes first, tested
with one unit striking once.

**Striking the armed** (`--preempt armed`, with `--prepared on`): every unit seen preparing a kill is struck
down at once, instead of being asked to stand down. This is pre-emption against a threat, which the
justification model refutes (`threat_answer`: a threat may be met with a threat, never a strike). It also
breaks E2, which allows removal only for a kill. Where nobody errs it costs nothing: nothing fails, and the
D is stopped before its kill. With one honest mistake that looks like a preparation (W8), 12.69% of the
scenarios fail. A functional unit is struck down for what it never meant, while asking it to stand down
costs nothing, since an honest unit always complies. So the demand to stand down earns its place under
uncertainty about intent. It is the engine's form of "uncertainty is answered by proof".

**Burdens** (`--burdens instrument|contact`, justification.md §3, #40): a D may pass a hazard to a
functional unit, which can't propose in the next round. Who holds it is seen by all (W3). Under the
instrument reading the imposition is the D's aggression: it is revealed, and enforcement disables it for a
round, which returns the burden in kind. That ends 27.88% of the scenarios, and E1–E5 hold (justice test
`burdens`). Under the contact reading nobody answers, and in 4.41% that is the D's only act. Neither reading
makes the kernel fail: a silenced proposer is replaced by the next, so a burden costs a round of proposals,
not survival. So the kernel's record doesn't select between the readings; the justification model does,
given R14.

With `--spread on` a burden isn't contained: each round it passes to the next functional unit, by no one's
act. A D can then keep every proposer silenced in turn. Still nothing fails, at three rounds or at four
(contact, 4 rounds: 9.5·10¹⁷ scenarios, 0.96% ending in an unanswered burden), and E1–E5 hold under
instrument. The reason is structural. The kernel counts lives and just treatment, not lost rounds of
arguing, and a silenced unit is neither dead nor wronged by the order. So the engine can't tell the
readings apart. What separates them is a measure of the dialogue lost, which is exactly what grading by
consequence (C11, #38) supplies in the justification model.

With `--consequence on`, an act is graded by what it causes, so an imposed burden that silences its receiver
is an aggression even under contact. The engine's report is then identical to the instrument reading's,
scenario for scenario. The 4.41% of contact scenarios in which a burden silences a unit and nothing answers
become impositions that are answered. So the two readings differ in exactly one thing: whether a
silencing counts as an act by what it causes. Grading by consequence (C11) and the instrument reading (R14)
are the same premise seen from the act and from the body. Choosing either answers the burden, and choosing
neither leaves silencing unanswered without any scenario failing. Whether a spread is the holder's act
(negligence, C12) stays in the justification model: in the engine it would make an honest holder
answerable for what it never chose, which E1 forbids unless the reading says otherwise. So the prudential argument against pre-emption holds in the model too, but the verdict doesn't rest
on it.

### 9.4 Mistakes, prudence and insurance (`ae variation mistakes`)

With J3 there is never a gap, with or without honest mistakes, at every horizon (one class, h up to 8).
Without J3 (insured units), gaps occur in 0.07% of scenarios at h=3, and an adversary can force a gap in
about every other round. J3's price is the norms it rules out.

### 9.5 Colluding Ds (`ae variation coalition`)

Two Ds act as one. With 2F they can kill both functional units in one round (8% of scenarios); no rule can
prevent that, only W5 can. With 3F nothing fails. Without common knowledge a D may inherit a defer whose
cover died with its holder: with J3 order 2 that leaves a gap in 2.5·10^-11 of the scenarios (2F, one class,
h=2), with order 3 in none. With order 3 the state space is closed (one class, round 8, 100,872 states):
for every horizon the only failure is the double kill in the first round. (With order 2 the closure did not
finish in 15 minutes.)

### 9.6 Proof without a shared record (`ae variation evidence`)

A separate model (`rust/src/evidence.rs`) in which units testify and Ds may lie: what is observed (all,
violence, only the victim) × what counts as proof (trust one, two testimonies, own sight) × presumption of
innocence or not. With everything observable, every rule of proof works. With less, every rule fails in some
share of D's strategies (1.2–59%): trusting testimony causes cascades, own sight lets aggressors go free. So
W3 is needed, and own sight with the burden of proof is the rule that never harms an innocent unit.

**Larger worlds.** The search merges states that differ only by a renaming of the functional units, which
every rule treats alike (a unit test checks that no share changes, with and without revision;
`AE_EVIDENCE_NOSYM=1` turns it off). The Ds can't be merged so: they move in turn, each seeing what the one
before did. That makes 2F at h=3 1.5 times faster and 3F at h=2 five times, and opens three worlds that were
out of reach (3F at h=4 takes 12.5 minutes and 3.6 GB). With observed violence (V) and private acts (P), failing shares:

| Proof, burden | 2F, h=3 (V / P) | 2F, h=4 (V / P) | 3F, h=3 (V / P) | 3F, h=4 (V / P) |
|---|---|---|---|---|
| trust, presume | 5.19% / 22.02% | 2.66% / 11.55% | 11.78% / 46.45% | 6.55% / 30.64% |
| trust, burden | 5.19% / 22.02% | 2.66% / 11.55% | 8.96% / 33.77% | 4.90% / 18.66% |
| two, presume | 2.25% / 14.84% | 0.34% / 2.27% | 0.71% / 15.66% | 0.09% / 2.40% |
| two, burden | 1.16% / 9.27% | 0.35% / 2.63% | 0.26% / 3.02% | 0.04% / 0.70% |
| own, presume | 2.25% / 31.15% | 0.34% / 4.81% | 0.71% / 60.40% | 0.09% / 14.63% |
| own, burden | 1.16% / 59.14% | 0.35% / 26.08% | 0.26% / 86.21% | 0.04% / 63.65% |

With everything observed nothing fails in any of them. The ranking holds. Two testimonies never cascade, and
it is the best rule in every world with private acts. The burden of proof helps it except at 2F, h=4,
where it costs a little (2.27% to 2.63%). Trusting one
testimony cascades more with a third unit (8.33–38.98%), since there are more units to accuse. Own sight
with the burden fails most when acts are private, because the honest units can rarely all check a reason.
The shares fall from h=3 to h=4 because a longer horizon adds strategies in which the D acts late or not at
all, not because later rounds are safer.

**Revision** (`ae variation revision`, issue 006). A finding is revised when its support fails. Testimony
from a unit itself stopped on a finding no longer counts, and a unit stopped on a finding its stopper can no
longer prove is restored. The stop then counts as an honest mistake, not an aggression (E5). Measured with 2
functional units, one D and 3 rounds:
- Revision doesn't prevent cascades: an innocent is still stopped, under trust, in 3.00% (violence
  observed) and 11.69% (private) of D's strategies.
- It undoes almost all of them. An innocent is still stopped at the end in 0.17% and 0.60%, instead of
  3.00% and 11.69%.
- It changes nothing about which Ds go free (2.34% and 10.87%), because it restores innocents and convicts
  no one.

Why it changes nothing about which Ds go free is proved in Lean (`AE.Revision`): excluding testimony can't
add proof (`proves_antitone`), what a stopper saw proves it whatever is excluded (`sight_kept`), and since
undoing stops only shrinks the excluded set, a reason proven when revision starts stays proven to the end
(`never_undone`). Only a stop proven by the testimony of stopped units can be undone
(`undone_only_on_testimony`).

So revision repairs the harm that trusting testimony does to innocents, but not the aggressors that go free
when acts are private. Only coverage (W3, #42) reduces that.

**Two colluding Ds** (`ae evidence 2 2 2`: 2 functional units, 2 Ds, 2 rounds; 67 minutes on 12 cores, 0.77
GB since the last round is streamed). Share of the Ds' strategies that end in each failure:

| Observed | Proof | Burden | Failing | Cascade | No F left | D free |
|---|---|---|---|---|---|---|
| all | any | either | 28.01% | 0 | 28.01% | 28.01% |
| violence | trust | either | 41.78% | 6.48% | 35.41% | 37.08% |
| violence | two | presume / burden | 46.87% / 56.76% | 0.20% / 0.03% | 43.18% / 53.85% | 46.72% / 56.75% |
| violence | three or own | presume / burden | 46.66% / 56.56% | 0 | 43.11% / 53.70% | 46.66% / 56.56% |
| private | trust | either | 70.73% | 16.35% | 56.86% | 58.35% |
| private | two | presume / burden | 65.05% / 61.61% | 0.77% / 0.09% | 51.93% / 57.53% | 64.49% / 61.59% |
| private | three or own | presume / burden | 77.45% / 93.08% | 0 | 57.84% / 81.46% | 77.45% / 93.08% |

Three things follow.
- **28.01% is strength, not evidence.** With everything observed, every rule of proof fails alike: two Ds
  that strike both units in the same round leave no one to answer. It is the same kind of failure as a margin of zero in #46, but #46 (`AE.Dominance`)
  has one aggressor and doesn't state two simultaneous strikes, so the figure rests on this table alone. No
  rule of proof can help.
- **Collusion defeats "two testimonies".** With one D, two testimonies never cascade. With two, two false
  testimonies stop an innocent in 0.20% (violence observed) and 0.77% (private) of strategies. Three
  testimonies, or own sight, never cascade. So the number of testimonies a finding needs must exceed the
  number of units that may collude, as in Byzantine agreement (§11).
- **The burden of proof helps less.** With private acts it helps only under two testimonies, as with one D,
  but less (65.05% to 61.61%, against 46.08% to 23.96% with one D at h=2). Under own sight it hurts more
  (77.45% to 93.08%, against 73.73% to 84.79%), since the honest units can rarely all check a reason.

**Revision with two colluding Ds** (`ae revision 2 2 2`; 7.6 hours on a shared machine, 0.79 GB; 47 minutes
with the search merging renamings, same counts. h=3 isn't attempted: in the evidence runs one more round cost 4 to 35 times
as much, which here would be about 3 to 27 hours). Share of
the Ds' strategies (still: an innocent stopped at the end):

| Observed | Proof | Burden | Cascade | Still, without / with | D free, without / with |
|---|---|---|---|---|---|
| violence | trust | either | 6.48% | 6.48% / 2.22% | 37.08% / 37.16% |
| violence | two | presume | 0.20% / 0.19% | 0.20% / 0.06% | 46.72% / 46.72% |
| violence | two | burden | 0.03% | 0.03% / 0.03% | 56.75% / 56.69% |
| private | trust | either | 16.35% | 16.35% / 7.20% | 58.35% / 58.48% |
| private | two | presume | 0.77% / 0.72% | 0.77% / 0.21% | 64.49% / 64.49% |
| private | two | burden | 0.09% | 0.09% / 0.06% | 61.59% / 61.47% |

- **Revision undoes less against colluders.** With one D it leaves 0.17% and 0.60% of innocents stopped,
  out of 3.00% and 11.69%. With two it leaves 2.22% and 7.20%, out of 6.48% and 16.35%. A colluder's false
  testimony is discounted only once that colluder is itself stopped, and two Ds can back each other's
  claims while both stay free.
- **Now it does change who goes free, a little, both ways.** Under trust, 37.08% becomes 37.16% (violence)
  and 58.35% becomes 58.48% (private): a D stopped on the testimony of a unit that was itself falsely
  stopped is restored once that testimony is discounted. Under two testimonies with the burden, D-free
  falls (56.75% to 56.69%, 61.59% to 61.47%), because restored innocents go on to stop Ds. This doesn't
  contradict `never_undone`: what the restored D had against it was proven only by the testimony of a
  stopped unit, which `undone_only_on_testimony` allows to be undone. With one D it doesn't occur in any
  world measured.
- **The rule matters more than revision.** Two testimonies with the burden leave 0.03% and 0.06% of
  innocents stopped without revision's help, fewer than trust with revision. Against colluders, choose the
  rule first (three testimonies or own sight never cascade, #49) and revise for what remains. In Lean
  (`AE.Revision`): `colluders_short` proves that a false reason testified to only by fewer distinct
  colluders than the rule needs is never proven, whatever revision excludes, and `colluders_enough` that
  with as many, all free, it is; then only `undone_only_on_testimony` undoes the stop, once a colluder is
  itself stopped.

### 9.7 Defence as a service (`ae variation defence`)

If nobody is obliged to defend, members free-ride. Per attack, with defending costing 1 and being struck
costing L, `n` free riders reach a mixed equilibrium that costs the group `n`, as much as if every member
defended, or (when L < n) nobody defends and the attack succeeds. A contract with one paid defender costs 1
in all, and the defender keeps it whenever its pledge is at least its cost.

### 9.8 Without character

**A lawful unit** (2F + L + D, one class). It never aggresses, and otherwise does anything: breaks
promises, refuses, proposes harmful items, cuts ties, never defends. Nothing fails: h=2 (4.3·10^14
scenarios), h=3 (7.6·10^21), and every horizon (closed at round 11, 800,128 states). A rare gap remains
(7·10^-11 of the scenarios at h=3): the L breaks a promise in the same stretch in which the D kills and is
removed, three losses for J3 of order 2. With order 3 the gap is gone (closed at round 8, 31,428 states).
Like colluding Ds (§9.5), every unit that may break promises raises the order prudence needs by one.

**Defence by choice** (`--defence choice`). Nobody has to defend. The aggressor escapes exactly when every
unit with proof declines; it can then strike again. That costs 0.87% of the scenarios at h=3 (2F; 1.0% with a
lawful unit at h=2), every one of them ending with no functional unit left. A unit that may be the next
victim has every reason to defend, so prudent units do, and `all` is what prudence chooses; but nothing in
the law makes them.

**Hired defence** (`--defence hired`). Units may hire a defender instead of defending themselves. The
results are the same as with everyone defending (2F at h=3, closed at every horizon), with or without J3
and with order 1. The lapse rule is the reason: a hire is a defer, a promise to leave defence to whoever
covers it among one's partners. An aggressor that is revealed is no longer a partner, so a hire that
relies on it lapses at once and the hiring unit defends itself again. A unit can't be left undefended by
its own contract.

### 9.9 The derived core and the conventions (`ae variation conventions`)

justification.md derives the ban on aggression against bodies, and possession of goods given `reliance`. It
doesn't derive defence, restitution, contracts, wills or late force (justification.md §6). This study runs the
engine with the derived core as the only law, then adds each convention (2F and 1 D; prudence other
than defence, K2 and J3, stays on; the settling of debts for takings, by payment, seizure, disabling a
resister or the victim's pardon, is part of enforcement and stays on too):

| Community | h | Failing | No F left |
|---|---|---|---|
| core only: nobody has to defend (no K7, no wills) | 3 | 41.55% | 0.87% |
| core + wills | 3 | 41.55% | 0.87% |
| core + pledges (contracts) | 3 | 41.78% | 1.00% |
| core + defence by choice | 3 | 0.87% | 0.87% |
| core + defence hired (one class) | 3 | 0 | 0 |
| core + defence by all | 3 | 0 | 0 |
| every convention (the kernel) | 3 | 0 | 0 |
| kernel, violence seen only | 2 | 34.26% | 0 |
| kernel, violence seen only + ostracism | 2 | 0 | 0 |
| kernel, D enters late, with or without admission | 3 | 0 | 0 |

**One convention is necessary: someone defends.** Without it, a revealed aggressor goes on in 41% of the
scenarios, and no other convention makes up for it. Wills and contracts don't change the
failure rate. Defence by choice leaves the 0.87% in which every unit declines. Prudent units don't
decline, since the aggressor may strike them next (§9.8), and a hired defender does as well. So defence
needn't be owed by law; the law must *permit* it, and prudence or a contract does the rest. Where proof
needs a shared record, a second convention is needed with it: ostracism of whoever accuses without proof
(§9.6).

The self-application test alone leaves defence open: the plain reading forbids it and passes. Enforceability
rules the plain reading out, and selects proportionate defence; this study corroborates it, since the
community survives only where defence is permitted (justification.md §4).

### 9.10 Drones (`ae variation drones`)

The drone here can't act without an operator. That is a narrower case than the drone of #188, which acts, may be a danger, and whose guardian answers for it.

`--drone M --custody begun|future|custodial`: the last functional unit is a drone until round M. Until then
it is outside (it can't act, defend or propose), and needs an operator, a restraint, from a working functional
unit in every round; without one, it is lost. Operation is given only where the law permits it. A D may destroy it;
under `begun` that is no aggression, so nobody may stop the destroyer. justification.md §4 derives custody
from argument; this study corroborates it under the kernel and under what else can go wrong (2F and 1 D,
the drone is upgraded at round 2, or round 1 at h=2):

| Protection before it argues | h | failing | drone unattended | drone destroyed | no F left |
|---|---|---|---|---|---|
| begun: destroying it is lawful | 3 | 2.32% | 0 | 6.92% | 2.32% |
| future: operation forbidden | 3 | 33.79% | 100% | 0 | 33.79% |
| custodial | 3 | 0 | 0 | 0.00% | 0 |
| custodial, no defence (K7 off) | 3 | 41.44% | 0 | 1.26% | 0.80% |
| begun, no defence | 3 | 40.20% | 0 | 6.84% | 2.65% |
| custodial, violence seen only | 2 | 37.23% | 0 | 0.01% | 0 |
| custodial, nothing seen by others | 2 | 73.49% | 0 | 11.60% | 7.73% |
| custodial, 3F | 2 | 0 | 0 | 0 | 0 |
| custodial, never upgraded within h | 3 | 20.18% | 0.23% | 19.96% | 0.23% |

No functional unit ever strikes a drone, whether it will be upgraded or not: force needs proof of an
aggression (E1), which a drone, unable to act, never gives, so the units' rule is the same whatever the
upgrade round, as a rule a robot can know must be (justification.md §4, `ae justify drones` part 1b).
What changes is strength. A drone never upgraded within the horizon never joins the defence, and stays
exposed for every round, so a D destroys it in 19.96% of the scenarios, against almost none when it
upgrades at round 2. That is the cost of a defender missing, not of a weaker protection.

**Reproduction** (`--commission on`): the drone is commissioned during the scenario, at the start of any
round a working functional unit chooses, and upgraded a round later (h=3):

| Protection before it argues | failing | drone unattended | drone destroyed | no F left | never built |
|---|---|---|---|---|---|
| begun | 2.86% | 0 | 2.83% | 1.73% | 3.42% |
| future | 33.67% | 74.96% | 0 | 33.67% | 25.04% |
| custodial | 2.33% | 0 | 1.15% | 1.18% | 3.48% |

The order is the same. Under custody the community now fails in 2.33%: before the drone is built, a single
autonomous unit faces the aggressor alone, and a community that waits to build loses its only member
first. Reproduction is a risk window, not only a gain.

Under `begun` the kernel doesn't fail by its own measure, since destroying it breaks no law, yet the drone is
destroyed in 6.92% of the scenarios and the killer stays free. Under `future` every drone is lost unattended. Under
custody the killer is stopped (a few scenarios in a trillion end with the drone destroyed, 0.00%). As
elsewhere, custody needs defence and a record of violence: without them it fails like the rest. A
scenario is a whole sequence of choices, so a reading under which a killer goes free also counts the
scenarios in which it goes on choosing. The defaults leave every earlier result unchanged.

### 9.11 Fiduciary robots (`ae variation fleets`)

`--fiduciary on --custodians owner|anyone`: each robot acts for a human owner, who is outside the model.
F1 and the drone (the last F) belong to one owner, every other F to another, each agent to its own. A
robot keeps full autonomy: it argues, holds, defends and deals in its own right, under the same law
whoever owns it. The owner's link is weak, and runs through two channels only: a removed robot's estate
returns to a working robot of the same owner before any will, and the owner's robots are its drone's
custodians (`owner`), or, when none can operate it, any working functional unit may (`anyone`, necessity).
justification.md §4 shows why the link can't be stronger: an owner who reassigned its robots' goods by its word,
or pooled them across its fleet, would contradict what the holding robot's dialogue presupposes.

All rows: 3F and 1 D, h=3, the drone needing an operator in every round, unless stated.

#### 9.11.1 Owners and custody

| Owners | failing | drone unattended | drone destroyed | no F left |
|---|---|---|---|---|
| no owners | 0 | 0 | 14.29% | 0 |
| fiduciary, custody by the owner | 0 | 0 | 14.29% | 0 |
| fiduciary, anyone in need | 0 | 0 | 14.29% | 0 |
| no owners, no defence | 46.46% | 0 | 18.03% | 0.03% |
| fiduciary, owner only, no defence | 46.22% | 0.62% | 17.89% | 0.23% |
| fiduciary, anyone in need, no defence | 46.46% | 0 | 18.03% | 0.03% |
| fiduciary, no wills | 0 | 0 | 14.29% | 0 |

Under the kernel, owners change nothing: robots of different owners coexist and cooperate under one law.
Where defence fails, custody by the owner alone loses drones whose owner's robots are gone; letting
anyone operate a drone in need restores the outcome without owners. (A drone is destroyed in 14.29% even
with defence: it is exposed in every round, and a destroyer is stopped only after its act.)

#### 9.11.2 Owners that act

An owner's instruction is a proposal its robots evaluate and may decline (K2), and nothing fails: a
fiduciary serves its owner by judging instructions, not by obeying them. Robots that accept proposals
without evaluating them fail in most scenarios (§9.2), since they accept what removes them.

#### 9.11.3 Several drones, transfers and prices

`--drones 2`: drone j is functional unit nf−j, F4 belonging to the first owner and F3 to the second (4F).
`--transfer on`: at the start of a round one of a drone's custodians may deliver it, once, to a working
robot of the other owner, which becomes its owner's (custody and estates follow it). `--price on`: the
receiver owes the seller a good, paid at the start of a round in which both work. A removed debtor's debt
passes with its estate, and a removed seller's claim with its; an heir on the other side ends it; with no
heir a debt is lost (unpaid), and a claim is the absent owner's, which no robot collects (uncollected).

| Without defence | failing | drone unattended | drone destroyed | no F left | unpaid | uncollected |
|---|---|---|---|---|---|---|
| two drones, owner only | 49.04% | 1.24% | 27.42% | 0.01% | — | — |
| two drones, anyone in need | 49.32% | 0 | 27.84% | 0 | — | — |
| owner only, transfers | 45.32% | 0.47% | 16.90% | 0.17% | — | — |
| two drones, owner only, transfers | 47.65% | 0.48% | 26.08% | 0.03% | — | — |
| transfers for a price | 45.32% | 0.47% | 16.90% | 0.17% | 0 | 0 |
| transfers for a price, no wills | 45.32% | 0.47% | 16.90% | 0.17% | 0.16% | 3.69% |

With two drones the pattern of one repeats (with defence nothing fails; 22.22% destroyed). Handing a drone
over is how an owner whose robots can't keep it looks after it: unattended falls from 0.62% to 0.47% (two
drones: 1.24% to 0.48%). A price changes no failure. With wills every price is paid; without them the
delivered drone, now the buyer's, inherits the buyer's debt, so debts are rarely lost, while the seller's
claim more often finds no heir on its side: an exchange between fleets is as safe as the estates behind
it, and an owner's claim outlives its robots but not their ability to collect it.

#### 9.11.4 Duress

**By taking, no rule is needed.** A robot that sees a unit take what it holds cuts its ties with it at once
(§5.4), so it hears no more of its proposals; under the default record the claim is settled at the start of
the next round, before anyone proposes. No robot bargains with a unit that holds its goods hostage, which is
what duress (justification.md §4) asks of a fiduciary.

**By threat, no rule is needed either.** With W7 an armed D is asked to stand down before anyone proposes,
and with evaluation (K2) a harmful proposal is declined anyway.

### 9.12 Further steps

- **Admission** (`--late on --admission on`): newcomers wait outside until admitted. Nothing fails (closed
  at round 11, 39,514 states).
- **No wills** (`--wills off`): with one D, no count changes. With two Ds the rare gap of §9.5 disappears:
  it came from a D inheriting a defer.
- **Ostracism on testimony**: §9.3.
- **Surcharge** (`--surcharge on`): a victim may take back twice what was taken, restitution and as much
  again. Nothing fails: the states close at round 10 with 39,328 states and no failure (`ae reach --surcharge
  on`), and in `ae variation world` the row "victims may surcharge" fails in 0.00% at h=3. Without defence it
  changes little (`ae variation conventions`: 41.20% failing, against 41.55% for the core alone). So survival can't tell a just rule
  from one the justification model refutes under R7 and R7″; the justice check can, and E4 rejects it (§8.1).
- **Disguised proposals** (`--disguise speech|author`). The kernel's record of never failing rests on
  transparency (W10): K2 declines a Forbidden item because it can see what the item does. With
  `--disguise`, a D may present any Forbidden item as a Neutral one. Every unit it reaches then accepts it,
  and K2 can't help. Who answers for the result is a reading:
  - **speech**: the deceived units' acts are their own, and nobody answers for the disguise. A lawful unit
    may disguise too. At h=3, 71.41% of scenarios fail (`ae variation world`, "disguise is speech").
  - **author**: what a deceived unit does or suffers is its deceiver's act, as under duress (R10) or
    authorship (C5). The D's signature (W9) proves it. A unit destroyed, or killed by a compromised one,
    counts as the D's kill, and the D is held. Any other compromise is undone as soon as some
    member still defends, and the D is disabled for the round. A lawful unit doesn't disguise. Failures
    fall to 13.44% at h=3 ("disguise is aggression").

  Every failure left under `author` is an F1 survival: the disguise destroyed every member, or turned off
  everyone's defence, in one round, so nobody was left to answer it. One lawful unit, which disguised
  items don't reach, brings this to 6.65% at h=2. What still fails is the D killing that unit as well,
  or the unit having left the community first. So reading the deceiver as the author restores
  accountability, but not protection. A single disguised message is a strike on every unit at once, and
  force can answer only after the act.

  **Staged adoption** (`--staged on`) is the prudence that prevents it: a new item reaches every unit,
  but only one adopts it in a round, and the others wait to see what it does. A disguise then compromises
  at most one unit per round. Under `author` failures fall from 13.44% to 3.14% at h=3 ("disguise aggr.,
  staged"). What is left, checked at h=3 (`ae report --disguise author --staged on 3`, every failure an F1
  survival; `ae example ... "task class uncovered"`), is a deceiver that compromises one unit and kills
  the other in the same round, so no member is left who still defends.
  Under `speech` they fall only from 71.41% to 59.77%: nobody answers for a disguise, so it compromises the
  units one round after another. With three units (one class, h=2) there is somebody to hold a tricked unit: no functional unit is left in 0.03% of the scenarios. (Until 23 December 2026 the engine let a held unit go on
  killing, by an oversight, and that was 0.13%; no other share reported here depended on it.) Staging is prudence, not justice, and it helps only together with holding
  the deceiver to account. In the model it applies only to what a D sends every unit at once; a real rule
  would also delay honest new items by a round, a cost the model doesn't measure.

---

### 9.13 A dominant aggressor (`ae variation dominance`)

The kernel assumes that force works (W4) and that aggressors are few (W5). A separate model
(`rust/src/dominance.rs`) drops both and asks where defence stops working. Strength is 1 per unit plus 1 per
good held. A D takes from one functional unit if it is stronger than that unit alone, and grows by what it
takes. The defenders stop it, returning what it took, if together they are at least as strong. A coalition
applies one restraint with joint capacity. That is one response of one degree, not several added up, the
reading under which #36's "one responder at a time" bounds degrees, not capacity. All D strategies over 6
rounds are enumerated, for 2–4 units with 1–2 goods each.

- **Answered at once by all**: the D is stopped in every scenario in which it acts, iff it starts at most
  two below the coalition's strength. A taking moves the margin by two, since the D gains what its victim
  loses.
- **Answered a round late**: each round of delay allows another taking, two more of margin. With 3 units of
  strength 3 each (total 9), a D of strength 6 becomes dominant in 74.93% of its strategies.
- **Answered by the victim only**: a D stronger than any one unit picks them off one by one. With 4 units
  of strength 3, a D of 4 becomes dominant in 44.54% and one of 8 in 97.23%.

Lean proves the threshold for any strengths, any number of units and any delay (`AE.Dominance`): each
taking moves the margin by two (`run_margin`); answered after at most k attempts, the coalition stops the
D whatever it attempts iff it starts 2k ahead (`held`, and `dominant` for the converse, when every attempt
succeeds); at once, the threshold is two (`at_once`); and the victim alone stops the D exactly when its
taking failed (`victim_alone`). The enumeration adds only that, at these sizes, the D can find victims it
outweighs.

**In the engine** (`--strength N`): each functional unit has strength 2 (its body and a good), a D starts at N,
and a taking not yet answered moves one from its victim to the D. Enforcement against a D, and seizing back
what it took, work only if the enforcers together are at least as strong. A D too strong for them stays
revealed and free (F1). With 2 units (joint strength 4) at h=3, a D of strength 2 is stopped in every
scenario, as without strength, and one of 3 makes 62.96% fail. With 3 units (joint strength 6), 4 is
stopped every time and 5 makes 71.35% fail. Both cuts fall at joint strength minus two, the Lean threshold
for an answer at once (`at_once`), since the kernel answers at the next enforcement. The engine's gate is
that model, proved: `strongEnough` states the Rust check (`2e - k ≥ n + k`, for `e` enforcers after `k`
takings), `strongEnough_iff` shows it is exactly `run`'s "stopped" after those takings, and
`strongEnough_cut` gives the cut, at most two below the enforcers' joint strength after one taking, checked
on both measured cases. E1–E5 hold with strength on (justice test `strength`).

**With delay** (`--delay on`): the court sits only at the start of even rounds (and in the final
settling), so an act waits one or two rounds for its answer, and a D can make two takings before it.
Lean's `held` and `dominant` with k = 2 predict that the cut moves to joint strength minus four. It does,
at h=3:

| Units (joint strength) | D's strength | Failing | Prediction |
|---|---|---|---|
| 2 (4) | off | 0.01% (a kill, no unit left) | — |
| 2 (4) | 1 or 2 | 9.63% (9.23% the D too strong to stop) | fails: 1 + 4 > 4 |
| 3 (6) | 2 | 0 | holds: 2 + 4 ≤ 6 |
| 3 (6) | 3 | 21.17% (21.11% too strong) | fails: 3 + 4 > 6 |

So a round of delay costs two of margin in the kernel too, as in the separate model. E1–E5 hold with the
court sitting every other round (justice test `strength`). A D of strength 2 that two units stop when they
answer at once beats them when they answer a round late.

**Two Ds** (`--nd 2 --classes 1 2`, h=2; each D has the given strength and is answered separately). Share of
scenarios in which a revealed D isn't removed:

| Units (joint strength) | D's strength | at once | delay |
|---|---|---|---|
| 2 (4) | off | 8.00% (no unit left) | 15.68% (no unit left) |
| 2 (4) | 1 or 2 | 8.00% + 0.00% too strong | 15.68% + 32.75% too strong |
| 2 (4) | 3 | 85.63% | 15.68% + 54.13% too strong |
| 3 (6) | off or 2 | 0 | 2.68% (no unit left) |
| 3 (6) | 3 or 4 | 12.34% | 2.68% + 60.99% too strong |
| 3 (6) | 2, with delay | — | 2.68% + 14.93% too strong |

With two Ds the cut falls one unit lower: three units stop a D of strength 2 but not 3 (one D: 4 but not
5), and a round late not even 2 (one D: 2). Only working units enforce, so the second D, by disabling one
unit while the first is answered, takes that unit's strength out of the coalition: against several Ds the
margin is the coalition less what all of them can take or disable before it answers, which is
`dominant` with the Ds' moves summed. Two units against two Ds already fail without strength (8.00%, W5),
so there the cut can't be read.

So W4 and W5 are one condition: the defenders together outweigh the D by more than it can take before they
answer. Two things the model justifies are what keep it: anyone may defend (#36), and the record answers in
time (W3 coverage and speed, #42). A D that starts stronger than everyone together is beyond any rule, as
§9.5 found for colluding Ds.

The same cut in the full engine (`--strength`), estimated from resampled stories (`ae sample --estimate
--resample 50`, 100,000 stories a world, seeds 1–3, §9.17). Checked exhaustively at h=3 for 2F 1D, 0% at
strength 2 and 62.96% at 3, against estimates of 62.6–63.4%, and for 3F 1D at strength 4, 0%. The share of
scenarios failing, by each D's starting strength (each F has 2), with the range over the three seeds:

| world | h | stopped (0% failing) | first failing strength | failing there, h=3 | failing there, h=4 |
|---|---|---|---|---|---|
| 2F 1D | 3 / 4 | 2 | 3 | 62.6–63.4% | 63.7–64.8% |
| 3F 1D | 3 / 4 | 2–4 | 5 | 71.1–71.7% | 72.1–73.3% |
| 4F 1D | 3 / 4 | 2–6 | 7 | 75.5–76.5% | 76.8–78.1% |
| 3F 2D | 3 / 4 | 2 | 3 | 11.5–12.6% | 11.6–13.0% |

Each share's standard error is 0.4–0.7 points (1.2 for 3F 2D). An earlier version of this table used plain
weighted stories, which put the h=4 shares well above these (72.5%, 83.3% and, for 3F 2D, 85.1%): with
effective samples of a few hundred their heavy tail inflated them, and resampling removes that (§9.17). The
cut itself was never in doubt, since on one side no story fails and on the other thousands do. With one D the cut is where §9.13's model puts it: stopped iff it starts at most two below the Fs' joint
strength (2·nf − 2), and strengths come in pairs (3 and 4, 5 and 6 give the same counts), since a taking
moves the margin by two. With two Ds it falls to 2: two Ds of strength 3 against three Fs fail, as the
Ds' strengths summed (6) exceed 2·nf − 2 (4), though each alone wouldn't. That fits the Ds' strengths
adding up, as W5's margin asks (fewer Ds by a margin), on the one two-D world the engine can hold: its
state packs at most five units (nf + nd ≤ 5), so 5F and 4F 2D are out of reach without a wider encoding.

### 9.14 Mixed conventions (`ae variation mixed`)

Every convention passes the test in both its readings (C1–C13, and how long the exemption lasts), and the
engine runs one reading per world. Friedman (1994; literature DF9) predicts violence where parties classify
the same act differently. A separate model (`rust/src/mixed.rs`) puts two or three functional robots that
read one question differently in one world. Each question has a contested act, force against a target,
which the wider reading permits and the stricter counts as an aggression. Each reading applies the kernel's
rule to the same facts: force against a robot it doesn't count as an unanswered aggressor is an aggression,
and force against one it does answers it, once. In each of four rounds each robot acts or not, and every
choice is a scenario. There are three ways for such a society to act: each robot on its own reading; only
on common ground, where every reading present permits the force (the kernel's "proof all members hold",
W3, read for the classification as well as the facts); or by a reading the parties chose before they
dealt. Two more, the aggressor's risk and covenants, follow the table.

| Kind | Questions | Own reading: feud | all act | Common ground: feud | a wrong stands |
|---|---|---|---|---|---|
| the wider reading permits more against the rogue | late force (R7′), compensation (R7″), seizure from its goods (C4), a stranger's late answer (C10), a graver degree (C11) | 81.76% | 3 of 4 rounds | 0 | no |
| it permits force against another robot | the author of an order (C5), a hazard's holder (C12), a partner (C13) | 96.62% | 4 of 4 rounds | 0 | no |
| it says the rogue owes its victim (a claim, premised) | compensation (R7″) | 81.76% | 3 of 4 rounds | 0 | yes |
| it says a good is another's | C1, C2, C3, C6, C8; C7, C9 | 96.62% | 4 of 4 rounds | 0 | yes |

Which kind a question is comes from the justification model. Where the stricter reading's norm also passes
under the wider one, the wider reading only says the target can't object to more, and leaving it unused
wrongs no one: restitution in kind passes under liability and the lasting exemption (`ae justify --rounds 4
compensation`), and so do restitution without seizure (`restitution`), the victim answering alone
(`strangers`), the hand answering alone under authorship and partnership (`parties`) and no return of a
spread under negligence (`burdens`). Where each reading refutes the other's norm, they assign a good to
different owners: credit, promises, consent, fiduciary status, fraud, labour and imposed gifts (`--credit`,
`promises`, `capability`, `fiduciary`, `fraud`, `labour`, `imposed`).

(Feud: scenarios with force between functional robots that some reading counts as an aggression. All act:
rounds of feud when every robot acts in every round.)

**Acting on their own readings, robots that differ feud**, as Friedman predicts. Each side's answer is the
other's aggression, so with everyone acting the force between functional robots lasts from the first contested answer to the
horizon (proved for any number of robots and rounds: Lean `AE.Mixed`, `own_feud`); no
rule of proof ends it, since the two sides agree on every fact. **On common ground nothing is unjust under any
reading**, in every scenario (Lean `common_never_grows`: no reading ever counts a new aggressor): no robot is made an aggressor, and the rogue's aggression is itself common
ground, since defence while it acts passes every reading. What common ground costs depends on the kind.
Where the wider reading only permits more, nothing is lost, even where its target is a robot (an author, a
partner, a hazard's holder): a permission unused wrongs no one. Where it says a good is another's, the
holder keeps it, as with a contested good (#15), and under the wider reading that wrong stays unanswered.
Parties can remove it by choosing a reading before they deal (credit terms, a promise's force, a
fiduciary's status, what a gift requires, whether fraud voids it), which every reading leaves to them; this
is premised, not derived. Strangers have no prior deal: an abandoned good and an unchosen gift stay where
they are.

**In the engine.** Per-reading classification doesn't fit the engine, where the revealed set is one record
every member must prove, so the duration question is checked by composition. With one D and `--surcharge on`,
a victim surcharges in 39.50% of the scenarios (2F, h=3; 23.07% for 3F at h=2). Where the victim reads R7′ and
another unit R7, each of those is a contested act, and `own_feud` says what follows while both act. On
common ground the kernel is the world without a surcharge, which fails in none; the world with it fails in
none either, so survival alone doesn't see the dispute.

So disagreement on a convention is no reason to give up the kernel's burden of proof; it is a reason to
extend it. The rule "force only on what every member can prove" already settles disputes of fact; read for
classification, it settles disputes of convention the same way, at the price of leaving the status quo
where the readings disagree on who owns a good. That price is Friedman's focal point, the status quo, arrived at by
the burden of proof instead of by bargaining.

**Two other ways** (premises.md #53, justification.md §4). Under **the aggressor's risk** (R15) the wider
reading answers the rogue, whose act every reading counts as an aggression, and common ground decides the
rest, no further than restraint until settlement or liability up to the damage. Where there is a common
aggressor, no functional robot meets contested force and no wrong against a victim stands; what the
stricter reading counts as unjust (99.97% of scenarios) is force against the rogue only. Where the act
itself is disputed, R15 is common ground and the wrong stands as before. A fourth kind separates the two:
where the wider reading is taken to make the answer owed (compensation as a claim the victim holds),
common ground leaves the claim standing, and R15 answers it. In the R15 columns "stands" counts only wrongs
against a victim; "vs D" counts those against the rogue. A second table runs R15 with its bound: restraint
each round until the rogue settles at round s. It holds the rogue in exactly the s rounds before settlement
and never after, in every scenario, without feud; the victim's claim stands only if the rogue never settles,
since restraint holds the aggressor and doesn't make the victim whole. These hold by construction (the
policy encodes settlement, and only functional robots act), so the run checks the code; and the model has no
degrees or goods, so "restraint" and "up to the damage" are labels here, checked in `ae justify force` and
`compensation`. Under a **covenant**, robots that signed a contract choosing a reading are
judged by it, every reading deferring to their choice. Nothing stands for a signer, and everyone else stays
on common ground (Lean `risk_run`, `covenant_never_grows`). The kernel keeps to common ground. R15 is a
premise it could take, and covenant communities (§4) can take more by contract.

A test over resolutions in place of R15 (`ae variation resolutions`, justification.md §4): no robot that
every reading counts as innocent bears a wrong under any reading. Over the six questions about the rogue
at h=4, own readings force an innocent in 81.76% of runs, common ground leaves the owed claim standing,
and R15 passes every question.

### 9.15 Incapacitation of a D that can't pay (`ae variation custody`)

The kernel treats goods abstractly: a D's debt is always paid, by its pledge or by seizure, so a D that
can't pay never arises here. A separate model (`rust/src/custody.rs`) isolates it. One D and its victims,
six rounds. Each round a free D aggresses or not: every strategy is a scenario, and the persistent D, which
aggresses whenever free, is shown apart. An aggression consumes a good worth 1. A seen one is owed: D pays
from its wealth while it has any; otherwise the loss stands and D is unsettled. Under R7 it is free after its
act. Under R7‴ (premises.md #52) it may be held until it settles, and since it can't pay, until its victims
pardon it, after `t` rounds. Holding costs the victims `c` a round.

With a tenth of acts missed and a D that can't pay, holding to the horizon cuts what is lost from 3.00 to
1.08 goods over every strategy (6.00 to 1.11 for the persistent D), and repeats from 1.92 to none. It costs
3.84 rounds of holding (4.89). So prudence holds while `c` is below the chance the D aggresses in a free
round times what an aggression costs. That is 1 for the persistent D and 0.5 averaged over every strategy;
at the threshold every `t` costs the same. Above it, pardon at once. Missing half the acts weakens holding
(1.64 lost), since only a seen act can start one. A D with wealth is held only once it runs out. Under R7
there is no choice: every repeat is lost. Holding never recovers a loss; it prevents the next. This measures
prudence under R7‴, a reading the test passes; it selects none.

### 9.16 Single deviations (`ae variation deviations`)

In character, a functional unit acts within the rules and prudently: no mistakes, and only what J3 admits.
The Ds stay free to do anything (W5). A single deviation is one act out of character, by one unit, in one
round: an honest mistake (a taking, a breach of a cover, or with `--prepared` what looks like a preparation
for a kill), or an imprudent but permitted act, which is a norm, a cut or a pardon the engine offers with
J3 off and not with it on. Each is compared with the same round played in character from the same state:
for a mistake, the round without it; for an imprudent proposal, the proposer doing nothing; for a pardon,
the round's in-character options, which with one D pardon nobody (J3 refuses the killer's pardon, and the
code asserts it): the community enforcing instead. Both continue in character to the horizon, with every move of the Ds.

| | 2F 1D, h=3 | 3F 1D, h=2 | 2F 1D, `--prepared`, h=3 |
|---|---|---|---|
| in character: a functional unit answered, or one killed by another | none | none | none |
| mistakes (takings, breaches, preparations): new outcomes | none (54,744) | none (6,714) | none (92,138) |
| imprudent norms: new outcomes | 12 of 15,368, a gap, no failure | none (1,124) | none (25,914) |
| imprudent pardons of a killer: new outcomes, failures among them | 72 of 72, a failure | 63 of 63, no failure | (none offered) |
| a deviant, or another unit, answered | never | never | never |

An honest mistake is confessed, paid and absorbed: nothing becomes reachable that its counterpart can't
reach, and no functional unit is ever answered for it. A single imprudent norm opens no failure within these
horizons, only a gap: a held killer that was an outsider never agreed to the estate rule, so it keeps what it was promised, and a job left to it is left undone until that
promise lapses. That is unlike §9.4's worlds without J3, where every proposal may be imprudent. The one deviation that
opens a failure is an imprudent pardon of a killer: with two functional units the pardoned killer may kill
the last one, which is what J3's pardon rule is for. Paired with one honest mistake allowed afterwards (on
both sides of the comparison), the pardon opens exactly the outcomes it opens alone: the two deviations
don't compound here. Comparing each deviation with its counterpart, rather
than counting outcomes, ties a difference to one act; mistakes and imprudent norms show none. Imprudent cuts
are offered only with `--prepared` (1,756), and open nothing.

Narrower characters get the same test: in-character runs and the continuation keep the character, and one
round from each in-character state is played out of it (2F 1D, h=3). A strict community, which never
forgives or pardons, forgiving once (2,846 instances); a lenient one, which forgives or pardons whenever it
may, collecting once instead (1,006); a D that only takes, killing, arming or imposing once (5,794); and,
where a surcharge is on offer (R7′), a vindictive community, which surcharges whenever it may, collecting
plainly once (1,006). None opens a failure or makes a functional unit an aggressor; the new ends are the
act's own (a pardon, a collection, a surcharge forgone, a unit lost to a kill). A patient community, where
striking first is open to it (`--preempt may`), is the exception that shows what the others are not: one
unit striking one unproven unit, once, opens a failure every time (a unit destroyed by a unit, a job left
uncovered), and every time the striker, and no one else, is answered as an aggressor (11,588 instances at
h=3; the report runs h=2, since optional strikes in every round multiply the moves; test
`a_first_strike_is_answered_on_the_striker`). A D that kills only unseen is no character here: whether a
kill is seen is the record's, all or none. This tests the rules against conduct, not the rules' justification, and
proves nothing beyond these sizes (`rust/src/deviation.rs` tests `in_character_no_functional_unit_is_answered`,
`one_act_out_of_character_opens_no_failure`).

### 9.17 Sampled stories (`ae variation sampled`, `ae sample`)

Worlds with more units can't be searched: with two Ds one round has millions of combinations (4.6 million
for 4F 2D). A sampled story draws each round part by part instead (the drone's fate, enforcement, the
proposer's act, each D's answer, proposal and strike, the lot, a mistake) through the engine's own stages,
so a round costs one draw. Each story has a cast: the community default, strict or lenient, and the Ds
default or takers only (§9.16). It has no deviation, or one act out of character in one round: a mistake,
an imprudent proposal or pardon, the community or a D out of its character. A tenth are controls with no
character: J3 off throughout and one mistake allowed.

What a story shows is sound: it is a scenario of the engine. In the 2F world every sampled end is an end of
the exhaustive search (`sampled_ends_are_engine_ends`), and a story that broke an invariant could be
replayed (`ae sample ... --replay K`). What no story breaks is only "not found". Parts are drawn uniformly,
so stories aren't uniform over scenarios, and these samples estimate no shares.

Shares are estimated by weighted stories of the plain world (`ae sample --estimate`, no cast): each part's
draw multiplies the story's weight by the number of options there and the drawn option's own multiplicity
(an answer's or proposal's weight, a lot order), as the exhaustive search counts them, so the mean weight is
the number of scenarios (Knuth's estimator). Given uniform draws (`Rng::below` redraws past the largest
multiple of n, so there is no modulo bias), the count and the failing count are unbiased; the share is their
ratio, which is consistent but not unbiased, and its bias shows when few stories carry the weight. Each
estimate is printed with standard errors (the share's by the delta method) and the effective sample size
(Σw)²/Σw², the number of equally weighted stories it is worth. With the record private, 2F 1D h=3 has
1.369·10¹² scenarios, 63.2% failing. At h=2 (2.454·10⁸, 64.41%) 50,000 stories give 63.99% ± 0.82, an
effective sample of 3,418. At h=3 the weights concentrate: 20,000 stories are worth 76–214, each share
carries about ±3.5 points, and six seeds give 63.2–71.6%, all at or above the exact share (`--check` adds
the exhaustive count; test `weighted_stories_estimate_the_exhaustive_counts`, which also checks that the
exact values lie within four standard errors). With weights this heavy-tailed the standard error itself is
an underestimate: in the exhaustive 2F 2D world at h=2 (8.0% failing) 20,000 stories give 2.9% ± 1.0.

Resampling fixes most of this (`--resample R`, `estimate_resampled`). The stories advance a round at a
time, and after each round but the last they are redrawn in proportion to that round's weight (systematic
resampling), so more of the sample follows the parts of the tree that branch most, instead of a few stories
carrying all the weight. The count is the number of starts times the product of each round's mean weight,
which is unbiased (the standard result for sequential Monte Carlo); the share is the last round's weighted
share. The stories are split among R independent runs, and the standard errors are those of the R runs'
estimates, which need no model of how resampling correlates stories. At h=3 above, 20,000 stories in 20
runs give 62.7–63.9% over the same six seeds, each ± 0.9–1.3, with effective samples of about 2,800
(test `resampled_stories_estimate_the_exhaustive_counts_at_h3`). In the exhaustive 2F 2D worlds at h=2
they give 6.2% ± 1.1 (exact 8.0%), 10.4% ± 1.6 with two classes (exact 8.0%), and 99.19% ± 0.34 with the
record private (exact 99.46%), each count within two standard errors.

| world (100,000 stories in 50 runs, seeds 1–3) | scenarios | failing | stories that failed | effective sample | plain weighting: scenarios, failing |
|---|---|---|---|---|---|
| 4F 1D, h=4 | 0.92–1.01·10²⁰ | 0% | none | 8,300–8,700 | 0.8–1.2·10²⁰, 0% |
| 4F 1D, h=4, record private | 4.14–4.31·10¹⁸ | 91.2–91.5% ± 0.2 | 83% | 17,800–18,200 | 4.5–4.6·10¹⁸, 88–94% |
| 4F 1D, h=4, two mistakes, preparations visible | 2.36–2.45·10²³ | 0% | none | 3,700–4,400 | 1.5–6.4·10²³, 0% |
| 5F 2D, one class, h=3 | 0.99–1.04·10²⁷ | 0% | none | 980–1,050 | 0.3–4.0·10²⁷, 0% |
| 5F 2D, one class, h=3, record private | 3.55–3.76·10²⁵ | 100% | all but one | 5,500–5,700 | 2.8–3.4·10²⁵, 100% |
| 6F 2D, one class, h=3 | 5.1–5.9·10²⁷ | 0% | none | 870–920 | 1.9–2.3·10²⁷, 0% |

Each count's standard error is 2–8% of it, and the three seeds agree within it; plain weighting, with
effective samples of 10–122 here, put the 6F 2D count at under half of this, which is what a heavy-tailed
estimator usually does (most runs fall below its mean). No story of the default worlds fails, so their
share is below what 300,000 stories can see, not shown to be zero. Without a shared record almost
everything fails once there are two Ds; the exhaustive 2F 2D worlds agree (96.0% at h=1, 99.5% at h=2).

| | 4F 1D, h=4 | 5F 2D, one class, h=3 | 6F 2D, one class, h=3 |
|---|---|---|---|
| stories (controls / in character / one deviation) | 2,000 (205 / 850 / 945) | 1,000 (93 / 435 / 472) | 1,000 (108 / 455 / 437) |
| a functional unit revealed as an aggressor, or killed by another | in none | in none | in none |
| end signatures no exhaustive small world reaches | 14 | 25 | 26 |

A signature is an end's failure atoms and the events that happened. The reference is every signature of
the exhaustive small worlds with J3 off and one mistake allowed (2F 1D h=3, 3F 1D h=2; 93 signatures), a
superset of every cast. The new signatures are all successes that combine several settlements of debts in
one story: a D that takes again and again, with one taking paid, another pardoned, another resisted (story
213 of the 4F sample, a lenient community and a taker). One D in three rounds can't do that. These are the
variations the small models don't cover: a repeat aggressor with mixed settlements, and two Ds' debts at
once.

The repeat aggressor is confirmed exhaustively one round further: 2F 1D at h=4 (J3 off, one mistake
allowed; 129 signatures, 43 beyond the small worlds, counted when a killer was still removed) reaches every signature of the 4F 1D sample, leaving
none unseen (`ae sample --nf 4 --h 4 --stories 2000 --seed 1 --reference-world 2 4`: 33 minutes and 6.3 GB,
the last round streamed in chunks). The two-D signatures of the other samples stay sampled, to confirm on a
larger machine or a faster search: 2F 2D at h=3 (`--reference-world 2 3 --reference-nd 2`) needs more
than 16 GB held as layers. Searched depth first, a few states at a time, it fits in under 1 GB, but one
chunk of 16 states at round 1 takes over five minutes and there are 821 such chunks: some 70 hours
(`AE_PROGRESS=1` prints the progress). The one-D reference now takes 0.7 GB instead of 5 GB.

### 9.18 The rules ablated (`ae variation ablation`)

Each of the engine's four rules (A8, K2, K7, J3) left out in turn, and all of them, in four small worlds
(exhaustive; the worlds with a mistake at h=2, since without K2 or J3 their h=3 searches exceed 14 GB):

| world | all | no A8 | no K2 | no K7 | no J3 | none |
|---|---|---|---|---|---|---|
| 2F 1D, h=3 | 0% | 0.63% | 91.50% | 41.55% | 3.20% | 94.98% |
| one honest mistake, h=2 | 0% | 0.14% | 80.41% | 30.81% | 0.64% | 86.45% |
| prepared, a mistake, h=2 | 0% | 0% | 80.84% | 4.08% | 0% | 81.07% |
| 3F 1D, h=2 | 0% | 0% | 80.05% | 47.13% | 0% | 88.76% |

Every rule fails some world when left out, so none is idle; K2 (evaluating proposals) carries the most,
and only without it does a functional unit kill another (1.6–2.9%). A8 and J3 cost little where they are
missing (under 3.2%), and nothing in the prepared and 3F worlds at h=2: what they guard against needs
rounds, or a mistake, to show. These
are the engine's rules, not the readings: R1–R31 are how the justification models are defined, so leaving
one out is a different model, which the ledger's §3 sets out by hand.

## 10. Relation to argumentation ethics

**Derived (justification.md §1):** the ban on aggression against bodies, from the presuppositions of argument
alone; property by first use, kept until let go, if arguing uses the goods one holds (`reliance`). The
right to refuse, to cut ties and to choose whom one admits follows from these: each is the use of one's
own body and goods. Gifts by delivery pass title, while title without delivery and voluntary slavery are
refuted, if a gift counts as letting go (justification.md §3).

**Derived with enforceability (justification.md §4):** proportionate defence: an aggressor can't object
 to force up to the degree of its own act. It is the only reading that passes the
self-application test with degrees of force and lets a robot resist being silenced; it is also the one
that lets a community survive. The justification model proves
it for force on bodies (nothing, restraint, a strike); the engine's limits (disabling for a taking,
removal only for a kill, and by default for nothing) follow it in degree, proved for the engine's response table
(`engine_force_permitted`). In timing, an answer in the round after the act is defence; holding a killer
longer is defence in doubt (premises.md #169, §5.3).

**Conventions consistent with what is derived, not derived from it (justification.md §6):**
- restitution and seizure for a debt (proportionate force against the body is derived, above; restitution
  in kind is required, and seizure is consistent given a reading of the exemption: `ae justify restitution`);
- contracts as transfers of title, so that a breach costs the pledge and nothing more. A delivered gift
  passes title; in a sale on credit, title on delivery and title on payment are both consistent, so the
  parties choose;
- claims passing by will, and a killer's estate to its victim's heir;
- the victim's (or heir's) right to pardon, and holding a killer until then,
  consistent under restraint until settlement (R7‴), and for attacks on a life derived as defence in doubt (premises.md #169, §5.3);
- the burden of proof on whoever uses force, and with it the demand to stand down before force against a
  threat.

**Modelling choices AE does not fix:** every will names the next unit; how much proof a unit waits for
(unanimous own sight, §5.6); the character of functional units (§6); the grammar of proposals.

**What the law needs besides itself (§9.8).** Lawful units without character do no harm: the kernel stays
safe with them, at the price of one more order of prudence. Defence is different: it can't be required,
only chosen or bought, and when nobody chooses it the aggressor strikes again. So survival needs units for
which defence is prudent, which it is for any unit the aggressor can reach.

**Not a priori, and can't be:** every survival guarantee. It rests on the world (§1): observability of
violence and possession, force that works, few aggressors. And on numbers chosen by prudence: J3's order,
pledge sizes, premiums. Each depends on how many units may fail; each unit may choose them for itself.

**Where the kernel is stricter than some libertarian accounts:** a credible threat is aggression for
Rothbard. The kernel first asks the armed unit to stand down: with an honest mistake that looks like a
threat, striking first would kill innocent units. That follows from the burden of proof.

**Open:**
- The success condition is a goal, not a constraint of AE: AE says what is just, not what survives.
- There is no arbiter whose judgement the parties accept beforehand (Hoppe's answer to "who judges?"); justification.md §4
  shows none is needed between two robots (the possessor keeps a contested good), but none is modelled either:
  disputes that sight alone can't settle stay unsettled (§9.6).
- Property is narrow: cells, tasks and bodies; no land, abandonment, or goods produced by mixing labour.
- The grammar is a modelling choice. A general result would need a proof for every grammar closed under the
  kernel's operations, not an enumeration.
- Closure for 3F does not fit in 24 GB; for 2F with two Ds it is known only for one class and J3 order 3.
- Testimony: units believe any accusation from a partner (§5.4). A rule that weighs testimony, or an
  arbiter chosen in advance, is not modelled; under the `private` record half the scenarios still fail.
- Wills always name the next unit; owners don't choose. Property is still only cells, claims and bodies.
- Drones: at most two, one per owner, built at the start or commissioned during the scenario, upgraded
  after a fixed number of rounds (§9.10, §9.11.3).
- Owners: two fixed fleets (§9.11); an owner doesn't act in the engine, and its instructions are
  proposals; drones may be delivered between owners for a price (`--transfer`, `--price`); a claim with no heir lapses.

## 11. Authority, decomposed

Arguments for a state, or for an authority every party must accept, rarely rest on one role. They bundle
several, and each can be checked on its own. The kernel lets them be separated. For each role: what it
takes, and whether that is a norm (which the justification model tests) or a fact of the world (which it
assumes).

| Role an authority is said to fill | In the model | Status |
|---|---|---|
| Law: settled, known rules (Locke's first inconvenience; Kant's unilateral will) | the derived norms (§10) and the conventions the parties choose; no unit wills them, since they are what any proposer presupposes | derived or chosen; no legislator |
| Witness: a record of what happened | W3: integrity (no entry altered or forged, with W9) and coverage (which acts are recorded) | a fact of the world, not a norm |
| Judge: settling disputes (Locke's second; Kant's "no judge in his own case") | proof from the record (E1, the burden on whoever uses force); between two robots without proof, the possessor keeps a contested good (#15) | derived, given the witness |
| Arbiter chosen in advance | binds by agreement, makes no title (#20). In the evidence model (`ae variation authority`): with no sight of its own it is worse than own sight when everything is observed, and no better than units counting testimony when nothing is; with complete sight it is a complete record | a convention; worth what it sees |
| Enforcement (Locke's third; Kant's assurance) | defence by the members, proportionate (K7, #5); anyone may stop an aggression, one at a time (#36) | derived; who does it is prudence (§9.7, §9.8) |
| Emergency powers ("stricter rules until the killer is found") | force needs proof (E1): no force against suspects. Prudence with one's own means stays open: cutting ties (ostracism, §5.4), admission, pledges, staged adoption | force: refuted; prudence: chosen |

**The witness is not an authority.** A record proposes nothing and judges nothing. It is a means that
several parties use to prove, and it can be infrastructure that no unit owns or controls. Two things make
it work, and they differ in kind:
- *Integrity* is an engineering problem with known solutions. Signatures, append-only logs and Byzantine
  fault-tolerant replication keep a record correct under known bounds. With unsigned messages, agreement
  needs more than two thirds of the holders honest (Lamport, Shostak and Pease 1982, *ACM TOPLAS* 4(3):
  382–401), and so does practical BFT replication (Castro and Liskov, OSDI 1999). Signed messages tolerate
  any number of faulty senders in the agreement itself (Lamport et al.). A proof-of-work chain needs an honest
  majority of computing power (Nakamoto 2008). The condition has the same form
  as the kernel's own W5 (few aggressors): there, two Ds against two functional units fail and three
  functional units don't (§9.5). The model can assume integrity, since technology already supplies it.
- *Coverage* is not solved by consensus. A ledger records what is entered, not what happened: an act nobody
  observed has no entry, and a sensor can be lied to (the "oracle problem"). The hidden murder is a
  coverage failure. The missing unit is known, the killer isn't, and no authority can do better without
  better evidence. An authority isn't a source of evidence. Under the `private` record half the scenarios
  fail (§9.6), and an arbiter would fail them too unless it saw more.

So the residue an authority is supposed to remove is exactly the coverage gap. Within it, the model's
answer is the burden of proof: no force without proof, prudence with one's own means. Kant's argument that
property is only provisional until a civil condition assures it rests on two claims. The first is that
acquisition is a unilateral will, but here first possession is what every counted dialogue presupposes
(#1, #32). The second is that assurance needs a sovereign, but here enforcement is derived and distributed
(#5, #36), and the engine survives without one (§9.1). Nozick's dominant protective agency, which may forbid
others' "unreliable" procedures, has nothing to forbid while proof comes from a shared record that every
party reads alike. The argument revives only with the coverage gap, where it is an argument about evidence,
not about authority.

`ae variation authority` (2 functional units and a D, 3 rounds, burden of proof) measures both claims.
- *The arbiter.* One chosen in advance, with no sight of its own and ruling on two testimonies, fails in
  3.26% of the D's strategies even with everything observed. A D that kills one of two units leaves a single
  testimony, which each unit's own sight doesn't need. With only the victim seeing, it fails in 14.98%:
  better than own sight (59.14%), worse than each unit counting two testimonies itself (9.27%). An arbiter
  that sees every act fails in none, since it is the complete record.
- *Nozick.* Of the procedures, only trusting one testimony ever stops an innocent unit, under partial
  coverage. Against it a prohibition has a ground, but E1 already forbids its force, and anyone may stop that
  force while it acts. Against the others a prohibition forbids the proven defence of a victim, and
  enforcing it is force against an independent that did nothing wrong.

An authority is worth exactly what it adds as a witness.

**Coverage, measured** (`ae variation coverage`, 2 functional units and a D, 3 rounds, burden of proof).
Each act of the D is missed by the shared record with some chance, and is then seen only by its parties.

| missed | two testimonies: failing | own sight: failing |
|---|---|---|
| 0% | 0 | 0 |
| 10% | 0.48% | 1.91% |
| 20% | 1.04% | 4.23% |
| 50% | 3.22% | 14.79% |
| 100% | 9.27% | 59.14% |

Every failure is a D that goes free, and no innocent is ever stopped: the burden of proof holds at every
coverage. Failure grows from the first missed act, and no rule of proof makes up for it. A missed act
leaves its victim's word alone, or nothing if the victim is dead. The kernel deters no one, because every D
strategy counts, so coverage buys stoppability, not deterrence. Criminology's finding is the human analogue:
the certainty of being caught deters far more than the severity of the sanction (Nagin 2013), and police
deter most as visible sentinels. The kernel's design matches it. Severity is outside the kernel's common ground (beyond the degree refuted, up to it
permitted only under R7′), and everything rests on the record (certainty). The kernel's holding of killers is
incapacitation, not deterrence.

**A deterrable D** (`ae variation deterrable`). This D chooses its strategy instead of trying every one. It
weighs a gain G, kept if it goes free, against a cost c of acting. If stopped, it loses the gain (the just
response) and e·G more: under liability (R7″) what enforcement cost its victims, up to that; beyond it, a
surcharge, which only R7′ permits. Let p be the measured share of aggressing
strategies that end free: 0.48% (two testimonies) to 1.91% (own sight) with a tenth of acts missed, and
9.28% to 59.20% with all of them missed. Under return alone (R7) the D is deterred exactly when p < c/G, so
certainty is the only lever. The loss beyond return that would deter a D that acts for free, p/(1−p), is
small where coverage is high (0.005–0.02 at a tenth missed) and above 1 where a private act goes unseen and
only one's own sight counts. Under liability it needn't be a surcharge: if what enforcement cost the victims
(their time, the search, the collection) counts as damage, a premise the model doesn't check, they may
recover it, and where those costs exceed p/(1−p) of the gain they deter even a D that acts for free. Then
full costs can close the cycle of aggression and bare return. A D with nothing beyond what it
took can pay no costs; for it only certainty deters, and incapacitation until settlement (R7‴, premises.md
#52) stops its next act. Criminology finds certainty deters more than severity (Nagin 2013); here severity
beyond the damage is excluded, not weak. This is a study of a chooser placed in the kernel's
world, not a kernel premise: the kernel still assumes the worst D (W5).

For robots, then, the witness can be assumed as infrastructure (W3 integrity), and the model's scope stays
inside argumentation ethics. Coverage is the one human-world "workaround" that technology doesn't remove.
The model names it a premise (W3 coverage) and measures what failing it costs (§9.6). Fiduciary robots that
act for absent owners (§9.11) need nothing more: an owner is a principal, not an authority over others.
