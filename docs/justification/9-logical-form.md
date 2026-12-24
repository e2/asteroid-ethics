<!-- Part of the justification model: ../justification.md is the index. -->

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
- whether there is a duty to argue, which Slenzok affirms as the ground of AE (S1, SL3);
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
- **It is where the debate stands.** Defenders supply this step: Dominiak with a moral ought (DO5), Slenzok with a duty to argue
  (S1, SL3). Critics contest it: Stayton's P1 (ST1–ST9), Ashbach's moral-person patch (AS1–AS12). As a premise it gives
  both one place to argue about, and critics can deny it without disputing any result.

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
some proposal of itself, by someone it applies to (`fails_forbids_advocacy`). The concrete test is this one:
with standards for rules, a proposal for a history, a point and the robot that first held the good, and
"permits a use" read as "guarantees it" (that robot's dialogue in force there, no other's), a standard passes
the bridge's test exactly when it passes the self-application test (`selfApplication_iff_passesT`), so
publicity gives the self-application test of every justified standard (`selfApplication_of_publicity`).
The reading of "permits" as "guarantees" is R2. It is a second normative step: it follows from security, that no one may stop a proposal the
rule permits (R19), where one use stops another (F4; `secure_iff_exclusive`, #63). The proposals' scope, the first holder, is carried to later
holders by fresh start (R12). Publicity can't be dropped
(`publicity_needed`): the barrier applies to it as it did to the bridge, so it is still a normative
step, and it is still a premise.

What changes is what a critic has to deny. Before, it was "a justified rule passes this test", which reads
as the model's own invention. Now it is "a justified rule may be openly advocated by everyone it applies
to": to reject it, a critic has to hold that some justified rule forbids its own advocacy, that a rule can
be right while those it binds may not say so and argue for it. Metaethical critics can still deny it (kind
E), and the decomposition doesn't make it logic. It mentions no body, good or aggression. Whether other
ethical theories share it is not yet shown: publicity conditions differ in what they require (that a rule
can be known, communicated, advocated or challenged), and some accounts allow justified secrecy. A comparison with other publicity conditions (Kant's transcendental
formula of public right, Rawls's publicity condition) waits on reading them (literature.md, "Not yet read").

**Publicity, split.** Publicity is itself two readings of "justified", and each is needed
(`publicity_iff`, `argumentative_not_enough`, `universal_not_enough`):
- **Argumentative justification**: a justified rule can be argued for, so some proposal of it is
  permitted. This is Stayton's P1 (ST6), "whatever can be justified can be argumentatively justified", and
  Hoppe's own claim that justification is propositional justification.
- **Universality**: a justified rule doesn't reserve its advocacy to some of those it binds. If it permits
  one proposal of itself, it permits every one.

Each reading alone admits a rival standard. A rule that lets only a privileged robot argue for it is
argumentative and fails the test, the shape of the `authority` standard. A rule that lets no one argue is
universal, vacuously, and fails the test, the shape of `neither`. So the bridge rests on two premises a critic
can reject one at a time: denying the first is Stayton's objection (ST7: one can justify privately), and
denying the second is holding that a rule can be justified while only some of those it binds may say so.
Neither is derived. The split shows which one a critic denies, and that the test's witnesses against the
rivals are the cases where one of the two fails.

**The challenger.** The first reading has a dialectical defence. Whoever demands a justification of a rule
("why argue?", "why this rule?") demands an answer, and so accepts, for the rule it challenges, that a
justification would be an argument. Granting that step, argumentative justification holds for every rule
someone challenges, and with universality the bridge holds there (`bridge_on_challenged`). It reaches
nothing nobody challenges: with no challenge, a rule that permits no proposal may be counted justified and
fails the test (`unchallenged_not_enough`). So Stayton's objection (ST7) is answered for the critic who
raises it, since raising it is a challenge, and not for an agent that never asks. The step from a challenge
to that acceptance is a premise, stated here, and the theorem fixes its scope. It can't be derived from
the facts: a rule that is challenged, counted justified and permits no proposal of itself is consistent
with all of them (`challenge_premise_needed`). (#191 starts from the one that asks, and does without universality: what is justified to it leaves it
its means, so a rule that fails has a victim it can't be justified to, `someone_left`.) The global sceptic's "why argue at all?" challenges every
rule, and so accepts argumentative justification, all of P1 (`global_challenge_iff`).

**"Every proposal" decides use against need.** A robot can argue from any of several things it holds, and each gives a
different proposal, with different uses. Publicity covers them all, and so protects every held means a robot could argue from
(`publicity_by_use`). Weakened to some proposal for each robot, it protects none in particular, and a rule that leaves each a
cell to argue in passes (`some_proposal_by_need`, `cell_passes_by_need`). That derives R16 from publicity, if proposals are counted
as acts and not by what they say: R17, a premise of its own, argued for in §4.

**Whom universality covers (R18, R18′).** Formally, "every proposal" is every proposal a robot can make from what it holds. A robot that holds no
room makes none, so read that way universality says nothing for it. R18 adds that nobody it binds may be deprived of the place it argues from, which the conditions for title already give
(`place_kept`, #154); whoever comes with a place then makes proposals like anyone else. The wider R18′, not adopted, asks that everyone have a secure chance to propose the rule, with a place or not. No rule gives that and lasting title in every room as well (`tenure_bars`), and one room open to all by turns is
enough, with first possession in the others (`forum_secure`, `forum_elsewhere`; #62). In that room the self-application test doesn't
bind, since it would give the first holder lasting title ([criticisms.md](../criticisms.md), 2). The order of turns is given from outside, since no impartial
rule can supply it (`impartial_bars`), and R18′ binds only as far as it can be met (R20, #64).

**Publicity's variants.** "Publicity" names four different premises, and they are not interchangeable:
(a) every proposal of a justified rule is permitted (`Publicity`); (b) the same, on the rules someone
challenges (`bridge_on_challenged`); (c) every proposer's means are permitted (`MeansPublic`); (d) as (a),
for the proposers in some set, such as the parties a rule affects (`PublicityQ`). Every refutation needs
only (c), which is the bridge itself (`means_refutes`). (a) gives (c), given use, and (c) doesn't give (a)
back where proposing uses more than the proposer's means (`means_not_advocacy`). (d) gives the test for that
set only (`bridge_Q`), so a refutation holds under it when its witness is a proposer in the set. Public
accessibility, the publicity of discourse ethics and public reason are further readings, and the model
takes no position on which of them an ethical theory should accept; it shows that its results need the
weakest, (c).

**Refutation, a family** (Lean `AE.Form`, section Refutation). "Performative contradiction" has several
readings, and the model's is one of five:

| Reading | A rule is refuted if… | Relation to the model's |
|---|---|---|
| some (the model's) | it forbids some proposer's means | — |
| every | it forbids some means of every proposer | stronger: implies some (`every_gives_some`) |
| self | it forbids the means of the one actually arguing | stronger: implies some (`self_gives_some`) |
| advocacy | it forbids some use some proposal of it makes | weaker: implied by some, given use (`some_gives_advocacy`), and strictly (`advocacy_broader`) |
| logical | "it is justified" has no model together with publicity | the same, given that a proposal uses exactly its proposer's means (`some_iff_logical`) |

So the performative contradiction of the model *is* a logical one, an inconsistency between "this rule is
justified", publicity and the facts of the history, once proposing is read as using the proposer's means
and nothing else. Which results survive every reading: a rule forbidding every proposer's means (slavery
for all) is refuted under all five (`forbid_all_refuted_every_way`). A rule privileging one robot is refuted
under some, advocacy, logical and the other robot's self, but not under every, and not when only the
privileged robot argues (`privileged_split`). So the results against privilege (#2's "a privileged robot's
word", impartiality #23) need refutation read over every possible proposer, as publicity's universality
reads it (`publicity_iff`), not over the actual arguer alone. A critic who reads performative
contradiction as the actual speaker's only keeps self-ownership against slavery for all, and loses the
results against privilege.

**Scope: what the verdict binds.** The results reach different things, and each reach has its own ground.

| Over | Reach | Ground |
|---|---|---|
| robots | every robot that could argue, whether its dialogue was held or prevented by force | `characterise`, `actual_fails_every` (a standard counting only held dialogues fails) |
| robots that can't argue | drones: custody, given R8 and R9; robots that never argue: unprotected, as before | `commissioning`, `prevention_selects_custody` (#11) |
| histories | every history, of any length | `characterise`, `openness` |
| goods | any number, the verdict on one good free to read every good's history | `characteriseS`, `characteriseS_title` |
| bodies | every body, never let go | `self_ownership` |
| norms, under the bridge | every rule, given publicity | `bridge_of_publicity` |
| norms, under the challenge premise | every rule someone challenges; every rule, if challenged by the global "why argue?" | `bridge_on_challenged`, `global_challenge_iff` |
| norms nobody challenges, without publicity | nothing: such a rule may be counted justified and fail the test | `unchallenged_not_enough` |
| agents | no agent is obliged to argue; the verdict binds norms, whoever proposes them | `bridge_needed` |

What lies outside every row is stated in premises.md §4.
