# The Longer Tour

*The [README](../README.md) is the short way in. This page has more detail, in plain words, and a [map](#map) of every document.*

**Can we prove what's right and wrong, before somebody decides it for us?**

Machines will soon act for companies, governments and you, and each will follow somebody's idea of right and wrong. Nobody has a proof of one that everybody accepts. So an answer gets picked, mostly by whoever has the power to pick.

This project tries another way: build an ethic from logic, step by step, and let a computer check every step. This page says what it starts from, what came out, and what it doesn't show. You need no philosophy and no programming to follow it.

![Three mining robots arguing on an asteroid ledge over an ice seam, a fuel cell, and a rack of drills](img/banner.jpg)

*The robots are our test track. They have no government, no history and no side to root for, so what is left to look at is the rule itself.*

## Contents

| If you want… | Go to |
|---|---|
| the idea, in plain words | [The big idea](#the-big-idea-in-one-minute) and [the claim](#the-claim-in-30-seconds) |
| the results | [What it found](#what-it-found) |
| the limits | [What it does *not* show](#what-it-does-not-show) |
| to settle an argument | [What you can fairly say](#what-you-can-fairly-say) |
| to know whether it is serious, as a libertarian or a sceptic | [Is it serious?](#is-it-serious) |
| the philosophy | [For philosophers](#for-philosophers) |
| the code, or AI agents | [For builders](#for-builders-and-ai-users) |
| something to write about | [The story](#the-story) |
| to know what comes next | [Where it is going](#where-it-is-going) |
| to see the robots | [Watch it run](#watch-it-run) |
| to ask your own questions | [Explore it with an AI](#explore-it-with-an-ai-no-coding-needed) |
| to check it yourself | [Run the checks](#run-the-checks) |
| a particular document | [Map](#map) |

## The big idea, in one minute

Suppose that two parties meet who share no owner, no law and no judge: two people, two companies, or two AI agents. Both want the same thing. One can take it, or they can argue about it.

*If they argue, does arguing already commit them to something?*

In 1988 the philosopher Hans-Hermann Hoppe made a bold claim. **Some rules can't be argued against
without contradicting yourself, because arguing already assumes them.** If you argue that you may take my
body, you are using your own body to argue, and you're asking me to answer you rather than shove you. So
"bodies are up for grabs" undercuts itself the moment you say it. From there Hoppe claimed you get the
core of libertarianism: you own yourself, and things belong to whoever used them first.

If that works, it is a big deal. Moral philosophy has a famous rule, Hume's law: you can't get an "ought"
from an "is". Most people treat rights as opinions, traditions or deals. Hoppe's argument says some rights
are more like the rules of logic: deny them and you're tripping over your own feet.

People have debated it in essays for almost forty years, and the essays mostly talk past each other. Is a
"performative contradiction" a real contradiction? Does it cover your phone, or only your vocal cords?
What about the punch, the thief, the debt, next week?

**This project stops debating in prose.** It rebuilds the argument as a precise model, small enough for
a computer to check completely, and asks it every one of those questions. The setting is a mining asteroid run by robots, some of them broken or hostile, with no police and no off switch. They argue about the ice, about who took the fuel cell, and about whether a 2-to-1 vote can hand the drills to the majority. (It can't.)

## The claim in 30 seconds

> **To argue that someone may take your body or your things, you must use your own body and things to
> argue, and ask to be answered with words rather than force. A rule that denies this to someone can't be
> argued for by the one it is used against.**

From that, and from premises it lists openly, the model derives:

- **You own your body.** Nobody may enslave you.
- **What you take up first is yours**, until you let it go or give it away. (This needs one more premise than your body does.)
- **Nobody's vote, tax or need makes your things theirs.**
- **You may defend yourself**, in proportion and while the attack lasts.

If that sounds like libertarianism, it is: the project formalises Hans-Hermann Hoppe's *argumentation ethics*. But it
isn't a pamphlet. It rules against famous libertarians where the logic goes against them, and it says exactly where
the argument stops.

## What it found

The short version: **more than the critics said, less than the fans hoped, and exactly where the line
runs.**

- **You own your body.** Of the standards of fair argument that were tried, one passes its own test, and it gives each
  robot its body, for any number of robots and any length of history. Rivals such as "the latest argument wins", "might
  makes right" and "the majority decides" fail it.
- **Owning other things needs one more assumption.** Standing room and the fuel you run on come with arguing. Everything
  else needs an extra premise. The critics were right about that, and the model names the premise exactly.
- **Discrimination fails.** A rule that treats robot A better than robot B in the same situation
  contradicts itself somewhere. Renaming the robots renames the verdict, and that is proved.
- **Self-defence: yes, proportionate, and right away.** A robot may use as much force as it takes to stop
  the attack, as far as it can tell, and no more than the attacker used where force can be measured out. Extra force on a body is refuted however long you wait. "An eye for an eye, next
  week" is consistent on one reading of the argument, which Kinsella defends, and not on another. The test alone doesn't choose. One further claim, about
  what force takes, does, and we make it ([more on this](#is-it-serious)).
- **No magic titles.** A majority's vote, an arbiter's ruling, a forced sale at a fair price, or simple
  need doesn't make another's fuel cell yours. Neither does buying it in good faith from the thief.
- **You owe what you break, and paying isn't permission.** Whoever does a wrong owes what was surely lost by it. A wrong that is paid for is still one, and may be stopped. Nothing here punishes: once it is over, what is left is what is owed.
- **No intellectual property.** A copy takes nothing from the one who has the original.
- **You can't sell yourself into slavery.** A robot that argues presupposes its body is its own while
  the argument lasts, so a rule that lets it give the body away for good contradicts its own dialogue.

- **And it has a price.** Somebody may starve beside a full store, and its owner has wronged nobody. A creature that surely never will argue isn't protected for its own sake. We list such verdicts instead of hiding them ([`core.md`](core.md), section 6).

Where this goes against famous libertarians, see [Is it serious?](#is-it-serious).

![Two miners reading one rule differently: own readings feud, common ground doesn't](img/mixed-conventions.gif)

*Two miners read one rule differently (how long a thief answers for its act). Each acting on its own
reading, they feud to the end. Keeping to what both readings permit, nobody fights.* (`ae sim --mixed`)

## What you can fairly say

You can say: *under its stated premises, a
machine-checked model shows that rules permitting slavery, taking by majority vote or forced sale
can't be argued for by everyone they bind;* and, in the model's terms, *a tax collected without the holder's
consent makes no title, whether the collector claims it, a majority votes for it, or it is paid back in
services* (`ae justify parties`, `ae justify sale`).

You can't say: that it proves libertarianism to someone who
rejects its one bridging premise (roughly, *a rule that not everyone it binds could argue for, without
breaking it, isn't justified*), or that whoever defends such a rule contradicts themselves, or that it settles any particular tax law or policy. The premise is stated, not hidden;
anyone who rejects it can say which line they reject.

## Is it serious?

For libertarians who have heard the argumentation-ethics debate go round for almost forty years: this is the whole
debate in one place, put to the test claim by claim. Those who built and defended the argument (Hoppe, Kinsella, Van Dun,
Eabrasu, Slenzok, Dominiak and more) and those who object to it (Murphy and Callahan, Long, Frederick, Avalos and
more) are read with page numbers. Every defence is matched with the result that bears it out or the premise it needs, and every
objection is filed against the premise it attacks and answered by a result, a concession or an open
question ([`literature.md`](literature.md)).

It also **checks its own side as closely as the critics.** Rothbard let criminals be enslaved: refuted. Taking back more
than was taken (a surcharge) is refuted on every reading of how long an aggressor stays answerable but one, the one
under which it never stops. Limited liability is fine toward creditors, and not toward victims. And it concedes what
the critics got right: owning things beyond what arguing uses needs one more premise, and the model names it.

**Kinsella's estoppel, and where we part.** Whoever starts force can't consistently object to force in proportion to it.
That is Stephan Kinsella's argument (1992, 1996, 1997), and it carries this kind of reasoning from who owns
what to what may be done about a wrong. It works as the test here does: a claim is out if it contradicts what its speaker can't help
granting. Most of what the model says of force agrees with him: the victim may defend itself, in proportion and no further;
only whoever started force may be met with it; doubts that a wrongdoer made fall on the wrongdoer; whoever orders a wrong
answers for it. *One case is left:* force on the body of somebody who attacked and has since stopped. He holds that it stays
open to the victim, and argues for that with care. **The model finds no contradiction in his view**, and the
test alone doesn't choose between it and ours. We decide the other way on premises of our own, which are named and can be
refused: that force falls first on the act it stops, or that everybody has to be left able to object, wrongdoers too. Whoever
refuses them can keep his answer ([where each argument stands](literature.md#kinsella)).

### How hard has it been checked?

| | |
|---|---|
| **Proofs** | Theorems in the [Lean](https://lean-lang.org) proof assistant, for every length of history and number of robots where the claim is general. There are no gaps (`sorry`), no axioms of its own and no trust in compiled code, only Lean's three standard axioms. |
| **Brute force** | Every rule the model can state (one verdict per resource per history) and every history in small worlds, checked in Rust. One small asteroid, with two miners and one rogue over three shifts, has 14.7 trillion possible histories. The checker counts every one of them. |
| **Counterexamples** | Every refutation prints a *witness*: a concrete history where the rule breaks. |
| **Bookkeeping** | Every result lists the premises it uses ([`premises.md`](premises.md)). |
| **The literature** | 869 published claims from 83 sources (defenders such as Kinsella, Van Dun and Slenzok; critics such as Murphy and Callahan, Long and Frederick; neighbours such as Gewirth and Habermas), each mapped to the result or premise it hits ([`literature.md`](literature.md)). |
| **Beyond brute force** | Worlds too big to search are sampled with random stories. The stories are marked as sampled and can be replayed to confirm on a bigger machine. Weighted samples estimate how many histories fail, with a standard error, and are checked against the exhaustive counts; resampling the stories each round keeps the estimates steady at long horizons. |

A witness looks like this (`ae justify --gifts`):

```
- voluntary slavery: a robot that gives its body away has given it for good
    B's body in round 0 after [>AA_]: it says A; but B argues before the first round,
    which presupposes that no one else may use B's body while the dialogue goes on
```

In plain words: B gave its body to A, but B was already arguing, and arguing presupposes that the body
is B's while the argument goes on. The rule "the gift sticks" contradicts B's own dialogue.

## For philosophers

**The argument in five sentences.** This is the road that the short paper takes. Each sentence can be refused, and [`core.md`](core.md) says what is left then.

1. *Being heard.* Whoever claims that a rule is right has to leave everybody a way to object to it. One objects with one's body, so each body is its robot's.
2. *Only what tells against it.* What a rule says of an act turns on what tells against the act, and on nothing else.
3. *Let me finish.* Whoever may begin to argue from a thing may finish. This gives title to goods, and for most goods it follows from the first two. It is a premise of its own only for what somebody can surely spare, and there the case for need stands.
4. *Arguing finds, it doesn't make.* Whose a thing is doesn't turn on who is arguing, and nobody gains by a wrong.
5. *One measure of what counts as a loss,* for all and throughout.

**The older road** starts from a test that a rule has to pass, and gives the body, first use and defence a second time. *What it rests on* is equal standing in argument: everyone a rule binds may argue for it or against it. That is a little different from Hoppe's charge that the speaker contradicts *itself*. A master who argues for
slavery contradicts nothing just then; the rule fails the slave. But if a rule has to treat whoever is in a
place alike, the master's own argument would contradict it with their places exchanged, and that is proved
(`own_iff`, #161). There is a second road that doesn't start from equal standing. The slave's objection, that it may not even
object, can be raised by anyone, the master too. If an objection counts for what it says and not for who raises it, then slavery can't be
justified to the master either: a rule that lets somebody be silenced is justified to nobody (`justified_to_nobody`, #192). Or, without that premise: whoever claims that a rule is right makes a claim open to criticism, and if anyone may have an objection nobody else has, it is open only if everyone is heard (`everyone_needed`, #202). This gives each its body (#193), an attacker too once it stops: until then it may be resisted, since stopping is a way to be heard (#196). Asked of a prohibition, "why may I not use this?" leads on to first possession of goods, but not to how long a claim lasts (#194): that takes one reading more, that a pause doesn't end a use (#195). Where the two readings part, docs/paper.md ("Which contradiction") lists what each keeps.

- **What the body result says exactly.** That each robot owns its body follows, for any number of robots and any length of history, under
  answerability, the one standard of fair argument tried that passes its own test. Each rival fails it:
  "the latest argument wins", "only arguments actually held count", "the means are shared" and "a
  privileged robot's word counts". For a good the result is stronger: any standard at all that passes the
  test and starts afresh once its dialogues have lapsed gives answerability's verdict (proved for one
  good). What the test asks is itself a premise: that arguing leaves the proposer its means alone, and,
  for bodies, that an argument force prevented still counts. The model also checks "might makes right" and "the majority decides"
  separately and refutes them.
- **And the one on goods.** Standing room and the fuel you run on come with
  arguing. How a good is taken up and let go is part of the model (D2), not derived; what is derived is
  that the dialogues that count agree with it. Everything else needs one extra premise, and the critics were right about that. The model
  names it exactly. It also finds where the gap closes: among robots that hold their goods for owners,
  ownership follows from their duty to those owners.
- **Hume's law is respected, not dodged.** The model's refutations are facts about rules. The step from
  "fails the test" to "is unjustified" rests on *publicity*: a justified rule permits its own
  advocacy by everyone it binds. With two non-normative steps (proposing uses the proposer's means; a rule
  permitting an act permits its parts) it gives the bridge, and each of the three is shown to be needed
  (`bridge_of_publicity`, `publicity_needed`, `use_needed`, `closure_needed`). Claims against others need a second
  premise, *security*: no one may stop a proposal the rule permits (`liberty_without_claim`).
- **Every premise has a price tag.** [`premises.md`](premises.md) lists every result with
  the premises it uses; a countermodel for dropping each premise; and minimal premise sets for the headline
  claims.
- **Readings, not verdicts by fiat.** Where the argument leaves a question open (how long an aggressor
  stays answerable, credit terms, labour as title), the model maps the readings that pass and calls the
  choice a convention. Later premises answer most of these (#384).
- **Hard cases are modelled, not waved away:** children (custody, never ownership), conjoined twins
  (including partial control as fractional shares), necessity, positive duties, intellectual property.
- **For reviewers:** [`review-guide.md`](review-guide.md) names the definitions that carry the
  philosophy and the questions most worth an outside answer.

## For builders and AI users

- **Ethics as a test suite.** A rule is code; a refutation is a failing test with a concrete counterexample
  (a *witness* history). The Rust checker enumerates every rule and every history in small worlds; Lean
  proves the general cases.
- **A society you can run.** The engine simulates a robot community with broken, hostile and mistaken
  units under the derived rules, and checks that the rules keep the peace. One finding for anyone building
  agents: robots that accept proposals without evaluating them fail in most scenarios. "Obey orders" is
  the wrong first law.
- **Rules for machines no single owner controls.** Autonomous agents owned by different people will need
  rules none of the owners imposes. This is one candidate, with its proofs and its limits.
- **Built with AI, checked without trusting it.** Most of the project was written with an AI coding
  assistant. Nothing rests on the AI being right: every formal result is a Lean proof or an exhaustive check you
  can rerun ([Run the checks](#run-the-checks)), and you can [explore it with an AI](#explore-it-with-an-ai-no-coding-needed) yourself.

## The story

For almost forty years a few philosophers have argued over whether one short argument settles what people may do to each other. Most of philosophy paid little attention. Now machines are about to need an answer, and machines can also help to check one. So a developer and an AI took the argument apart, step by step. Some of the threads:

- an old, heated debate turned into numbered premises and machine-checked theorems;
- a result that goes against its own side's most famous names;
- robots on an asteroid as a laboratory: they make the questions exact (copies, resets, conjoined bodies, drones
  that will one day argue) in a way human cases can't;
- a bet that ethics for AI agents may be checked like software rather than decreed;
- and what it's worth if it fails: then it shows at which step, and what one has to suppose to go on.

## Why it matters, if it holds up

**Whoever can't show that a rule is right can only impose it.** That holds for a law, a company policy and the orders of an AI. A rule that the other side can check for itself is a different thing: it needs no trust, and no power behind it to be right. (To be *kept*, it may still need some. A proof doesn't stop anybody.)

**It bears on who decides about AI.** One set of rules with one switch is also one point of failure. This model doesn't show that many owners are safer than one; that is a question about what happens, and it belongs to economics and history. What it does say is narrower: that nobody gets a say over others merely by being many, strong or worried.

**It makes a bet about reasoning machines.** If these rules follow from what arguing presupposes, then any mind that argues could find them, ours or not. That wouldn't make it keep them. It would mean that there is something to appeal to.

**How narrow is it?** In this formal model, under its stated premises, these rules are
the only ones that pass the self-application test: a robot that grants the premises can't argue against
them without its own proposal refuting itself. One that denies a premise may hold a rival, and the strongest
are listed with what they cost. Asimov's Three Laws came from the robots' makers, and his stories then spend most of their pages
showing how those laws go wrong. These come with proofs, and with a list of exactly where they stop.

## What it does *not* show

Honesty is the point, so here are the limits:

- **That anybody outside has checked it.** No philosopher and no Lean expert from outside has reviewed it yet. Many of its smaller choices were adopted by an AI, and only the author has reviewed them ([`decisions.md`](decisions.md)).
- **That robot "dialogues" are really arguments.** The model shows only that its results don't depend on
  the details critics usually target.
- **Why anyone should argue at all.** If you'd rather not, the argument has nothing to say to you. It has
  nothing for you to object with, either.
- **The bridge from "passes the test" to "is right".** This is a stated premise, not a result. It follows
  from publicity, that a justified rule permits its own advocacy by everyone it applies to, but that is a
  premise too.
- **That the test alone settles everything.** How long an aggressor stays answerable, for example, it leaves open. We answer that on further premises, which are named and can be refused.
- **Large worlds.** These are checked by sampling, which can find problems but can't rule them out.
- **Rights for those who never argue.** A robot that will argue gets custody; one that never will is
  unprotected by the argument. That is where the argument stops, not a verdict about them.
- **Rules beyond its language.** A rule says who may use each resource after each history: one robot,
  anyone or no one (premises D3). A right shared by some robots but not all can't be stated in the core,
  so "every rule" means every rule of that form. Positive duties are stated in a richer layer: one is
  refuted only if performing it crowds out the bearer's arguing, and is otherwise left open.

Open questions are listed in [`open.md`](open.md). Where the model stops, it says so.

## Watch it run

```sh
cd rust && cargo build --release
./target/release/ae sim --seed 7           # robots mining a shrinking asteroid, crime answered by the rules
./target/release/ae sim --showcase         # 4 miners, radiation glitches, threats, 8 shifts
./target/release/ae sim --seed 7 --step    # one shift at a time: space for the next, b for back, q to the end
./target/release/ae sim --scenes           # a list of scenes, each showing one part of the engine
./target/release/ae sim --scene drone-sold # one of them: a drone sold to another owner, and paid for
```

Every frame of `ae sim` is a state the rules allow. If a run ever breaks a claim of the model, the sim says so and
asks you to report it. That would be a real finding, and the project wants it.

`ae colony` is a small roguelike world for looking at edge cases. Robots homestead, trade, argue in an open
room, silence and hold each other, and wear out into drones and goods unless somebody mends them:

```sh
./target/release/ae colony --seed 1                  # space steps on, b back, p plays, ] goes to the next case, q quits
./target/release/ae colony --seed 1 --log a.log      # also write the log: every act is a line you can read and edit
./target/release/ae colony --replay a.log --until 40 # play a log again, edited or not; from turn 40 the robots go on by themselves
./target/release/ae colony --survey 200              # 200 worlds: the hard cases, and those no rule was found for
```

The colony is apart from the engine. Its rules are written by hand from [`premises.md`](premises.md),
so what it shows is a question to look into and not evidence for an answer. It is looser than the ledger: its
test checks that each result it cites exists, not that the result says so. Where it logs that no row was found,
its world still does something (a guard's contract ends, say), and that is no verdict.

## Explore it with an AI (no coding needed)

An AI assistant that can read files and run commands, such as [Claude Code](https://claude.com/claude-code),
can read the Rust and Lean for you. Clone the repository
(`git clone https://github.com/e2/asteroid-ethics`), open it in your assistant, and try:

- "Read docs/tour.md and docs/paper.md. Explain what this proves as if I were a smart 15-year-old, then
  list the three assumptions I should be most suspicious of."
- "I think [your objection]. Which premise in docs/premises.md does it attack? Encode it as a rule in
  rust/justify/src/justify.rs, run it, and show me whether it survives."
- "Argue against this project as a skilled critic of Hoppe would, then check each argument against
  docs/literature.md: which are already answered, and which are new?"
- "A pirate robot holds a drill to a miner's head and makes it steal ice. Who answers for the theft?
  Run `ae justify parties` and explain."
- "A robot is running out of power. May it take another robot's last fuel cell? Use `ae justify
  necessity`."
- "Open lean/Justify.lean. Which definitions carry the philosophy, so that a wrong one would make a
  theorem true but irrelevant?"

With a chat-only AI, upload [`paper.md`](paper.md) and [`premises.md`](premises.md)
instead.

## Run the checks

You need [Rust](https://rustup.rs), and optionally [Lean 4](https://lean-lang.org) (via `elan`) for the
proofs.

```sh
cd rust
cargo build --release
./target/release/ae justify               # the core claim: bodies, then goods
./target/release/ae justify parties       # three robots: good faith, arbiters, majorities, orders, threats
./target/release/ae justify force         # defence, late force, excess force, and how long each lasts
cargo test --release                      # every report against its golden file (about a minute)

cd ../lean
lean Small.lean                           # the small model by itself (about a second): prints axioms only
lean Justify.lean                         # no output means every proof checks (about 15 s)
./axioms.sh                               # the axioms each theorem rests on
```

`./reproduce.sh` does all of this in one run: it checks the proofs and their axioms, runs the tests, and
writes every report a golden file pins into `out/`, comparing each with its golden file (`--all` adds the
slow ones: about 30 minutes, 6 GB at most). Every command is listed in [`rust/README.md`](../rust/README.md). *AE* stands for Argumentation Ethics; the
tool is `ae`.

## Map

**Read first**

| Where | What |
|---|---|
| [`core.md`](core.md) | a draft of a small model: twelve premises in eleven sentences, what follows from them, and what they cost |
| [`paper-short.md`](paper-short.md) | the short version for submission (about 9,400 words with its references): what a rule must answer, the body, goods, when force may be used |
| [`paper.md`](paper.md) | the paper draft: start here for the argument |
| [`explainer/index.html`](explainer/index.html) | an interactive page on the self-application test: write a history of two robots and a good, and see which standards keep the proposer its good; it checks every history up to five rounds. Illustration only, not evidence |

**What was found**

| Where | What |
|---|---|
| [`premises.md`](premises.md) | every result in a few lines: what it says, what it assumes, its evidence, the criticisms it answers |
| [`results/`](results/) | the longer results in full: the reasoning, the rivals tried and the limits |
| [`rules.md`](rules.md) | what may be done to whom: every rule on conduct in one table, checked together |
| [`without-agreement.md`](without-agreement.md) | what holds between strangers without a word, what agreement can change, and what it can't |
| [`principles.md`](principles.md) | the Universal Principles of Liberty next to the model, article by article: what is derived, and where the two part |
| [`routes.md`](routes.md) | twelve steps from "I may speak now" to "I may sell it", and where each argument stops |

**What tells against it**

| Where | What |
|---|---|
| [`criticisms.md`](criticisms.md) | the strongest criticisms that still stand, against the model and the approach |
| [`literature.md`](literature.md) | published objections and replies, claim by claim |
| [`a-priori.md`](a-priori.md) | how much a denier already grants: every premise, by who can refuse it and what is left then |
| [`variants.md`](variants.md) | what would change if a choice had been made the other way |
| [`inquiry/`](../inquiry/README.md) | a small separate model: which criticisms of a proposed ethic count, and what each can change |
| [`open.md`](open.md) | open questions, and what has narrowed each |

**How it hangs together**

| Where | What |
|---|---|
| [`roots.md`](roots.md) | the small graph: seven conclusions, each joined straight to the premises it rests on |
| [`premise-graph.md`](premise-graph.md) | the premises as a graph: which are roots, and what rests on what |
| [`simplify.md`](simplify.md) | how few of the premises and choices one has to hold, and what a smaller model would be |
| [`exceptions.md`](exceptions.md) | what to ask before an exception is made, and what each one rests on |
| [`terms.md`](terms.md) | words with all their values, their names in the literature, and which table asks what |
| [`glossary.md`](glossary.md) | the vocabulary; how to read a witness; which command checks what |

**How it is checked**

| Where | What |
|---|---|
| [`assurance.md`](assurance.md) | what supports each headline claim: Lean theorems, exhaustive checks and bounds, assumptions, premises |
| [`review-guide.md`](review-guide.md) | for outside reviewers, Lean and philosophy: where to start, the definitions and premises that carry the weight, the questions most worth an answer |
| [`tests.md`](tests.md) | what the tests cover and don't, how to break them, and what to put together |
| [`patterns.md`](patterns.md) | why results had to be corrected, sorted by cause, and what the program can do against each |
| [`ai-part.md`](ai-part.md) | what an AI did in this project, what the author did, and what neither proves |
| [`papers-and-code.md`](papers-and-code.md) | where each premise is in the code, and whether that says what the papers say |
| [`register.md`](register.md) | every decision, whether it is in use, and the six priorities they serve; printed from the program, whose list counts |
| [`reread.md`](reread.md) | sentences in older results that are to be read otherwise since a later one |
| [`drop-one.md`](drop-one.md) | what you lose with each sentence of the small model: the plainest case, what may stand in its place, and what that costs |
| [`six.md`](six.md) | a draft of the small model from nine suppositions under those six priorities, for comparison with `docs/core.md` |
| [`six-tried.md`](six-tried.md) | sixty cases answered by the six priorities before the program was asked, and what came out |
| [`priorities.md`](priorities.md) | nine questions for a new case, in the order in which to ask them |
| [`faculties.md`](faculties.md) | what it takes to argue, and what of it can be handed on |
| [`decisions.md`](decisions.md) | choices made by Claude and reviewed by the author, with their rivals, and how to reverse one |
| [`decisions-as-code.md`](decisions-as-code.md) | every decision and its rivals run on the same facts, and the patterns across them |
| [`justification.md`](justification.md) | the justification model in detail (`ae justify`): an index of its eleven parts, in [`justification/`](justification/) |
| [`kernel.md`](kernel.md) | the engine: a robot community, some broken or hostile, under the derived rules |
| [`lean/Small.lean`](../lean/Small.lean) | **the small model's proofs by themselves,** some 550 lines: the body, goods, a rule for each premise that does without it, and force. Start here if you read Lean |
| [`lean/Justify.lean`](../lean/Justify.lean) | the proofs (Lean 4, no libraries) |
| [`rust/`](../rust/README.md) | the exhaustive checks (`rust/justify/`), the engine and the sampler (`rust/engine/`), and the command that runs them |

**Plans**

| Where | What |
|---|---|
| [`roadmap.md`](roadmap.md) | what comes next: outside review, what to build, what could become a business, and what would end it |
| [`strategy.md`](strategy.md) | the method, and where each kind of objection stands |
| [`if-it-works.md`](if-it-works.md) | speculation, kept apart: what could follow if the project reached its goal, early or late, for good and ill |

## Where it is going

The next step isn't more results. It is to have a small part of this attacked by people who want it to fail: a Lean reader, and philosophers who can say which premise they refuse. After that come an economic model beside this one, and a use of the method on other people's rules, which doesn't need this theory to be right. [`roadmap.md`](roadmap.md) has the steps, and what would end the project.

**If you could review a part of it,** start at [`review-guide.md`](review-guide.md) and open an issue. One premise refused, with a reason, helps more than praise.

## Contributing

Objections are the most useful thing you can bring, especially ones the model can't answer yet. Sources,
proofs, scenarios and plain-language questions are welcome too. See [`CONTRIBUTING.md`](../CONTRIBUTING.md).
The project's one rule: **every claim comes with a witness or a proof.**

## License

- **Code** (`rust/`, `lean/`): your choice of [MIT](../LICENSE-MIT) or [Apache-2.0](../LICENSE-APACHE).
- **Documentation** (the README, `CONTRIBUTING.md`, `docs/`): [CC BY 4.0](../LICENSE-DOCS).

Unless you say otherwise, a contribution is licensed on the same terms.
