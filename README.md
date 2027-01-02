# Asteroid Ethics

**Can we prove what's right and wrong, before somebody decides it for us?**

AI is taking over jobs. Robots are next. Soon machines will act for companies, armies, governments, and you. Every one of them will follow somebody's idea of right and wrong.

**Whose?**

If nobody can *prove* an answer, one gets picked. By a committee in a hurry. By a company with a deadline. By a dictator with a robot army. Whoever has the power will choose, and nobody will have to show that they're right.

Philosophers were supposed to solve this. They've had some 2,400 years, and they left us brilliant ideas, and no proof that everybody accepts.

But something has changed. **AI now helps to prove things that humans couldn't** ([an example](#whos-behind-it)). So this project points it at the oldest open problem of all:

> **Build ethics from logic, step by step, and let a machine check every step.**

It starts from a little-known argument that sounds too simple to be true. Most philosophers waved it away. If it holds, it turns philosophy upside down. So don't believe it. **Check it.**

*So far: 2499 theorems, checked by machine. Outside experts who reviewed it: none yet. It isn't finished, and it may fail. [Here's exactly where it stands.](#how-far-along-is-it)*

## Why it matters now

**Your job.** When machines do the work, one question is left: who owns what, and why? "Because we voted" and "because we can" are the answers that start fights.

**Your business.** You've bought tools that promised everything and broke in production. AI models change every few months. The rules they act on shouldn't change with them, or clash on a Friday night.

**Your safety.** "Let the government make AI safe" sounds sensible. But look at it like an engineer: one set of rules, one switch, **one point of failure.** If that one goes wrong, or falls into the wrong hands, who is still allowed to have a defence? Nature survives by being diverse. Many owners, many systems, many protections: then one rogue AI is a bad day, and not the end. *(That's our argument, not one of our proofs.)*

**The day it's smarter than us.** A mind like that may ask, *"Why shouldn't I?"* "Because we said so" won't hold it for long. A reason might. And if right and wrong can be worked out by logic, a reasoning machine can work them out too. Then we could know *today* where it might end up. *(Might. A machine can understand a reason and still ignore it. We'd rather have one to give.)*

Ideas like this have moved the world before. Locke's helped to start the United States. Marx's helped to start the Soviet Union. **Nobody ran a check on either.**

## What if it works? What if it doesn't?

- **If it works,** anybody can hold a rule up to the light: a law, a company policy, an AI's orders. No need to trust us, like us, or vote for us.
- **If it fails,** we'll know at which step, and why. That would be worth a lot too. People have argued about this for thousands of years without finding out whether it *can* be settled.

Either way, the shouting gets shorter.

## How do you test ethics?

![Three mining robots arguing on an asteroid ledge over an ice seam, a fuel cell, and a rack of drills](docs/img/banner.jpg)

Car makers use crash-test dummies. We use robots on an asteroid. No police, no president, no flag, no old grudges. Nobody has a team to root for, so you can see what the rule itself does.

1. **We try everything.** One tiny asteroid, with two miners, one rogue and three shifts, has 14.7 trillion possible histories. The computer counted every one.
2. **We prove what we can.** [Lean](https://lean-lang.org), a proof checker that mathematicians use, goes through each step. It doesn't care who's famous.
3. **We list every assumption.** No computer can tell you whether those are true. So we keep them few, in plain sight, and we keep shrinking them.
4. **We attack our own answers.** Then we write down what broke.

**And the argument it starts from?** It's called *argumentation ethics*, and the philosopher Hans-Hermann Hoppe put it in words in the 1980s. In one line:

> **A rule that gags its critics can't claim that it won the debate.**

To claim you're right, you need people who are free to object. They object with their bodies, so your rule must leave everybody their own. Slavery fails right there. Property needs a few more small steps. You may refuse those, and we'll show you [what it costs](docs/drop-one.md).

Does it feel like a trick? Good. That's the healthy reaction. Now try to find the trick.

### What came out so far

| Question | The model says |
|---|---|
| May I own you? | **No.** Not even if you signed. |
| May a majority vote away what's yours? | **No.** Not if you never agreed to the vote. |
| Who owns what nobody had before? | Whoever used it first, till they let it go. |
| May I fight back? | **Yes.** Use no more than it takes to stop the attack. Then stop. |
| May I punish the thief afterwards? | **No.** But the thief owes you. |
| May I copy your idea? | **Yes.** You still have it. |
| Do the powerful get other rules? | **No.** Same case, same answer. |
| Must I feed the hungry? | **Nobody may force you.** That's the painful one. |

Libertarian? Mostly. Comfortable? Not always. It overrules Rothbard on enslaving criminals. It parts with Kinsella, respectfully, on [force after the attack ends](docs/literature.md#kinsella). And it doesn't hide the price.

## Where to next?

| You are… | Go to |
|---|---|
| curious | [Quick answers](#quick-answers) |
| running a business, or building AI | [Is there a use for this?](#business-is-there-a-use-for-this) |
| a libertarian | [What you can claim](#libertarians-what-you-can-claim) |
| not buying it | [How to sink this project](#critics-how-to-sink-this-project) |
| dreaming ahead | [If it works, then maybe…](#if-it-works-then-maybe) |
| a scientist, a philosopher or a Lean user | [Read the real thing](#read-the-real-thing) |
| a coder | [Run it](#run-it) |

## Quick answers

*Click one.*

<details><summary><b>Will an AI obey a proof?</b></summary><br>

Nothing guarantees that. A proof isn't a leash. But it gives builders something better than "be nice" to build in, and it gives everybody else a way to show that a machine, or its owner, is in the wrong.
</details>

<details><summary><b>So are you against making AI safe?</b></summary><br>

No. Dangerous machines are dangerous, and you may stop one that attacks. The question is who gets to decide for everybody, and by what right. "We're scared" is a reason to think hard. It isn't yet a reason to hand one group all the switches.
</details>

<details><summary><b>Does this prove libertarianism is correct?</b></summary><br>

Not yet, and not "full stop". It proves *if–then*: **if** you grant these few things, **then** you get most of it. The "ifs" are short and public. Pick one and refuse it, and we'll tell you what it costs.
</details>

<details><summary><b>Does this refute the need for a government?</b></summary><br>

It doesn't say you don't need one. It says nobody may *force* you to pay for one you never agreed to.

Think of a gym. Great idea. Join. But the gym can't bill the whole town.
</details>

<details><summary><b>Wouldn't warlords take over?</b></summary><br>

The model says what is *right*, not what will *happen*. A warlord is wrong in it, and you may fight back, and others may help you. Whether that keeps the peace is a question for economics and history.

But notice: "somebody might grab power, so let's give somebody power" needs an argument too.
</details>

<details><summary><b>What about democracy?</b></summary><br>

Sure, if everybody involved agreed to it first. Ten friends may vote on pizza. They can't vote on *your* wallet if you never joined.
</details>

<details><summary><b>What about taxes?</b></summary><br>

If you freely agreed, it's a fee. If you didn't, then in the model collecting it doesn't make the money theirs, whoever votes for it and whatever you get back. That doesn't settle any real tax law. Real history is messier than an asteroid.
</details>

<details><summary><b>Can Bob be treated differently than Susan?</b></summary><br>

Not for being Bob. If Bob stole and Susan didn't, then yes: Bob owes. Swap their names, and the answer must swap too.
</details>

<details><summary><b>What about the poor?</b></summary><br>

The hardest part. In this model somebody may starve beside a full store, and the owner wronged nobody. You may call the owner a jerk. You may help. You can't force the owner to.

It's uncomfortable, and we won't hide it. The project looked hard for a way out. [Every way out it found has a price too](docs/criticisms.md).
</details>

<details><summary><b>What about children?</b></summary><br>

Nobody owns them. A guardian decides for a child until it can argue for itself, and may not harm it lastingly for nothing.
</details>

<details><summary><b>And animals?</b></summary><br>

If a creature surely never will argue, this argument doesn't protect it. That is where the argument *stops*. It isn't a licence to be cruel. In doubt, the doubt protects. And whoever keeps an animal answers for what it does, just as with a child, or a land mine.
</details>

<details><summary><b>Why robots?</b></summary><br>

Physics starts with a ball that has no friction. We start with a robot that has no politics. Nobody has a team to root for, so you can look at the rule itself.
</details>

<details><summary><b>Does it work for humans? Aliens?</b></summary><br>

Roughly. The core asks one thing: *can you argue?* Skin, steel or tentacles don't matter. But humans are messier: they forget, bluff and grow up slowly. So treat it as a sketch for humans, not as a law.
</details>

<details><summary><b>Isn't arguing just talk? What if I simply shoot?</b></summary><br>

Then you didn't show that you're right. You showed that you have a gun. No proof stops a bullet. It only takes away the excuse.
</details>

<details><summary><b>Did an AI write this?</b></summary><br>

Mostly, yes. A human steers, asks the hard questions and pushes back. That human has reviewed the AI's choices too. Nobody outside has.

So don't trust the AI. [Rerun the checks](#run-it). [This page](docs/ai-part.md) says who did what.
</details>

<details><summary><b>So is it anarcho-capitalism?</b></summary><br>

It starts from an argument by Hans-Hermann Hoppe, an anarcho-capitalist, and lands close to it. But it wasn't allowed to cheat: no punishment, no slavery for criminals, no patents, and a promise alone moves nothing. Some ancaps will be upset. Good. Tell us why.
</details>

## Haven't people tried this before?

| Somebody tried… | And then… |
|---|---|
| **The Ten Commandments.** "Don't steal." | Great rule! But whose was it first? The tablets don't say. |
| **Solomon's judgment.** One wise judge. | Brilliant. Now find a Solomon for every court, every day. |
| **The divine right of kings.** "God picked me." | Everybody's king said so. Many wars followed. |
| **Guild charters.** Members agree on rules. | Fine for members. Outsiders often got shut out. |
| **Revolutions.** "This time the *right* people rule." | France got the Terror, and then an emperor. |
| **Asimov's Three Laws.** Robots must obey. | He then wrote story after story on how they go wrong. |

Each of them asked you to trust somebody. **What if you could check instead?**

## If it works, then maybe…

> ⚠️ **Pure speculation from here to the end of this section.** We proved none of it. It's fun, though. [More of it here](docs/if-it-works.md).

Suppose that this holds, or that somebody smarter takes it further:

- 🏛️ **Governments turn into insurance companies.** They only get paid if you *stay*. Conflict of interest: gone.
- 🏢 **Corporations rule the world?** Only over those who signed. The day one uses force, it's just another warlord with a logo.
- ⚖️ **Robots settle a dispute before you find your lawyer's number.** Both check the same proof. Case closed.
- 🚀 **The first asteroid war doesn't happen.** Both sides know who got there first, and why that counts.
- 👽 **First contact goes well.** They argue. We argue. That's the whole treaty.
- 🤖 **An AI tells its owner "no".** And it can show *why*.

"Obey" is a bad first law for a machine. Ask Asimov. Or ask whoever lives under somebody who owns the machines.

## How far along is it?

Not finished. Here is the honest dashboard.

| | | |
|---|---|---|
| **Open questions closed** | `███████████████████░` | 26 of 28 open questions, most of them inside a smaller model |
| **Criticisms fully answered** | `██░░░░░░░░░░░░░░░░░░` | 1 of 12 criticisms. We narrowed most others, but they stand |
| **Assumptions to go** | `11 → … → 0?` | the small model has 11. A [draft](docs/six.md) says the same in 9, but that's tidier, not weaker. Zero may be impossible |
| **Reviewed by outside experts** | `░░░░░░░░░░░░░░░░░░░░` | **nobody yet.** Could it be you? |

What stands behind it:

- **2499 theorems in the Lean files.** No gaps in the proofs. Whether the assumptions are *true* is another matter.
- **612 results, each listing its assumptions.**
- **869 published claims** checked, from 83 sources (fans, critics and neighbours).
- Small worlds only. The checker counts every history of a tiny asteroid. Bigger ones, it can't.
- When we find a mistake, we [write it down](docs/patterns.md).

**The goal:** an ethic that nobody can argue against without already granting it. For your *body*, it gets close. For your *stuff*, it still needs assumptions that you may refuse.

## Who's behind it

A software developer with 20+ years of making things work, and one wish: a freer world, where nobody carries burdens they never agreed to. Not a philosopher, not a lawyer, not an economist.

To a philosopher, Hoppe's idea was a claim to fight over. To a developer it looked like a **spec**, and a spec you can test. What was missing was the time to test it. Then AI made that affordable. One AI got argued with for hours, while the proofs of another ran in the background. That made **over 1,200 commits in three weeks.** The assumptions keep getting fewer and sharper.

It's a good time to try. In November 2026 somebody announced a computer-checked proof of the **Riemann hypothesis**, which mathematicians had chased since 1859. An AI helped to write it. It runs to 17 million lines, and humans are still catching up: by mid-December, volunteers had [signed off 3 of its 803 parts](https://arxiv.org/abs/2612.08225). *Ethics has one big difference:* it needs assumptions that people fight about. So we keep the heart of it short enough for a human to read: [one file, under 500 lines](lean/Small.lean).

## Libertarians: what you can claim

| ✅ Say this | ❌ Not this (yet) |
|---|---|
| "A computer checked that these conclusions follow from these assumptions." | "A computer proved libertarianism." |
| "If you claim your rule is right for everybody, you already granted me my body." | "You contradict yourself, so I win." |
| "In this model, no vote makes your stuff theirs." | "This proves that tax law is void." |
| "Which assumption do you reject?" | "You can't reject any of them." |

That last question is the exciting part. **It ends the shouting and starts the search.**

## Critics: how to sink this project

You're busy, so we did your homework. Hit it here:

1. **Refuse "let me finish".** Say that need beats ownership of things people can spare. You won't contradict yourself. You'll only have to live with the price. ([The price list](docs/drop-one.md), for all eleven.)
2. **Say that a proof can't check its own assumptions.** Correct. It can't.
3. **Point out that nobody outside reviewed it.** Correct. And one author chose the assumptions.
4. **Say that some answers are awful.** We [keep a list](docs/criticisms.md).
5. **Best of all: find two assumptions that clash.** That would really sink it. We'd put your name on the wreck, gratefully.

All twelve of our best shots against ourselves: [`docs/criticisms.md`](docs/criticisms.md). Got a thirteenth? [Open an issue](https://github.com/e2/asteroid-ethics/issues).

## Business: is there a use for this?

You don't need to buy the philosophy. And we won't promise you tranquility and profits. Take the method:

- **Turn a policy into code.** Then let a computer hunt for cases where it clashes with itself.
- **Set default rules for AI agents** that meet without sharing an owner, a contract or a court. [Here's a draft](docs/without-agreement.md). Nobody has tried it on real agents yet.

**The pitch:** *"We test rules the way you test software, before they hurt somebody."*

It's research, not a product. [The roadmap](docs/roadmap.md) says what could come next.

## Run it

```sh
git clone https://github.com/e2/asteroid-ethics
cd asteroid-ethics/rust && cargo build --release
./target/release/ae sim --showcase   # watch robots mine, quarrel and settle it
./target/release/ae justify          # check the core claim
cd ../lean && lean Small.lean        # check the small proof (about a second)
cd .. && ./reproduce.sh              # check everything (much longer)
```

You need [Rust](https://rustup.rs), and [Lean 4](https://lean-lang.org) for the proofs.

![Two miners reading one rule differently: own readings feud, common ground doesn't](docs/img/mixed-conventions.gif)

*Two miners read one rule differently. Each follows its own reading, and they feud to the end. Then both keep to what they share, and nobody fights.*

**No coding?** Open this repository in an AI assistant that reads files, and ask it: *"I think [your objection]. Which assumption does that attack, and what does it cost me?"* AIs misread things, so make it show you the file.

## Read the real thing

| You have… | Read |
|---|---|
| 5 minutes | [the longer tour](docs/tour.md), in plain words |
| 20 minutes | [the small model](docs/core.md): what it assumes, what follows, what it costs |
| an hour | [the short paper](docs/paper-short.md) |
| a weekend | [the full paper](docs/paper.md) |
| Lean | [the small proof](lean/Small.lean), then [all proofs](lean/Justify.lean) |
| a red pen | [the review guide](docs/review-guide.md) |\n| an objection | [ten questions first](docs/for-critics.md): five minutes that may save you an hour |
| a question about one document | [the map of everything](docs/tour.md#map) |

## Help

- **Refuse one assumption, and say why.** That beats a hundred stars. (We like stars too.)
- **Know a philosopher or a Lean expert?** Send them [the review guide](docs/review-guide.md).
- **Ask the "stupid" question.** It often isn't one. [How to contribute](CONTRIBUTING.md).

One house rule: **every claim comes with a proof or an example.** Except in the speculation section. There we just had fun.

---

Code: [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), as you like. Text: [CC BY 4.0](LICENSE-DOCS). *AE* means Argumentation Ethics, and the tool is `ae`.
