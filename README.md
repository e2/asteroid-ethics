# Asteroid Ethics

![Three mining robots arguing on an asteroid ledge over an ice seam, a fuel cell, and a rack of drills](docs/img/banner.jpg)

**Which laws can a robot argue against without contradicting itself?**

Picture a mining asteroid run by robots. Some belong to companies, some to people back on Earth, and some
are broken or hostile. Nobody is in charge. The robots argue a lot: about the ice mine, about the fuel
cell someone took, about whether a majority can vote to share the drills.

The philosopher Hans-Hermann Hoppe claimed that some rules can't be argued against without contradicting
yourself, because arguing already assumes them. His examples are that your body is yours, and that a thing
belongs to whoever used it first. The theory is called *argumentation ethics*. Whether it works has
been debated, in prose, since 1988.

This project stops debating in prose. It builds the argument as a precise, finite model. It checks every
possible rule by brute force in Rust, and proves the central results for every case in the Lean proof
assistant. It finds out exactly which conclusions follow, and from which assumptions, and it records the
answer to each published objection.

*AE* stands for Argumentation Ethics; the command-line tool is `ae`.

## Three Laws, compared

Asimov gave his robots three laws, written by their makers. His stories spend most of their pages showing
how those laws go wrong. These are the laws a robot can't argue against without contradicting itself:

| | Asimov (given by the makers) | Here (what passes the self-application test, given its readings) | Checked by |
|---|---|---|---|
| **1** | A robot may not injure a human, or through inaction allow a human to come to harm. | A robot's body is its own, and so is what it took up first or was given, until it lets go. *Through inaction* doesn't count: need gives no title, not even to the last fuel cell. | `ae justify`, `ae justify necessity` |
| **2** | A robot must obey orders given by humans. | An order is a proposal. Robots that accept proposals without evaluating them fail in most scenarios. And whoever orders a theft may answer for it. | `ae report --ablations 3` (the engine, without K2), `ae justify parties` |
| **3** | A robot must protect its own existence. | A robot may defend itself, with as much force as the aggressor used and no more. More than that is refuted whenever it comes; "an eye for an eye next week" holds only on one reading of how long an aggressor's exemption lasts. | `ae justify force`, `ae justify compensation`, `ae justify strangers` |
| **0** | (Asimov's later law) A robot may not harm *humanity*. | No collective outranks the individual: a majority's vote, an arbiter's ruling, or "humanity" makes no title. | `ae justify parties` |

And, unlike Asimov's, these come with proofs.

## What it finds, in plain words

- **Self-ownership follows, and nothing else does.** Under one standard of fair argument, every robot owns
  its own body: a dialogue that began earlier binds those that begin later, even one that force
  prevented. This holds for any number of robots and any length of history. Every rival standard for which
  dialogues count fails its own test: the latest wins, all count, conflicting ones don't count, a
  privileged robot's win, only dialogues actually held count, or the means are shared. Rules such as
  "the strongest wins" or "the majority decides" are refuted separately, with witnesses.
- **Discrimination fails.** A rule that treats robot A better than robot B in the same situation is
  refuted. The model proves that renaming the robots renames the verdict, so a rule that treats them
  differently contradicts some robot's counted dialogue (`discrimination_refuted`).
- **Property in what arguing needs follows** (standing room, the fuel you run on). **Property in
  everything else needs one more assumption.** The critics were right about that, and the model says
  exactly which assumption it is. On an asteroid where every robot holds its goods for an owner, the
  gap closes: there it follows from the robots' duty to their owners, at every length.
- **It takes sides in disputes among libertarians, with evidence:**
  - force beyond what the aggressor used is refuted; force after the act, up to what it used (Kinsella's
    estoppel), is consistent only if an aggressor's exemption outlasts its act, which nothing selects;
  - compensation for a destroyed good holds without licensing a surcharge, on a liability reading;
  - an aggressor may be held until its victims are made whole or pardon it, on a reading that ends the
    exemption at settlement; once they are, nothing more may be done to it. Where the readings disagree
    on the answer to an aggression, the model can resolve it against the aggressor (a stated premise,
    not derived), and contracts settle the rest for those who sign them;
  - anyone may stop an aggression in progress, one responder at a time, since force adds up;
  - a forced sale (a taking paid for) is refuted, whatever the price;
  - a promise doesn't transfer title;
  - limited liability is fine toward creditors and not toward victims;
  - a buyer in good faith of stolen goods gets nothing;
  - selling yourself into slavery is impossible;
  - fraud is theft only if the parties read consent as informed: both readings are consistent;
  - whether a gift needs the receiver's acceptance, and whether an aggression is graded by its
    consequences, are conventions too; a need never counts as an aggression.
- **In a running community of robots** (the engine), the same rules hold up:
  - a just community deters through the certainty of being caught and, on a liability reading, if
    the victims' enforcement costs count as damage (a premise), through those costs; severity beyond the damage is a surcharge, which no reading but the lasting
    exemption permits;
  - a unit that can no longer prove why it stopped another lets it go, which frees almost every innocent
    wrongly stopped;
  - an aggressor that grows by taking is stopped exactly when everyone answers it together, and in time.
- **It knows what it doesn't show.** Whether robot "dialogues" are really arguments, and why to argue at
  all, are outside it. Every result is tied to the assumptions it needs in
  [`docs/premises.md`](docs/premises.md).

Two miners that read one rule differently (how long a thief answers for its act), from `ae sim --mixed`:
each acting on its own reading feuds to the end; keeping to what both readings permit, nobody fights
(premises #51).

![Two miners reading one rule differently: own readings feud, common ground doesn't](docs/img/mixed-conventions.gif)

Every refutation comes with a *witness*: a concrete history where the rule breaks down. For example,
from `ae justify --gifts`:

```
- voluntary slavery: a robot that gives its body away has given it for good
    B's body in round 0 after [>AA_]: it says A; but B argues before the first round,
    which presupposes that no one else may use B's body while the dialogue goes on
```

(`[>AA_]` is one round: B *gave* its body to A, A and B are both controlled by A, and nobody holds the
good. B's own earlier dialogue refutes the rule that the gift sticks.)

## Explore it with an AI (no coding needed)

You don't have to read Rust or Lean. An AI assistant that can read files and run commands can do that for
you, for example [Claude Code](https://claude.com/claude-code), Cursor or Copilot.

1. Get the code: `git clone https://github.com/e2/asteroid-ethics`, then open the folder in your assistant. With Claude
   Code, run `claude` inside the folder.
2. Paste any of the prompts below.

With a chat-only AI, upload [`docs/paper.md`](docs/paper.md) and [`docs/premises.md`](docs/premises.md)
instead, and skip the prompts that run code.

**To understand it:**
- "Read README.md and docs/paper.md. Explain what this project proves to me as if I were a smart
  15-year-old, then list the three assumptions I should be most suspicious of."
- "Pick one result from docs/premises.md, run the command that checks it, and walk me through the
  witness it prints: what happened in that history, and why the rule fails there."
- "What is a performative contradiction? Show me the simplest example in this repository."

**To challenge it** (the most useful thing you can do):
- "I think [your objection, e.g. 'a robot that saves another's life is owed something']. Which premise in
  docs/premises.md does it attack, and which kind of objection is it (docs/strategy.md §2)? If it's a
  rule, encode it next to the others in rust/src/justify.rs, run it, and show me whether it survives."
- "Argue against this project as a skilled critic of Hoppe would. Then check each of your arguments
  against docs/literature.md: which are already answered, and which are new?"
- "Find the weakest premise in docs/premises.md and tell me what the project loses if it is dropped."

**Asteroid scenarios:**
- "A pirate robot holds a drill to a mining robot's head and makes it steal ice. Who answers for the
  theft? Run `ae justify parties` and explain the threats section."
- "A robot is running out of power. May it take another robot's last fuel cell? What if the other has
  two? Use `ae justify necessity`."
- "The asteroid's robots vote 2 to 1 to give the ice mine to the majority. Is that title? Find the witness."
- "May a drone that will one day become autonomous be scrapped? May a working robot be stripped for
  spare parts? Use `ae justify drones` and `ae justify parts`."
- "A robot is reset and forgets everything. Does it still own its tools? Use `ae justify --resets`."
- "Robot A steals from B. Next week, may B strike A back? Explain the two readings in `ae justify force`."

**For mathematicians:**
- "Open lean/Justify.lean. Explain the statement of `passes` and `self_ownership` in standard
  mathematical notation, then the proof strategy. Which definitions carry the philosophy, so that a
  wrong definition would make the theorem true but irrelevant?"
- "Check whether `impartial` really says what docs/paper.md claims it says. Is anything weaker than
  advertised?"
- "Which results in docs/premises.md are checked only within bounds (E), not proved (L)? Propose a Lean
  statement for one of them."

## Run it yourself

You need [Rust](https://rustup.rs) to run the checks, and optionally [Lean 4](https://lean-lang.org) (via
`elan`) to check the proofs.

```sh
cd rust
cargo build --release
./target/release/ae justify               # the core claim: bodies, then goods
./target/release/ae justify parties       # three robots: good faith, arbiters, majorities, orders, threats
./target/release/ae justify necessity     # the last fuel cell, and a spare one
cargo test --release                      # every report against its golden file (about a minute)

cd ../lean
lean Justify.lean                         # no output means every proof checks (about 15 s)
./axioms.sh                               # the axioms each theorem rests on (about a minute)
```

The proofs use no `sorry`, declare no axioms of their own and don't use `native_decide`, so nothing rests
on trusting compiled code. Lean's kernel reports that every theorem depends on at most its three standard
axioms: propositional extensionality, quotient soundness and choice. Choice enters only through proofs
by contradiction (`Classical.byContradiction`).

Every command is listed in [`rust/README.md`](rust/README.md).

## Map

| Where | What |
|---|---|
| [`docs/paper.md`](docs/paper.md) | the paper draft: start here for the argument |
| [`docs/premises.md`](docs/premises.md) | every result, what it assumes, its evidence, and the criticisms it answers |
| [`docs/literature.md`](docs/literature.md) | published objections and replies, claim by claim, with page numbers |
| [`docs/strategy.md`](docs/strategy.md) | the method, the objections and where each stands, next steps |
| [`docs/open.md`](docs/open.md) | open questions, and what has narrowed each |
| [`docs/justification.md`](docs/justification.md) | the justification model in detail (`ae justify`) |
| [`docs/glossary.md`](docs/glossary.md) | standards, rules and readings; how to read a witness; which command checks what |
| [`docs/kernel.md`](docs/kernel.md) | the kernel engine: robots, some dysfunctional, coordinating under the derived rules |
| [`lean/Justify.lean`](lean/Justify.lean) | the proofs (Lean 4, no libraries) |
| [`rust/`](rust/README.md) | the exhaustive checks and the engine |

## Contributing

Objections, sources, proofs, scenarios and plain-language questions are all welcome. See
[`CONTRIBUTING.md`](CONTRIBUTING.md). The project's one rule: **every claim comes with a witness or a
proof.**

## Ideas

- **An asteroid sandbox:** a visual, playable society of robots under these rules. You could try a
  scenario, see what the rules say and why, and submit the edge cases you find.
- **More of the literature:** the reading queue is at the end of
  [`docs/literature.md`](docs/literature.md).

## License

- **Code** (`rust/`, `lean/`): your choice of [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
- **Documentation** (this README, `CONTRIBUTING.md`, `docs/`): [CC BY 4.0](LICENSE-DOCS).

Unless you say otherwise, a contribution is licensed on the same terms.
