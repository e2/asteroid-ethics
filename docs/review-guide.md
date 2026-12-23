# A guide for reviewers

Two outside reviews would test what the project can't test itself: a Lean reviewer, on whether the proofs
prove what the prose says they prove, and a philosopher, on whether the premises are argumentation ethics'
own. This guide gives each a route through the repository, the definitions that carry the weight, and the
questions where a mistake would matter most. Neither review needs the other.

[assurance.md](assurance.md) is the common starting point: each headline claim with the Lean theorems, Rust
checks and bounds behind it, and, at its end, what is assumed rather than checked.

## For a Lean reviewer

**Setup.** `lean/Justify.lean` is one file (about 9,000 lines, 1179 theorems), with no dependencies beyond
Lean's core, pinned by `lean/lean-toolchain` (v4.36.0). In `lean/`:
```sh
lean Justify.lean    # no output: every proof checks (about 15 s)
sh axioms.sh         # the axioms of every theorem; fails on sorryAx or Lean.ofReduceBool
```
`./reproduce.sh` at the top runs both, with the Rust tests. Expect only `propext`, `Classical.choice` and
`Quot.sound`. The exhaustive checks use `decide`, so the kernel evaluates them; there is no `native_decide`.

**The map.** The header comment (lines 1–47) lists the main theorems. The namespaces:

| Namespace | What it is | Start at |
|---|---|---|
| `AE` | The closed form: who would hold a good without force (`r`), which dialogues count, the self-application test over *all* standards | `r` (69), `counts` (91), `counts_iff` (182), `passes` (471), `self_ownership` (514), `SelfApplication` and `FreshStart` (791, 798), `characterise` (863), `answerability_unique` (1048) |
| `AE.Exec` | The Rust algorithm transcribed, made executable: each named standard, and the exhaustive checks | `Std` (1615), `counted` (1688), `guaranteed` (1703), `exec_counts_iff` (2076), `rivals_every_length` (2493) |
| `AE.Force` | Degrees of force: which reading of the aggressor's exemption passes the test and is enforceable | `window` (2655), `windowN` (3071), the section `Estoppel` (2706) |
| `AE.Justice`, `AE.Burdens` | The engine's justice properties at every length | kernel.md §8.1 |
| `AE.Form` | The normative step: the bridge as a premise, and a two-field analogue of Russell's barrier | `refuted` (3730), `bridge_needed` (3736) |
| `AE.Dominance`, `AE.Revision`, `AE.Mixed` | Smaller results cited in justification.md §4 | each section's comment |

(Line numbers are those of the commit this guide was written at; the names are stable.)

**The definitions that carry the weight.** If one of these says something other than its comment and the
prose, the results built on it say something else too:
1. `r`: who holds a good without force. Control passes peacefully only by release from the rightful holder,
   and a good nobody is entitled to goes to whoever takes it up. Every verdict is stated through `r`.
2. `lets` and `coversAt`: when a dialogue lapses (its robot let go) and when it is in force at a point.
3. `SelfApplication`: the test, quantified over *every* history and every point. It is a hypothesis of
   `characterise`. Is it too strong (no interesting standard could meet it) or too weak (it lets through
   what justification.md §4 says it excludes)? `answerability_axioms` shows that answerability meets it, so
   it isn't vacuous; `test_needed` shows it does some work.
4. `FreshStart`: what a standard does once every counted dialogue has lapsed. `fresh_start_needed` shows that
   without it a rival passes the test. Is it a fair condition, or does it build the answer in?
5. A standard is `sel : Hist R → Nat → Prop`, any function from a history to the starting points of the
   dialogues it counts. The claim "among all standards" rests on this type. Is every standard a philosopher
   would propose expressible as such a function? premises.md D3 says what the model leaves out.
6. `AE.Exec.counted` and `guaranteed`: the executable test. `exec_counts_iff` ties it to the closed form on
   every good track of any length; `AE.ExecN` repeats the counting for any number of robots
   (`execN_counts_iff`), and `execN_agrees` checks its three-robot instance is `AE.Exec`'s.

**Questions most worth an answer.**
- Do the theorem statements say what the header comment and justification.md §5 say? A proof can be
  correct and its statement narrower than its prose. The statements to read first are `characterise`,
  `answerability_unique`, `characteriseS`, `r4_unique`, `rivals_every_length`, `window` and `windowN`.
- Are any hypotheses unsatisfiable, or satisfiable only in degenerate cases, so that a theorem holds
  vacuously? The `_needed` and `_axioms` theorems are the project's own checks of this; are there gaps?
- `AE.Exec` is a transcription of `rust/src/justify.rs`, not a proof about the Rust code. The link is
  checked from both sides: `ae justify closed` compares the Rust enumeration with the closed form at 1–4
  rounds, and `rust_and_lean_agree_on_the_test` compares Rust's verdict of the test with Lean's evaluation
  of `AE.Exec.passesAll`, every standard at 1–4 rounds. Does the transcription read faithfully against the
  Rust where these checks don't reach, such as which dialogues count history by history?
- `AE.Form` is deliberately shallow (justification.md §9): its use is to make the shape of the normative
  step exact. Does it overclaim its relation to Russell (2022)?

## For a philosophy reviewer

**Reading order.**
1. [paper.md](paper.md): the argument, its premises and its results, in about 11,500 words.
2. [premises.md](premises.md): every premise, named. R1–R31 are readings of what arguing presupposes; C1–C15
   conventions; F1–F11 facts; D1–D5 modelling choices. Each result says which it uses.
3. [justification.md](justification.md), an index of eleven parts: §1 (the claim and its form), §4 (the self-application test), §9
   (the logical form, and the bridge from passing the test to being justified) and §10 (the test among rival
   accounts of performative contradiction).
4. [literature.md](literature.md): 408 claims from 43 sources, each with its page and where the model
   stands on it: answered, conceded, a reading, a convention, or outside the model (kind E).
5. [criticisms.md](criticisms.md): the strongest criticisms that still stand.
6. [open.md](open.md): what is unresolved, by the project's own account.

No Lean or Rust is needed: every result is stated in prose, with the theorem that proves it named for
anyone who wants to check.

**The premises that carry the weight.** If one of these isn't argumentation ethics' own, the results that
use it are about some other theory:
1. **R1, counted dialogues.** Every dialogue that has begun counts, and every one force prevented: an absent
   or silenced robot is protected by the dialogue it could have begun. For bodies this is part of the
   definitions; for goods it is derived (#32). Is the counterfactual clause what Hoppe, Van Dun and Eabrasu
   mean (EA5, V2), or something stronger?
2. **R3, refutation.** A norm is refuted if it forbids what a counted dialogue uses. Is this a fair
   rendering of a performative contradiction, given that it is the victim's dialogue, not the speaker's,
   that refutes (justification.md §10, MC4)? Five readings are now compared (justification.md §9, section
   Refutation; premises.md, "Which readings of refutation each result survives"): the model's coincides
   with the logical one (`some_iff_logical`), and the results against privilege need refutation over every
   possible proposer (`privileged_split`).
3. **The bridge.** A justified rule passes the test. The model states it as a premise (justification.md
   §9), and every metaethical objection lands on it. Is it stated at the right strength?
4. **The facts F1–F11**, especially F1 (a robot argues with its own body) and F3 (arguing uses the goods it
   argues from). Do the robots' facts carry over to humans where the paper says they do? justification.md
   §11 lists every idealisation and the results that depend on it.
5. **D3, the candidate space.** "Every norm" means every norm of the model's form: a verdict per resource
   per history. What can't be said in that form (premises.md D3) is outside every uniqueness claim. Need and consent can be put on record (#142): then there is one verdict for each account of when claims begin and end, and the choice of account rests on R13 and R31.
6. **F10 and R28**, what force takes. The test alone leaves open whether an aggressor's exemption ends with its act (R7) or lasts (R7′,
   Kinsella's estoppel). F10, that force falls first on the act it stops, excludes late force on a body (#94). Is F10 a fair claim about
   force? Is R29, that an act doesn't shield what must be taken to stop it, argumentation ethics' own (#116, #118)? Where it fails, is least sufficient force (R28) the right fallback?

**Four questions first.** Each is where a critic's objection would land, and where the project most needs
an outside view:
1. **The bridge** (justification.md §9). The refutations need only that a justified rule permits each
   proposer's means (`means_refutes`). Is that premise argumentation ethics' own, or is the step to it from
   "a justified rule permits its own advocacy" (`bridge_of_publicity`) one Hoppe doesn't take?
2. **Publicity's variants** (justification.md §9). Publicity gives permissions; that no one may stop a permitted proposal is a premise
   of its own (R19, #63). Is it argumentation ethics' own, or only natural to add? Universality is read as forbidding that anyone be deprived of a place
   to argue, and not as asking that one be provided (R18 against R18′, #154). Is that the right reading, and is its price, a castaway with no claim, one argumentation ethics accepts? Publicity, the challenge premise (`bridge_on_challenged`),
   the bridge itself and a protected set's version (`bridge_Q`) are different premises. Which does the
   literature use, and does the paper ever cite a stronger one than its results need?
3. **Acquisition** (premises.md D2, P1, R10, R11, R16, R17). Title to an unclaimed good begins with control: the
   first of the three principles that fix possession (`title_unique`). It isn't a premise beside the test;
   the test demands it of a holder's dialogue, given that a dialogue stands on what its robot holds. That is
   a fact for what arguing needs (F3) and a premise for far goods (R11, or R10's duress). R11 follows from
   two smaller steps: a dialogue presupposes the means it uses, not only that something would serve (R16), and
   any good a robot holds can serve in arguing (F9) (`argued_from`). R16 follows from publicity if proposals are counted as acts, not by content (R17, `publicity_by_use`). The case for that is that a performative contradiction is with the act (§4); is it good, and is its cost, refuting free-standing limits on when and where to argue, acceptable? Rejecting it also gives
   up the room a robot argues in wherever another is free (`need_protects_iff`). And is F9 true of enough goods?
4. **Shared bodies** (#60, open question 015). For an organ part of two arguers' bodies, the exclusive
   reading lets no rule pass and the use reading refutes the twin who would stop it; the model picks the
   use reading by the criterion that decides copies (`joint_arguing_rules_out_exclusive`). Is that
   criterion, "a presupposition is what the dialogue in fact needed", right for bodies? Partial control
   (fractional shares, `AE.Shares`) and a twin who never argues but could (`AE.SharesTime`) give the same
   verdicts; is the counterfactual dialogue doing honest work there?

**Three newer questions**, on results added after the review of 2026-12-17:
1. **Readings of refutation** (`AE.Form`, section Refutation). Are the five readings (some, every, self,
   advocacy, logical) the ones the literature uses, and is "self" (only the actual speaker's dialogue
   counts) the reading critics such as Murphy and Callahan have in mind? Under it the results against
   privilege hold only when the unprivileged robot speaks.
2. **Ought implies may** (`AE.Form`, section Directed). A rule that imposes a duty is read as permitting
   its performance, and a duty is refuted only where performing it excludes a use arguing makes
   (`crowding_out_refuted`). Is that the right deontic link, and is a duty compatible with arguing rightly
   left open rather than counted as justified?
3. **Substitutes** (`AE.Reach`, `ae justify reach`). Dependence protects only what every way of going on
   with a dialogue uses, so a good with substitutes is unprotected on its own. Is "one of several
   alternatives" the right model of how arguing depends on goods, or does it understate dependence (a
   good that is cheaper, nearer, or already in hand)?

**Questions most worth an answer.**
- Is a result anywhere stated more strongly than its premises allow? The paper's abstract and conclusion
  are where an overstatement would do most harm.
- Is any literature row (literature.md) a misreading? Each cites a page; the claim column should be fair to
  its author.
- Are there accounts or objections that the ledger misses, and that the model would get wrong?
- Does the model's split between readings, conventions and facts hold? A premise filed as a convention
  that is really a reading (or the reverse) changes what the results claim.

## Reporting

Anything found can be filed as an issue at github.com/e2/asteroid-ethics, citing the theorem or the
premise and the line or row. A finding about a statement or a premise is as useful as one about a proof:
the project's claims are only as strong as the narrowest of the three.
