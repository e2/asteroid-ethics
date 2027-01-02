# A guide for reviewers

Two outside reviews would test what the project can't test itself: a Lean reviewer, on whether the proofs
prove what the prose says they prove, and a philosopher, on whether the premises are argumentation ethics'
own. This guide gives each a route through the repository, the definitions that carry the weight, and the
questions where a mistake would matter most. Neither review needs the other.

[assurance.md](assurance.md) is the common starting point: each headline claim with the Lean theorems, Rust
checks and bounds behind it, and, at its end, what is assumed rather than checked.

## For a Lean reviewer

**Start with [`lean/Small.lean`](../lean/Small.lean).** It has the core of the project in some 460 lines, by itself: the body, goods, force. Every premise is a hypothesis or one of six short definitions, and each stands under the sentence it is meant to say. Three questions are enough for a first review, and they are at its head: *does each premise say what its sentence says; is any so strong that it is the conclusion over again; can they all be met at once?* The third isn't idle. Writing this file showed that two theorems in the big one had premises that contradicted each other (#490). They are mended, and **the theorems beyond `Small.lean` haven't been gone through for that.** What follows is about the big file.

**Setup.** `lean/Justify.lean` is one file (about 25,600 lines, 2497 theorems), with no dependencies beyond
Lean's core, pinned by `lean/lean-toolchain` (v4.36.0). In `lean/`:
```sh
lean Justify.lean    # no output: every proof checks (about 15 s)
sh axioms.sh         # the axioms of every theorem; fails on sorryAx or Lean.ofReduceBool
```
`./reproduce.sh` at the top runs both, with the Rust tests. Expect only `propext`, `Classical.choice` and
`Quot.sound`. The exhaustive checks use `decide`, so the kernel evaluates them; there is no `native_decide`.

**The map.** The header comment lists the main theorems. The namespaces:

| Namespace | What it is | Start at |
|---|---|---|
| `AE` | The closed form: who would hold a good without force (`r`), which dialogues count, the self-application test over *all* standards | `r`, `counts`, `counts_iff`, `passes`, `self_ownership`, `SelfApplication` and `FreshStart`, `characterise`, `answerability_unique` |
| `AE.Exec` | The Rust algorithm transcribed, made executable: each named standard, and the exhaustive checks | `Std`, `counted`, `guaranteed`, `exec_counts_iff`, `rivals_every_length` |
| `AE.Force` | Degrees of force: which reading of the aggressor's exemption passes the test and is enforceable | `window`, `windowN`, the section `Estoppel` |
| `AE.Justice`, `AE.Burdens` | The engine's justice properties at every length | kernel.md §8.1 |
| `AE.Form` | The normative step: the bridge as a premise, and a two-field analogue of Russell's barrier | `refuted`, `bridge_needed` |
| `AE.Dominance`, `AE.Revision`, `AE.Mixed` | Smaller results cited in justification.md §4 | each section's comment |
| `AE.Whole` | Title in one model with many rooms, loans and co-owners | `title`, `place_kept`, `all_owned` |
| `AE.Regain`, `AE.Lethal`, `AE.Stakes`, `AE.Kinds`, `AE.Seized`, `AE.Holding` | Defence from premises that weren't made for it (#160–#169) | `both_iff`, `lethal_only`, `force_faulted`, `proportion`, `open_only`, `hold_only` |
| `AE.Standing` | How far the model's test is the speaker's own contradiction (#161) | `own_iff` |

(Names are stable and line numbers aren't: find one with `grep -n "theorem characterise " Justify.lean`.)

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
- `AE.Exec` is a transcription of `rust/justify/src/justify.rs`, not a proof about the Rust code. The link is
  checked from both sides: `ae justify closed` compares the Rust enumeration with the closed form at 1–4
  rounds, and `rust_and_lean_agree_on_the_test` compares Rust's verdict of the test with Lean's evaluation
  of `AE.Exec.passesAll`, every standard at 1–4 rounds. Does the transcription read faithfully against the
  Rust where these checks don't reach, such as which dialogues count history by history?
- Many results since #100 have one shape: some conditions leave exactly one rule (`stand_down_only`, `one_standard`, `lethal_only`, `open_only`, `hold_only`). Such a theorem is short, and its weight lies in the conditions. Is any condition the conclusion
  said again? Is any pair of them in conflict, so that no rule meets them (the brute-force twins in `rust/justify/src/second/` check that one does)?
- `AE.Form` is deliberately shallow (justification.md §9): its use is to make the shape of the normative
  step exact. Does it overclaim its relation to Russell (2022)?

## For a philosophy reviewer

**Reading order.**
1. [paper.md](paper.md): the argument, its premises and its results, in about 20,000 words.
2. [premises.md](premises.md): every premise, named. R1–R39 are readings of what arguing presupposes; C1–C15 conventions, most of them answered since (#384); F1–F11 facts; D1–D5 modelling choices. Each result says which it uses.
3. [justification.md](justification.md), an index of eleven parts: §1 (the claim and its form), §4 (the self-application test), §9
   (the logical form, and the bridge from passing the test to being justified) and §10 (the test among rival
   accounts of performative contradiction).
4. [literature.md](literature.md): 869 claims from 83 sources, each with its page and where the model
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
   force? R29, that an act doesn't shield what must be taken to stop it, now follows from premises used elsewhere (#160, #162); are those steps sound? Where it fails, is least sufficient force (R28) the right fallback?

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

**Readings the tool proposed.** The model was drafted with an AI model. The author made the decisions the ledger marks *Decided*. The following were proposed by the tool while proving things, and the author has since confirmed each, the two marked only for now. None is derived, they have had no outside check, and each could be wrong
in a way the proofs can't show:

| Reading | Result | What to ask |
|---|---|---|
| "A forbidden act changes nothing" speaks of uses, and removing whoever is in the way is a way of using one's own | #160 | Is this R29 under another name? |
| Who does only what it may keeps its permission, though it is lost for good if it does otherwise | #162 | Is a permission kept if one can lose it for good? |
| The losses that count are those no goods can answer: the ability to argue, lasting harm to the body, pain in which one can't speak or that one can't end | #164, #167, #585 | Why these? A thief that is never found leaves only an empty claim |
| A doubt whether one will ever argue counts if somebody that looked so turned out to argue, and a difference between two cases counts only if it is known to rule arguing out | #168 | Is that the right measure of how alike two cases must be? *By these words the first of a new kind wasn't protected; since #435 (adopted by Claude, reviewed December 2026) it is, till every known way of arguing was tried on it (#441)* |
| A hold with no end in the held's own hands takes its body for good | #169 | Does "it could show that it is over" give a real way out? |
| Impartiality is a premise, and with it the contradiction is each speaker's own | #161 | Is it Hoppe's first filter, or more than he grants? |
| Nobody has to show or keep evidence for a claim it has no part in (from the author's decision on duties, #155) | #170 | Is that a cost argumentation ethics can bear, when claims are settled by argument? |
| Where a wrong destroyed the evidence of what was lost by it, the victim's word is taken as far as others can't rule it out | #170 | Is it right that a liar gains here, rather than that destroying evidence pays? |
| A milder means of defence rules out a stronger one only if it works wherever the stronger would, and leaves the defender no worse off | #171 | Almost any doubt then opens the stronger one, up to the bound on kinds of loss. Is that bound enough? |
| A doubt that looking would settle isn't the attacker's once nobody looks, so whoever ties someone up and goes away has to see that it is let go in time | #173 | Whose doubt is it, when the attacker made it and the holders could end it? |
| Force may be used only if it surely leaves nobody uninvolved worse off than the attack would | #174 | Is it right that an attacker in a crowd may often not be shot at? Is the attack the right measure? |
| To threaten a life for what is another's begins an attack, so whoever does it may be held while it is open that it will do it | #176 | Do words alone begin an attack? Where does a boast end and a threat begin? |
| A blameless danger to a life may be harmed where nothing milder stops it, and never killed | #177 | Why stop at killing, if it may be maimed? Or why maim one that did nothing wrong? |
| For pain, relief is owed for each round it hurt, on the victim's word; its word on what that was worth isn't taken | #178 | Is the cost of relief the right measure, or only one that has a ceiling? |
| What a deadly blow took is owed for as if its victim had lived, until it would surely be gone | #397, #399 | Is care owed for that nobody will need? Or is the number of blows no reason to owe less? |
| Where something seen only may have ended the loss (half of those aboard were saved), the loss goes on, for a death as for a kept tool | #405 | A killer may pay for one that would have drowned. Is that the wrongdoer's doubt, or a guess at what would have been? |
| What the wrongdoer had itself offered for leave to do a harm, and was refused, is owed at least | #178 | Should one that asked first owe more than one that never asked? |
| A wrong changes nobody's entitlement but its doer's, in doubts as in losses, so whoever did wrong bears the doubt it made | #179 | Is a doubt something a wrong can take from its victim, as a loss is? |
| Whoever chooses a loss through a hand that can't tell does it itself | #180 | Is a person ever another's means in the sense a tool is? Then why does the hand answer when it knew? |
| What is done to one that can't be asked isn't done against it if, however things may be, it ends no worse off than if left alone | #181 | Is that care, or a way round consent? Is having been touched against one's will no loss that counts? |
| Where one of two that did no wrong must bear a doubt, it falls on the one whose loss can be made good, and whoever puts it there makes it good | #182 | Is that fairness, or a leave to interfere for whoever can pay? Has one that does the like itself really agreed? |
| A danger is no more than another only if it is no more in any respect that counts for the one it is put on: what it may cost, how many it may hit, how often its like has, how hard it is to keep out of its way | #184 | Are these the respects? Should something rare and vast count as unlike something frequent and small? |
| A hold takes nothing that counts if the one held can end it without giving up anything it may keep | #185 | Is a thief's time worth less than a suspect's? Who says what one may keep? |
| A "no" is unclear only if something plainly at work on the one that says it could make anybody cry out so, or its words plainly don't answer to what is before it; never for what it refuses | #186 | Who says what is plain? Is despair at work on one as a fever is? |
| For a drone, a child among them, only what can't be made good counts against its guardian | #187 | Is great distress that passes no loss at all? |
| A guardian's breach ends its guardianship at once, and whoever then takes the drone in is its guardian | #188 | Should one breach be enough? Who says that there was one? |
| A breach of guardianship owes the least for which somebody accepts the drone | #189 | What if the only taker asks for all there is? |
| Where a guardian may be about to cost its drone something lasting, the drone may be taken out and given back; it is kept only where the breach is sure, *and its guardian saw it, or was told and goes on (#432)* | #190 (*adopted for now*) | Does that let too many take drones on a suspicion? Who judges when it goes back? |
| To justify a rule to somebody has to leave that one what asking and objecting use | #191 | Is an objection that may not be made unanswered? Is this R23 under another name? |
| An objection is judged by what it says, and not by who raises it | #192 | Is that R23, or impartiality again? Is the egoist's refusal more than a refusal to argue? |
| An objection is heard only if some way to make it, now, is left whatever others lawfully do | #193 | Is "later" really no answer, where "elsewhere" is one? Does this put security in by another name? |
| A prohibition has to be answered to whoever it forbids something | #194 | It grounds R30. Which answers count is a further question: is "you would stop a use begun when nothing told against it" the only good one? |
| A pause doesn't end a use | #195 | Is meaning to come back more than a wish? Is this R17 under another name? |
| Whoever can end the force against it by lawful conduct of its own, from now on, can be heard | #196 | It lets #193 stand with defence, and limits defence to the attack. Is it an exemption for defence after all? And what keeps "pay or be seized" from passing by it? |
| "Why may I not do this?" is asked of what is done to a body as it is of the use of things | #197 | With #194's one answer it excludes tribute and forced service without R31. Is that answer chosen because it does? |
| Being heard yields where every rule leaves somebody without | #198 | It lets one be held for good whom nothing could clear. Is whoever its attack would kill left without by the rule, or only by the attacker? |
| A claim is open only if the rule claimed keeps nobody who may have an objection from putting it, whenever it is claimed | #202 | With it being heard (R33) follows from openness, and needs no premise about whose objections count. Is it what openness means, or R33 put into it? May one be open who only answers what reaches it? |
| A held attacker is cleared when no fault that has a precedent, and that its trials would have missed, can show where nothing wards it | #203 | It says what ends a hold, and that trials are for faults and wards for ill will. Is it fair that an attack is taken for ill will until shown to be a fault? |
| What a rule says of an act turns only on what tells against it, and on whether one could object by it | #204 | With being heard it gives that every prohibition needs an answer. May something tell *for* an act too, such as that it is the only way left to object? |
| Whoever has a part in another's having no way to object owes it a hearing before anything is lost for good, and no more on that account | #208 | It says when neglect silences. Is it enough that a hearing comes in time? Has a bystander with the only voice really no part? |
| A norm binds only whom it leaves able to find it out and to check it, whatever others may lawfully do | #213 | It gives each its body by any norm that binds everybody, whatever anybody claims. Is it enough to be told the norm? May a norm bind some and leave the others outside it? |
| What force takes from somebody is what it would have had without the forbidden act that is being stopped, so a starving taker may be kept from another's bread | #236, #237 | It replaces an exception for hunger (#215) that let a wrong get its doer a protection. Somebody may starve beside a full store. Is the baseline the right one? |
| Only the act that is being stopped is left out, and no old wrong; and it is left out whoever does it, a child too | #237 | Without the first, an old wrong would make an outlaw. Without the second, whoever sends a child is protected. Is it too hard on a child that nobody looks after? |
| Being able to find and check a norm "whatever others may lawfully do" (R33, R38) is told by what one is using: whoever is kept out of what it isn't using is left as able as it was | #242, #243 (*adopted for now*) | Read plainly, title wouldn't bind a castaway with nowhere to go. Are the three reasons in #243 good ones, or was the reading chosen for its result? |
| A doubt about which norm is right is a reason for one's own conduct, and gives no leave to force others: force goes by a norm that one claims and answers for | #244 | Is this fair to whoever is killed while others doubt? Or does the model use its own unproved premises to forbid what doubt would forbid? |
| Whoever is at another's thing by an act without leave, its own or somebody else's, may be put out if that surely leaves it no worse than without that act, also where coming in was permitted; not by its guardian, nor if somebody there would take it, nor to die, unless somebody else couldn't be heard if it stayed *(and didn't choose the last step to that, #498)* | #246, #247, #341 | Does the line between being told to leave off and being told to go hold up what is put on it: that one at the door may die, and one inside may not be put out? |
| What the one that is touched *may* lose counts in full, and for the one that acts only what it *surely* would lose, also where a wrong of the first made the doubt *(a guardian may also choose for its drone what nothing else surely beats, #437)* | #248 | Should a thief that may be left worse be spared, or should it bear a doubt that its own wrong made (#156)? |
| Whoever is in another's empty room first may keep out a second whose coming would or may cost it its life, though the room is neither's | #249 | Is that defending a life, or title by another name? |
| A drone that was sent may be held though it would do to hold whoever sent it; and it may be harmed where what would stop that one is more than may be done to it | #250 | Should a drone lose an arm because its sender may not be killed for an arm? |
| Losses aren't added up over people | #251 | May many that did no wrong each lose a limb to save one limb? |
| Whoever asks to be let alone with its norm in a domain of its own grants the like to all that ask | #252 | May a commune ask for its own border and deny one to an owner? |
| A step after which one surely breaks one's own norm is a breach already, and a duty goes only as far as one can | #253 | Is somebody whose store burned in the wrong for not feeding whom it guards? |
| Whoever asks to be let alone in a domain asks for one that others' coming, or laying hands on it, doesn't change | #255 | Does an egalitarian who wants shares to follow the number of heads ask to be let alone? |
| Whoever holds an attacker may let it go for cost only where it can't go on, or those in danger agree *(a thief isn't held, and owes what surely keeps it off, #509)* | #259 | May a killer go free because its cell is dear? |
| Until a count is surely complete, what holds before it goes on: a use that was begun | #260 | Is a rough count of all mankind good enough for equal shares? |
| Whoever sends a speaker elsewhere has to be sure that elsewhere will do | #263 | Isn't it enough that some place is left to it? |
| A forbidden act settles nothing also in this sense: the verdict is the same with it left out of the record | #222 | It shuts out title by an owner's silence. Should what everybody relied on for a century count for nothing? |
| Once nobody is left whose a thing is, it is open to all but whoever brought that about | #223 | Without this, land whose owner was murdered would stay closed for ever. Is it ad hoc? |
| What is owed for a drone's next guardian is what somebody would do it for if nobody had to pay, and not what the only taker asks | #225 | It may leave a drone without a guardian that could have been paid for. Who should bear that? |
| An intuition counts if it meets four conditions | #165 | Are they fair to the critic? Were the cases chosen fairly? |

**The author's decisions that cost most:** no claim for a castaway (#154), the line between a body and a good at arguing (#145), no killing of a blameless danger, even to save its victims (#163; one that acts by mistake isn't one, #480), that a seized victim may treat the seizure as deadly (#166), and that only the certain loss is owed (#115).
criticisms.md §9 lists the verdicts that tell against the model.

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
