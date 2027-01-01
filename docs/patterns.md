# Why results had to be corrected

A review of 29 December 2026, after #430. 80 results have corrected older ones, 135 times in all. What did they have in common, what would have kept us from the mistake, and what of that can the program do by itself?

*How it was counted.* Every result that an "Amended by" in [premises.md](premises.md) names, sorted by hand under the *one* cause that seemed to matter most. Somebody else would move some of them. Whether that changes the order can be checked, since all are listed.

## What went wrong

| | Cause | Results | Since #409 | Which |
|---|---|---|---|---|
| A | **A question that one place asks, another never did.** Two tables speak of one case, and one has no input for what decides it | 17 | 11 | #343 #358 #360 #371 #373 #407 #409 #410 #411 #414 #415 #418 #419 #420 #422 #427 #430 |
| B | **Rules never put side by side.** Each was right by its own case, and they clash | 17 | 1 | #196 #246 #248 #250 #267 #285 #307 #308 #341 #342 #345 #368 #370 #377 #378 #382 #416 |
| C | **One word for two things.** "Sure" (for whom?), "harm", "knew", "owes" (what?), "the danger", "doing nothing" | 19 | 6 | #134 #268 #286 #327 #340 #349 #363 #367 #372 #387 #391 #399 #408 #412 #413 #417 #424 #426 #429 |
| D | **Right for one step, and not for several in a row** | 7 | 3 | #362 #379 #383 #405 #421 #423 #428 |
| E | **Too small a world:** two robots, or a kind of event left out | 4 | 0 | #376 #380 #381 #386 |
| F | **Decided before it ran:** the fault was defined by the rule, a value came in by the counting, or a choice was never tried the other way | 4 | 0 | #237 #359 #366 #375 |
| G | *No mistake:* an argument was carried further, or a rival taken up | 12 | 1 | #193 #273 #312 #313 #323 #389 #392 #393 #394 #395 #406 #425 |

**Three things stand out.**

1. *Of the 68 that were mistakes, A and C make 36.* Both are about words, and not about ethics: a distinction that we had, and didn't use everywhere, or didn't have a word for.
2. *B is nearly over, and A took its place.* Once the rules of a kind were in one table they stopped clashing. What was left is between the tables, and there it isn't a clash of rules. It is a question that one of the two never asks.
3. *The same distinction was missing again and again.* How somebody came to be without its drone or its thing was found missing five times, in #414, #419, #420, #422 and #427, one way at a time: it died, left it, handed it over, was robbed, had it taken on a doubt. Each time one place was mended. What one could *tell* was found missing in #411, #412, #415 and #419.

## What the program could have shown

**A list with all its values, and a `match` without "everything else" (A).** The tables had numbers. `1` meant "couldn't tell" in the table on neglect and "would have been told had it asked" in that on who pays, and a comment said so. Rust checks that a `match` answers for every value of an `enum`, and can't do that for a number. The shared words are types now (`terms.rs`).
*Did it help?* We put the seven ways to be without a thing into one `enum` (`Gone`) and asked who owes. The compiler wants an answer for each, and the answer to "robbed", for a drone, was that #420 and #422 say different things. **That was a mistake a few hours old, and nobody had seen it** (#430).

**A page that says of each table which facts it asks, and why not the others (A).** [terms.md](terms.md). A blank has to be excused, by hand, and a test sees to it that none is missing. Eleven facts by nine tables are 99 cells. Four came out open:
- Does a guardian lose its drone for good if it was only careless? (The careless guest isn't put out, #411.)
- Whoever had a helpless one and was robbed of it: does it answer for a need that it would have neglected anyway?
- May somebody be put out to die where it is only *likely* that the owner would die otherwise?
- May one keep what *perhaps* wasn't let go of?

**Branch coverage, but not of the whole (B).** Each check goes through all cases of its table, so coverage of all is always full and says nothing. What does say something is what is reached by those checks that put a table beside *another*. `scripts/coverage.py` measures that: **of 262 outcomes of single conditions 22 never come about.** Three groups of them are worth a look:
- deals beside others: never the last thing its giver has (`last`);
- conduct beside others: never a drone at somebody's thing in the clause on killing, nor a doubt about a thing;
- guardians beside others: never two of its means at once.

*What coverage can't do is find A.* A question that was never asked has no branch. So the page on facts comes first, and coverage second: it says whether a distinction that we do have is ever put to work.

**Which rule comes first (B).** Most clashes were of the kind "it passes", with no word on what goes before it (#368). Would an order of the rules have done, or were distinctions missing? That can be asked: *where two rules clash, is it always the same one that is kept to?* If now the one wins and now the other, no order helps. In the tables on things and on conduct 18 pairs clash as written, **and in 15 of them the same one always wins; and those fit into one order** (`of_two_rules_one_always_wins`, a test). So for these an order was all that was missing, and it could be written down once in place of every "unless". *It was all 18 until #455.* Two of the others are of a voice that somebody got in good faith: its owner has it back before that one's hearing if the owner is silent without it, and after it if not. The third is of a home that a debtor gave away: whoever is without one by that debtor's wrong has it, and any other creditor waits (#456). There distinctions were missing, and the mended table asks for them.
*Asked by numbers and not by sentences it came out wrong:* six results stood in a circle. #345 says three things under one number, and one of them comes before what another comes after. **One number, one sentence** would have kept that apart. Its three are numbered now, and whoever cites one says which.

**Several values under one number (C).** Six of our codes had an "or" in their comment: "a guardian *or* a keeper", "in its own right, *or* in good faith on old land", "not sure, *or* together", "a doubt that its own wrong made, *or* a pause", "the owner's act *or* leave", "hold, put out *or* put aside". The first of them hid #414 and #415. The other five were gone through ([terms.md](terms.md#one-value-for-two-things)): no result treats the two unlike, but for one that a second input tells.

**A verdict that says more than yes or no (C).** Nine tables answer with a `bool`. "Owes" as a `bool` hid that a guest owes for its stay and not for the death (#413), and that a debtor's friend owes for the wait and not for the thing (#417). It should say *what* is owed: to give back, to make good, to care for, or nothing.

**One state, one value (C).** What #408 found by the author's question can be checked: give a function from histories to states, and ask whether a rule gives one verdict on each state. #425 did that by hand.

**Does it go round? (D)** #389, #391 and #425 each found by hand a rule by which a thing is handed on for ever. `goes_round` finds that for any rule with finitely many states, and takes two states as one if they differ only in the robots' names (#449, the author's suggestion).

**Can it be had by agreement? (D)** Ask of a rival whether those that like it could have it under the rule it attacks. If so, the dispute is about whom it may bind (#451, from a remark of the author).

**Courses, and not steps (D).** #421, #423, #425 and #428 each wrote the same loop: every course of events up to some length. One driver that takes the steps and the rule would make it cheap to ask this of every rule on a step.

**Tests that can fail (F).** A fault should be told without calling the rule that is tested. In #422, #427 and #429 two of the counts still go by the ground of the rule; their texts say so.

**Who can make it so? (H, since 1 January 2027.)** One more cause, found after the count above: *a fact was put in as if it were given, and one of the two sides can set it.* #113, #387, #438 and #466 went wrong by that (#563), and #352, #360 and #421 where a friend helps (#566, #567). The program now has a list of such ways, and asks every coded decision (#564, #565).

**What it couldn't have shown.** That "harm" was the wrong word in #426, or that an exception needs a ground (#359). For that somebody has to ask what a sentence means. A good name helps there more than a test.

## What names from the literature would have told us

The law has had to tell these cases apart for a long time. [terms.md](terms.md) sets our words beside its own. Three of ours were found the long way:
- Our "part in a harm" (#297) *is* the NESS test, that of a necessary element of a sufficient set.
- *Damnum absque injuria,* a loss that is no wrong, is what #413 and #426 had to find out.
- Hohfeld tells a privilege from a claim: that I may do something doesn't yet mean that nobody may stop me. #342 and #416 are that.

And one name told of a distinction **that we didn't have**: *sciens non est volens.* To know of a danger isn't to agree to it. Our tables had one value for both. *It was a mistake* (#431): by them a warning took a path from whoever walked it.

*The danger in borrowing names* is that verdicts come along with them. "Negligence" brings a reasonable person with it, and "bailment" a contract. So we take the distinction, and say for ourselves what follows. Where ours is plainer it stays in the texts.

## <a id="one-order"></a>Is it enough to say which goes first?

Where two sentences clash as written, one of them has to give way. *If it is always the same one, "this one first" says it all.* If it is now the one and now the other, no priority will do: the table asks something that neither sentence did. The program tells the two apart now (`Order`), and each table says which pairs it expects.

| Table | Always the same one stands, all in one order | Now the one, now the other | What the table asks there, and the sentences didn't |
|---|---|---|---|
| things (#352), conduct (#248), guardians (#190) | all pairs | none | – |
| rooms (#246) | 2 | #113 and #157, #113 and #243 | was it left worse than without its own act? |
| deals (#356) | 10 | #8 and #188, #180 and #188 | does a drone speak for itself, or carry its owner's word? |
| neglect (#361) | 4 | #182 against #155, #181, #188 and #355 | from whom does it matter that one knew? |
| who pays (#370) | 9 | #182 against #155, #180 and #290; #290 against #155, #180 and itself; #124 and #133 | the same; did somebody else's wrong come in between, that one only *could* have told of; and did its victim let the loss grow after the harm, or was it only unguarded before? |

**So a pair that goes both ways points at a word with two meanings.** "Knew of it and came" (#182) is in seven of the thirteen, and it was the word that #431 had to take apart. "Could tell" (#290) is in four, and "saw it coming" had been taken apart from it by #370. Gone through again, it had been asked of one side only (#440). The other pairs were settled by the question in the last column, and hide nothing more that we can see. *Whoever adds a table looks at these pairs first.*

## What we do from now on

*Since then,* by the same causes: a question that one place never asked, #432, #433, #436; rules never put side by side, #434, #435, #437; one word for two things, #431 ("knew"), #438 ("to spare"), #439 ("fetching", found by a critic). **Four of these nine were found by the tools of this page and not by an example:** #431 by the name in the law, #434 by the list of ways, #436 and #437 by the coverage.

| Suggestion | Against | State |
|---|---|---|
| shared words as types, no numbers for them, no `_ =>` over them | A | done for all nine tables; how much is at stake stays a number, since it is compared as an amount |
| every fact is asked or excused in every table | A | done, with a test |
| coverage of a table by its comparisons | B | done as a script; the 22 were gone through ([tests.md](tests.md#never-reached)). Two of them hid a fault: #436 and #437 |
| the order of the rules is written down once, as data, and the "unless" in each follows from it | B | done as `Order` in the program, for seven tables; what it found is [below](#one-order) |
| a result that says several things says them as numbered sentences | B, C | done for #345, #291 and #370, whose sentences are cited one by one; next by how often they are cited as one: #341, #187, #194, #181 |
| values with an "or" in their comment are split, or excused | C | done |
| "owes" says what for | C | done in [terms.md](terms.md#owes-what): the tables all ask who makes good a loss, or who may have a thing back; what is owed as care no table asks |
| one driver for courses of events, and one check that a state has one verdict | D, C | the driver is `courses`; that a state has one verdict is #408, which has its own check |
| before a new word, look up its name, and what that name tells apart | C | from now on |
| a fault is told without the rule that is tested | F | already in [tests.md](tests.md#before-adding-a-check) |

*How the numbers went:* each input got its type, and the compiler named every number that was left, 814 of them. No verdict and no count changed.
