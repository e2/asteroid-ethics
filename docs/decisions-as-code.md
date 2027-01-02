# The decisions as code

Every decision that says whom something goes against stands in `rust/justify/src/second/decided.rs` as a small function, beside its rivals, and is run on every scenario that its facts allow (#499). There are 185 questions, 288 rivals, 34 facts, 1558 scenarios. The tables below and the counts are printed by the program (`ae records write`), and a test fails if they differ from it. The notes in the first table are in `notes.rs` there.

**How to read them.** Each decision judges one robot, called *it*, and whoever is on the other side is *the other*. All use the same list of facts, and a fact always means the same. The answer is yes if it goes against *it*: it gives something up, owes, may be held or struck, is bound, or is made to act.

**What this can't show.** The rows were written from the words of the decisions, by hand. So they show how the decisions hang together, *and not that any is right.* A decision may have had a circumstance in mind that its words leave out. How many rows a pattern has says nothing about how often such cases happen. The decisions that aren't here, with the reason, are listed at `ELSEWHERE` in the same file.

**To add a decision,** add a row to `decided`. If a row of [decisions.md](decisions.md), or a decision of the author's in the ledger, is neither coded nor excused, the test names it.

## Which have no row

A row asks whether something goes against somebody. Some decisions ask something else, and have only their check (`ELSEWHERE` in the code has the list):

- they are about method, or how something is said;
- they say how much, how long or in what order, and not whether;
- they draw a line between kinds, as #145 does between a robot and a good;
- or they ask what another row here asks already.

*Nine got a row on 31 December 2026* (#31, #151, #249, #253, #282, #284, #285, #311, #379), as they ask something of their own.

## What it shows

1. **Want never decides.** The other's want, short of losing its life or its voice, is asked about in 9 decisions, and it turns none of them. In 10 a rival brings it in. It is the most common thing that rivals add.
2. **What one did decides most.** That it had a part turns more decisions than any other fact, and always against it. What becomes of the other comes second, and hardly ever by itself (5).
3. **No fact cuts both ways within a decision** (the program stops at one that does). Whatever tells against it in one circumstance never tells for it in another. So there are no traps, where one would do better by having done worse.
4. **Nobody goes without for good unless the other would too.** That holds of all that ask it, without exception. Two rows broke it as first written, #371 (2) and #407. Their full texts say that the other's life is at stake as well, and their short wording had left it out.
5. **The other's life counts against one that did nothing in 16 decisions,** and they are of three kinds. The thing isn't its own, or its time there is over (#157, #341, #348, #352, #371, #406, #407, #410, #411, #455). Or it comes from a wrongdoer (#459, #463, #502). It loses nothing by it, or nothing that it wouldn't lose anyway (#174, #382). In #131 the words take in that it attacked. *None takes from it what is surely its own and costs it something.*
6. **Whoever was careless pays, and whoever saw it coming goes.** That it could have told decides what is *owed*, and never by itself that it gives up a place or is held. For that it has to have seen it. *But for one (#379):* whoever buys a thing that somebody needs so as to undo a harm, and could have been told so, gives it up. It loses nothing for good by that, as it has its price back from the seller (#522).
7. **Rivals mostly leave something out.** They drop a fact that we ask 347 times, and bring one in that we don't 142 times. What they drop most is that it had a part in it, and what becomes of the other. *So 172 of the 288 are our rule with a question or two less,* and what tells against them is a case in which that question matters. Another 77 only bring something in, and 36 do both.

*In the program's words:* rivals that drop facts only: 172; that bring facts in only: 77; that do both: 36; that ask the same: 3.

## What had not been decided

Two facts may each turn several decisions of one kind, one for *it* and one against it, and no decision may have asked about both. There the priority is open. The program lists such pairs, and each was looked up. **One was undecided, and there two of our results met:** that it meant a wrong, and that the other then chose to end its own last way out. It is #498, and found by this. Three more had an answer that nobody had written down. They have rows of their own now:

- **#499 (1)** Whoever destroyed another's home *with its leave* doesn't give up its own last one. (What one agreed to is no wrong to it: #363, #431.)
- **#499 (2)** A thief that said it would come owes all the same. A warning frees whoever keeps a danger, and not whoever does a wrong (#370, #477).
- **#499 (3)** Whoever sold the only home it has stays while it would die outside, and owes for that, unless the buyer would die as well (#341, #371, #462).

| What is at stake | against it | for it | |
|---|---|---|---|
| gives up a thing or a place | it had a part in it, by its own act | it had the thing first | who had it first, and did the other a wrong since, goes (#456); who bought it before that, and helped the wrong on: #502 (4) |
| owes, or bears the loss | it had a part in it, by its own act | whoever answers for it first still can | whoever did it answers first, and that somebody else can pay helps it only if that one took it on (#566) |
| is held, struck or touched | it had a part in it, by its own act | the other agreed | what one agreed to is no wrong to it (#363, #431) |
| gives up a thing or a place | what it did, or does, is a wrong | it had the thing first | the same (#456) |
| gives up a thing or a place | what it did, or does, is a wrong | something milder does as well | #508: if it can be parted, it needn't give up the whole, whoever did it |
| owes, or bears the loss | what it did, or does, is a wrong | whoever answers for it first still can | a wrong is answered by its doer, whoever else could pay |
| is held, struck or touched | it is still at it | the other agreed | the same, for as long as one can still say no (#493) |
| gives up a thing or a place | it saw it coming, or was told | it refuses | to refuse counts for one's body, whatever one saw (#284); for a thing it changes nothing |
| gives up a thing or a place | it saw it coming, or was told | the other agreed | whoever agreed bears it (#431), so it doesn't go; #499 (1) |
| owes, or bears the loss | it saw it coming, or was told | whoever answers for it first still can | whoever saw it coming and had no part owes nothing, whoever could pay |
| owes, or bears the loss | it could have averted it | somebody else answers for it, or caused it | #370 (3): it owes only if it helped the wrong on |
| owes, or bears the loss | it could have averted it | whoever answers for it first still can | whoever can no longer avert it owes nothing for that, whoever could pay (#155) |
| owes, or bears the loss | it could have averted it | the other knew of it | #440 and #445, which ask it as "could have told" |
| gives up a thing or a place | the time it was given is over | it had the thing first | can't both be: to whom it was given, that one wasn't first |
| gives up a thing or a place | it let go, by its own word or hand | it had the thing first | nothing hangs on it: it was first, and let go (R5) |
| gives up a thing or a place | it let go, by its own word or hand | it is there, or has it, by a leave that still runs | nothing hangs on it: what one has let go isn't one's own |
| gives up a thing or a place | it let go, by its own word or hand | something milder does as well | nothing hangs on it (R5) |
| gives up a thing or a place | it let go, by its own word or hand | the other agreed | nothing hangs on it |
| gives up a thing or a place | it agreed | it had the thing first | goes by what it agreed to (#82, #431) |
| gives up a thing or a place | it agreed | it is there, or has it, by a leave that still runs | its word settles it, by leave or by letting go (#563) |
| gives up a thing or a place | it agreed | it refuses | its word settles it, by leave or by letting go (#563) |
| gives up a thing or a place | it agreed | it would lose its life or its voice | its word settles it, by leave or by letting go (#563) |
| gives up a thing or a place | it agreed | something milder does as well | its word settles it, by leave or by letting go (#563) |
| gives up a thing or a place | it agreed | the other agreed | its word settles it, by leave or by letting go (#563) |
| gives up a thing or a place | it let others see or told them so | it is there, or has it, by a leave that still runs | a word or a sign of its own settles nothing but leave (#563) |
| gives up a thing or a place | it let others see or told them so | it would lose its life or its voice | a word or a sign of its own settles nothing but leave (#563) |
| gives up a thing or a place | it let others see or told them so | something milder does as well | a word or a sign of its own settles nothing but leave (#563) |
| gives up a thing or a place | it let others see or told them so | the other's own chosen act left it so | a word or a sign of its own settles nothing but leave (#563) |
| gives up a thing or a place | it let others see or told them so | the other agreed | a word or a sign of its own settles nothing but leave (#563) |
| gives up a thing or a place | it can surely spare it | it had the thing first | P3: who was first keeps also what it can spare (#393, #497) |
| gives up a thing or a place | it can surely spare it | it is there, or has it, by a leave that still runs | who has it by leave goes by the leave (#82, #479) |
| gives up a thing or a place | it can surely spare it | it would lose its life or its voice | can't both be: what one lives by can't be spared |
| gives up a thing or a place | it can surely spare it | something milder does as well | what is milder goes first (#557) |
| gives up a thing or a place | it can surely spare it | the other agreed | a debt that was forgiven (#397) |
| gives up a thing or a place | that on which it turns is sure | it had the thing first | goes by what is sure (#438) |
| gives up a thing or a place | that on which it turns is sure | it is there, or has it, by a leave that still runs | goes by the leave |
| gives up a thing or a place | that on which it turns is sure | it would lose its life or its voice | #341: that it is sure makes no difference |
| gives up a thing or a place | the other had the thing first | it had the thing first | can't both be |
| gives up a thing or a place | the other had the thing first | it refuses | a body was nobody's before (#284); for a thing it changes nothing |
| gives up a thing or a place | the other had the thing first | the other's own chosen act left it so | #473, #498: whose step came last |
| gives up a thing or a place | the other had the thing first | the other agreed | goes by what it agreed to (#82, #431) |
| is held, struck or touched | the other loses its life or its voice otherwise | others can tell what tells for it | one that others can tell is no danger is a bystander (#174, #206) |
| is held, struck or touched | the other loses its life or its voice otherwise | the other agreed | the same (#493) |

*The search sees pairs only,* and only facts on the list. It missed a clash that shows only with a third robot. The author's example led to that one (#500). Three facts at a time are in #502.

## Sentences tried on every decision

| The sentence | decisions it speaks of | where it fails |
|---|---|---|
| nobody goes without for good, unless the other would too | 17 | – |
| the other's life alone doesn't go against one that did nothing | 49 | #131, #157, #174, #341, #502 (4), #348, #352 (1), #371 (2), #382, #406 (4), #407, #410, #411, #455, #459, #463 |
| nobody owes that did nothing | 49 | #170, #179, #511, #375 (1) |
| no force where something milder does | 12 | #171 |
| nobody goes, or is forced, for having been careless only | 6 | #379 |
| no force against one that is over with it, as others can tell | 10 | #135, #186 |
| nothing is taken from one that only is without leave | 6 | #282, #341, #406 (4), #462, #473 |

*The exceptions.* #170 and #179 are about doubts and proofs, and #375 (1) is about what one didn't refuse. #511 is about a price for something that wasn't its to sell. In #171 it isn't sure that the milder thing does. In #135 others can tell that it is safe but its victim hasn't agreed, and #186 is help, not defence. The last sentence isn't ours: whoever is there without leave may have to go (#341, #406, #462, #473), though not to die for the room alone.

## Which fact turns how many decisions

| The fact | asked in | turns | against it | for it | rivals that drop it | rivals that bring it in |
|---|---|---|---|---|---|---|
| it had a part in it, by its own act | 54 | 48 | 48 | 0 | 40 | 6 |
| the other loses its life or its voice otherwise | 49 | 39 | 39 | 0 | 37 | 13 |
| what it did, or does, is a wrong | 27 | 26 | 26 | 0 | 17 | 1 |
| that on which it turns is sure | 26 | 21 | 18 | 3 | 23 | 7 |
| something milder does as well | 19 | 18 | 0 | 18 | 20 | 2 |
| it saw it coming, or was told | 24 | 17 | 17 | 0 | 19 | 7 |
| it would lose its life or its voice | 20 | 17 | 0 | 17 | 14 | 3 |
| it is still at it | 15 | 15 | 15 | 0 | 11 | 0 |
| it let go, by its own word or hand | 15 | 15 | 15 | 0 | 0 | 0 |
| it agreed | 14 | 13 | 13 | 0 | 4 | 1 |
| others can tell what tells for it | 16 | 13 | 0 | 13 | 13 | 3 |
| it could have told, had it looked | 19 | 12 | 12 | 0 | 14 | 7 |
| the other's own chosen act left it so | 14 | 11 | 0 | 11 | 20 | 3 |
| somebody else answers for it, or caused it | 23 | 10 | 3 | 7 | 13 | 13 |
| the other agreed | 10 | 10 | 0 | 10 | 6 | 0 |
| the time it was given is over | 10 | 9 | 9 | 0 | 7 | 1 |
| the other had the thing first | 10 | 9 | 9 | 0 | 9 | 1 |
| it has the thing in hand | 14 | 8 | 5 | 3 | 5 | 6 |
| it refuses | 12 | 8 | 2 | 6 | 6 | 4 |
| it let others see or told them so | 14 | 8 | 8 | 0 | 12 | 6 |
| the other knew of it | 9 | 8 | 0 | 8 | 6 | 1 |
| it could have averted it | 11 | 7 | 7 | 0 | 7 | 4 |
| it had the thing first | 6 | 6 | 0 | 6 | 5 | 0 |
| it is there, or has it, by a leave that still runs | 6 | 6 | 0 | 6 | 7 | 0 |
| whoever answers for it first still can | 5 | 5 | 0 | 5 | 12 | 0 |
| what it loses can be made good | 7 | 4 | 4 | 0 | 6 | 3 |
| it can surely spare it | 10 | 4 | 4 | 0 | 6 | 8 |
| the other paid, or gave up its own, in good faith | 4 | 4 | 3 | 1 | 4 | 0 |
| it gave up its own for it, in good faith | 4 | 2 | 0 | 2 | 1 | 2 |
| it meant it | 8 | 1 | 1 | 0 | 1 | 7 |
| it makes no use of it now | 10 | 1 | 1 | 0 | 0 | 15 |
| it can wait, or have it by turns | 3 | 1 | 1 | 0 | 2 | 2 |
| the other is in want, short of that | 9 | 0 | 0 | 0 | 0 | 10 |
| the other can give it back and go again | 4 | 0 | 0 | 0 | 0 | 6 |

## Where two facts pull apart

Both hold, one tells against it and the other for it. Which one wins?

| Against it | for it | it always goes against it | never | it turns on more |
|---|---|---|---|---|
| it had a part in it, by its own act | it is there, or has it, by a leave that still runs | #462 | – | #406 (4), #461 |
| it had a part in it, by its own act | it would lose its life or its voice | – | – | #157, #326, #406 (4) |
| it had a part in it, by its own act | something milder does as well | – | #169, #508 | – |
| it had a part in it, by its own act | that on which it turns is sure | – | #399, #405 (2) | – |
| it had a part in it, by its own act | others can tell what tells for it | – | #149, #169, #173, #346 (3), #372 | – |
| it had a part in it, by its own act | the other's own chosen act left it so | – | – | #157, #406 (4), #464 |
| it had a part in it, by its own act | the other agreed | – | #499 (1), #363 (4) | – |
| it had a part in it, by its own act | the other knew of it | – | #31, #419, #424, #429 | – |
| what it did, or does, is a wrong | it is there, or has it, by a leave that still runs | #462 | – | #473 |
| what it did, or does, is a wrong | it would lose its life or its voice | – | #367 | #507 (1) |
| what it did, or does, is a wrong | something milder does as well | – | #160, #510, #446 | – |
| what it did, or does, is a wrong | somebody else answers for it, or caused it | – | #500 | #502 (3) |
| what it did, or does, is a wrong | the other's own chosen act left it so | – | #498, #473 | – |
| what it did, or does, is a wrong | the other agreed | #368 | #128 | #367 |
| it is still at it | something milder does as well | – | #160, #162, #163, #480 | – |
| it saw it coming, or was told | it had the thing first | – | – | #502 (4), #431 |
| it saw it coming, or was told | somebody else answers for it, or caused it | – | – | #502 (3), #415 |
| it could have told, had it looked | somebody else answers for it, or caused it | – | – | #360, #415, #421, #428 |
| it could have told, had it looked | whoever answers for it first still can | – | – | #360, #421, #428 |
| it could have told, had it looked | the other knew of it | – | #419, #440 | – |
| it has the thing in hand | something milder does as well | – | #146, #150 | – |
| the time it was given is over | it would lose its life or its voice | – | #371 (3), #408 | #157, #407, #410, #411 |
| the time it was given is over | the other's own chosen act left it so | – | – | #157, #407, #410 |
| it agreed | the other's own chosen act left it so | #511 | #311 | – |
| that on which it turns is sure | it refuses | – | – | #181, #186 |
| that on which it turns is sure | others can tell what tells for it | – | #444 | #186 |
| somebody else answers for it, or caused it | it would lose its life or its voice | – | #570 | #352 (1) |
| somebody else answers for it, or caused it | whoever answers for it first still can | – | #348, #352 (1) | – |
| the other had the thing first | something milder does as well | – | #512, #513 | – |
| the other loses its life or its voice otherwise | it had the thing first | – | #463 | #502 (4) |
| the other loses its life or its voice otherwise | it is there, or has it, by a leave that still runs | – | – | #341, #406 (4), #461 |
| the other loses its life or its voice otherwise | it would lose its life or its voice | #371 (2) | – | #157, #167, #326, #341, #507 (1), #499 (3), #352 (1), #406 (4), #407, #410, #411, #455 |
| the other loses its life or its voice otherwise | something milder does as well | – | #150, #162, #163, #480 | #410 |
| the other loses its life or its voice otherwise | somebody else answers for it, or caused it | – | #500 | #502 (3) |
| the other loses its life or its voice otherwise | whoever answers for it first still can | – | #348, #352 (1) | – |
| the other loses its life or its voice otherwise | the other's own chosen act left it so | – | – | #157, #406 (4), #407, #410 |
| the other loses its life or its voice otherwise | the other knew of it | – | #31, #463 | – |

*Only one pair is decided both ways:* a wrong, and that the other agreed. In #128 the victim of an attack pardons its attacker, and knows what it does. In #368 a seller said "it is yours at once" to a liar. *So what somebody agreed to counts as far as it could tell what it was agreeing to* (#365).

## What turns nothing by itself

The first fact turns the decision only where the second holds. In how many decisions?

| This | only with this | decisions |
|---|---|---|
| it had a part in it, by its own act | the other loses its life or its voice otherwise | 13 |
| the other loses its life or its voice otherwise | it had a part in it, by its own act | 11 |
| the other loses its life or its voice otherwise | it would lose its life or its voice | 11 |
| it had a part in it, by its own act | it could have told, had it looked | 5 |
| it saw it coming, or was told | it had a part in it, by its own act | 5 |
| it saw it coming, or was told | it could have told, had it looked | 5 |
| it would lose its life or its voice | the time it was given is over | 5 |
| something milder does as well | the other loses its life or its voice otherwise | 5 |
| others can tell what tells for it | it had a part in it, by its own act | 5 |
| the other loses its life or its voice otherwise | it is still at it | 5 |
| it had a part in it, by its own act | it saw it coming, or was told | 4 |
| what it did, or does, is a wrong | the other loses its life or its voice otherwise | 4 |
| it is still at it | the other loses its life or its voice otherwise | 4 |
| it saw it coming, or was told | the other loses its life or its voice otherwise | 4 |
| something milder does as well | it is still at it | 4 |
| that on which it turns is sure | the other loses its life or its voice otherwise | 4 |
| somebody else answers for it, or caused it | it could have told, had it looked | 4 |
| somebody else answers for it, or caused it | the other loses its life or its voice otherwise | 4 |
| the other loses its life or its voice otherwise | what it did, or does, is a wrong | 4 |
| the other's own chosen act left it so | the other loses its life or its voice otherwise | 4 |

**The combination that comes up most** is that it had a part in it, and that the other would lose its life or its voice. In 13 decisions its part counts only if that would happen to the other, and in 11 that counts only if it had a part.

## By what is at stake

| The fact | what happens to it | tells against it in | tells for it in |
|---|---|---|---|
| it had a part in it, by its own act | gives up a thing or a place | 17 | 0 |
| it had a part in it, by its own act | owes, or bears the loss | 26 | 0 |
| it had a part in it, by its own act | is held, struck or touched | 5 | 0 |
| what it did, or does, is a wrong | gives up a thing or a place | 10 | 0 |
| what it did, or does, is a wrong | owes, or bears the loss | 6 | 0 |
| what it did, or does, is a wrong | is held, struck or touched | 8 | 0 |
| it is still at it | is held, struck or touched | 11 | 0 |
| it saw it coming, or was told | gives up a thing or a place | 9 | 0 |
| it saw it coming, or was told | owes, or bears the loss | 7 | 0 |
| it could have told, had it looked | owes, or bears the loss | 11 | 0 |
| it could have averted it | owes, or bears the loss | 6 | 0 |
| it has the thing in hand | owes, or bears the loss | 3 | 0 |
| it had the thing first | gives up a thing or a place | 0 | 4 |
| it is there, or has it, by a leave that still runs | gives up a thing or a place | 0 | 6 |
| the time it was given is over | gives up a thing or a place | 8 | 0 |
| it let go, by its own word or hand | gives up a thing or a place | 15 | 0 |
| it agreed | gives up a thing or a place | 7 | 0 |
| it agreed | is bound, or has no say | 3 | 0 |
| it refuses | gives up a thing or a place | 0 | 3 |
| it refuses | is held, struck or touched | 1 | 2 |
| it let others see or told them so | gives up a thing or a place | 3 | 0 |
| it let others see or told them so | is bound, or has no say | 3 | 0 |
| it would lose its life or its voice | gives up a thing or a place | 0 | 15 |
| it can surely spare it | gives up a thing or a place | 3 | 0 |
| something milder does as well | gives up a thing or a place | 0 | 5 |
| something milder does as well | is held, struck or touched | 0 | 11 |
| that on which it turns is sure | gives up a thing or a place | 3 | 0 |
| that on which it turns is sure | owes, or bears the loss | 2 | 2 |
| that on which it turns is sure | is held, struck or touched | 8 | 1 |
| that on which it turns is sure | is bound, or has no say | 5 | 0 |
| others can tell what tells for it | is held, struck or touched | 0 | 10 |
| somebody else answers for it, or caused it | gives up a thing or a place | 3 | 2 |
| somebody else answers for it, or caused it | owes, or bears the loss | 0 | 5 |
| whoever answers for it first still can | owes, or bears the loss | 0 | 3 |
| the other had the thing first | gives up a thing or a place | 6 | 0 |
| the other loses its life or its voice otherwise | gives up a thing or a place | 25 | 0 |
| the other loses its life or its voice otherwise | is held, struck or touched | 12 | 0 |
| the other's own chosen act left it so | gives up a thing or a place | 0 | 8 |
| the other agreed | gives up a thing or a place | 0 | 5 |
| the other agreed | is held, struck or touched | 0 | 3 |
| the other knew of it | owes, or bears the loss | 0 | 5 |

## <a id="one-rule"></a>One rule, several decisions

60 of the decisions are cases of 19 rules. *Each case was decided by itself, often a hundred results apart,* against another rival or for another setting, and its rule came out the same. So whoever wants to reverse one has to reverse the rule, or to say what sets its case apart (#551).

| The rule | argued in | decided again in | premises that all of them name |
|---|---|---|---|
| What one rightly began is one's own until one lets it go, by one's own word or hand. (What one owes, or brought on, is asked elsewhere.) The others each try an exception: a use that seems over, silence, want, another place, a way that seems unused, want of one's own making, a small loss, others that need it more. | #392 | #195, #222, #237, #263, #340, #453, #470, #492, #438, #346 (6) | – |
| For another's life one gives up what is one's own if one's own act left the other without, and not otherwise: nobody has to provide. | #154 | #402, #378, #456 | R21 |
| For good a guardian loses its drone only if it saw what came of its neglect and goes on. Whoever was told that it never looks has seen it. | #432 | #443 | R25, R31 |
| What has an owner others use by its leave, and not otherwise, whether or not it is in use. | #387 | #436, #442, #466, #469, #474 | – |
| What one grows or builds on one's own gives way where it stops a use of another's that was first, unless something milder does. | #512 | #513 | R17, R19, R25, R27 |
| One owes for what one's own act had a part in: all of it, once, however many had one, and nothing of what one had none in. | #447 | #514, #414, #422 | R31 |
| For what another does with it one answers if one saw it coming and helped it on. | #370 (3) | #180, #423 | R21, R25 |
| One owes for what one's act brings that one could have told of, also if one didn't look, and also if one was robbed in between of what would have done it anyway. | #290 | #420, #430 | R25, R31 |
| What is owed for a loss goes on till the loss would surely have come anyway. | #399 | #405 (2) | R7″, R21, R25, R31 |
| What one's act does to another counts only if it stops a use that the other had. | #300 | #426 | R19, R24 |
| A warning frees of what the other could tell from it, and of no more. | #429 | #424 | R25, R31 |
| A wrong falls on its doer, with all that it surely cost, announced or not, and on nobody else. | #295 | #439, #499 (2) | – |
| Whoever could tell of something and hands it on in silence answers for it until somebody takes it on rightly and knows, and could stand for it as far as others could tell. | #421 | #428 | R21, R25, R31 |
| Nobody owes for what it couldn't avert. | #308 | #434 | R31 |
| Whoever has surely struck may be held until it is shown that it needn't be. | #149 | #346 (3) | R25 |
| Only one that is itself about to end a life or a voice may be killed, whether or not it means it, and only if nothing less stops it. (A bystander that would surely die anyway is #174.) | #162 | #163, #480 | R17, R19, R21, R33 |
| Whoever attacked stays held as long as nothing milder does and others can't tell that it is over. | #203 | #198 | R15, R17, R19, R25 |
| What somebody said, allowed or knew counts as far as others could tell it. | #365 | #358 (5), #412 | R21, R25, R31 |
| A guardian may choose for its drone whatever nothing else surely beats. | #187 | #437 | R8, R9, R25 |

*Where the last column is empty,* no premise tells against all the exceptions, but each is met by one or another. So whoever refuses a premise brings back some of them, and not all.

Some decisions turn on the same facts and are no case of the same rule:

| Only alike | since |
|---|---|
| #467 | that one has the home in hand counts there as having begun; in #349 what is in hand is what was given already |
| #371 (3) | it says in whose place a creditor may ask; #408 says when what was lent goes back |
| #493 | of a thing it rests on having begun; of a body (#284) it follows from being heard |
| #476 | what was shown there is an offer, which binds as long as it stands; in #433 it is whether a thing passed |
| #223 | what has to be sure there is whose it is; in #475, whether its owner can still have it |
| #372 | it is about who has to show something; #173 is about whom one left helpless |
| #133 | the loss is its own there, and so it bears what it could have averted |
| #252 | it says what rivals over a norm are to be told; #217 says that one isn't bound by refusing |
| #441 | what has to be sure there is that somebody can't argue; in #187, that a choice does harm |

## Every decision and its rivals

| Decision | What it asks | The rival | says otherwise in |
|---|---|---|---|
| #31 | What it proposed took over whoever accepted it. May it be held for that? | to propose is speech | 1 of 8 |
| #31 | What it proposed took over whoever accepted it. May it be held for that? | for anything that it kept to itself | 1 of 8 |
| #128 | May it still be held after its attack on a life? | nobody is held once the act is over | 1 of 8 |
| #128 | May it still be held after its attack on a life? | until it is pardoned, shown harmless or not | 1 of 8 |
| #131 | Is only a killer held, or whoever attacked a life? | only one that killed | 2 of 4 |
| #133 | Does a victim bear what it could have averted at less cost? | never | 2 of 4 |
| #133 | Does a victim bear what it could have averted at less cost? | only what it saw | 1 of 4 |
| #135 | Does a held attacker stay held, though its victim would let it go? | its victim's word is enough | 1 of 4 |
| #146 | May an armed stranger be struck? | whoever is armed | 7 of 16 |
| #146 | May an armed stranger be struck? | never | 1 of 16 |
| #147 | May it be silenced for what it proposes? | whatever its hearer finds undermining | 1 of 4 |
| #149 | Is whoever struck for good held, if it may have been a mistake? | only if it surely meant it | 1 of 4 |
| #149 | Is whoever struck for good held, if it may have been a mistake? | in any case | 1 of 4 |
| #150 | May it be struck without being asked, where asking costs a life? | never unasked | 1 of 8 |
| #150 | May it be struck without being asked, where asking costs a life? | whoever is armed | 3 of 8 |
| #151 | It takes the last there is. Must it leave it for one that is in need? | if it can spare it | 2 of 16 |
| #151 | It takes the last there is. Must it leave it for one that is in need? | in any case | 2 of 16 |
| #154 | Must it keep a room open for one that has none? | whoever can spare one | 2 of 8 |
| #154 | Must it keep a room open for one that has none? | everybody | 2 of 8 |
| #155 | Does it owe for a harm that it could have averted? | whoever could have averted it | 2 of 8 |
| #155 | Does it owe for a harm that it could have averted? | for a life only | 2 of 8 |
| #157 | May it be put off another's ship? | whenever its leave is over | 8 of 32 |
| #157 | May it be put off another's ship? | never where it can't live | 6 of 32 |
| #160 | May a victim use some force on it? | nobody uses force | 1 of 8 |
| #160 | May a victim use some force on it? | also when the wrong is over | 3 of 8 |
| #162 | May it be killed in defence? | for any wrong that nothing less stops | 1 of 8 |
| #162 | May it be killed in defence? | never | 1 of 8 |
| #163 | May a danger be killed that does nothing itself? | if a life hangs on it | 1 of 8 |
| #166 | May it be killed for seizing a body? | only if it surely kills | 2 of 8 |
| #167 | May force take from it what can't be made good? | whatever stops it | 1 of 8 |
| #167 | May force take from it what can't be made good? | never | 1 of 8 |
| #169 | May an attacker be held? | until it is pardoned | 3 of 8 |
| #169 | May an attacker be held? | only while it is seen to attack | 1 of 8 |
| #170 | Does its refusal to show something count against it? | always | 1 of 4 |
| #170 | Does its refusal to show something count against it? | never | 1 of 4 |
| #171 | May a stronger means be used on it, where a milder one might do? | never where a milder one might do | 1 of 4 |
| #173 | Does it answer for one that it left tied up? | not once it has gone away | 1 of 4 |
| #174 | May a bystander be hit in defence? | if a life hangs on it | 1 of 4 |
| #174 | May a bystander be hit in defence? | never | 1 of 4 |
| #176 | Is what was handed to it under a threat not its own? | after any threat, also one to do what it may do | 1 of 4 |
| #179 | Does a doubt fall on it? | only what is sure counts | 1 of 4 |
| #180 | Does it owe for what it had another do? | only the hand that did it | 1 of 8 |
| #181 | May one that can't be asked be touched for its own sake? | only if it agreed | 1 of 8 |
| #181 | May one that can't be asked be touched for its own sake? | unless it said no | 3 of 8 |
| #182 | May its danger be stopped, that has hurt nobody yet? | only when it is sure | 1 of 16 |
| #182 | May its danger be stopped, that has hurt nobody yet? | on any doubt | 6 of 16 |
| #184 | Must it give up a danger that the other keeps too? | whatever the other keeps | 1 of 2 |
| #185 | May it be touched for being the danger, on a doubt that nobody made? | on any doubt | 1 of 4 |
| #186 | May it be helped against a "no" that may not be its word? | any no is a bar | 1 of 8 |
| #186 | May it be helped against a "no" that may not be its word? | whenever the danger is sure | 1 of 8 |
| #187 | May a guardian's choice be set aside? | on a doubt too | 2 of 4 |
| #187 | May a guardian's choice be set aside? | whatever lasts | 2 of 4 |
| #188 (harm) | Does a guardian owe for what its drone does? | only for its own fault | 1 of 4 |
| #188 (kill) | May a drone be killed? | if a life hangs on it | 1 of 4 |
| #188 (kill) | May a drone be killed? | as a thing | 2 of 4 |
| #190 | May a drone be taken out of its hands on a doubt? | only when it is sure | 1 of 4 |
| #195 | Is its use over? | once it is idle | 1 of 4 |
| #197 | Pay or be seized? | if the other is in want | 3 of 8 |
| #198 | Is it still held? | not if it did all it could | 1 of 8 |
| #203 | Is it still held after quiet days? | not once it has been quiet | 1 of 8 |
| #208 | Does it owe a voice to one that has none? | whoever could give one | 2 of 8 |
| #208 | Does it owe a voice to one that has none? | nobody | 2 of 8 |
| #217 | Is it bound to a state? | though it refuses | 1 of 2 |
| #222 | Does its title pass by silence? | unless it objects | 1 of 4 |
| #223 | May a group have back what it holds, when nobody knows the owner? | whoever may be the owner | 1 of 2 |
| #223 | May a group have back what it holds, when nobody knows the owner? | nobody | 1 of 2 |
| #237 | Must it let one that starves have what it can spare? | if it can spare it | 1 of 8 |
| #237 | Must it let one that starves have what it can spare? | in any case | 2 of 8 |
| #244 | May it be stopped, since its norm may be wrong? | on a doubt about the norm | 2 of 4 |
| #249 | Another wants the same thing. May it be met by force over that? | whoever is the stronger | 1 of 4 |
| #249 | Another wants the same thing. May it be met by force over that? | nobody may use force | 1 of 4 |
| #251 | Is it spared, since stopping it takes many attackers' lives? | numbers count | 1 of 8 |
| #252 | May a norm that isn't settled be forced on it? | yes, one has to hold | 1 of 2 |
| #253 | May it be stopped for what its act would lead to? | if it is only likely | 1 of 8 |
| #253 | May it be stopped for what its act would lead to? | not before it has happened | 1 of 8 |
| #263 | May it be sent elsewhere to argue? | if another place does | 1 of 4 |
| #282 | It has begun to use what another had. May it be stopped before it has finished? | whatever was begun is finished | 3 of 8 |
| #282 | It has begun to use what another had. May it be stopped before it has finished? | leave holds till one has finished | 1 of 8 |
| #284 | Somebody lives inside it. Must it let its body be used for that, against its word? | if the other would die | 2 of 8 |
| #284 | Somebody lives inside it. Must it let its body be used for that, against its word? | if it had a part in that | 2 of 8 |
| #285 | It is inside another that wants to end that. May it be cut? | never, if it dies of it | 1 of 8 |
| #285 | It is inside another that wants to end that. May it be cut? | in whatever way | 2 of 8 |
| #290 | Does it owe for a harm that it didn't see coming? | only for what it saw | 1 of 6 |
| #290 | Does it owe for a harm that it didn't see coming? | for all that came of it | 1 of 6 |
| #295 | Does it bear another's wrong? | whoever is nearest | 1 of 4 |
| #297 | Does it owe for smoke that many made? | each of them | 1 of 4 |
| #297 | Does it owe for smoke that many made? | nobody, as no one act did it | 1 of 4 |
| #300 | Does any effect on another count? | every effect | 1 of 4 |
| #300 | Does any effect on another count? | only a large one | 1 of 4 |
| #308 | Does one born in another's room owe for its stay? | whoever is there | 2 of 4 |
| #311 | Is it held to orders that its maker locked against question? | it says yes to them | 2 of 8 |
| #311 | Is it held to orders that its maker locked against question? | whoever made it may bind it | 4 of 8 |
| #314 | Is a thing open that it has only spoken of? | a word is enough to keep it | 1 of 4 |
| #326 | Does its debt take its last? | to the last, for any debt | 3 of 8 |
| #326 | Does its debt take its last? | never the last | 1 of 8 |
| #340 | Does its way end? | when it hasn't been walked | 2 of 8 |
| #340 | Does its way end? | when there is another way | 2 of 8 |
| #341 | May it be put out to die? | whenever its leave is over | 3 of 8 |
| #341 | May it be put out to die? | never | 1 of 8 |
| #498 | Each of two chose a part in it that one home is left for both. Does it go, that did the other a wrong? | whoever meant a wrong goes | 1 of 8 |
| #498 | Each of two chose a part in it that one home is left for both. Does it go, that did the other a wrong? | the wrong is asked first | 2 of 8 |
| #500 | Several burnt one home each of the same robot. Does it go, that burnt one before the last? | any of them may be asked | 1 of 8 |
| #502 (3) | It burnt one before the last, and saw that the other would burn that. Does it go? | whoever took the last step goes | 1 of 16 |
| #502 (4) | It bought the wrongdoer's home before the wrong, and saw what was coming. Does it go? | whoever bought before keeps it | 1 of 8 |
| #507 (1) | It set something off. May what stops that be taken from it? | nobody is touched any more once the act is done | 3 of 16 |
| #507 (1) | It set something off. May what stops that be taken from it? | from whoever has it | 3 of 16 |
| #507 (1) | It set something off. May what stops that be taken from it? | whatever it costs, and on a doubt as well | 1 of 16 |
| #507 (2) | It set something off that still runs, and alone can say how to stop it. Is it pressed to? | nobody is made to do anything | 1 of 8 |
| #507 (2) | It set something off that still runs, and alone can say how to stop it. Is it pressed to? | whoever surely knows | 1 of 8 |
| #507 (2) | It set something off that still runs, and alone can say how to stop it. Is it pressed to? | on a doubt as well | 1 of 8 |
| #508 | Its thing and the other's can't be parted any more. Does it leave the use of the whole to the other? | nobody does, they take turns | 1 of 4 |
| #508 | Its thing and the other's can't be parted any more. Does it leave the use of the whole to the other? | whoever joined them, though they can be parted | 1 of 4 |
| #510 | It stole from somebody else. Does it owe a stranger for what that one put up against it? | only whom it robbed | 1 of 8 |
| #510 | It stole from somebody else. Does it owe a stranger for what that one put up against it? | whether or not the stranger spent anything | 1 of 8 |
| #511 | It sells the whole, with the other's part in it that can't come out. Does it owe a share of the price? | always | 1 of 4 |
| #511 | It sells the whole, with the other's part in it that can't come out. Does it owe a share of the price? | only if it agreed to | 1 of 4 |
| #512 | Its tree has grown into where the other works. May the other cut it there? | whoever has the ground has all above it | 1 of 4 |
| #512 | Its tree has grown into where the other works. May the other cut it there? | nobody did it, so nobody may | 1 of 4 |
| #513 | Its new house would shut off light that the other uses. May it be kept from building it there? | one builds on one's own what one likes | 1 of 4 |
| #513 | Its new house would shut off light that the other uses. May it be kept from building it there? | whoever loses light may object | 1 of 4 |
| #514 | Several thieves made one lock necessary. Does it owe the whole of it? | not where the others would have been enough | 1 of 4 |
| #514 | Several thieves made one lock necessary. Does it owe the whole of it? | whichever thief is caught | 2 of 4 |
| #499 (1) | Does it give up its last home for one that it destroyed with the other's leave? | whoever did it | 1 of 8 |
| #499 (2) | Does a thief owe that had said that it would come? | to be told is to bear the risk | 1 of 4 |
| #499 (3) | It sold the only home it has. Does it go? | a deal is a deal | 1 of 8 |
| #499 (3) | It sold the only home it has. Does it go? | never, where it would die | 1 of 8 |
| #346 (3) | May a helper hold one of two that fight, when it can't tell who began? | it stands by | 1 of 4 |
| #346 (6) | May its food be eaten that it surely can't have any more? | if it surely can't | 2 of 8 |
| #346 (6) | May its food be eaten that it surely can't have any more? | whoever is in want | 2 of 8 |
| #348 | Does a claim follow what a debtor gave away? | whether or not the debtor can pay | 5 of 16 |
| #348 | Does a claim follow what a debtor gave away? | it follows any gift | 11 of 16 |
| #348 | Does a claim follow what a debtor gave away? | none | 5 of 16 |
| #349 | May what keeps it alive be stopped? | not by hand nor by machine | 1 of 2 |
| #349 | May what keeps it alive be stopped? | all may be taken | 1 of 2 |
| #351 | Does its no give way to whoever has the drone in hand? | whoever has it decides all | 3 of 4 |
| #351 | Does its no give way to whoever has the drone in hand? | nobody decides | 1 of 4 |
| #352 (1) | Is a debtor's gift taken from it, though it lives in it? | whether or not the debtor can pay | 5 of 16 |
| #352 (1) | Is a debtor's gift taken from it, though it lives in it? | at once | 11 of 16 |
| #353 (2) | Does a gift that came back to it still answer for the debt? | it is its own again | 2 of 2 |
| #353 (2) | Does a gift that came back to it still answer for the debt? | unless it bought it back | 1 of 2 |
| #355 | Is a surgeon made to finish? | whoever began | 2 of 8 |
| #355 | Is a surgeon made to finish? | whoever agreed to | 4 of 8 |
| #356 | Is its machine's slip binding? | only what it meant | 2 of 4 |
| #358 (5) | Is it bound by an agent that went too far? | only as far as it told the agent | 2 of 4 |
| #360 | Does a friend that lives in the gift owe for the wait? | from when it could tell | 5 of 16 |
| #360 | Does a friend that lives in the gift owe for the wait? | not while the debtor is asked | 3 of 16 |
| #363 (4) | Must whoever put a patient to sleep see that it wakes? | it is the patient's risk | 1 of 4 |
| #365 | Is it held to what wasn't said? | only words count | 2 of 4 |
| #365 | Is it held to what wasn't said? | what it meant counts | 2 of 4 |
| #367 | Does it give back what it got, when what it was for didn't come? | it passed by the handing over | 3 of 8 |
| #368 | Does "it is yours at once" pass over a lie? | it passes over both | 1 of 4 |
| #370 (2) | Does a victim bear what it could have averted before the wrong? | of any loss | 1 of 4 |
| #370 (3) | Does it answer for another's wrong? | whatever it could have thought of | 3 of 6 |
| #371 (2) | Does a buyer that didn't pay give up the home, that has no other? | only one that could have paid | 1 of 8 |
| #371 (2) | Does a buyer that didn't pay give up the home, that has no other? | like one in good faith | 2 of 8 |
| #371 (3) | Does a creditor have from it what its debtor could have back? | only what the debtor has | 1 of 4 |
| #372 | Does whoever struck owe, if nobody saw how it began? | whoever asks has to show it | 1 of 4 |
| #375 (1) | Does it answer for what was handed to it unasked? | whatever is handed over passes | 1 of 2 |
| #377 (1) | Does a killer go without its partner's share? | it has the whole, like any partner that is left | 1 of 2 |
| #377 (2) | Is whoever killed kept from what is left? | whoever ended somebody | 1 of 4 |
| #377 (3) | Must it keep a thing since another's claim shows in it? | for any open claim | 1 of 4 |
| #378 | May its goods be used at once to turn a harm away? | it pays afterwards | 1 of 4 |
| #379 | May what it bought be had back for a neglect of the seller's? | the claim goes along with the thing | 1 of 4 |
| #379 | May what it bought be had back for a neglect of the seller's? | whoever paid keeps it | 1 of 4 |
| #381 | Is its thing the buyer's, while a thief has it? | not till it is handed over | 1 of 4 |
| #382 | Does an older claim wait for one in danger? | never | 1 of 4 |
| #382 | Does an older claim wait for one in danger? | always | 1 of 4 |
| #383 | Does it lose what a later buyer paid for? | never | 1 of 4 |
| #383 | Does it lose what a later buyer paid for? | whoever paid keeps it | 1 of 4 |
| #387 | Must it bear a change to its thing? | if uses of the kind went on across it, unless it told others so | 1 of 8 |
| #392 | Does being put out end its use? | whoever is out has no use there | 1 of 4 |
| #399 | Does a killer owe the care of its victim? | nothing, as nobody is left | 1 of 4 |
| #402 | Must it provide a way to be heard? | whoever can | 1 of 4 |
| #405 (2) | Does the care go on, when something only may have ended it? | it ends there | 1 of 4 |
| #406 (4) | One of two goes without for good, and neither did wrong. Is it the one that isn't the owner? | the thing is its owner's | 11 of 32 |
| #406 (4) | One of two goes without for good, and neither did wrong. Is it the one that isn't the owner? | whoever is in stays | 5 of 32 |
| #407 | Does a borrowed voice go back? | only if it could have given it back in time | 4 of 64 |
| #407 | Does a borrowed voice go back? | when its time is up | 12 of 64 |
| #407 | Does a borrowed voice go back? | never | 20 of 64 |
| #408 | Does it go back when both could have it by turns? | when its time is up | 1 of 6 |
| #408 | Does it go back when both could have it by turns? | by turns, though its owner doesn't want it | 1 of 6 |
| #410 | Is a guest put out for its host's life? | only one that could have gone in time | 4 of 128 |
| #410 | Is a guest put out for its host's life? | no guest is put out where it can't live | 4 of 128 |
| #410 | Is a guest put out for its host's life? | every guest | 12 of 128 |
| #411 | Does a careless guest go without for good? | whoever could have found out | 1 of 24 |
| #411 | Does a careless guest go without for good? | only one that saw it, also when its time is up | 2 of 24 |
| #412 | Is it taken to have known? | only what it took in | 3 of 6 |
| #412 | Is it taken to have known? | whatever it could have found out | 3 of 6 |
| #413 | Does a guest owe for its host's death? | every guest | 3 of 8 |
| #413 | Does a guest owe for its host's death? | none | 1 of 8 |
| #414 | Does a later guardian owe for what a drone did before? | whoever is its guardian when somebody asks | 1 of 4 |
| #415 | Does a keeper owe one that came to the danger? | each table by itself | 5 of 12 |
| #416 | May it be held off a third's bread? | only for the other's life | 1 of 4 |
| #417 | Does a debtor's friend owe? | whenever it could tell | 3 of 8 |
| #418 | Does it owe a drone that it had to stop? | nobody does | 1 of 4 |
| #419 | Does whoever hands on a danger owe? | only who keeps it now | 7 of 16 |
| #420 | Does whoever was robbed of a dangerous thing owe? | never | 2 of 6 |
| #420 | Does whoever was robbed of a dangerous thing owe? | whoever saw it coming | 2 of 6 |
| #421 | Does whoever had a danger on its way owe? | whoever knows of it may take it, also if it has nothing | 2 of 16 |
| #421 | Does whoever had a danger on its way owe? | only the last hands | 8 of 16 |
| #421 | Does whoever had a danger on its way owe? | nobody is ever let off | 2 of 16 |
| #422 | Does a guardian owe that was robbed of its drone? | in any case | 2 of 4 |
| #422 | Does a guardian owe that was robbed of its drone? | if it left the door open | 1 of 4 |
| #423 | Does it owe that gave the house on in silence? | only who has it now | 4 of 8 |
| #424 | Does it owe, having warned of another danger? | any warning is enough | 1 of 8 |
| #425 | Has it had its turn? | whoever has waited longest is next | 1 of 8 |
| #426 | Does an owner owe one that finds every place taken? | each owner does | 1 of 8 |
| #427 | Does a guardian owe while others hold its drone on a doubt? | in any case | 1 of 8 |
| #428 | Does it answer for a helpless one that it handed on? | whoever knows of it may take it, also if it has nothing | 2 of 16 |
| #428 | Does it answer for a helpless one that it handed on? | only who has it now | 8 of 16 |
| #429 | Does "at your own risk" free it? | any word does | 2 of 8 |
| #430 | Does a robbed guardian owe for what its neglect would have brought anyway? | being robbed frees it | 1 of 4 |
| #431 | Does one bear its loss that knew of the danger? | knowing is enough | 1 of 8 |
| #431 | Does one bear its loss that knew of the danger? | only its word | 1 of 8 |
| #432 | Is a careless guardian kept from its drone? | wherever a breach is sure | 3 of 6 |
| #432 | Is a careless guardian kept from its drone? | only if it saw it from the start | 1 of 6 |
| #433 | Did its thing pass, when that is unclear? | what it meant decides | 4 of 8 |
| #433 | Did its thing pass, when that is unclear? | unless it made clear that it didn't | 4 of 8 |
| #434 | Does a robbed guardian owe a word? | until somebody has the drone rightly | 1 of 2 |
| #434 | Does a robbed guardian owe a word? | nothing more | 1 of 2 |
| #435 | Does one that looks like nobody before count as a thing? | unless its like has argued | 2 of 4 |
| #436 | Is its idle house open to one without a home? | to one that can give it back | 1 of 8 |
| #436 | Is its idle house open to one without a home? | to whoever comes | 2 of 8 |
| #437 | Is a guardian overruled in the table on conduct? | on a doubt, for all that lasts | 1 of 4 |
| #438 | Is open what it surely won't use? | if it surely makes no use of it | 2 of 16 |
| #438 | Is open what it surely won't use? | to whoever is in want | 1 of 16 |
| #439 | Does a thief owe what finding the thing cost? | only once it refused | 1 of 4 |
| #440 | Does whoever comes to a danger bear what it could have asked? | only what it saw | 2 of 6 |
| #440 | Does whoever comes to a danger bear what it could have asked? | whatever it could tell | 2 of 6 |
| #441 | Is it shown that one can't argue? | if it has no feature of its own | 2 of 8 |
| #441 | Is it shown that one can't argue? | unless its like has argued | 4 of 8 |
| #442 | Is its idle house open to one that gave up its own home? | to one that can give it back | 2 of 16 |
| #442 | Is its idle house open to one that gave up its own home? | not to one that did it for this | 2 of 16 |
| #443 | Does a guardian keep its drone that was told that it never looks? | if it heeds each single word | 1 of 4 |
| #444 | Does a trial on another count for it? | unless a difference was shown to matter | 1 of 4 |
| #445 | Does a keeper owe that thought they knew? | only if it meant to keep it back | 1 of 6 |
| #446 | Does a thief owe a search that cost more than the thing? | nothing | 1 of 4 |
| #446 | Does a thief owe a search that cost more than the thing? | whatever it cost | 1 of 4 |
| #447 | Does each of several thieves owe the whole? | only what the others don't | 1 of 4 |
| #453 | Must it give what it can spare to one in want? | whoever is in want | 2 of 16 |
| #453 | Must it give what it can spare to one in want? | unless of its own making | 1 of 16 |
| #455 | Does a buyer in good faith go, whose home was stolen from another? | whoever gave up its own stays | 3 of 16 |
| #455 | Does a buyer in good faith go, whose home was stolen from another? | it stays where it would die | 2 of 16 |
| #456 | Does it give up its last home to one whose home it destroyed? | it keeps the place it lives in | 1 of 8 |
| #458 | Is it kept out, having let its own home fall down? | only for a deed | 1 of 12 |
| #458 | Is it kept out, having let its own home fall down? | for carelessness too | 1 of 12 |
| #459 | Does a buyer give up what a wrongdoer sold after the wrong? | if it could tell | 2 of 4 |
| #459 | Does a buyer give up what a wrongdoer sold after the wrong? | never | 2 of 4 |
| #460 | Which of two guardians has no say for now? | whoever hasn't got it | 1 of 4 |
| #461 | The same by an honest mistake: does it give up its last home? | only one that saw it | 1 of 16 |
| #461 | The same by an honest mistake: does it give up its last home? | whatever its leave | 1 of 16 |
| #462 | One place is left for two that would both die. Is it the one to go? | leave comes first | 3 of 8 |
| #463 | Does a buyer go that would die without what the wrongdoer sold it? | whoever has begun stays | 1 of 16 |
| #464 | Is it asked for its last home, for what several did together? | only its share | 4 of 16 |
| #464 | Is it asked for its last home, for what several did together? | only one that meant it | 2 of 16 |
| #466 | Must it let one into a room that it doesn't use? | whatever it says | 2 of 8 |
| #466 | Must it let one into a room that it doesn't use? | if the other is in want | 1 of 8 |
| #467 | Two victims, one home: does it go? | whoever was favoured gives way | 1 of 4 |
| #469 | Must it let one in that couldn't go again, though it may need the room? | if that one can go again, or it surely needs it no more | 6 of 32 |
| #469 | Must it let one in that couldn't go again, though it may need the room? | if it had no part in its want | 7 of 32 |
| #470 | Must it bear a small loss, so that another lives? | whatever can be made good | 1 of 8 |
| #470 | Must it bear a small loss, so that another lives? | any that is less | 2 of 8 |
| #473 | It came in by a wrong, and the owner ended its own other home. Does it go? | the wrong is asked first | 2 of 8 |
| #474 | Must it let one in that was only promised a seat? | if it was given one | 2 of 16 |
| #474 | Must it let one in that was only promised a seat? | a promise is enough | 3 of 16 |
| #475 | Is its room open, since it has long been gone? | so many years are enough | 2 of 8 |
| #475 | Is its room open, since it has long been gone? | or its silence | 2 of 8 |
| #476 | Must it sell to whoever comes? | to one in want | 1 of 4 |
| #476 | Must it sell to whoever comes? | never | 2 of 4 |
| #477 | May it be met as a threat, that says it will pay for the next wrong? | only while it is at it | 1 of 4 |
| #478 | Does one owe that was threatened into a wrong? | it is excused | 2 of 8 |
| #479 | Does a borrower give the thing back before the day? | whenever its owner asks | 1 of 4 |
| #480 | May one be killed that kills by an honest mistake? | only one that means it | 1 of 16 |
| #481 | May the like be done to one that says "whoever pays may"? | never | 2 of 4 |
| #481 | May the like be done to one that says "whoever pays may"? | after any wrong | 1 of 4 |
| #483 | Does one twin give way? | to the one that could live | 4 of 8 |
| #483 | Does one twin give way? | never without its word | 2 of 8 |
| #484 | Is its one spare thing used for its debt? | whatever it owes | 1 of 8 |
| #570 | It was given something before its giver did a wrong. Does the claim for that reach it? | only what was given afterwards | 1 of 16 |
| #570 | It was given something before its giver did a wrong. Does the claim for that reach it? | any gift | 1 of 16 |
| #567 | It lives in a debtor's gift, and gave its own home away. May the creditor have that one? | only what the debtor gave away | 1 of 4 |
| #567 | It lives in a debtor's gift, and gave its own home away. May the creditor have that one? | told of the claim or not | 1 of 4 |
| #489 | Did it let go by walking off? | whoever walks off | 1 of 8 |
| #492 | Must it give what it can spare, as the other surely loses more? | if nobody else might need it | 1 of 16 |
| #492 | Must it give what it can spare, as the other surely loses more? | to the one that asks | 2 of 16 |
| #493 | May its thing be taken without its consent? | if the other loses more | 1 of 8 |
| #494 | Is it still held, though it put a weapon down? | not if it did put it down | 1 of 4 |
| #495 | May its use be ended though it refuses? | never | 1 of 4 |
