# Questions for a new case, in order

*The author asked* for a list of priorities that helps with decisions still to come. Here it is, as nine questions. (*There were ten until #563:* "does it cost it nothing, or can it have the thing back?" opened what an owner doesn't use.) They are in `rust/justify/src/second/priorities.rs`, and are put to every scenario of every decision that we have (#504). The numbers are the program's, and a test fails if they differ.

**How to use it.** Say whom the case may go against: whoever would have to give something up, pay, be held, be bound or be made to act. Call that one *it*. Ask from the top. *The first question that has an answer settles the case.* If none has, the case is new: look for the decisions that are most like it, and see [exceptions.md](exceptions.md) before you make one.

**What this isn't.** The questions were drawn from the decisions, so that they agree with most of them is no evidence for either. *An order of questions isn't a ranking of what matters more.* Each can be asked only when those before it are answered. The grounds are in the last column.

| | Question | answers first in | otherwise than decided | If so | From |
|---|---|---|---|---|---|
| 1 | Would it be made to act? | 8 | 0 | nobody is made to serve | #355, #361 |
| 2 | Would it lose its life or its voice, and the other wouldn't? | 118 | 1 | then it stays | #341 |
| 3 | Did it let go of it, or agree? | 125 | 2 | then it is bound by that | R5, #195 |
| 4 | Did the other bring it on itself: agree, know, or choose the last step? | 194 | 39 | then the other bears it | #498, #431, #440 |
| 5 | Does something milder do, or is it shown to be over? | 83 | 2 | then no more than that, or nothing | #557, #160, #339 |
| 6 | Is there somebody who answers for it first, and can? | 71 | 8 | then that one is asked | #370, #500; #502, #524 |
| 7 | Did it have every part in it that is asked about? | 126 | 5 | then it goes against it | #155, R31 |
| 8 | Did it have none? | 78 | 0 | then it doesn't | R31 |
| 9 | Is that on which it turns in doubt, by nobody's wrong? | 36 | 1 | then it is left alone | #156, R25 |

They speak in 839 of 1558 scenarios. In the others the case turns on something finer, and the decisions are 442 for it and 277 against it.

## Does the order matter?

Two questions may both have an answer, and not the same one. How often do our decisions go with the one that comes first?

| | with the first | with the later |
|---|---|---|
| 1 before 3 | 4 | 0 |
| 1 before 7 | 2 | 0 |
| 2 before 3 | 1 | 0 |
| 2 before 7 | 4 | 0 |
| 3 before 4 | 17 | 2 |
| 3 before 6 | 9 | 0 |
| 3 before 9 | 12 | 0 |
| 4 before 7 | 13 | 0 |
| 5 before 7 | 8 | 0 |
| 6 before 7 | 0 | 3 |

**In every such case but two the earlier one wins.** The two are #311: a robot says yes to its maker's orders, since its maker locked that in. So question 3 is to be read as: did it let go, or agree, *by a word of its own?* In particular:

- *Its life goes before its word* (2 before 3): whoever sold its only home isn't put out to die for that.
- *Its word goes before the other's part, before who answers first, and before doubt* (3 before 4, 6 and 9).
- *What the other chose, and what is milder, go before its own part* (4 and 5 before 7). That is the order of #498.

*How much that shows:* the order was set with the decisions in view, like the wording. So it is no surprise that one was found that fits. What it does show is that one exists: with a yes that isn't one's own left out, no two questions pull now one way and now the other.

## Where a decision says otherwise

| Decision | Question | scenarios | Why |
|---|---|---|---|
| #135 | 4 | 1 | holding ends only if it is shown to be over *and* its victim lets it go, since others may be in danger |
| #135 | 5 | 1 | holding ends only if it is shown to be over *and* its victim lets it go, since others may be in danger |
| #146 | 7 | 3 | whoever only has a weapon, and hasn't been asked or hasn't said no, has begun nothing |
| #157 | 4 | 4 | whoever has somewhere to go loses nothing for good, so what the other brought on doesn't matter, and the room goes back |
| #166 | 9 | 1 | its own wrong made the doubt, and the row doesn't say so |
| #186 | 5 | 1 | what is shown there is that the *no* is its own word, and not that a danger is over |
| #284 | 7 | 1 | it had a part in the other's being there, and a body answers for nothing (#145) |
| #285 | 2 | 1 | it would die of it, and it is in the body of one that says no (#284) |
| #311 | 3 | 2 | it says yes since its maker locked that in, so the yes isn't its own |
| #360 | 6 | 1 | the debtor answers first there, and the row asks it beside whether it can |
| #406 (4) | 4 | 10 | the same, of whoever can do without the thing; and where both had a part in it, neither counts (#547) |
| #407 | 4 | 8 | the same: whoever can wait gives the part back (#408) |
| #410 | 4 | 16 | the same, of a guest that can live elsewhere |
| #421 | 6 | 2 | somebody can pay there, and none has taken the danger on |
| #428 | 6 | 2 | the same, of one that is helpless |
| #467 | 6 | 1 | the wrongdoer favoured one of two victims, and answers for nothing by that |
| #481 | 7 | 1 | the wrong is over, so what it did is no part in what is asked |
| #570 | 6 | 2 | what was given by one that had the wrong in view goes back, though whoever has it did nothing |

*None of the nine decisions is wrong for that.* In four the row's few words leave out what the question asks (#146, #166, #186, #481), and in two the word stands for something else (#311, #467). In two somebody's body is at stake, which goes before the questions (#284, #285). #135 has two grounds for one hold. **Two more showed a gap in question 7** (#348, #352): the one that answers first may have nothing to give. The search over three facts came to the same (#502). Since #524 the program asks that too, and the two are gone from the list. *Four more came with #550* (#157, #406, #407, #410): question five doesn't ask whether anything is lost for good, and where nothing is, it doesn't matter who brought it on.

## Cases put to them since

*They were made for this:* so here are the cases, none of which any result had, and what the questions said before anything was decided.

- **A device that only its maker can stop** (#507). Is it hurt until it tells? The first question said no in every scenario, and since #615 it isn't asked there: whoever turns off its own device lets go, and isn't made to work. Is the code taken from it? They answer in seven scenarios of sixteen, all of them no, and are silent on the one that matters, where it did the wrong and the other would die. There the premises say yes.
- **Goods poured together** (#508). They answer in one scenario of four: whoever joined what can't be parted gives way (question seven). That neither gives way if neither did it, and that what can be parted is parted, they leave open.
- **A thief that robs somebody else each time** (#510). They answer in four scenarios of eight, where nobody did a wrong (question eight). Where there was one they are silent, also where a stranger had to spend something because of it.
- **The whole is sold, with another's part in it** (#511). They answer in three of four, and as the premises do: whoever agreed to share owes (question three), and whoever put its part there itself is paid nothing (question four).
- **A tree that has grown over the fence** (#512). They are silent in all four.
- *Four more were thought of, and had an answer already:* a beast that bites (#188), a false tale that drives others away (#180), somebody whose illness is a danger to whoever comes near (#163, #185), and a threat to tell what is true (#176).
- **Light from the side** (#513). They are silent in all four.
- **One lock against several thieves** (#514). They answer in three of four, as the premises do, and are silent on the one that matters: where the others would have been enough.

- **One of a crowd is about to kill** (#530). *Read off afterwards, as this and the next two have no row in the program.* Question ten says that one isn't held on a doubt that it didn't make, and so do the premises. Who may be held then they leave open.
- **A robot is copied** (#531). The new one owes nothing for what the old one did (question eight). Who has the house, and what if nobody can tell the two apart, they leave open.
- **A device at the door that can't tell who comes** (#532). They say no wherever something milder would do (question five). What may be left to a device that can't look they don't ask.
- **The coat on its back** (#533). *From here on read off as well.* Question three answers it, and as the premises do: it would lose its life, and the other wouldn't. But it would say the same of the loaf in its hand, and there the premises say no.
- **A robot is copied, and the old body destroyed** (#535). They are asked of somebody whose acts are known. Whose acts they were is the question here, and they don't speak of it.
- **A mind on a shelf** (#536). They ask what goes against a robot, and here the question is whether there is one. They don't speak of it.
- **Ten times if I'm late** (#537). Question four says that whoever agreed is bound by that. *That is too much here:* a bare word passes nothing, and one has to ask whether anything was handed over.
- **You watched me build** (#538). Question eight goes against the builder, who did it all itself. The owner's silence comes in only if one asks the questions of the owner as well. *So where both did something, ask them of both.*
- **A robot is cut in two** (#540). Question eight, asked twice: both did it.
- **An animal and a link** (#542, #544). They are asked of somebody that argues or may. Here the question is whether it may, and what is added answers that.

*What it shows so far.* They say no to something at once, and seldom say yes. Where they are silent one still has to go through the premises.

## Five questions about the decision itself

These no program can ask for you. Each comes from a mistake that we made.

1. **Is it said of whoever does the same?** Swap the names. Does the verdict turn round with them (P2)?
2. **What could each have done the day before?** If one had a way that kept everybody heard, and left it, it is that one (#473, #498).
3. **Does it hold with a third robot?** (#500, #502)
4. **Has it a ground, or only a feeling?** If two answers pass, it is a convention, and is to be called one.
5. **Does it count deaths, wealth or numbers?** Then it is economics, and no ground here.
