# The decisions, and the six priorities they serve

*This page is printed by the program* (`ae records write`; `ae justify decisions` shows what it puts in), from the list in `rust/records/src/decisions.rs`. **That list is what counts:** if a page says otherwise, the page is wrong, and a test fails (#515). The reasons and the rivals are in [decisions.md](decisions.md), and the decisions as small functions in [decisions-as-code.md](decisions-as-code.md).

## The six priorities

| | In a sentence | Premises that say it | decisions that serve it | coded decisions that turn on it |
|---|---|---|---|---|
| **Heard** | Nobody's way to object is ended by another's act: not its body, its voice or its life. | R33, R18, R13, R20 | 58 | 47 |
| **Own** | What one rightly began is one's own until one lets it go, by one's own word or hand. | R17, R19, R5, R24, R35 | 62 | 71 |
| **Acts** | Everybody answers for its own acts, and nobody for what it had no part in. A wrong gives its doer nothing, and takes no claim from anybody else. | R31, R21, R15, R7, R7″ | 130 | 118 |
| **Told** | Only what others can tell counts. | R25 | 86 | 40 |
| **Least** | Nothing is forbidden for nothing, and no force goes further than it has to. | R17, R19, R27, R30, R26 | 42 | 23 |
| **Same** | What counts, counts the same, whoever it is and whenever. | R37, R23, R39 | 20 | 0 |

**They are no ranking.** Two of them set limits to all the others, and three have to be read together:

- *Told and Least are limits.* Where others can tell what speaks for somebody, or something milder would do, another priority never wins against that. Two decisions ask one thing more there: whether giving less is enough (#410), and whether the victim agrees (#135).
- *Heard, Own and Acts can't be put in one order.* Now the one wins and now the other (see [below](#apart)). What settles it are two questions. *Would both lose as much?* If not, whoever would lose its life or its voice goes first (#341, #157). If so: **whose act left it so that not both can be had?** (#406, #462, #498). If neither's did, title decides (#455). That leaves nothing open but cases that are their own mirror image (#519).
- *Same* is about the rule and not about a case, so no fact of a case can show it.

**Want isn't among them,** nor how many are served, nor what pays. No decision turns on them.

## Which are in use

299 decisions: 289 in use, 10 not. Of those in use 173 have a row of their own beside their rivals and a check, 5 a row, 110 a check, and 1 neither (#524). Four more that had neither, on proposals in disguise (#31), on which beings count (#145), on leaving enough (#151) and on what an intuition shows (#165), were given a check on 31 December 2026.

**Not in use:**

| Decision | What it said | Instead |
|---|---|---|
| #128 | A killer, and nobody else, is held until it is pardoned | #131 |
| #141 | The bans on idle prohibitions speak of goods only | #145 |
| #213 | A norm binds only whom it leaves able to find it out | #554 |
| #215 | The starving may take bread where the owner wouldn't die of it | withdrawn |
| #224 | An owner keeps from the starving what the longest winter asks for | withdrawn |
| #233 | A taker isn't stopped if it would lose more than the owner | withdrawn |
| #234 | A need that doesn't end may bring an owner down to what it needs | withdrawn |
| #355 | Whoever began something is made to finish it | #361 |
| #435 | One is a good if it has no feature that all shown to be unable lack | #441 |
| #454 | Whoever came in good faith and gave up its own stays, where neither had a part | #455 |

## Which of them matter

247 shape the model, 3 are conventions, and 39 say how something is told.

- *It shapes the model* if its rival gives up a priority.
- *It is a convention* if its rival gives up none. People may agree otherwise, and it holds where they haven't.
- *It is told* if no case comes out otherwise by it. It says how something is proved, worded or asked.

**How that was checked.** Which is which was judged by hand, by asking what the rival gives up. The program checks what it can: a decision that is said to serve a priority has to turn on a fact that belongs to it, by our rule or by a rival. As first written twelve didn't, and their entries were mended. Where what counts is that all are treated alike, no fact shows it (#184, #251, #300, #467, #476, #481, #492).

## Do they all pull one way?

Each fact that a decision can turn on belongs to one priority, and tells one way there: that it had a part tells against it, that something milder does tells for it. **In all coded decisions a fact tells the other way only 12 times,** and each time it is the word that means something else there, and not the decision that is at odds with the rest. The program stops at any other.

| Decision | The fact | What it means there |
|---|---|---|
| #146 | it refuses | it was asked to stand down, and to refuse that tells others something |
| #170 | it refuses | it was asked to show something, and the same |
| #171 | that on which it turns is sure | what is sure there is that the milder thing does, which tells for it |
| #348 | somebody else answers for it, or caused it | the somebody else is the debtor, and the thing came from it |
| #349 | it has the thing in hand | in hand is what it was given already, which is its own |
| #352 (1) | somebody else answers for it, or caused it | as in #348 |
| #399 | that on which it turns is sure | what is sure there is that the use would have ended anyway |
| #405 (2) | that on which it turns is sure | the same |
| #460 | it has the thing in hand | to have the drone in hand is to have begun, and no wrong |
| #467 | it has the thing in hand | to have the home in hand is to have begun |
| #478 | the other paid, or gave up its own, in good faith | whoever threatened has paid the victim already, so nothing is left to pay |
| #570 | somebody else answers for it, or caused it | the somebody else is the giver, and it saw its own wrong coming |

*The rivals:* 29 rivals turn a fact round, or bring in one that belongs to no priority; 154 leave out all that some priority says there; 105 do neither.

*What this can't show.* The priorities were drawn from the decisions, so that they fit is no evidence that they are right. What it shows is that no decision needs a priority of its own, and that none turns one round.

## <a id="apart"></a>Where two priorities pull apart

In one decision a fact of the first tells against it, and one of the second for it. Where both hold, what comes out?

| Against it | for it | always against it | never | it turns on more |
|---|---|---|---|---|
| Heard | Heard | #371 (2) | – | #157, #167, #326, #341, #507 (1), #499 (3), #352 (1), #406 (4), #407, #410, #411, #455 |
| Heard | Own | – | #182, #499 (1), #463 | #341, #502 (4), #406 (4), #461 |
| Heard | Acts | – | #31, #500, #348, #351, #352 (1), #463 | #157, #502 (3), #406 (4), #407, #410 |
| Heard | Least | – | #150, #162, #163, #182, #480 | #410 |
| Own | Heard | – | #371 (3), #408 | #157, #499 (3), #407, #410, #411, #455 |
| Own | Own | #181, #431, #479 | – | #282 |
| Own | Acts | #511 | #311 | #157, #407, #410 |
| Own | Least | – | #146, #512, #513 | #410 |
| Acts | Heard | – | #367, #570 | #157, #167, #326, #507 (1), #352 (1), #406 (4), #411 |
| Acts | Own | #368, #379, #462, #495 | #297, #499 (1), #363 (4), #415, #570 | #502 (4), #367, #406 (4), #431, #461, #473, #570 |
| Acts | Acts | #460 | #31, #498, #500, #348, #352 (1), #418, #419, #424, #429, #440, #445, #473, #478 | #157, #502 (3), #360, #406 (4), #415, #421, #428, #464 |
| Acts | Told | – | #149, #166, #169, #173, #346 (3), #372, #399, #405 (2) | – |
| Acts | Least | – | #146, #150, #160, #162, #163, #169, #508, #510, #446, #480 | – |
| Told | Heard | – | – | #507 (1) |
| Told | Own | – | – | #181, #186 |
| Told | Told | – | #444 | #186 |
| Least | Acts | – | #348 | – |

## The premises under the priorities

*Can the priorities take the place of the premises (#516)?* Not as they stand, since a heading proves nothing. But some of them say one thing twice, or follow in part.

What is left to suppose under each, by the numbers of [core.md](core.md):

- **Heard** (1, 9): 1. That no rule is blamed for what none can do (9) is its last clause.
- **Own** (3, 6, and half of 5): 3, and that letting go undoes a use. That a claim ends by nothing that others do is in 3 already, wrongs included (`lasts`).
- **Acts** (8, 5, 11): 8, and that a wrong gives its doer nothing. 11 follows (#482).
- **Told** (7): 7.
- **Least** (10): which of two different ways is the milder, and which losses count. That no force goes beyond what is enough follows from 3 (`excess_is_late`).
- **Same** (2, 4): 2, said so that who is arguing isn't among what tells against an act. Then 4 is said already (`blind_from_grounds`).

**So title rests on two of the six,** Own and Same, where a thing is open at the outset (`title_from_two`).

**None of the six can go.** In the tables of things and of conduct each has cases of which no other says anything.

**Three conflicts were found,** and none is new in its verdict:

1. *Heard, Own and Acts contradict each other if each is said without its limits.* The limits are in sentences 1, 8 and 10, and they all ask whose act it was. That is why no order of the three will do.
2. *What a victim could have averted (#133)* was defended by saying that otherwise more would be lost than need be. That is economics, and none of the six. It stands on another ground: what one saw coming and could have stopped is one's own doing (#458).
3. *Sentence 4 was assumed twice* in the proof of title, once by itself and once in how sentence 2 was put.

## The register

| Decision | What we hold | Serves |
|---|---|---|
| #31 | A disguised proposal that takes over whoever accepts it is an attack on a body | Heard |
| #131 | Whoever attacked a life may be held, whether or not it killed | Heard, Told |
| #133 | Of a loss that its victim let grow, the lesser of the loss and the cost of stopping it is owed | a convention |
| #135 | A held attacker is let go when its victim agrees and everybody else in danger is warned | Heard, Told |
| #145 | Whoever can argue, or may one day, is nobody's; the body of one that surely never will is a good | Heard |
| #146 | A stranger is struck only if it is armed, was asked, didn't stand down, and nothing less stops it | Told, Least |
| #147 | To put forward what would undo the rules is no attack | Heard, Acts |
| #149 | Whoever might have meant what can't be undone is held; that it was meant is only presumed | Told |
| #150 | Where to wait for an answer would cost a life, one need not wait | Heard, Least |
| #151 | A taking need not leave enough for those who may be in need | Acts |
| #154 | Nobody is deprived of its place, and nobody has to provide one | Heard, Acts |
| #155 | Nobody owes anything over what it had no part in | Acts |
| #157 | A ship's owner may put out whom it likes where that one can live | Heard, Acts |
| #160 | A wrong takes no use from its victim, so the least force that restores it is permitted | Own, Acts, Least |
| #161 | The papers say from what the verdicts follow, and not that a defender of slavery contradicts itself | told: Same |
| #162 | To kill is permitted only against a grave wrong that nothing less stops | Acts, Least |
| #163 | A danger that has done no wrong may be held, and never killed | Heard, Acts |
| #165 | An intuition about a case counts under four conditions, for us as against us | told: Same |
| #166 | A seizure of a body with no end in sight may be met as an attack on a life; a taking of goods may not | Heard, Told |
| #167 | Force takes no kind of loss that counts and that the wrong wouldn't cause | Heard, Least |
| #168 | A doubt whether somebody can argue counts if one that looked so turned out to | Told |
| #169 | An attacker is held only while it is open that its attack goes on, and nothing less would do | Heard, Told, Least |
| #170 | Nobody has to keep evidence for another; whoever destroyed it by a wrong bears the doubt | Acts, Told |
| #171 | A milder means rules out a stronger one only if it does as well however things may be | Told, Least |
| #173 | Whoever tied somebody up sees to it, or lets it go | Heard, Acts |
| #174 | A bystander may be put at risk only if it surely isn't left worse off than without that | Heard, Acts |
| #176 | A threat to do what one may not do voids what is handed over for it | Told |
| #177 | The rules of force: a bystander first, and whoever surely attacks is taken to do it itself | Heard, Acts, Told, Least |
| #178 | Pain that something would have relieved is owed at what the relief would have cost | Told |
| #179 | A doubt that a wrong made falls on its doer | Acts |
| #180 | Everybody that chose the loss owes the whole, and it is paid once | Acts |
| #181 | One that can't be asked may be helped, by the least that surely leaves it no worse off | Heard, Told, Least |
| #182 | A doubt that nobody made by a wrong falls where the loss can be made good | Told, Least |
| #184 | Whoever does the like itself can't object to it | Same |
| #185 | On a doubt that nobody made, no person is touched, and only what can be undone is done | Told, Least |
| #186 | A no that may be panic is overruled only where the danger is sure | Own, Told |
| #187 | A guardian may choose whatever risks no lasting loss for nothing | Heard, Least |
| #188 | There are robots, drones and goods, and no fourth kind; what a drone does falls on its guardian | Heard, Acts |
| #189 | A guardian's breach costs it the least for which somebody else takes the drone in | Acts |
| #190 | A guardian may resist just what anybody may; whoever sent a drone is stopped before the drone is harmed | Heard, Acts, Least |
| #191 | That a rule be justified to whom it binds is told as a step of its own | told: Heard |
| #192 | An objection counts the same, whoever raises it | Same |
| #193 | To be heard is to have some way to object that nobody may end; so each body is its own | Heard |
| #194 | What counts against a use is that another use, rightly begun and not let go, would be stopped | Own |
| #195 | A use is over when its user says so | Own, Told |
| #196 | Force ends with the attack, so that its doer is left a way to be heard | Heard, Least |
| #197 | Nobody is stopped for not paying or not serving | Own, Acts |
| #198 | Whoever could show that its attack is over, and won't, is held by its own choice | Heard, Told |
| #202 | A claim that a rule is right is open only if by that rule everybody can be heard | Heard |
| #203 | A held attacker is cleared once no fault that fits what it did is left untried or unwarded | Told |
| #204 | What a rule says of an act turns only on what tells against it | Same, Least |
| #208 | Whoever silenced somebody owes it a way to speak | Heard, Acts |
| #217 | Nobody is bound to join by what it would be bound by if it refused | Own |
| #222 | Silence lets nothing go | Own |
| #223 | A thing is taken back only by a group in which its owner surely is | Own, Told |
| #225 | What is owed isn't raised by what the only taker asks | Acts, Told |
| #237 | Want is no exception to title | Own, Acts |
| #242 | No room has to be kept open for all | Acts, Least |
| #244 | A doubt about which norm is right gives no leave to use force | Told |
| #246 | Whoever is let into an empty room by the rules isn't put out of it to die | Heard, Least |
| #248 | On conduct there is one table, and it settles every case | Heard, Acts, Told, Least |
| #249 | Two that want one thing may never both use force | Own, Acts, Least |
| #250 | Among guardians' orders, one means is always left where the table permits any | Heard, Least |
| #251 | Losses are asked of each by itself, and not added up over people | Same |
| #252 | Rivals over a norm are told what separation would take, and which division is left open | told: Same |
| #253 | An act is barred by where it leads only if that is sure | Told |
| #255 | No act of another's changes whose a thing is | Own, Acts |
| #259 | Terms under which it attacked again aren't used for it again | Told |
| #260 | Before any count things may be used, and what was begun goes on | Own |
| #263 | Whoever speaks from a thing keeps it until it lets go; nobody else can tell that another place would do | Own, Told |
| #274 | A drone put off for however long is still a drone | Told |
| #282 | "May finish" is said of what was open or one's own | Own |
| #283 | What doesn't tell against going on doesn't tell against beginning | Same, Own |
| #284 | Nobody's body is used against its word, not by one inside it either | Heard, Own |
| #285 | The bearer may end the use, by what cuts the one inside least | Heard, Least |
| #286 | Not to save isn't to kill | Own, Acts |
| #289 | Nobody else is asked for what nature or a dead robot did | Acts |
| #290 | One owes for what one could tell, also if one didn't look | Acts, Told |
| #292 | A part lent to argue with is its user's body only while nothing else would do | Heard, Own |
| #295 | By a wrong only its doer can lose a claim | Acts |
| #297 | An act has a part in a harm if with some of the others it is what brings it | Acts |
| #300 | What everybody puts on everybody wrongs nobody | Same |
| #301 | What counts against an act is the harm that it added to what was there | Acts, Same |
| #304 | Whoever force kept from ever arguing is answered as if it argued | Heard |
| #307 | Whoever was kept from arguing by anything done to it counts, permitted or not | Heard |
| #308 | Whoever was made in another's room owes nothing for a stay that it couldn't end | Heard, Acts |
| #311 | A maker can't hold its robot to orders that it locked against question | Heard, Acts |
| #314 | A thing that nobody uses isn't shut by what somebody says of it | Own, Least |
| #315 | That a chance is gone doesn't tell against a taking | Same, Least |
| #316 | A place is taken up when one can no longer turn away and others can tell | Own, Told |
| #322 | What one speaks from one may finish with there, as nobody else can tell that it isn't needed | Heard, Told |
| #325 | A loss is told by one measure, whether a use ends or a chance is gone | Same |
| #326 | A claim in goods leaves the debtor what it lives and speaks by | Heard, Acts |
| #335 | What somebody did can be shown once for good, and how things stand can't | Told |
| #336 | What trials show lasts, and a ward clears nobody once it is gone | Told |
| #340 | A right of way ends by its holder's word, or when nobody is left whose it is | Own, Least |
| #341 | Nobody that came without leave is put out to die, or left worse off for having come | Heard |
| #346 (3) | A helper that can't tell who began may hold both | Told, Least |
| #346 (6) | Food that would surely rot before its owner could have it may be eaten | Told, Least |
| #347 (4) | Among equal claims to too few berths, the ship's owner chooses | Own |
| #348 | A claim follows what its debtor could spare and gave away, and never its last | Heard, Acts |
| #349 | An owner may stop giving, and may not take away what is there | Own, Acts |
| #351 | Of two guardians that disagree, whoever has the drone in hand decides what can be undone | a convention |
| #352 (1) | A debtor's gift that somebody lives in waits for its claim | Heard |
| #353 (2) | A gift that comes back to the debtor answers for the debt again | Own, Acts |
| #356 | A machine that deals for its owner binds it, also by a slip that others couldn't tell | Acts, Told |
| #358 (5) | An agent binds its sender as far as others were shown | Told |
| #360 | While a claim waits for whoever lives in a gift, the debtor owes for the wait first | Acts |
| #363 (4) | Whoever put a patient to sleep and stops wakes it, or hands it on | Heard, Acts |
| #365 | What wasn't said counts as far as both could tell it | Told |
| #367 | What was handed over goes back if what it was for didn't come | Own, Told |
| #368 | "It is yours at once" covers a late price and not a lie | Own, Told |
| #370 (2) | Nobody has to guard against another's wrong beforehand | Acts |
| #370 (3) | For another's wrong one answers if one saw it coming and helped it on | Acts, Told |
| #371 (2) | A buyer that didn't pay has the thing as a borrower whose time is up | Heard, Acts |
| #371 (3) | A creditor may have what its debtor could have back | Heard, Own, Acts |
| #372 | Whoever strikes owes unless it is shown that it had to | Told |
| #373 | Eight questions are asked before the tables, and aren't in them | told: Told |
| #375 (1) | What costs its holder passes only if it is taken | Own, Acts |
| #377 (1) | Whoever killed its partner keeps its own share, and gets nothing of the other's | Acts |
| #377 (2) | Whoever killed in defence may take up what was left, as anybody may | Acts |
| #377 (3) | A claim that only this thing can show counts once somebody has begun to look | Own, Told |
| #378 | The goods of whoever answers for a neglect may be used at once to turn it away | Acts |
| #379 | What was sold at its price to one that couldn't tell is out of reach of a neglect | Acts, Told |
| #381 | A price paid while a thief has the thing makes it the buyer's | Own, Acts |
| #382 | An older claim gives way to one in danger where that costs its owner nothing | Same, Least |
| #383 | A later buyer keeps what its owner let be seen as sold | Own, Told |
| #384 | Five things have an answer where nothing was said, and may be agreed otherwise | a convention |
| #387 | A change is idle if uses of that kind were seen to go on across it | Told |
| #392 | A use that was begun holds against what others do, and not only against what happens | Own, Acts |
| #396 | The questions on conduct are worded so that they say what the table says | told: Told |
| #397 | For a death the care is owed that the blow took, as after a maiming | Acts |
| #399 | That care is owed until its victim would surely be gone, and nobody lets the killer off | Own, Told |
| #402 | Being heard says what others may not do, and not what they have to provide | Heard |
| #405 (2) | Where something only may have ended the use, the care goes on | Told |
| #405 (4) | Whoever takes up a claim left to nobody has the rounds that it collected | Own |
| #406 (4) | Where one of two goes without for good, it isn't one whose leave runs, nor one that the other's act brought to this | Heard, Acts |
| #407 | A borrower with no other voice keeps the part only while it has leave, or if its lender's act brought it to this | Heard, Acts |
| #408 | A loan goes back when its time is up, unless its holder would lose something for good | Heard, Own |
| #409 | Whoever gave up its home in good faith for another isn't put out of that to die | Heard |
| #410 | A guest whose leave is over may be put out, if its host would die otherwise and didn't bring it to this | Heard, Acts |
| #411 | Whoever was careless pays, and while its leave runs only one that saw it coming goes without | Acts, Told |
| #412 | One is taken to know what it was told, and what it is shown to have seen | Told |
| #413 | A guest that couldn't go owes for its stay, and not for its host's death | Acts |
| #414 | For what a drone does owes whoever was its guardian then, or sent it | Acts |
| #415 | A keeper owes nothing to one that came to the danger, or for a wrong that it didn't see coming | Acts |
| #416 | Either of two may hold the other off a third's bread, and gains no bread by it | Own, Acts, Least |
| #417 | A debtor's friend owes only while a claim on the gift has to wait for it | Acts, Told |
| #418 | Whoever stopped a drone that had no guardian owes for that | Acts |
| #419 | Whoever hands on a danger that it could tell of owes, unless the other knew | Acts, Told |
| #420 | Whoever was robbed of a danger owes only for the harm that it would have done anyway | Acts |
| #421 | Whoever could tell of a danger owes for it until somebody takes it on rightly and knows | Acts |
| #422 | A guardian robbed of its drone without a fault of its own doesn't owe for it | Acts |
| #423 | Whoever was told of a claim and gives the house on in silence owes for the wait | Heard, Acts |
| #424 | Of two dangers it is asked of the one that did the harm who could tell | Acts, Told |
| #425 | Turns are a rule for those that agreed on them | Own |
| #426 | Many have a part in a harm only if they stop a use that somebody had | Own |
| #427 | A guardian doesn't owe for its drone while others hold it on a doubt | Acts |
| #428 | Whoever could tell what a helpless one needs answers until somebody takes it on and knows | Acts, Told |
| #429 | A warning frees if nothing was kept back that would have helped | Told |
| #430 | Being robbed frees nobody of what its own neglect would have brought anyway | Acts |
| #431 | To know of a danger isn't to agree to it | Acts |
| #432 | A guardian that was only careless gets its drone back | Acts, Told |
| #433 | A thing passes only if its owner showed that it does | Own, Told |
| #434 | A robbed guardian owes its drone the word that would still help | Acts |
| #436 | What stands idle and may be wanted again is open to one that can give it back | Least |
| #437 | A guardian may choose for its drone whatever nothing else surely beats | Heard, Least |
| #438 | What its owner surely will make no use of is open to whoever comes | Least |
| #439 | Whoever took a thing owes what it surely cost to find it | Acts |
| #440 | Whoever comes to a danger bears what it would have been told had it asked | Acts, Told |
| #441 | That one can't argue is shown by trying every known way | Told |
| #442 | Whoever gave up its home, and could tell that only others' would be left, is kept out | Acts |
| #443 | A guardian that was told that it never looks saw it | Acts, Told |
| #444 | A trial counts for another if they are alike in all but what is known to make no difference | Told |
| #445 | That a keeper believed that all knew doesn't free it | Acts, Told |
| #446 | The search for a stolen thing is owed in full by the cheapest way, however dear | Acts |
| #447 | Each of several thieves owes the whole of what it had a part in | Acts |
| #448 | That being put out ends no use is no premise where P1 says it already | told: Heard |
| #449 | That a rule comes to rest is what a critic may be asked to grant, and no premise | told: Own |
| #450 | That a rule comes to rest is told as following from P3 | told: Own |
| #451 | What isn't forbidden isn't ranked | told: Least |
| #452 | P3 stays as it is worded | told: Own |
| #453 | That want of one's own making counts for nothing is told against need, and changes no rule | told: Told |
| #455 | Where neither had a part and one goes without, the thing is its first owner's | Own, Acts |
| #456 | Whoever destroyed another's only home gives up its own last one, if one of the two goes without | Acts |
| #457 | "Once, and never again" is told as a rival that costs P2, and not as refuted | told: Same |
| #458 | One's own doing is what one did, and what one saw coming and could have stopped | Acts |
| #459 | What was sold after a wrong is still had by one that is lost by it otherwise | Acts |
| #460 | What was snatched gives nobody the say over a drone | Acts |
| #461 | A mistake doesn't spare its doer where one of two goes without | Acts |
| #462 | Where one place is left, whoever's own act left it so goes, the owner too | Acts |
| #463 | The oldest claim on a wrongdoer's home holds against its buyer too | Acts |
| #464 | Whoever lost its home by several may ask any of them | Acts |
| #465 | An idle room isn't barred, whichever way one reads that a norm must be findable | Least |
| #466 | An owner bars somebody only where its use would be stopped or something spoiled | Least |
| #467 | Of two victims of one wrong, whoever is in stays | Own, Same |
| #468 | A home that wore away was ended by whoever took enough that it would stand without that | Acts |
| #469 | One that couldn't go again may not come into a room that its owner may need | Own, Least |
| #470 | A loss counts however small | Same, Own |
| #471 | One that came by its own act goes, where the owner lost its other home later and not by choice | Acts |
| #472 | A seat for each makes one adrift able to go again, so an idle room is open to it | Least |
| #473 | An owner that chose to end its other home goes itself | Acts |
| #474 | Only a seat that was given now counts | Told, Least |
| #475 | That an owner is long gone or silent doesn't make it sure that it won't come | Told |
| #476 | To sell or give a thing is a use as much as to eat it | Same, Own |
| #477 | To pay for a wrong is no leave to do it | Own, Acts |
| #478 | One threatened into a wrong owes what the one that threatened can't pay | Acts |
| #479 | A loan for a set time ends on its day, and not before | Own |
| #480 | Whoever is about to kill by its own act may be stopped, by mistake or not | Acts |
| #481 | Whoever says that one may do a wrong and pay gives that leave against itself | Same |
| #482 | That the doer bears the doubt is told as following, and not as a premise | told: Acts |
| #483 | Neither of two in one body is cut away to save the other | Heard, Same |
| #484 | A creditor uses its debtor's thing until the debt is made up, and doesn't sell it | Own, Acts |
| #485 | To have found a rule right is to have left others a way to show that it is wrong | told: Heard, Told |
| #486 | What tells for an act tells against stopping it, by one rule | Same |
| #487 | That a verdict doesn't turn on who argues isn't granted with being heard | told: Same |
| #488 | Whoever takes because it loses more has to be sure of it | Told |
| #489 | Walking off isn't letting go, but for whoever knew that it is taken so | Own, Told |
| #490 | Letting go leaves a thing as it was before one had it | Own |
| #491 | A set of demands comes with something that meets it | told: Same |
| #492 | If need counts, it counts of everybody who might be given the thing | Same |
| #493 | Consent is asked of acts, and not of rules | Own |
| #494 | A sign that could be given with the weapon still there ends no hold | Told |
| #495 | One can refuse only for a use that is itself against nobody | Own |
| #496 | An act has begun, for whoever it touches, when it begins to use what they use | Own, Told |
| #497 | The step from may to must keep off is put on two things that name no duty | told: Own |
| #498 | Of two that each chose a part, the one goes that chose the last step | Acts |
| #499 | Leave to destroy is leave, a warning frees no thief, and a deal puts nobody out to die | Heard, Acts |
| #500 | Of several that burnt a home each, whoever knowingly burnt the last goes | Acts, Told |
| #501 | Five things can't be handed on without its being another that argues | Heard |
| #502 | If whoever answers first has nothing to give, the next is asked | Acts |
| #503 | That a word counts for one side only is told as a reason against need, and not as a refutation | told: Same |
| #504 | A new case is put to ten questions before anything is decided for it | told: Same |
| #505 | A premise that follows from others gets no function of its own | told: Same |
| #506 | P5 is asked of a whole rule | told: Same |
| #507 | Whoever set off what still runs, and surely can end it, may be pressed to | Heard, Least |
| #508 | Of what was poured together each has what it put in, and the loss is the pourer's | Acts |
| #509 | A second theft takes neither standing nor title, and its doer owes what keeps it off | Acts, Told |
| #510 | Whoever had to put something up because of a thief is owed that | Acts |
| #511 | Whoever put its part into another's thing has no share of the price, and keeps the part | Own, Acts |
| #512 | What grew over another's ground may be cut where it stops a use that was first | Own, Least |
| #513 | A new house may not take light that another's use already lives by | Own, Least |
| #514 | Several thieves that each made one lock necessary each owe it whole, once | Acts |
| #515 | A decision shapes the model if its rival gives up one of six priorities, and is a convention otherwise | told: Same |
| #516 | That who argues makes no difference is a clause of P2, and that force stops with the act follows from P3 | told: Same |
| #517 | The small model can be told from nine suppositions under the six priorities, and the eleven sentences stay for now | told: Same |
| #518 | The six priorities are headings, and a case is decided by the sentences under them | told: Same |
| #519 | Of two that Heard speaks for, it is asked whose act left it so, and where a case is its own mirror image nobody may use force | told: Same |
| #520 | Being let finish stays a premise, for the one case that the other priorities leave open | told: Own |
| #521 | That a thing is one's own only while one speaks for it is told as costing what criticism 3 costs, and no more | told: Own |
| #522 | Whoever didn't see a harm coming answers for it only if something showed it that there was something to ask | Acts, Told |
| #523 | Who chose the last step is asked in the sixth of the six questions, and the rule on conduct takes it in | told: Acts |
| #524 | A debtor's gift isn't reached while the debtor itself can still pay, and the seventh question asks whether whoever answers first can | Acts |
| #525 | That nobody is made to act is asked in the first of the six questions, and what only a wrongdoer can stop is asked there with it | told: Acts |
| #526 | What is lost with each of the eleven sentences is told by the plainest case that nothing decides without it | told: Same |
| #527 | Of two that fight each is asked by itself: whoever was seen to strike may be held until it is shown that it had to | Acts, Told |
| #528 | That one may finish with what one can surely spare is as much as one verdict, on the hardest case, and no easier case will do | told: Own |
| #529 | A word counts for the occasion it was said for, and of a mind that comes and goes the last clear word counts, as late as one can wait | Told, Heard |
| #530 | Of several of whom one is a danger, only those are held that let themselves be, or that can't be asked and would die otherwise, or the only one left | Acts, Told |
| #531 | If a robot is copied the old one keeps what it had and owed; if nobody can tell which is the old one, they share both | Own, Acts |
| #532 | A device may do to whoever comes only what a hand might do to each that may come | Acts, Least |
| #533 | What keeps somebody alive while it does nothing isn't taken off it so that it dies; what it would first have to take up or eat may be | Heard, Own |
| #534 | That one may finish with what one can surely spare comes to two mild sentences: one may lay a thing down and have it back, and whose it is doesn't change by the weather | told: Acts, Own |
| #535 | A robot that is copied and destroyed has died, and hasn't moved; one that is repaired part by part, reset or carried over goes on | Acts, Same |
| #536 | A mind that is only stored is a thing; a machine that is switched off and would argue in its own body is asleep | Acts, Told |
| #537 | What was agreed for being late is due as far as it was handed over beforehand, and not if the other made one late | Own, Acts |
| #538 | An owner that silently watches another build in good faith keeps its ground, and owes for what was spent since it saw | Acts, Told |
| #539 | Whoever wants to find out whether its rule is right has to hear everyone, as whoever has found it right does | Heard, Told |
| #540 | A robot cut in two, of which each half goes on, has gone on twice: they share what it had, and each owes all that it owed | Acts, Same, Told |
| #541 | What is mine doesn't stop being mine by what befell somebody else and nobody did | told: Acts, Own |
| #542 | Something is somebody already if what has to be added to it couldn't argue without it | Acts, Told |
| #543 | If one mishap strikes us both, what is mine stays mine unless it would have stopped being mine by what befell me and it alone | Own, Acts |
| #544 | Something is somebody already if it has a body of its own and what has to be added brings none of what can't be handed on: to understand, to hold two things together, to settle | Acts, Told |
| #545 | Whoever could tell that it wouldn't be able to go on the day, and let the owner count on it, goes where one of the two has to; told in time, the owner may not end its other place | Acts, Told |
| #546 | That one was let in counts, by the word alone, as far as the word reached; that it counts after that is a decision (#406) and doesn't follow | told: Acts, Own |
| #547 | What both did tells them apart no more than what neither did, and the next question is asked | Acts, Same |
| #548 | Whoever turns a danger from one of two owes the other what its act added, and what it had a part in and let come, and nothing for having helped only one | Acts |
| #549 | Want that its owner couldn't tell of ends no claim, whoever speaks for need; what is left in question is want that is plain | told: Told, Own |
| #550 | One that was let in stays while its leave runs, and after that only if its host's own act brought it to this; else the thing is its owner's | Own, Acts, Told |
| #554 | That a norm can be found (R38) is no premise of the model | told:  |
| #558 | That no more force is used than is enough (R28) is no premise of the model: it follows, but for which losses count | told:  |
| #563 | What has an owner others use by its leave, and its no needs no reason; there is no third kind beside what is owned and what nobody has | Own, Told |
| #566 | Whoever hands on a danger is freed only by one that could stand for it, as far as others could tell | Acts, Told |
| #567 | A friend that took a debtor’s gift, and was told of the claim, answers also with what it gave away | Acts, Told |
| #569 | Whoever hands on a danger answers for as much as those after it didn’t seem good for | Acts, Told |
| #570 | A claim reaches also what was given away before the wrong, with the wrong in view | Acts, Told |
| #574 | A danger holds ground that nobody has only as far as it uses it when nobody comes | Own, Acts |
| #585 | Pain counts if one can't speak in it, or can't end it by letting go of what isn't one's own | Heard, Least |
| #615 | To turn off what one set going is to let go of it, and no work | Acts, Least |
