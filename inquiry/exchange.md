# A criticism over time

[README.md](README.md) asks what a criticism changes once something is *shown*. Here somebody names a weak spot, looks into it, and finds something or doesn't, while the other side answers, mends, or only talks. What is everybody held to meanwhile? Most of the rules compared here are the author's proposals (26 December 2026). What it means that *no* proposal is decisive, and whether rivals should then live apart, is taken up in [#252](../docs/premises.md).

**The answer in short.**

- *Naming a weak spot frees nobody.* Only a flaw that is shown does, and then everybody, not only whoever found it.
- *It does give something:* whoever names a definite spot and looks into it may ask that what can't be undone, and rests on that spot, waits until there is an answer.
- *That has a price:* the waiting is owed only while it really looks. It ends with a finding, with an answer, or when the critic takes it back.
- *Some norms don't rest on any proposal,* and hold before, during and after: nobody may hinder the search by force.

## Played out

A spot is a premise or a step, sound or flawed. Nobody sees which until something is shown, and nothing is shown that isn't so. The critic may name it, look, stop looking without a word, take it back, or find the flaw. The defender may answer (with a proof, or "that is a premise"), or put something else in its place, which may be flawed too. Either may say something that shows nothing.
The numbers count the points at which a rule goes wrong in the way named above the column; 0 is good.

```text
61826 points in all courses of up to 6 moves

When is one no longer held to what rests on the spot?
                                         frees from sound  holds to flawed  turns on a word
  as long as an error isn't ruled out               28044                0                0
  as soon as the spot is named                       8520                0                0
  while the critic looks into it                     6412                0                0
  while the critic has the last word                11176              418            61826
  once a flaw is shown                                  0                0                0

When must wait what can't be undone?
                                             nobody looks     was answered flaw, unanswered  flaw, a premise
  never                                                 0                0             4988             1424
  as long as an error isn't ruled out               43264            12888                0                0
  while the spot is named                            4216             3652                0                0
  while the critic looks into it                        0             2848                0                0
  the same, until it was answered once                  0                0                0             1424

What ends the critic's task?
                                              nothing can     critic can't
  only a finding                                     6412             6412
  a finding or an answer                                0             6412
  either, or taking it back                             0                0

How often can critics make all wait? (2 spots, named 6 times, each answered at once)
                                                 1 critic        2 critics        3 critics
  only for the asking it was given to                   6                6                6
  for the critic that asked                             2                4                6
  for everybody                                         2                2                2
```

`cargo run --release -- exchange` prints this.

## What comes of it

**1. Is one held to a conclusion until it is refuted?** Not to every one. Two proposals that nobody has refuted may ask for opposite things, and nobody can do both (`both_unrefuted`). One is held to what follows *from what one grants*. Whoever grants the premises and sees no gap can't refuse the conclusion because there might be an error somewhere: there always might. Whoever doesn't grant a premise isn't held by that argument. It hasn't refuted it either.

**2. Does a definite suspicion free one from it?** No. A suspicion can be had against anything, the right proposal too, so in the table every rule that frees one before a flaw is shown also frees from what is sound. "Whoever spoke last" is worst: there words that show nothing decide.

**3. What is it good for, then?** It asks for an answer, once. Until then, what can't be undone and rests on that spot should wait, for both sides: the defender forces nothing on the strength of it, and the critic does nothing that couldn't be made good if the spot holds. What can be undone goes on. A bare "there may be an error" doesn't make anything wait, or all would wait for ever with nobody looking.

**4. Does naming a spot commit one to looking?** *To name it doesn't.* It may be left to others, as a question. *To ask others to wait does:* they wait because somebody is looking. Whoever has them wait and doesn't look denies by what it does the ground that it gives. That is where the contradiction is.

**5. Until it has delivered?** That would be too long. If the spot is sound there is nothing to find, and the task never ends (`endless`). If only a finding or an answer ended it, the critic would hang on whether the defender speaks. So it may also take its suspicion back. It loses the waiting by that, and nothing else.

**6. The defender strengthens the spot.** Then the critic is held as before, and to nothing stricter. A *mended* proposal is another one. It may ask for more, it is open to being questioned again, and it says nothing on what was done before it was made, except that nobody was held to what turned out flawed.

**7. Is success rewarded?** Whoever finds a flaw is freed, but no more than a bystander who did nothing (`shown_for_all`), since reasons decide and not who gives them. So the search serves all, and there is no private prize for it. To keep a finding to oneself frees nobody in the eyes of others, who can't tell it from a mere claim.

**8. Does success free one from the norms of the search?** From the task, yes. From the norm not to hinder others, no: that is said by every ethic that may be right, and rests on none of them, so it stands when one is gone (`still_stands`). The other norms of criticising hold for whoever takes part, for as long as it does. A defender that commits itself to look commits nobody else.

**9. Does it pay not to listen?** *Here an earlier version of the README said too much:* that to look never makes one answer for more. A reply may teach one what it couldn't have found alone, and from then on one answers for that too (`told_more`). Still nothing is gained by not listening. What one would have been told could be found *by listening*. So whoever saw that there may be something to find, and turned away, answers for it all the same (`not_listening`). Only one to whom it never occurred is excused, and nobody can choose that.

**10. Who can't follow reasons** isn't bound by a norm, and may need somebody to look after it ([#188](../docs/premises.md), which isn't supposed here). *Who can and won't* is bound like anybody: to refuse a reason isn't to be unable to follow one. And it may not be told by what somebody holds. If to deny a thesis were enough, each of two opponents could put the other under guardianship, and neither would be heard (`each_unfit`). It has to show in conduct that both sides would judge alike.

**11. Since all this may change at a moment's notice,** it is prudent to do what is right whichever way an open question goes, and to put off what can't be undone. As a counsel that holds always. As something that others may ask, it holds only as in 3.

**12. Several critics.** Can they make everybody wait for ever by taking turns? If each may ask for its own answer, a crowd can: with every critic more there is more waiting. So *an answer counts for everybody,* and not only for whoever asked. That follows from the README: a reason is the same whoever gives or gets it. Then there are at most as many waits as there are spots, however many ask. *An answer may bring new spots,* since a proof has steps. It is the defender that decides how many: "that is a premise" brings none.
If the defender *doesn't* answer, critics may hand the search on to each other, and all wait as long as one of them really looks. That is no abuse, since one word would end it. Nor may a new critic be sent off because others asked before: whoever *shows* a flaw is heard at any time.

**13. May one answer by silence?** Not by the rule that is left. Godden and Walton say of a question what is said here: that it has to be answered, that the answer may be short, and that it then falls to the questioner to show that it won't do ([literature](literature.md)). The waiting is more than they say.

## So everybody is under some norm of the search

| Who | Held to |
|---|---|
| anybody who can follow reasons | not to hinder the search by force; what follows from what it grants |
| whoever asks a question | nothing more |
| whoever names a spot and asks others to wait | really to look; to take no such step itself; to take it back or go on once answered |
| whoever says that it has found a flaw | to show it, and to leave it open to an answer |
| whoever defends | to answer a definite question once, if only with "that is a premise"; not to call proved what isn't |
| whoever is freed by a finding | not to hinder the search by force; what follows from the rest that it grants |
| who can't follow reasons | nothing |

## What no rule here does

**A premise that is openly assumed may be false.** The rule that is left lets things go on once the spot has been called a premise, and in the last column that goes wrong in 1424 points: a critic was looking again, and the flaw was there. To wait there too would let anybody hold up anything by asking the same question again (2848 points). *Neither can be had without the other.* Whoever does what can't be undone on a premise that it has only assumed answers for it.

## Limits

- One spot at a time, one defender, six moves; several critics only in how often they can make all wait. That an answer is a good one, and that somebody really looks, are inputs; whether it really looks may be hard to tell from outside.
- That waiting is owed at all is a *proposal*: it rests on weighing what can't be undone against what can, which the README doesn't suppose. *Confirmed* (the author, 26 December 2026). Whoever drops it keeps points 1, 2 and 6–10.
- How long an honest search may take isn't settled. The defender can end the waiting by answering, and whoever has no answer to a definite question has a reason to wait.
