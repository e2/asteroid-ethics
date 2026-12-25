# Inquiry: which criticisms count

Imagine a machine that makes every possible criticism of a proposed ethic for all sapient beings, and somebody who keeps improving the proposal. Which of the criticisms does it have to answer? This is a small model of that, separate from the
rest of the project. It asks nothing about property, need or force. It can be used on any proposal of this kind, and on the criticisms of [Asteroid Ethics](../docs/criticisms.md) first.

**The answer in short.** A criticism counts for what it has *shown*, and not for who made it, how strongly it is felt, or that it can be made.

| It has shown that | What has to change |
|---|---|
| two premises can't both be so, or one is false, or there is no such ethic | the proposal goes, as it stands |
| a step doesn't follow | the argument goes; the conclusion may still be right |
| something is unproved that was called proved, or not the only one, or not complete | the claim is corrected, and nothing else |
| another proposal does as well by the same standard | the two are set side by side; neither goes |
| whether there is such an ethic can't be settled | proof is given up, and comparing goes on |
| the way of searching wrongs somebody | the way changes, and the search goes on |
| **nothing of these** | **nothing** |

## Use it

```sh
cd inquiry
cargo run --release                          # the whole table below
cargo run --release -- list                  # what a criticism may have shown
cargo run --release -- check rival says-only # what has to change once that is shown
lean Inquiry.lean                            # the proofs; prints nothing if they hold
```

For a criticism in words, ask in this order: *What has it shown, and not only said? Which name in the list is that? What does the proposal claim of itself?* Then `check`. If no name fits, nothing has to change.

## What is supposed

Only what somebody grants by raising a criticism at all:

1. there is somebody who can follow a reason, and somebody to give it to (one who criticises its own proposal is both);
2. reasons decide, and not who gives them;
3. a thing and its contrary aren't both so;
4. proposals may be made, objected to and changed.

Whoever denies one of these *by way of a criticism* takes away its own ground (`undercut`). Whoever stays silent, or uses force, isn't refuted by this, and isn't criticising either.

**It isn't supposed** that there is an ethic for everybody, that it can be found, or that it could be proved. All six ways that may be are gone through (A–F below).

## Why this standard and no other

Nobody can look and see whether there is such an ethic or whether a proposal is it. So a standard can go only by what has been shown. Ask two things of it: *it never rejects a proposal that may be right for all that has been shown*, and *it always rejects one that was shown not to be*.
Then one standard is left (`one_standard`): **reject exactly if the proposal isn't right in any way things may still be.** The two demands aren't taken from ethics. They are what it means to look for something without throwing it away or keeping what isn't it.

- *"It could be wrong"* decides nothing as long as it could also be right (`could_be_wrong`). If it were enough, it would be enough against every proposal, the right one too (`nothing_hits_all`).
- *The machine* makes every criticism, of the right ethic as well. So that a criticism has been made says nothing (`machine`).
- *A rival* rejects nobody by standing there, since it would go for the same reason (`rival_alone`). What it does is end the word "only" (`not_only`) and open a choice.
- *"There is none"* takes as much as deciding against every proposal there could be (`none_is_all`). And "there are no norms, so you ought to stop" asks for a norm (`no_norm_no_stop`).
- *It may stay undecided.* Where what is shown fits both, no standard spares the right one and rejects the wrong one (`undecided`). That is a result and no failure.

## The table

Computed, not chosen. A change is listed only if it is right in **every** state in which what was shown is so. A letter says where the criticism can be so at all.

```text
4448 states of the world and the proposal

How things may be:
  A there is one, and it can be settled
  B there is one, it can't be settled, and that can be shown
  C there is one, it can't be settled, nor that be shown
  D there is none, and it can be settled
  E there is none, it can't be settled, and that can be shown
  F there is none, it can't be settled, nor that be shown

The least that forces each change:
  reject the proposal                      clash, or false, or none
  withdraw the argument as it stands       clash, or gap, or false, or none
  stop calling it proved                   clash + says-proved, or gap + says-proved, or false + says-proved, or unproved + says-proved, or rival + says-proved, or none + says-proved, or unsettled + says-proved
  stop calling it the only one             rival + says-only
  stop saying that it covers every case    hole + says-all
  set it beside the rival and compare      rival
  end the search for an ethic              none
  give up proof, and compare instead       unsettled
  change the way of searching              wrongs

Must a criticism bring something better?
  changes something by itself, whatever the proposal claims: clash, gap, false, rival, none, unsettled, wrongs
  can be so where there is nothing better to bring:          clash, gap, false, unproved, rival, hole, none, unsettled, wrongs
  a criticism that has shown nothing changes:                nothing
  the same with a rival at the same standard:                set it beside the rival and compare

What the ethics that may be right say of the search (6 of 16 are left):
  hinder others by force                                     permitted by 0: forbidden by all
  not search oneself                                         permitted by 3: not settled
  let oneself die                                            permitted by 4: not settled
  take another's means where nothing else keeps one alive    permitted by 4: not settled
  of those that forbid letting oneself die, 2 of 2 permit taking another's means

Kinds of criticism, where each can be so, and what it changes:
  Two premises contradict each other
    ABCDEF  reject the proposal; withdraw the argument as it stands
  A step doesn't follow, or a word changes its meaning
    ABCDEF  withdraw the argument as it stands
  The same, of a proposal that calls itself proved
    ABCDEF  withdraw the argument as it stands; stop calling it proved
  A premise is false, shown by proof or from what the proposer grants
    ABCDEF  reject the proposal; withdraw the argument as it stands
  A premise isn't proved, and the proposal says that it is
    ABCDEF  stop calling it proved
  A premise isn't proved, and the proposal says so itself
    ABCDEF  nothing
  Another proposal does as well by the same standard, and this one calls itself the only one
    ABCDEF  stop calling it the only one; set it beside the rival and compare
  Another proposal does as well by the same standard
    ABCDEF  set it beside the rival and compare
  Another proposal, held to a lower standard or to none
    ABCDEF  nothing
  It says nothing about a case, and claims to cover all
    ABCDEF  stop saying that it covers every case
  It says nothing about a case
    ABCDEF  nothing
  Its verdict seems wrong, and nothing more
    ABCDEF  nothing
  Its verdict seems wrong, and a rival at the same standard avoids it
    ABCDEF  set it beside the rival and compare
  It could be wrong
    ABCDEF  nothing
  I don't accept that premise
    ABCDEF  nothing
  Look who says it, or why
    ABCDEF  nothing
            it denies what raising it supposes: reasons decide, and not who gives them
  There is no ethic for everybody, with a proof
    ---D--  reject the proposal; withdraw the argument as it stands; end the search for an ethic
  There is no ethic for everybody, without one
    ABCDEF  nothing
  It can't be settled, with a proof
    -B--E-  give up proof, and compare instead
  It can't be settled, without one
    ABCDEF  nothing
  This way of searching wrongs somebody, by a norm that is accepted
    ABCDEF  change the way of searching
  Nobody ought to propose, criticise or search
    ABCDEF  nothing
            it denies what raising it supposes: proposals may be made, objected to and changed
  Reasons decide nothing, or nobody can know anything
    ABCDEF  nothing
            it denies what raising it supposes: somebody can follow a reason, and there is somebody to give it to
  A contradiction is no objection
    ABCDEF  nothing
            it denies what raising it supposes: a thing and its contrary aren't both so
```

**What it says about the truth.** Most kinds of criticism can be so in all six worlds. So which ones count doesn't depend on whether there is such an ethic, and nobody has to know that first. Two kinds do depend on it, "there is none" and "it can't be settled", and these need a proof.

## Norms for criticising

They hold for whoever takes part in looking for such an ethic. They follow from the standard above, and are no commands to anybody else.

1. **Show something, or bring a rival at the same standard.** One of the two is needed. A criticism that does neither asks for nothing.
2. **Ask only for the change that it forces.** A gap in an argument doesn't show that its conclusion is false.
3. **A rival comes with its own premises,** and is held to the standard that it holds the other to.
4. **Say what is assumed.** A premise that is named as one is no error. Calling it proved is.
5. **Don't ask others to stop looking** unless you have shown that there is nothing to find. You may ask them to look *in another way*, if theirs wrongs somebody.
6. **Unanswered isn't refuted, and dismissed isn't false.** What changes nothing now is kept in a list, since it may show where to look, and may be shown later.
7. **The same goes for the defence.** "You haven't refuted it" doesn't show that a proposal is right, and gives nobody leave to force it on others.

## Four ideas that didn't hold up, or only in part

They came up while this was made, and are here so that nobody has to try them again.

- *"Every criticism must bring an improvement."* Half of it holds. **It holds for whatever has shown nothing:** "it seems wrong", "I don't accept that", "it could be wrong" change nothing until they bring a rival at the same standard. It doesn't hold for what has shown something, and that goes for all nine things that can be shown and not only for a contradiction: each can be so where there is no right ethic to bring instead (see the table). To ask for a repair there would keep what was shown to be wrong for as long as nobody has a better one (`repair_shelters`). Nor is it needed: what was shown names what to change, and whatever decides against one proposal leaves fewer, with the right one still among them (`narrows`).
- *"Only an a priori criticism can refute."* It has to be decisive, and that is something else. What the proposer grants is enough, and so is a plain fact against a premise about facts.
- *"Which criticisms are allowed depends on whether there is such an ethic."* It can't, since nobody knows that beforehand. The table shows that it needn't.
- *"To look for the ethic can never be wrong."* That there is an ethic that forbids some ways of looking, or puts a limit on what it may cost, contradicts nothing. But it would have to be shown, and that is looking.

## What the search asks of people

Whoever sees that there may be an ethic for everybody: do they owe the search something? Go through the ethics that may be right, by what they permit. One more thing is supposed here, and it is a premise: *a norm binds only whom it leaves able to look for it and check it*, whatever others may do (R38 of Asteroid Ethics).

- **To hinder the search by force is permitted by none of them** (`no_leave_to_hinder`). That can be said now, whatever is found later. It may be stopped as far as any use of others' bodies and means may be. A bad argument, a refusal to help, or giving up one's own search hinders nobody.
- **That one has to search isn't shown** (`not_yet_a_duty`). Some of the ethics that may be right ask for it, and some don't. To take the possible duty for a real one is a wager, and the same wager would forbid the search as well, for an ethic that may forbid it.
- **Nor that one has to stay alive for it.** And whoever adds that duty gets more than it asked for: if one has to stay alive, may do what one has to, and nothing but another's bread is left, one may take it (`must_live_may_take`). That is the exception for hunger again, and this time for whoever says that it is searching.
- **Nor does understanding the idea put anybody under it**, at least for whoever holds that duties come from what one has done (R31).

What may be said instead: *whoever claims any norm for everybody has a reason to keep the search open*, since it asks others to follow what they may check. And whoever wants the search to go on may agree with others to pay for it, keep its records and guard it. If nothing can ever be settled (C and F), a duty to go on until there is a result would never end; an agreement can say when it does.

*Machines.* One that can look for the ethic by reasons can follow reasons. Then it is one of those the ethic would be for, and the work isn't pointless without anybody else.

## Applied to the criticisms of Asteroid Ethics

See [sorted.md](sorted.md): nothing known rejects the model now, several of its premises face a rival at the same standard, and a bare "this seems wrong" needs no more than a place in the list.

## Limits

- **What was shown is an input.** Whether an argument really shows a clash or a gap is the work itself, and no table does it.
- *Clash* is said of the proposal as a whole. What is left after a premise is dropped is a new proposal.
- *"The same standard"* has to be named by whoever compares: the same tests, and the premises listed on both sides.
- An argument that starts from the four suppositions and derives a contradiction from them would hit every proposal and every criticism alike. It would count, and isn't modelled.
- A clear case that seems wrong to nearly everybody is no proof here. Whoever thinks that such cases can show something has to say how; then they enter as a premise. The project's own rule for them is [#165](../docs/premises.md).
- This model is a proposal too, and is open to criticism by its own standard.
