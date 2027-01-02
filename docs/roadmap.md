# Roadmap

*A proposal of 30 December 2026, for the author to change. Dates suppose one person, working part of the time. Whatever depends on others (reviewers, funders, customers) can't be promised, and is marked so.*

## Where it stands

- **Bodies:** whoever claims a rule to be right for all has granted that each body is its robot's. The case is strong.
- **Goods:** first use gives title on premises that can be refused, and each refusal has a named price ([core.md](core.md), section 7).
- **Checks:** every result in the small model has a proof or an exhaustive check, and the whole can be rerun with one command.
- **What is missing:** *nobody outside has reviewed it.* Over a hundred choices were adopted by an AI, and only the author has reviewed them ([decisions.md](decisions.md)). No proof makes up for that.

So the next step isn't more results. It is to make a small part firm, and to have it attacked by people who want it to fail.

## 1. Make it reviewable (January to February 2027)

| Step | Done when |
|---|---|
| *Done on 31 December 2026, as a whole:* the author goes through the choices that others rest on, first those marked in [decisions.md](decisions.md) as bearing the most | each is confirmed, changed or thrown out |
| The small model is frozen: twelve premises, twenty-odd results, one page of costs | a tagged version that reviewers can cite, with a DOI from an archive |
| *Done on 30 December 2026:* the small model has a Lean file of its own, [`lean/Small.lean`](../lean/Small.lean), some 570 lines. **Next: go through the big file for theorems whose premises can't be met together,** as two were found (#490) | a Lean reader can go through it in an afternoon |
| The part that an AI had in it is written down plainly | a reviewer finds it in the paper and not by surprise. Most venues ask, and some restrict it |

*What not to do meanwhile:* add premises, or widen the model. An error found is always welcome.

## 2. Outside review (from February 2027; depends on others)

Three papers, not one. Each has its own readers, and none has to carry the others.

| Paper | What it claims | For whom |
|---|---|---|
| **A. The argument** ([paper-short.md](paper-short.md)) | what a claim that a rule is right grants, and what property takes besides | philosophers of rights, and libertarians on both sides of the debate |
| **B. The method** | a moral theory can be tested as software is: rivals enumerated, clashes between verdicts found, errors listed ([patterns.md](patterns.md)). *It holds whether or not A does* | logic, formal ethics, proof assistants |
| **C. Rules between strangers' agents** ([without-agreement.md](without-agreement.md)) | what two agents without a common owner, court or contract may do to each other | AI and multi-agent research |

**In this order:**
1. **One Lean reviewer** for the frozen file. The question is small: do the statements say what the prose says? The [review guide](review-guide.md) has it ready.
2. **Two or three philosophers, by letter,** a critic among them. One page, one question each: *which premise do you refuse?* The people whose work is discussed in [literature.md](literature.md) come first, since they have something at stake, and are owed a check of how they are quoted.
3. **A conference for B.** *Shelved for now by the author, 30 December 2026.* [DEON 2027](https://philevents.org/event/show/152757), on deontic logic, takes abstracts until 5 March and papers of up to 15 pages until 12 March 2027. It meets in Hangzhou from 29 June to 1 July. That is tight: if the frozen file isn't there by mid-February, it is better to wait for the next one. ITP, on theorem proving, is the other; its dates for 2027 still have to be confirmed.
4. **A journal for A,** after the letters. A journal close to the debate knows the literature, and one far from it is the harder test. The second is worth more. *Which journals take it, and what they say on the use of AI, has to be looked up for each.*

**What would count.** A premise shown to be false, or two that clash, is the best thing that can come of it, and gets fixed or ends the claim. "I refuse premise 3" is what we expect. "It is repugnant" is on our list already ([criticism 9](criticisms.md)). *If ten people have been asked and nobody has answered by the autumn,* the text is at fault: rewrite A at half the length.

## 3. What to build on it (from summer 2027)

In the order in which they would help the rest:

1. **An economic model beside this one:** prices, guards, bonds, attackers that adapt ([open question 028](open.md)). It says what keeping the rules costs. It is never a ground for them.
2. **A second implementation, by somebody else,** from the text alone. Nothing shows better whether the text says what the program does.
3. **A record that two systems can read:** who did what to whom, and what follows. Only once somebody wants to use it.
4. **The question whether people are robots here** ([§11](justification/11-transfer.md)), written up for lawyers and ethicists.

## 4. What could become a business

The model needn't be right for the method to be useful. That matters, since *whoever sells a verdict has a reason not to look for its faults.* So the first of these comes first.

| | What is sold | Who might pay | First test, cheap | What tells against it |
|---|---|---|---|---|
| **A. Clash-finding in rule sets** *(recommended)* | a company's own rules (what its AI agents may do, who may approve what) put into one table; the cases where two rules disagree, and those that no rule covers | teams that let AI agents act for them; compliance | one real policy, for free or for little: did it find a clash they didn't know of, and did they change something? | it is consulting at first, and scales only with a tool |
| **B. A conduct check for agents** | a library: "may my agent do this to that one?", with the reason | makers of agents that meet strangers' agents | an open version with the two tables; does anybody install it? | the law decides and not we; it has to give way to local law |
| **C. Who owes what, between agents** | records and a first finding when two agents fall out | marketplaces, payment and escrow services | ten disputes from public cases, worked through and shown to one marketplace | needs both sides to agree on it, so it is slow to start |
| **D. A world to play or to teach with** | the colony, as a game or for classes | teachers, players | one class, one evening | small market; good for being known |

**Before any company:** five talks with people who have the problem in A, and one paid piece of work. If nobody has the problem, stop. *Kept apart in any case:* the proofs and the texts stay open, no customer has a say in a verdict, and nothing sold is called legal advice.

## 5. What would end the project, or a part of it

- Two premises of the small model clash, and no mend is found that isn't made for the purpose.
- A reviewer shows that a definition carries the conclusion, beyond what [criticism 1](criticisms.md) already grants. Then A becomes an analysis and not a derivation, and B stands.
- Nobody uses A or B of section 4 after an honest try. Then it is a piece of research, which is what it set out to be.
