<!-- Part of the justification model: ../justification.md is the index. -->

## 2. The model

**World.** Two robots, A and B, each with a body, and one good. A history records, round by round, who
controls A's body, who controls B's body and who holds the good. `[AB_ BBA]` means: first each robot
controls its own body and nobody holds the good; then B controls both bodies and A holds the good.

**Norms.** A norm says who may use each resource after each history: A, B, anyone, or no one. (In the
kernel engine, kernel.md §2, a "norm" is something else: a directed promise between units.) Every
such norm is a candidate. With 3 rounds there are 1,884 histories and 4^5652 norms.

**Dialogues.**
- Robot x argues from some round, or from before the first round.
- It uses its body and, under `reliance`, the good it holds then.
- Proposing presupposes that no one else may use these means while the dialogue goes on, which is
  until x lets the good go. A body is never let go.
- A robot whose body another controls can't argue, but under answerability the dialogue it *could* have
  begun counts: another controls a body only by force.

**Refutation.** A norm is refuted if it forbids, at some history, what a counted dialogue presupposes
there. The survivors at each history are what every unrefuted norm may say.

**Standards** (`--standard`): which dialogues count. AE's standard is answerability. Each rival drops
or replaces one part of it:

| Standard | Which dialogues count |
|---|---|
| `answerability` | every dialogue, actual or counterfactual; of two that conflict, the earlier |
| `later` | of two that conflict, the later |
| `all` | both |
| `neither` | neither: a conflict is undecidable |
| `authority` | the one A takes part in |
| `actual` | only actual dialogues, begun in the last round |
| `shared` | every one, but anyone may use a participant's means meanwhile |

**A reading** (`--defence`): a robot that uses means another's counted dialogue protects can't count on its
own body meanwhile. The model has one degree of force, taking control, and with one degree forfeiture and
proportionate defence coincide (the window with k = 1, §4).

**A world switch** (`--copyable`): the good can be copied. Both robots may hold it at once (`*` in a
history), and using a copy doesn't stop the other using its own. So a dialogue standing on a copy
presupposes only that its holder may use it ("it or anyone"), not that no one else may. A robot lets go
when it drops its copy. Taking someone's only copy is still a wrong in the sense that a rule giving the
good to the taker alone is refuted; but even a single holder's use is left open between it and "anyone",
since others could copy instead of taking. The switch models goods whose use never excludes others.

**A world switch** (`--gifts`, up to 3 rounds): a round's changes of control may be gifts of whoever had
control (`>` in a history). A gift of the good is its holder letting it go to the receiver. A gift with
no change of control is a declaration.

**A world switch** (`--credit`, up to 3 rounds): a holder may give the good on credit (`?`), and the
receiver may pay later (`$`). Two readings of letting go: *delivery*, where a gift on credit is let go at
once, and *retention* (`--retain`), where it is let go only when the receiver pays while holding it.

**A world switch** (`--resets`, up to 3 rounds): a robot may be reset (`A~`), losing the memory of its
dialogues. Two readings: *persistence*, where a reset changes nothing, and *lapse* (`--lapse`), where it
ends the robot's dialogues as if it had let go of what it held. The test's proposer is the robot, which is
its body; a reset isn't letting go.

**Worlds that need no switch.**
- *Abundance:* more goods change nothing. The verdict for each good depends on its own history alone, for
  any number of goods (`verdictS`, §5).
- *Remote bodies:* the model has no places. A body is a means only its robot argues with, wherever it is.
- *More robots:* the closed form is proved for any number (§5), and the self-application test is checked
  for three (§4). A majority isn't a standard here: the robots who would vote don't stand on the good, so
  their dialogues presuppose nothing about it; only its holder's do.
