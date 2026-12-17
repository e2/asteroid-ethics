<!-- Part of the justification model: ../justification.md is the index. -->

## 5. Every horizon: the closed form and its proof

Let r(h) be who would hold the good after h without force. A holder keeps the good until it releases
it, and a good nobody is entitled to passes to whoever takes it up. Under answerability:
1. **A dialogue standing on the good counts if and only if its robot is r where it begins.**
2. **Wherever the good is held, r's counted dialogue covers the point, and every counted dialogue in
   force there is r's.** With exclusive means, the verdict there is r, which is AE's possession, and
   nothing else.

`lean/Justify.lean` proves both for histories of any length, any number of robots and any number of
goods: `counts_iff` and `verdict` for one good, `countsS_iff` and `verdictS` for several. A dialogue may
stand on any set of the goods its robot holds. It counts if and only if its robot is r for every one of
them, and each good's verdict is its own r. So goods don't interact: standing on several at once gains
nothing that standing on each would not. Robots and goods are arbitrary types, so the proof covers every
finite population at once.
`self_ownership` is the same theorem for a body: a track that starts with its own robot before the first
round and is never empty-handed, since someone always controls a body. Its robot's dialogue covers it at
every point, and every counted dialogue in force there is its own.
- it uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and no `sorry`;
- check it with `lean lean/Justify.lean`.

The link to Rust is checked, not proved; a proof would need a verified Rust. In three steps:
- `ae justify closed` checks the Rust enumeration against the Lean definitions, also under gifts, credit
  and resets;
- the executable Lean model, which follows the Rust algorithm (greedy counting in order of start),
  provably counts exactly the dialogues `counts_iff` says, on every good track of any length with up to
  three robots (`exec_counts_iff`); written for any number of robots, the same algorithm does too
  (`execN_counts_iff`), and its three-robot instance is checked to be `AE.Exec`'s (`execN_agrees`);
- the executable model and Rust agree on the self-application test (§4).

`ae justify closed` checks:
- which dialogues count;
- every requirement keeping AE's verdict;
- every use being covered.

It agrees at 1–4 rounds (45,242 dialogues at 4). `ae justify horizon` shows the verdict is a function
of 72 states, with none new after round 3, at 1–5 rounds.

**The characterisation, as stated.** The prose calls R1 and R4 derived. What Lean proves is uniqueness
under two hypotheses, and a reader should see them as formulas, not only as glosses:

```lean
def SelfApplication (sel : Hist R → Nat → Prop) : Prop :=
  ∀ (q : Hist R) (x : R), holder (q.drop (q.length - 1)) = some x → ∀ k, k < q.length →
    ¬ lets x (q.drop k) (q.length - 1 - k) → ∀ y, (coversAt q (sel q) k y ↔ y = x)

def Openness (inF : List ρ → Nat → Nat → Prop) (sel : List ρ → Nat → Prop) : Prop :=
  ∀ (q : List ρ) (x : R), holder ((q.map hold).drop (q.length - 1)) = some x → ∀ k, k < q.length →
    ¬ lets x ((q.map hold).drop k) (q.length - 1 - k) → ∀ y, (coversL hold inF q (sel q) k y ↔ y = x)
```

`SelfApplication` says: on every history, the robot that holds the good in the first round is covered,
alone, by the counted dialogues at every later point until it lets go. That is the possession verdict at
the first holder, and it is how the test is formalised: the proposer stands on the good and must be left
it. The universal quantifier applies it to every history, suffixes included, which is what "applied from a
proposal on" amounts to. There is no separate conjunct that the standard on the whole history equals the
standard on a suffix. `FreshStart` is the structural half: once earlier dialogues have lapsed, counting
starts afresh, a time-invariance of when counting begins. `Openness` is the same exclusive cover for any
lapse rule, with `Begins` and `EndsByR5`.

So the claim is conditional, and should be read so. Given exclusive first-holder cover until letting go,
propagated by fresh start, answerability's verdict is the only one (`characterise`, `answerability_unique`),
and R4 is the only lapse rule (`openness`, `r4_unique`). The same holds for any number of goods, for
standards that make one good's verdict depend on every good's history ("whoever holds more goods"): a
standard is then a family, one per good, each reading the joint history, and the test and fresh start are
stated good by good, a split cutting every good at the same round. These are instances of `Openness` and
`FreshStartL`, whose round can be the joint holding, so `openness` gives first possession on every good
(`characteriseS`), and answerability read good by good meets both (`answerabilityS_conditions`,
`answerabilityS_unique`). Each hypothesis is needed (`fresh_start_needed`,
`test_needed`, `openness_needed`), and so is the word "alone": weakened to "the first holder is covered",
the test is met by every dialogue counting, which starts afresh and covers a taker beside the holder
(`covered_admits_every`). "Alone" is the weakened test plus the
demand that some verdict refute no counted dialogue, read with exclusive presuppositions (R2)
(`covered_survives_alone`, via `alone_of_rivalry`). That demand holds exactly where at most one robot is
covered, so it restates "alone" as a condition on the standard, no two counted dialogues in conflict; it
doesn't derive it from anything weaker. Every dialogue counting breaks it (`every_no_verdict`). What is derived is that nothing beyond these hypotheses is needed: no
order of standards, no pairwise rule, no neutrality between robots. What is not derived is the hypothesis
itself, which states, for the first holder, what the proposer's dialogue presupposes. "Neither mentions
property" is true of the words "property" and "title", not of the content: the hypothesis mentions holding
and letting go.
