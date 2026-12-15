# Open questions

What the model doesn't decide yet, one entry per question, with what has narrowed it. The working notes are
kept locally in `issues/`, which isn't versioned; this file is their tracked summary. Results are numbered
as in premises.md.

| # | Question | Kind | Where it stands |
|---|---|---|---|
| 001 | Who answers for an act done under deception? Duress moves responsibility to the threatener (#25); deception has no counterpart | gap | **done** (#50, `ae justify parties`, deceptions): the deceived hand answers under every reading, since it used another's means (#36); the deceiver answers too only under the authorship reading (C5), as in the engine's `--disguise author` (kernel.md §9.12). Fraud passing title is a convention (C8) |
| 002 | Is harm graded by its consequences, not only by the act's degree? | gap | **mostly done**. Grading a taking that silences its victim as a strike is a convention, and counting a need as an aggression is refuted (#38, C11). Burdens: the receiver's consent is required under R14, and whether a holder answers for a spread is a convention (#40, C12). In the engine, burdens imposed or spreading make nothing fail, because the kernel counts no lost dialogue (kernel.md §9.3). In the engine, contact graded by consequence (`--consequence on`) is identical to instrument, so C11 and R14 are one premise for burdens (kernel.md §9.3). **Done** |
| 003 | Outlaw rules: a killer forfeits all protection permanently, or anyone may strike it at any later time | unchecked | **done** (#44): for any aggression it is punishment, refuted; for a killer it is estoppel at the top degree, consistent only under R7′, refuted under proportion over time (`outlaw_lasting`, `outlaw_fails_sum`); strangers are C10 |
| 004 | What happens to a claim when no heir is left? | design choice | **done** (kernel.md §3.5): the wrong stands (R1, and death is no release under R5), enforcement by anyone would be permitted but isn't required, and in the engine no heir means no unit able to enforce is left. So abandoning is just, though not forced |
| 005 | A dominant aggressor: one that grows by taking what others hold | limit of the evidence | **done as a separate model** (#46, kernel.md §9.13): defence by all, answered at once, holds iff the D starts at most two below the coalition; delay and victim-only defence are what let it dominate. In the kernel (`--strength N`) the cut falls at joint strength − 2, as Lean's `at_once` says. With the court sitting every other round (`--delay on`) it falls at joint strength − 4, as `strongEnough_iff` with two moves says (2F: 9.63% fail at strength 2; 3F: none at 2, 21.17% at 3). **Done** |
| 006 | Revision of a finding when it is later disproved | gap | **mostly done** (#45, `ae variation revision`): revision undoes almost every cascade (an innocent still stopped at the end: 0.17–0.60%, not 3.00–11.69%) but frees no fewer Ds, so weaker records still need coverage. With two colluding Ds (`ae revision 2 2 2`, kernel.md §9.6) it undoes less (still stopped: 2.22% and 7.20%, out of 6.48% and 16.35%) and can free a D stopped on a stopped unit's testimony (D-free moves by up to 0.13 points), which `undone_only_on_testimony` allows. So the rule of proof comes first and revision second. One round longer (`ae revision 2 2 3`) isn't attempted: h=2 takes 47 minutes, and a round costs 4 to 35 times more in the evidence runs. **Done** |
| 007 | Liability for force on a mistaken target | unstated property | **done for the engine**: E5 (an honest mistake is repaid, never punished; `tests/justice.rs`). Aggression doesn't depend on belief (#36), and punishment is refuted (#24). Harm beyond the good itself waits on 002 |
| 008 | Negligence | gap | **reduced to 002**: fault decides nothing once punishment is refuted. Whether a holder answers for a hazard it didn't contain is a convention (C12); strict liability is refuted under omission (`strict_refuted_omission`, every length) |
| 009 | Robots that hold different conventions in one world (one reads a promise as binding, another not; C1–C13). Friedman (1994, DF9) predicts conflict where classifications differ | gap | **open**: every world has one convention per question. A mixed world would show whether the kernel's justice holds when parties disagree on what was agreed |

Also open, from the strategy (strategy.md):
- whether proportion over time is forced by anything beyond the test (#39: it isn't by the test);
- Gewirth (1978) and Beyleveld (1991), to check justification.md §8 against the texts (the step summary is
  checked via Fuenmayor and Benzmüller 2018, including their 2019 strong variant); Beyleveld (2012) is open
  access but its host refuses automated download;
- the bridge is decided (justification.md §9): it stays a premise, the one place left for a metaethical
  critic; the analogy with ought-implies-can is the case for accepting it, not a reason to call it logic.
