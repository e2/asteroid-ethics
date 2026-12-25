# ae: the checks behind Asteroid Ethics

One command-line tool, two models:
- **`ae justify`**, the justification model (`../docs/justification.md`): every norm for two or three
  robots over short histories, put to the self-application test, with a witness for every refutation;
- **`ae report`** and its relatives, the kernel engine (`../docs/kernel.md`): robots, some of them
  dysfunctional, coordinating under the derived rules. Every strategy of the dysfunctional units and every
  option of the functional ones are counted exactly.

```
cargo build --release
./target/release/ae report --ablations 3            # every outcome at h=3, and each rule switched off
./target/release/ae report --nf 3 --classes 1 2     # other worlds: see the options below
./target/release/ae justify                         # the claim in two parts: bodies, and the good if reliance holds (../docs/justification.md)
./target/release/ae justify --standard later        # a rival standard: later|all|neither|authority|actual|shared
./target/release/ae justify --defence              # answerability with defence (one degree of force)
./target/release/ae justify reflexive               # every standard put to its own test, defence, and survival as corroboration
./target/release/ae justify exec-table              # the test's verdict, standard by standard at 1-4 rounds, to compare with Lean's (lean/exec_table.txt)
./target/release/ae justify --rounds 4 closed       # the enumeration against the Lean proof's definitions
./target/release/ae justify --rounds 4 horizon      # verdicts at horizons 1..4, as a finite-state function
./target/release/ae justify --copyable              # a world switch: the good can be copied (IP)
./target/release/ae justify --gifts                 # a world switch: changes of control may be gifts
./target/release/ae justify reliance                # is reliance forced? room against far goods
./target/release/ae justify force                   # degrees of force: readings, enforceability, every waiver, threats
./target/release/ae justify --credit                # sales on credit: delivery against retention of title
./target/release/ae justify --resets                # resets: does property survive lost memory?
./target/release/ae justify drones                 # drones: readings, possibility, prevention, risk, survival, exchange
./target/release/ae justify fiduciary              # robots acting for human owners: which link is consistent
./target/release/ae justify disputes               # contests and registries without an arbiter
./target/release/ae justify firms                  # limited liability toward creditors, victims and officers
./target/release/ae justify restitution            # two goods: which of an aggressor's goods answer to its victim
./target/release/ae justify --rounds 4 compensation # a destroyed good: is compensation owed, and under which reading?
./target/release/ae justify compensation3          # the same with three goods (about a minute, 4 GB)
./target/release/ae justify --rounds 4 priority     # two victims, one aggressor: which victim gets its goods first?
./target/release/ae justify strangers              # three robots: who may stop an aggression, and who may answer it after the act?
./target/release/ae justify --rounds 4 consequences # may an aggression's degree count what it causes?
./target/release/ae justify promises               # a promise of a future good under two readings of letting go
./target/release/ae justify capability             # giving away, or claiming by need, the means to argue
./target/release/ae justify parties                # three robots: good faith, arbiters, majorities, orders, threats
./target/release/ae justify necessity              # a robot that never held sustenance; the last unit and a surplus
./target/release/ae justify parts                  # a body part arguing doesn't need (a kidney): in the body, and taken out
./target/release/ae justify joint                  # joint ownership by agreement: pooling a good with the other
./target/release/ae justify labour                 # labour or first possession: does a worked good stay its worker's when dropped?
./target/release/ae justify fraud                  # does a gift obtained by a false statement let the good go?
./target/release/ae justify imposed                # does a gift need its receiver's acceptance?
./target/release/ae justify burdens                # a good that costs its holder: consent, negligence
./target/release/ae justify sale                   # may a non-holder take a held good if it pays?
./target/release/ae justify reach                  # how far dependence reaches: chains of needs, substitutes (AE.Reach)
./target/release/ae justify duties                 # directed duties over time slots: refuted only where they crowd out arguing
./target/release/ae justify premises                # the standards, world switches, readings and premises
./target/release/ae reach [--maxd D]                # closure: does the result hold for every horizon?
./target/release/ae example 3 "seized"              # one scenario whose conclusion contains the text
./target/release/ae table 2 > rows.tsv              # parameters x outcome x failure atoms x count
./target/release/ae variation world                 # world, mistakes, deviations, sampled, coalition, defence, evidence, authority, coverage, deterrable, custody, revision, dominance, conventions, mixed, drones, fleets
./target/release/ae evidence 2 1 3                  # rules of proof without a shared record (2F, 1 D, h=3)
./target/release/ae revision 2 2 2                  # revision of findings with colluding Ds (2F, 2 D, h=2)
./target/release/ae sim --seed 7                     # one random run, animated: robots mining a shrinking asteroid
./target/release/ae sim --seed 7 --preempt first     # the same world where robots strike first: every run fails
./target/release/ae sim --seed 7 --h 8 --step         # 8 shifts, one at a time: space for the next, b back, c plays on, q to the end
./target/release/ae sim --record private --pick typical  # runs shown as often as they occur among the scenarios (approximately)
                                                    # a run that breaks a claim of the model ends with a note to report it
./target/release/ae sample --nf 6 --nd 2 --classes 1 --h 3 --stories 1000   # sampled stories in a world too large to search; --replay K tells one
./target/release/ae sample --nf 4 --h 4 --stories 2000 --reference-world 2 4  # confirm a sample's signatures against 2F 1D h=4 (33 min, 6.3 GB)
./target/release/ae sample --record private --h 3 --stories 200000 --estimate --check  # weighted stories: estimates with standard errors, beside the exhaustive count
./target/release/ae sample --nf 4 --record private --h 4 --stories 100000 --estimate --resample 50  # the same, resampled each round: for long horizons
./target/release/ae sim --scenes                     # the engine's parts to look at, one by one: contracts, pardons, a slow court, drones sold ...
./target/release/ae sim --scene drone-sold           # one of them; any other option can be added
./target/release/ae sim --showcase                   # 4 miners, radiation faults, threats, 8 shifts, the eventful turns favoured
./target/release/ae sim --showcase --hunt dismantle  # seeds whose run mentions the text (log or verdict), for picking clips
./target/release/ae sim --seed 4 --vs "--preempt first"  # the same seed under these rules and with the options added, side by side
./target/release/ae sim --seed 4 --vs "--surcharge on"  # restitution and compensation beside a surcharge (victims take as much again)
./target/release/ae sim --seed 4 --vs "--surcharge on" --cast out.cast  # write an asciicast (fixed size, exact timing); then e.g.
agg --idle-time-limit 10 --last-frame-duration 8 out.cast out.gif    # agg's default 5 s idle limit would cut the intro
./target/release/ae sim --seed 5 --vs "--no-compensate"  # victims paid for lost work (a convention) beside not
./target/release/ae sim --mixed                        # two miners reading one rule differently: own readings feud, common ground doesn't (#51)
./target/release/ae sim --vs "--surcharge on" --hunt surcharge  # with --vs, --hunt searches the second run and lists both
./target/release/ae colony --seed 1                  # a small roguelike world: robots, drones and goods, an open room, homesteads, characters that wear out
./target/release/ae colony --seed 1 --log a.log      # its log: every act a line, with what came of it and the ledger's row
./target/release/ae colony --replay a.log --until 40 # play a log again, edited or not; from turn 40 the characters go on by themselves
./target/release/ae colony --survey 200              # 200 worlds: the cases no row was found for, the hard ones, and where to see each
cargo test --release                                # justice properties (src/justice.rs), the justification model's
                                                    # golden files, the engine at one round (about a minute)
AE_GOLDEN_ALL=1 cargo test --release                # also the survival studies and longer engine runs (minutes)
cargo test --release --test justice -- --ignored    # justice properties with two aggressors (minutes)
```

Options (every command): `--nf N --nd N --nl N --classes C --j3 ORDER --without A8|K2|K7|J3`
`--record possession|violent|private --prepared on|off --late on|off --slips N --pledge N`
`--drone M --custody begun|future|custodial --commission on|off --drones N --fiduciary on|off --custodians owner|anyone --transfer on|off --price on|off`
`--defence all|choice|hired --surcharge on|off --disguise off|speech|author --staged on|off --preempt off|first|always|armed|may --burdens off|instrument|contact --spread on|off --consequence on|off --strength N --delay on|off --wills on|off --ostracism on|off --admission on|off`.
Threads: `RAYON_NUM_THREADS`. Large runs need a lot of memory; cap them with `ulimit -v`.

## Modules, in dependency order

| module | contents |
|---|---|
| `params` | `Params` (the world and the switchable rules), `Rule`, `Rules`, `Record`, command-line parsing |
| `grammar` | the meta-proposal grammar: verdicts and what accepting an item does to a unit |
| `ctx` | `Ctx` = params + derived masks. Norms are bits of a `u128`; safety, prudence (J3), splits, waivers, wills, lapses, circles |
| `state` | `State` (`Copy`, hashable), history flags, moves |
| `engine` | one round: `enforce_options`, `f_options`, `d_choices`, the stages `answer` → `propose` → `strike_d` → `f_strikes` → `slip` → `aftermath`, and `step` |
| `outcome` | `Outcome` (failure atoms as bits, `Success`, losses, gap) and its wording |
| `search` | exact counts (`run`, parallel), `reach` (closure), `example` (traces), report text |
| `sim` | `ae sim`: one random run through the engine's options (drawn a level at a time, each a step `round_moves` lists), drawn in the terminal a frame per action (typed out, after an opening legend), with plain-word events and verdict, an ore ledger kept by the display (stakes, mining that halves for a robot that acts, restitution, compensation to victims for lost work, a convention; defenders who lost nothing bear their own cost; a surcharge), a ledger test that ore is never made or lost, and the exhaustive count as a footer where it is small (`--seed`, `--h`, `--speed`, `--pick options\|outcomes\|drama`, `--showcase`, `--rogues-mine`, `--no-compensate`, `--plain`, `--speed`, `--type`, `--intro`, `--cast FILE`, `--end`, `--count`, `--no-count`; `--hunt TEXT --tries N --max N` lists matching seeds; `--vs "OPTIONS"` splits the screen; `--mixed` shows two readings of one rule, own readings beside common ground (#51); a rules card heads every frame, with only what differs from the defaults) |
| `colony`, `colony_law`, `colony_mind`, `colony_play` | `ae colony`: a small roguelike world, apart from the engine: a map with ore, plots and an open room; robots that wear out into drones and goods or are mended; homesteading, sale, gifts, wills, guards, force, holding, silencing, custody, salvage. Each act is a line of text and the world follows from the acts, so a log replays exactly and an edited one is another history. The rules are written by hand from the ledger, each line citing its row; what no row was found for is logged as `review` |
| `report` | kernel reports and the golden engine jobs |
| `experiments` | the studies of docs/kernel.md §9 |
| `evidence` | the rules of proof without a shared record (a separate model) |
| `sample` | sampled stories in worlds too large to search: casts of characters, at most one act out of character, invariants and signatures (`ae sample`, `ae variation sampled`, kernel.md §9.17) |
| `deviation` | single deviations: every functional unit in character but one unit, once, compared with the same round in character (`ae variation deviations`, kernel.md §9.16) |
| `mixed` | robots that read one convention differently, in one world: own readings, common ground, prior agreement (`ae variation mixed`, a separate model; docs/kernel.md §9.14) |
| `force` | degrees of force (../docs/justification.md §4): proportionality and agents who can't argue |
| `justify` | the justification model (../docs/justification.md): two robots, every norm for both bodies and one good, answerability and its rivals, the self-application test, copyable goods, viability through the engine, and the check against ../lean/Justify.lean |
| `priority` | an aggressor and two victims: which order among the victims passes (`ae justify priority`, #56) |
| `restitution` | two or three goods, with values: which of an aggressor's goods answer to its victim (`ae justify restitution`), and compensation for a destroyed one, up to the damage (`ae justify compensation`, `compensation3`) |
| `strangers` | three robots, degrees of force: whom an aggressor's exemption is against (`ae justify strangers`) |
| `parties` | three robots: good faith, arbiters, majorities, orders, threats (`ae justify parties`) |
| `necessity` | units of sustenance: the last unit and a surplus, under two readings of prevention (`ae justify necessity`) |
| `justice` | the justice properties E1–E5 the engine's steps must satisfy (docs/kernel.md §8.1) |
| `table` | TSV rows: every parameter as a column, every failure atom as a 0/1 column |

### What carries a claim

Every module but one supports a claim of the docs, and a change to it can change a result:
- **the justification model**: `justify`, `characterise`, `openness`, `force`, `necessity`, `parties`,
  `restitution`, `priority`, `strangers`, `consequences`, `burdens`. Each backs results of
  docs/premises.md, its reports are pinned by golden files, and most have Lean counterparts;
- **the kernel engine and its studies**: `params`, `grammar`, `ctx`, `state`, `engine`, `outcome`,
  `search`, `justice`, `evidence`, `experiments`, `deviation`, `dominance`, `mixed`, `custody`, `sample`
  (docs/kernel.md);
- **plumbing**: `main`, `lib`, `report`, `table`.

`sim` (`ae sim`, the animated run) is for showing, not proving: no result, golden file or estimate depends
on it, and it may change freely. It draws its runs through the engine's own options, so what it shows is a
scenario of the engine, but its ore ledger, characters and display are its own. `colony` (`ae colony`) proves
even less: its rules are a reading of the ledger, not its checks, so a case it logs for review is a question
to take to the ledger, and nothing it shows is evidence for an answer. The test
`no_claim_rests_on_the_simulator` keeps it so: no module but `main` uses them, and neither premises.md
nor assurance.md cites them.

## Invariants the code relies on

- Units: F1..Fn are `0..nf`, then the agents: lawful units, then Ds (at most 2 agents); unit sets are
  `u8` masks. Per-agent arrays are indexed by agent number (`ctx.agent_list()`; `ctx.ds_list()` for Ds).
- A norm is bit `((holder*nu + bound)*2 + kind)*classes + class` of a `u128`.
- `State` holds what later rounds or the conclusion read, and nothing else: an extra field splits equal
  states and multiplies the work (it also changes "distinct end states" in the golden files).
- Counts are `u128` (2F at h=4 reaches 3.4·10^17).
- Two outcomes are equal iff their text is equal: a field the text does not show must be zeroed (see
  `conclusion`).
- No decision of a functional unit may depend on knowing which units are functional (no common
  knowledge). `ctx.fs` says which units follow the kernel, and the conclusion judges from outside.

## Golden files

`tests/golden/engine_*.txt` start with the command that makes them (`# report ARGS`); the jobs are listed in
`report::JOBS`. `variation_NAME.txt` is `ae variation NAME`. After a deliberate change, delete the files it
affects and run `ae write-golden tests/golden`, which writes only the missing ones.
