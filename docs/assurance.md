# What supports each headline claim

For each claim made in the README and the paper's abstract: the Lean theorems that prove it, the Rust
checks and their bounds, what is assumed about how the two match, and the premises beyond the common base.
Result numbers (#n) and premise ids are those of premises.md, which has the full ledger. This file is a
map for reviewers. The citation lint checks that every Lean theorem a row names is cited by the result the
row covers (`assurance_map_agrees_with_the_ledger`); bounds and prose are reviewed by hand.

**Last full reproduction:** `./reproduce.sh --all` at commit b76e25d (2026-12-22, Lean 4.36.0, rustc
1.93.1), in one uninterrupted run of 30 minutes: all 735 Lean theorems of that commit checked with standard axioms only (since then more have been added, 804 in all, which pass the Lean check), every
test that isn't marked ignored passed (one is), and all 93 reports identical to their golden files. The run used the stricter
scripts: `axioms.sh` accepts only Lean's three standard axioms, and `reproduce.sh` stops if a report's command fails.

**Kinds of support.** *Lean*: a theorem, at every length and number of robots unless the row says
otherwise, with only Lean's standard axioms (`lean/axioms.sh`). *Exhaustive*: every history (and, in the
justification model, every rule of the model's form, D3) within the stated bounds. *Sampled*: estimates
from weighted stories, with standard errors (kernel.md §9.17); they can find a failure, not rule one out.
*Engine study*: a share of an exhaustive engine search, corroboration only.

**The common base** of the justification results: R1–R3 (answerability, exclusivity, refutation as
performative contradiction), F1 (a robot argues with its own body) and F2 (role symmetry). R1's
counterfactual dialogue (one prevented by force counts) is part of the definitions for bodies. Each row
names only what it adds. Every justification result also assumes the bridge (a justified rule is one that
passes the test), which premises.md states as a normative premise and divides into what each
result needs of it.

## The justification model

| claim | Lean | exhaustive (Rust) | how Lean and Rust are matched | premises beyond the base |
|---|---|---|---|---|
| each robot owns its body (#1) | `self_ownership`, `passes` | `ae justify`, 2 robots 1–4 rounds | Lean's model is the reference; `ae justify closed` checks the Rust enumeration against Lean's definitions (2 robots, one good, 1–4 rounds) | none |
| the six rival standards fail their own test (#2) | `rivals_every_length`, `*_fails_every` (in `AE.Exec`) | 2 robots 1–4 rounds, 3 robots 1–3 | `AE.Exec` transcribes the standards of `rust/src/justify.rs` by hand; the transcription isn't extracted or proved equal to the Rust | none; the claim is about the six rivals named, not every standard |
| for goods, every standard that passes the test and starts afresh gives answerability's verdict (#32), for any number of goods | `characterise`, `answerability_unique`; `characteriseS`, `answerabilityS_unique` | not needed | none | the test as formalised (`SelfApplication`, with R2), fresh start (R12), F4. Any number of goods, including standards that read every good's history (open question 013, resolved by `characteriseS`) |
| a dialogue stays in force until its robot lets go (#33) | `openness`, `r4_unique` | `ae justify openness`: 256 lapse rules with pauses | `ae justify openness` encodes the lapse rules independently | openness (R13), R5, R12 |
| goods arguing needs belong to whoever holds them (#3) | `no_reliance_fails`, `counts_iff`, `verdict`, `countsS_iff` (any number of goods) | `ae justify reliance` | `exec_counts_iff`: the Rust counting algorithm, transcribed, equals the closed form at every length | F3, R4, R5; R18 excepts one room (#62), and then R16 (#68); taking up and letting go are modelled (D2) |
| goods arguing doesn't need (#4) | `duress_forces_reliance` (with R10); `r_relabel_goods` (R11 reduced to a definition); `argued_from`, `not_argued_from`, `use_protects_iff`, `need_protects_iff`, `publicity_by_use`, `count_agree_iff`, `coarse_self_violation`, `common_protected` (with R16, R17, F9) | `ae justify reliance` | as above | R16 with F9, R10 or R11, or for fiduciary robots F8 |
| discrimination, sovereign and caste rules fail (#23) | `r_rename`, `impartial`, `discrimination_refuted`, `sovereign_refuted` | caste and privilege witnesses in `ae justify` | none | none |
| conflict-freedom and universality give self-ownership with three robots or more; for goods they need freedom to take up, to go on holding, and independence of others' acts, after wrongs too (#61) | `body_unique`, `lawful_unique`, `law_unique`, `thiefKeeps_passes` | none | none | none of R1–R4: the conditions are in the statements |
| title in every room can leave a robot nowhere to argue; one room open to all, by turns in a given order, serves everyone and leaves first possession in the rest; no impartial rule can supply the order (#62) | `tenure_bars`, `forum_secure`, `forum_elsewhere`, `impartial_bars`, `forum_impartial`, `no_bounded_wait`, `bounded_wait` | none | none | R18 |
| permission isn't a claim, and a claim during use isn't title: each step has its own premise (#63) | `liberty_without_claim`, `secure_iff_exclusive`, `peaceful_title`, `security_not_title` | none | none | R19, F4; R1 and R4 for title |
| with fewer units than robots no rule serves everyone, and an impartial rule can't choose (#64) | `all_at_once_iff`, `scarce_unfaulted`, `impartial_serves_none` | none | none | R18, R20 |
| a reserve of one unit fewer than the robots lets title last on everything else (#65) | `reserve_iff`, `reserve_arrival` | none | none | R18, R20 |
| title follows from conditions on single rounds that name no first holder and no duration; force moves nothing, however long it lasts (#66) | `settled_unique`, `settled_needed`, `force_moves_nothing`, `body_settled` | none | none | R19, F4, R21, R5; an unused good is open to all |
| read as letting go, only the entitled robot's silence passes title; each ground heard once bounds the hearings (#67) | `accepted_moves`, `only_entitled_accepts`, `hearings_bounded` | none | none | the readings named |
| a silent robot's body is protected by the need to object, and its goods aren't once a room is open to all (#68) | `objection_protects_iff`, `silent_body_protected`, `forum_frees` | none | none | R19, F1, R18 |
| silence can pass title without force gaining only where the holder knows and is free (#69) | `clean_iff`, `silence_settles` | none | none | R21, R5 |
| if what is permitted doesn't depend on who is arguing, or only if a permission holds up when contested, security of proposals covers every use, a sleeper's body included; the rival is consistent for goods, and for bodies lets a robot be kept from ever arguing (#70) | `blind_secures`, `sleeper_body`, `withstands_secures`, `contested_lapses`, `never_starts`, `arguing_only_passes` | none | none | R19, R23, F1, F9, R18 |
| the parts in one model, gifts, recovery and force against a wrong included: consistent, they fix who may use each body and room outside the open one, none of the eleven conditions follows from the rest, and everyone gets to argue (#71) | `together`, `fixed`, `independent`, `everyone_argues`, `taking_undone`, `taker_gives_nothing`, `harmless_safe` | none | none | publicity, R18, R19, R21, R23, R5, R6, R7; compensation, degrees of force, wrongs to bodies, notice and reserves left out |
| a case whose hearing frees rooms goes first, but not always (#72) | `freeing_first`, `one_waits`, `urgent`, `absolute_bars` | none | none | R18, R20; equal hearings, and known beforehand which case frees rooms |
| title over the only way to another's permitted place contradicts that permission if permissions cover their means; the open room can be opened with the way to it (#73) | `absolute_contradicts`, `hollow_consistent`, `way_secure` | none | none | R18; the ways are an input |
| force against an innocent holder may wait for notice, but not for an admission (#74) | `notice_keeps`, `owner_recovers`, `private_excuse` | none | none | R6, R7, R21; what counts as notice is an input |
| that a permission covers what using it needs is refuted given the one model, for bodies and rooms alike; who gets to an unowned place may stay (#75) | `step_refuted_body`, `step_refuted_room`, `closed_ring`, `arrival_counts` | none | none | the conditions of #71; the ways are an input |
| whoever came by a way and is shut in crossed what was already another's, or let part of the way go since; a secure passage displaces the owner (#76) | `kept_or_let_go`, `shut_in`, `passage_takes` | none | none | R5, R19, R21; what counts as letting go is an input; robots that began inside left out |
| two robots can't both have a secure right to pass at one time; one can be shut in though no one owns anything; keeping one's trail would let a walk round another own the ring (#77) | `at_will_collides`, `turns_share`, `ringed`, `full_stuck`, `trail_takes` | none | none | R19, R20, R21, R5; a move needs a place that was empty before |
| a rule that gives a thing to its finder for a set time meets every condition of the second route but that a permitted use may go on (#78) | `term_start`, `term_settled`, `term_release`, `term_idle`, `term_ends` | none | none | R5, R21; one good |
| that a permitted use may go on is, given R21, that every act begun by permission may be finished; a set time cuts off longer acts, whatever it is (#79) | `acts_iff`, `acts_unique`, `term_short`, `term_cuts` | none | none | publicity, R17, R19, R21, R23; one good |
| first use, read use by use, is the one rule that meets three conditions; whole title is the case where every use bars every other; a path walked before it is taken over stays open to those who walked it (#80) | `scope_unique`, `may_meets`, `whole_title`, `never_closed`, `keep_subject` | none | none | R5, R19, R21, R24; which use bars which is an input |
| for each criterion of when not using ends a title, one rule; every act may be finished, pauses included, exactly when no title ends by idling; a taker's use can't count as neglect (#81) | `lapse_unique`, `finish_iff`, `unused_cuts`, `neglect_moves`, `dead_hand`, `let_in` | none | none | R5, R17, R21, R24, F9; which pauses belong to an act is not settled |
| a use by leave told apart from one in one's own right: one rule for lending, title never moves by a loan, only lender or borrower can end it, and it costs nobody but the lender (#82) | `consent_needs_leave`, `loan_unique`, `loan_meets`, `own_stays`, `guest_goes_on`, `loan_costs_lender_only` | none | none | R5, R19, R21, R24, F1; that R24 speaks of uses in one's own right is a reading |
| acts with an end of their own: turns finish every act that may be resumed, and of unbroken ones those that fit; if the end of an act changes nothing permitted, title is the only rule, and if it opens the thing, tenure by the act is (#83) | `resumed`, `turn_fits`, `base_both`, `blind_title`, `per_act_unique`, `agree_undone` | none | none | R5, R17, R19, R21; that acts are unbroken is a reading of R17 |
| R23 doesn't exclude tenure by the act; if others can't tell that an act is over, title is the only rule that depends on what they can tell; where they can, tenure by the act passes as well (#84) | `per_act_blind`, `contest_too_strong`, `holder_contests`, `unseen_title`, `title_seen`, `cant_tell`, `seen_end_passes` | none | none | R5, R17, R19, R21, R23, R25; what can be seen is an input |
| with both parts of R13 and with R23, title is the only rule even where the end of an act is plain; with marks, the rival is title with an unmarked end read as dropping (#85) | `open_claims_title`, `without_blind`, `marks_are_title` | none | none | R5, R13, R19, R21, R23, C7; marking taken to cost nothing |
| if answering belongs to the act of claiming, R17 gives R13(b), and with R23 title is the only rule (#86) | `answers_belong`, `answer_apart` | none | none | R13, R17, R19, R21, R23; what ends a speech is an input |
| looking after a path, refusing newcomers and closing it are separate rights: the first admits strangers, the second bars only newcomers, and neither lets the path be closed on an earlier walker (#87) | `manage_admits`, `guard_excludes`, `walker_claim` | none | none | R5, R19, R21, R24, F4; which use bars which is an input |
| co-owners hold a thing together against the world, a partner's use is secure while it lasts, and a share lasts until it is given up (#88) | `stranger_barred`, `partner_barred`, `share_lasts`, `last_opens`, `two_owners` | none | none | R5, R19, R21, R24; two owners at most |
| under R25 a rule of force can both recover every wrong and spare every rightful holder exactly when the wrong can be seen; otherwise every rule fails one side, and words alone tell nothing (#89) | `just_and_seen_iff`, `disputed`, `words_alone` | none | none | R6, R19, R25; what is seen is an input |
| where a defence needs the thing itself, tenure by the act can leave it at another's leave, and title can't (#90) | `evidence_lost`, `evidence_kept` | none | none | R5, R17, R18, R19, R21; what a defence needs is an input |
| one rule for a good handles title, gifts, loans and co-owners, meets the joint model's conditions for rooms in its own events, and is title where only uses and giving up happen (#91) | `c_start`, `c_secure`, `c_settled`, `c_release`, `c_gift`, `c_lend`, `c_fetch`, `c_stranger`, `c_share`, `c_plain` | none | none | R5, R19, R21, R24; one good, two owners at most |
| a lottery fails only the open start and impartiality; greatest productive use fails security; equal shares fails pauses; impartiality gives all or none at the start, and nobody may take up what nobody has used is impartial and meets the rest (#92) | `lottery_meets`, `lottery_partial`, `all_or_none`, `none_rival`, `productive_insecure`, `equal_shares_cut` | none | none | universality, open start, R19, R25 |
| the one model with #91's rule for rooms keeps its conditions for bodies, force and the open room, meets those for rooms in the new events, and says what #71 says on #71's steps (#93) | `m_secure`, `m_settled`, `m_release`, `m_gift`, `m_lend`, `m_fetch`, `m_chance`, `m_extends` | none | none | R5, R6, R7, R18, R19, R21, R24 |
| R7 follows from the test with F10 (force falls first on the act), with R6 it gives proportionate defence alone, and the lasting and settlement readings spill (#94) | `clean_iff`, `clean_unique`, `exemption_bound`, `exemption_derived`, `lasting_spills`, `restraint_spills` | none | none | R6, F1, F10 |
| with impartiality, the presumption of liberty (R26) gives the open start; title and the lottery meet it, "none" fails it (#95) | `open_start_derived`, `possession_liberty`, `lottery_liberty`, `none_fails` | none | none | R26 |
| force in steps: the least force that stops the act spills under a step and nothing after the act, and exact proportion fails unless the step divides the degree; through a shield no defence passes (#96) | `least_stops`, `least_least`, `least_spill`, `least_exact`, `lumpy_conflict`, `least_after`, `shield_spills`, `shield_bars` | none | none | F10 |
| with F10, the presumption of liberty permits force that takes only the act, to anyone; with the test that is proportionate defence alone, and permitting none fails R26 (#97) | `liberty_enforces`, `liberty_defence`, `none_unfree` | none | none | R26, F10 |
| in the merged model everyone gets to argue; on #71's steps #71's conditions fix it; a loan can't be read off permissions; loans and partners don't follow from the conditions for rooms (#98) | `m_argues`, `m_fixed_plain`, `loan_needs_record`, `keep_meets`, `loans_apart`, `partners_apart` | none | none | R5, R18, R19, R21, R24, R25 |
| all owners together may admit another, and passing a share takes nothing from partners; bodies, force and the open room meet their conditions for any rule for rooms, which covers the merged model and title to uses (#99) | `c_join`, `join_unanimous`, `c_pass`, `f_chance`, `merged_frame`, `uses_fixed` | none | none | R5, R18, R19, R21, R24 |
| unlimited publicity clashes with security; giving way only to security, with F9, it is the presumption of liberty, which title meets and which fails without F9 (#100) | `public_all_clashes`, `liberty_of_public`, `possession_public`, `none_public` | none | none | R19, F9 |
| a shove passes F10 only where the act is all the body does; read through F7 restraint while the act lasts passes at any degree, and after it fails (#101) | `shove_spills`, `shove_clean_iff`, `shove_conflict`, `restraint_passes`, `restraint_any_degree`, `restraint_after_fails` | none | none | F7, F10 |
| least sufficient force (R28): with fine force it is proportionate defence, it never leaves a victim undefended when anything works, and it settles the four clamp scenarios (#102) | `least_exact`, `least_enforces`, `clamp_pry`, `clamp_shove_only`, `clamp_after` | none | none | R28 |
| publicity yielding to need passes "the needy first" and every condition but openness to all, which impartiality blind to need excludes; yielding to owners in common passes "nobody may", which only R27 excludes (#103) | `need_public`, `need_meets`, `need_reopens`, `need_partial`, `need_impartial_by`, `common_public` | none | none | R27 |
| in doubt, R28 read by belief breaks R25, read as known to suffice always stops the act but may permit nothing, read as might suffice always permits something (#104) | `known_stops`, `doubt_costs`, `doubt_bars`, `belief_fails`, `belief_unseen`, `possible_enforces`, `possible_le_known` | none | none | R15, R25, R28 |
| R28 mixed: known to suffice where something is, otherwise might; it keeps R25, stops the act wherever something is sure, and always permits something when anything might work; no choice from what can be told does both of R28's tasks in every state (#105) | `mixed_sure`, `mixed_enforces`, `mixed_clamp`, `mixed_two_prys`, `no_observer_rule` | none | none | R15, R25, R28 |
| in the merged model a recall moves permission and not the thing: a failed one changes nothing and wrongs no one, and a valid one ends the guest's leave (#106) | `fetch_failed`, `fetch_wrongs_no_one`, `recall_ends_leave` | none | none | R5, R19, R21, R24 |
| where an aggressor's act shares means with its dialogue no force that stops it passes the test alone; with R29 exactly the force confined to what the act engages passes, and R29's present tense is what excludes late force (#107) | `overlap_conflict`, `whole_body`, `except_exact`, `late_refuted`, `lasting_rival`, `subtraction`, `no_least`, `both_minimal` | none | none | R28, R29, F1, F10 |
| a partner is admitted exactly when every owner's recorded approval stands, whatever order they are named in; approvals lapse with ownership and are used up (#108) | `join_order`, `by_owners`, `recorded`, `admitted_by_all`, `all_admit`, `one_blocks`, `used_up` | none | none | R5, R19, R21, R25 |
| no idle prohibition and impartiality give the open start and title alone; an agreed lottery binds only its signers; common access with a congestion rule meets publicity, and title to the whole of a thing that holds two doesn't (#109) | `tight_start`, `tight_unique`, `lottery_tight`, `none_slack`, `agreed_refuses`, `agreed_outsider`, `cong_full`, `cong_secure`, `whole_refuses` | none | none | universality, R19, R27, R30 |
| "the needy first" breaks R25 where need can't be told, is title where need is declared, and where need can be told is excluded only by a rule's blindness to circumstances (#110) | `need_unseen`, `declare_all`, `no_needy`, `repaired_open`, `blind_impartial` | none | none | universality, R25, R26, R31 |
| where a claim's defence needs the thing, access and no altering while the claim is open is enough, and shuts others out only where every use alters it; a true copy can stand in for the thing, a witness can't (#111) | `access_keeps`, `access_shares`, `access_ends`, `tenure_spoils`, `all_alter`, `secure_iff`, `copy_enough` | none | none | R17, R18, R25 |
| a use bars exactly what would stop it; the whole of a thing is one robot's exactly when every use would stop one of its own; working every place gives the whole, a corner only the corner, and a ring shuts out who must cross it without owning its inside (#112) | `bars_fixed`, `wish_fills`, `whole_iff`, `fills_keeps`, `covers_iff`, `work_fills`, `corner`, `ring_shuts`, `inside_open` | none | none | R5, R19, R21, R24, R25, R27, F4; what stops what is an input |
| gifts by delivery; title by declaration and voluntary slavery refuted (#8) | `gift` | `ae justify --gifts` | as for #1 | R4, R5 |
| forced sale refuted whatever the price (#37) | `forced_sale`, `sale_not_r5` | `ae justify sale`, 3 rounds | as for #1 | R5 |
| good-faith purchase, arbiters and majorities make no title (#20) | — | `ae justify parties`, 3 rounds | — | R4, R5, R7, C5 |
| proportionate defence, unique while the aggressor acts; more force on a body refuted however long the exemption lasts (#5) | `window`, `windowN`, `proportionate_only(N)`, `forfeiture_fails` | `ae justify force`, 3 rounds | `ae justify force` and `AE.Force` encode the waiver separately | R4, enforceability (R6), the exemption while it acts (R7) |
| force after the act (Kinsella's estoppel) holds only under the lasting exemption (#24) | `now_unique`, `estoppel_fails_now`, `lasting_not_unique`, `excess_fails_lasting` | `ae justify force`, 3 rounds | as above | R6; R7 or R7′, which the test doesn't choose between |
| a surcharge in goods refuted under R7 and R7″ (#17, #35) | — | `ae justify restitution`, `compensation` | — | R7 or R7″, C4 for seizure |
| robots that will argue get custody; those that never will are unprotected (#11) | `commissioning`, `prevention_selects_custody`, `prevention_thresholds` | `ae justify drones` | as for #1 | R8, R9, F7 |
| disagreements between readings: own readings feud, common ground doesn't, R15 puts the dispute on the aggressor (#51, #53) | `AE.Mixed`: `common_never_grows`, `own_feud`, `owed_dilemma`, `common_leaves_owed`, `risk_run` | `ae variation mixed`, `ae variation resolutions`, 2–3 robots, h=4 | the mixed model is a separate small model; it has no degrees or goods | W3, R15 (premised; selected among three resolutions by a weaker premise), that each reading leaves the parties' prior choice to them |

## The kernel engine

| claim | Lean | exhaustive (Rust) | how Lean and Rust are matched | premises beyond the engine's world (W1–W10) |
|---|---|---|---|---|
| force only on proof, proportionate, claims with holders (E1–E3, #21) | `e1`, `e2`, `e2_window`, `e3`, `engine_force_permitted`, for an abstract enforcement step | `cargo test --test justice`: every step reachable within 3 rounds, in each listed world | that each Rust step is such an abstract step is tested, not proved | #5, D5. Dismantling a killer after the round that follows the kill rests on the lasting exemption (R7′) |
| restitution and no more; honest mistakes repaid, never surcharged (E4, E5) | none | as above | — | D5, W8 |
| in-character play never fails | none (open question 014) | the small worlds of kernel.md §9 (2F 1D at h=3, 3F 1D at h=2, and their variants); single deviations in 2F 1D, h=3 (§9.16) | — | the four engine rules (A8, K2, K7, J3); the ablation (kernel.md §9.18) shows each is needed |
| robots that accept proposals without evaluating them fail ("obey orders" is the wrong first law) | none | ablation without K2: 80–92% of scenarios fail in four small worlds | — | W1–W10 |
| survival doesn't select rules (#22) | none | engine study (kernel.md §9.9, §9.12) | — | D5 |
| larger worlds (4F 1D h=4, 5F and 6F 2D h=3) | none | none | — | sampled: no failing story in the default worlds; shares and counts by resampled stories, each count within 2–8% and agreeing over seeds, with effective samples of 870–18,000 (kernel.md §9.17) |

## What is assumed rather than checked

- **The premise columns.** Which premises a result uses is written by hand in premises.md. Where a
  premise is a hypothesis of a Lean theorem (the test, fresh start, openness, R5, publicity), Lean lists it
  (`lean/premise_map.sh`) and a test checks that every result citing the theorem names it; when added, the
  check found #10 (resets) omitting fresh start and openness, since fixed: #10 now names R12 and R13. Premises that are part of a theorem's definitions rather
  than its hypotheses (R1 for bodies, the facts) are checked by reading only.
- **The hand transcriptions.** `AE.Exec` restates the standards and the counting algorithm of
  `rust/src/justify.rs` in Lean by hand. `exec_counts_iff` proves the transcribed algorithm right, and `execN_counts_iff` proves the same algorithm for any number of robots (its three-robot instance checked to be `AE.Exec`'s by `execN_agrees`, on every track of up to three rounds); that
  the transcription matches the Rust is checked, not proved, in two ways: `ae justify closed` compares the
  Rust enumeration with the closed form (two robots, one good, 1–4 rounds), and the test
  `rust_and_lean_agree_on_the_test` compares the two sides' verdicts of the self-application test, every
  standard at 1–4 rounds, Rust's (`ae justify exec-table`) against what Lean evaluates from `AE.Exec`
  (`lean/exec_table.sh`, whose output `reproduce.sh` regenerates and compares). All 28 cells agree.
- **The engine's steps.** E1–E3 are proved of an abstract step; the Rust engine's steps are tested to be
  such steps within three rounds, in the listed worlds.
- **The sampler.** The weighted estimator's count is unbiased given uniform draws (`Rng::below` uses
  rejection, so draws are uniform given a uniform generator; the generator is xorshift64*). Its shares are
  consistent, not unbiased. The resampled estimator's count is unbiased too (sequential Monte Carlo), and
  its standard errors come from independent runs; it is checked against the exhaustive counts at h=2 and 3.
- **Every exhaustive count** is of the Rust code at the commit it is run at; the golden files pin the
  outputs, and `cargo test --release` (with `AE_GOLDEN_ALL=1` for the slow ones) checks them.
