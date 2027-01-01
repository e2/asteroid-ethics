//! The open questions, for docs/open.md: what each asks, how far it is settled, and what settled it.

/// How far a question is settled. No other word can be used for it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    Open,
    /// Narrowed, with a stated residue.
    Partly,
    /// For the acts, bounds or engine named in the entry, and not beyond.
    InASubmodel,
    /// At the scope of the question, with a proof.
    Resolved,
}

impl Status {
    pub fn printed(self) -> &'static str {
        match self {
            Status::Open => "open",
            Status::Partly => "partly resolved",
            Status::InASubmodel => "resolved in a submodel",
            Status::Resolved => "resolved",
        }
    }
}

pub struct Question {
    pub n: u32,
    pub asks: &'static str,
    /// What sort of hole it is: a gap, a limit, a choice.
    pub kind: &'static str,
    pub status: Status,
    pub stands: &'static str,
}

use Status::*;

pub const ALL: &[Question] = &[
    Question {
        n: 1,
        asks: "Who answers for an act done under deception? Duress moves responsibility to the threatener (#25); deception has no counterpart",
        kind: "gap",
        status: InASubmodel,
        stands: "**done** (#50, `ae justify parties`, deceptions): the deceived hand answers under every reading, since it used another's means and the lie used none of its own; the deceiver answers too only under the authorship reading (C5), as in the engine's `--disguise author` (kernel.md §9.12). Fraud passing title is a convention (C8) as far as the test goes. *Since then:* whoever chose the loss through the deceived one owes it (#180), and what a lie got goes back (#367, #368). Whoever lies so that a loss comes of it has done it itself (#552), and so has whoever says as known what it saw it didn't know (#555), if it saw or was shown that something hangs on it (#562)",
    },
    Question {
        n: 2,
        asks: "Is harm graded by its consequences, not only by the act's degree?",
        kind: "gap",
        status: InASubmodel,
        stands: "**mostly done**. Grading a taking that silences its victim as a strike is a convention, and counting a need as an aggression is refuted (#38, C11). Burdens: the receiver's consent is required under R14, and whether a holder answers for a spread is a convention (#40, C12). In the engine, burdens imposed or spreading make nothing fail, because the kernel counts no lost dialogue (kernel.md §9.3). In the engine, contact graded by consequence (`--consequence on`) is identical to instrument, so C11 and R14 are one premise for burdens (kernel.md §9.3). *Later wrongs and averted losses* (#123): each act answers for what it added when it was done (`turns_unique`), so nobody answers for what others wrongly do later; whether a loss its victim could have averted is owed was C12 again, decided for a cap in #133 (`averts_iff`). *And since:* whoever had a part, could tell and could avert a harm answers for it (#155, #361), and force is bounded by the kinds of loss that the wrong would cause (#167). Left open: a loss that grows by itself between two wrongs *Since then (30 December 2026):* a loss that grows by itself between two wrongs belongs to the wrong that it grows out of, until its victim can tell and could stop it (#370 (2)); the second wrong answers for what it added (#123) *Closed (30 December 2026):* with the last case answered above, nothing in this question is left",
    },
    Question {
        n: 3,
        asks: "Outlaw rules: a killer forfeits all protection permanently, or anyone may strike it at any later time",
        kind: "unchecked",
        status: InASubmodel,
        stands: "**done** (#44): for any aggression it is excess force, refuted; for a killer it is estoppel at the top degree, consistent only under R7′, refuted under proportion over time (`outlaw_lasting`, `outlaw_fails_sum`); strangers are C10",
    },
    Question {
        n: 4,
        asks: "What happens to a claim when no heir is left?",
        kind: "design choice",
        status: InASubmodel,
        stands: "**done** (kernel.md §3.5): the wrong stands (R1, and death is no release under R5), enforcement by anyone would be permitted but isn't required, and in the engine no heir means no unit able to enforce is left. So abandoning is just, though not forced",
    },
    Question {
        n: 5,
        asks: "A dominant aggressor: one that grows by taking what others hold",
        kind: "limit of the evidence",
        status: InASubmodel,
        stands: "**done as a separate model** (#46, kernel.md §9.13; in the engine the cut is lower once killers are let go): defence by all, answered at once, holds iff the D starts at most two below the coalition; delay and victim-only defence are what let it dominate. In the kernel (`--strength N`) the cut falls at joint strength − 2, as Lean's `at_once` says. With the court sitting every other round (`--delay on`) it falls at joint strength − 4, as `strongEnough_iff` with two moves says (2F: 9.63% fail at strength 2; 3F: none at 2, 21.17% at 3). **Done**",
    },
    Question {
        n: 6,
        asks: "Revision of a finding when it is later disproved",
        kind: "gap",
        status: InASubmodel,
        stands: "**mostly done** (#45, `ae variation revision`): revision undoes almost every cascade (an innocent still stopped at the end: 0.17–0.60%, not 3.00–11.69%) but frees no fewer Ds, so weaker records still need coverage. With two colluding Ds (`ae revision 2 2 2`, kernel.md §9.6) it undoes less (still stopped: 2.22% and 7.20%, out of 6.48% and 16.35%) and can free a D stopped on a stopped unit's testimony (D-free moves by up to 0.13 points), which `undone_only_on_testimony` allows. So the rule of proof comes first and revision second. One round longer (`ae revision 2 2 3`) isn't attempted: h=2 takes 47 minutes, and a round costs 4 to 35 times more in the evidence runs. **Done** *Closed (30 December 2026):* what was asked, what revision does to a finding that turns out wrong, is measured. A round longer would check the same thing further, and asks nothing new",
    },
    Question {
        n: 7,
        asks: "Liability for force on a mistaken target",
        kind: "unstated property",
        status: InASubmodel,
        stands: "**done for the engine**: E5 (an honest mistake is repaid, never surcharged; `rust/engine/tests/justice.rs`). Aggression is use of another's means, and the models have no belief state (AV4), so what a unit believed doesn't change what it owes; a surcharge on it is outside the kernel's common ground, as every surcharge is (#17, #51). Harm beyond the good itself waits on 002",
    },
    Question {
        n: 8,
        asks: "Negligence",
        kind: "gap",
        status: InASubmodel,
        stands: r#"**reduced to 002**: fault decides nothing where late force is refuted (R7, R7″; under R7′ it could bound late force up to the act's degree). Whether a holder answers for a hazard it didn't contain is a convention (C12) as far as the test goes; strict liability is refuted under omission (`strict_refuted_omission`, every length). *Decided in #290:* "could tell" means that it saw it, was told, or would have been told had it asked; and for effects that come by way of nature one answers only so far. *Who* answers is one table now (#361): whoever had a part, by an act, a thing it keeps or somebody it has in hand. What can be used while the harm can still be helped is #378. *How far one has to look* is #522: as far as something shows one that there is something to ask, and one can ask without giving up what one lives by. To have been careless is paid for, and costs nothing that can't be made good"#,
    },
    Question {
        n: 9,
        asks: "Robots that hold different conventions in one world (one reads a promise as binding, another not; C1–C13). Friedman (1994, DF9) predicts conflict where classifications differ",
        kind: "gap",
        status: InASubmodel,
        stands: "**done** (#51, kernel.md §9.14, `ae variation mixed`): acting on their own readings they feud to the horizon, as Friedman predicts; force only on common ground is just under every reading, and leaves the holder in possession where the readings disagree on who owns a good. Parties can choose a reading beforehand; strangers can't. For strangers most of these questions have an answer by now, and the rest something that holds where nothing was said (`no_feud`, #384). **Done**",
    },
    Question {
        n: 10,
        asks: "Need caused by the holder: a robot brought into need by another's act (stranding), and a drone whose only place to survive is in another's room or body (eviction). #26 covers need a robot didn't cause; custody (#11) assumes operation leaves a drone able to argue",
        kind: "gap",
        status: InASubmodel,
        stands: "**narrowed**, and settled for rooms (#247): a drone is put out where it can't live only by an owner that isn't its guardian, if an act without leave brought it there, it is left no worse than without that act, nobody would take it, and somebody else would be lost if it stayed (#341). Another's body is taken up in #284: the bearer may end the use of its body, and may not cut the one inside (decided, 26 December 2026; what is past saving is a thing, #285). Settled for the release case: need left by a robot's own release gives no claim on the taker (`ae justify necessity`, own release, refuted at `[A _ B]` under the readings that pass), and a duty to sustain owed only by the taker, read as prevention, fails the test (with a surplus too). Stranding proper, need the holder's own act caused: within the model's acts (taking up, letting go, taking) one robot's act leaves another without sustenance only by a taking (owed restitution, #17), by taking up what the other let go (above), or by first appropriating a unit while the other has none (the Lockean proviso's case). A duty on the appropriator alone, read as prevention, fails the test too (`ae justify necessity`, the proviso reading, one and two units), and at every length, since `omission_dilemma` holds whatever makes the needy robot's claim count: where the appropriator holds every unit and its claim counts there, the appropriator isn't guaranteed what it stands on. **Closed for the model's acts.** Need caused by an aggression is owed restitution (#17): the robot put back as it was. Need after a consensual act (a ride, an invitation) would need a duty arising from the act; a binding promise is refuted (#18), so the model gives none, and whether a convention could is unchecked. Where removal itself prevents a drone's future dialogue, `prevention_shield` with k = 1 forbids every force on it, and that conflicts with the holder's own body (#2); by #284 the first yields *Closed (30 December 2026):* a promise passes nothing (#18), but whoever takes somebody along on a ride has a part in where it is by its own act. It may not put it out to die (#157, #410), and answers for a loss that it could tell of and could avert (#155, #361). So no convention is needed for that",
    },
    Question {
        n: 11,
        asks: "Can the aggressor's risk (R15) be derived? The test passes R7, R7‴ and R7′, and R15 resolves the choice against the aggressor where the wider reading makes the answer owed to the victim. It is premised, argued from avoidability and known guilt (justification.md §4)",
        kind: "gap",
        status: InASubmodel,
        stands: "**to the premise that carries liability** (#179): that a wrong changes nobody's entitlement but its doer's (#124), read of doubts as well as losses, gives R15 and its bound (`kept_iff`, `widest`). So one premise does for R15 and R7″. It doesn't reach whether an attack is its doer's own (`both_ask`). *Before that,* **narrowed** (#54). Read as its debtor's continuing act, an unpaid claim keeps R7 and permits compensation while it is unpaid, but alone it refutes compensation once payment is taken (the debtor still argues from the good, and taking isn't letting go). With a second premise, that payment is final, it requires exactly what liability (R7″) does, with the cap at the damage explicit: two goods of equal or unequal value (`ae justify --rounds 4 compensation`) and three (`ae justify compensation3`). With the cap written as a ledger, the two coincide by definition. On bodies the first premise makes the exemption while it acts the exemption until settlement, uncapped: the act's degree while the debt is unpaid, not R7‴'s restraint (open question 012). So the premise moves rather than goes: from a rule for resolving disagreement to two readings of what a claim is, neither derived. A test over resolutions (`ae variation resolutions`; no robot innocent under every reading bears a wrong under any reading, by force or by a wrong left unremediable) passes R15 and refutes own readings and, where the answer is owed, common ground: among the three resolutions modelled it selects R15, from a weaker premise, without the bound. Over every resolution (Lean `AE.Force.Resolve`, `passes_iff`): a common resolution passes exactly when it gives the answer wherever withholding it leaves the victim's wrong standing; elsewhere giving and withholding both pass. So the test over resolutions forces R15's verdict exactly where R15 decides anything, and leaves R15's bound and its verdict on unowed answers to the reading. The theorem is short because the work is in the abstraction (the answer wrongs only the common aggressor; withholding it wrongs the victim exactly where it is owed), which `ae variation resolutions` checks in the mixed-world model for the three resolutions there. **Narrowed further**: what stays premised is the test over resolutions itself (no robot innocent under every reading bears a wrong under any) and which answers are owed (#53) *Closed (30 December 2026):* it can. A doubt that a wrong made falls on its doer since the victim had no part in it, or since a wrong takes no claim from anybody else (`follows_from_two`, #482). Whether an attack is its doer's own isn't reached by it, and stays the presumption of #177",
    },
    Question {
        n: 12,
        asks: "Can the restraint cap of R7‴ be derived? After the act, the exemption until settlement covers restraint only: holding an aggressor stops its next act, and more than restraint neither stops nor restores anything",
        kind: "gap",
        status: Resolved,
        stands: "**by another route** (#169, #177). Holding whoever attacked a life is defence while it is open whether the attack is over, and not force after it. It is capped at a hold because, once the attack may be over, there is nothing there for a strike to stop, and holding is enough (R28); and it is only for a life because a hold with no end in the held's own hands takes its body for good (`only_for_a_life`). For other wrongs the model holds nobody past the act, so there is no cap to derive. *What follows is about R7‴ itself, which is no longer needed for this:* with F10, no restraint after the act passes (#94: `restraint_spills`), so the cap question falls away under that claim; without it, **open; the test doesn't select it** (`ae justify force`). Uncapped, the exemption until settlement permits the worst unsettled act's degree, and proportionate defence, incapacitation and late force until settled all pass under it; each reading, as its own answer, passes and is enforceable. Proportion over time (#39) bounds the sum of degree-rounds and refutes long restraint as well as repeated late force, and permits a single late strike for a strike, so it doesn't give the cap either. The two together (the uncapped exemption, with the permitted force met summed at most the force used summed) are met, of the five answers, only by proportionate defence: they select R7's answer and refute the cap, since restraint held while the aggressor doesn't settle outgrows the act's degree-rounds. The cap rests on what force after the act can achieve, a consequence the model doesn't treat as a ground (literature KP2). **Answered negatively in Lean** (`cap_not_selected`, `late_passes_uncapped`): the capped and uncapped readings each pass as their own answer and are enforceable, and they differ, so the test with enforceability can't select the cap; adding proportion over time selects R7's answer instead (above). The cap stays part of the reading R7‴",
    },
    Question {
        n: 13,
        asks: r#"Does #32's characterisation hold for several goods? It was proved for standards that read one good's history; first possession's uniqueness carried "one good" as a condition (DF2, ST8)"#,
        kind: "limit of the evidence",
        status: Resolved,
        stands: r#"**resolved** (2026-12-17): a standard for several goods is a family, one per good, each reading the joint history, with the test and fresh start stated good by good over joint cuts. Those are `Openness` and `FreshStartL` with the joint holding as the round, so `openness`, proved for any round type, gives first possession on every good (Lean `characteriseS`); answerability read good by good meets both (`answerabilityS_conditions`, `answerabilityS_unique`). Cross-good standards ("whoever holds more goods") are among those covered"#,
    },
    Question {
        n: 14,
        asks: "Does in-character play never fail at every horizon? The engine's checks are exhaustive up to h=3–4 (kernel.md §9.16) and sampled beyond (§9.17); no proof covers every horizon",
        kind: "limit of the evidence",
        status: Partly,
        stands: "**mostly done** (26 December 2026): no failure at any horizon for up to four functional units and one D, and for three and two Ds (one class), by leaving the promises out of the state (kernel.md §9.1, `ae reach --forget-promises`, Lean `safe_if_forgotten`). The search closes, since no failure depends on the promises. The plan below looked for an invariant about them, and none is needed. *Left:* any number of units; that forgetting hides nothing, which is argued from the code place by place (`stage_by_stage`) and tested; Lean doesn't have the engine. (Two units against two Ds do fail.) **What was tried before:** Lean models the justification test, not the engine: no rounds, enforcement, K7 or J3. A proof needs (1) the engine step formalised for one round, in a world with abstract counts of Fs and Ds; (2) an invariant, the candidate being: no functional unit is an aggressor under the community's record, every D aggression seen is answered in the next round (K7), and every live functional unit holds its body; (3) preservation of the invariant by each rule (A8 orders force first, K2 declines harmful proposals, K7 answers, J3 refuses norms unsafe after one or two losses) under every move of the Ds; (4) induction over rounds. The ablation (§9.18) says which rules each part of (3) needs: K2 and K7 always, A8 and J3 only once mistakes or time enter. An inductive check in Rust (the invariant preserved by one step from every state satisfying it, not only the reachable ones) would be the executable half and would already lift the result to every horizon. **Pushed further** (2026-12-17): `ae reach` now stores each new state once as it is found, and 3F 1D in character is checked on every state reachable within 5 rounds (7,218,078 states, no failure; previously h=2), and every state reachable in round 6 is checked too, without being stored (`--no-store-last`: no failure). The state space doesn't close there: each round adds about six times the last (round 5 added 5,974,618), and storing round 6's states needs more than this machine's memory. So every horizon for 3F still needs the invariant. **Narrowed further** (2026-12-17): every field of the engine's state is a bounded bitset or a small array, so the state space is finite and every horizon is decidable in principle by a search to a fixpoint (finite, not feasible: the norm set makes it enormous); `ae reach --fields` shows the norm set is the only field that keeps growing (95,433 distinct values over the 1,243,460 states of round 4; every other field at most 8). Lean's `safety_every_horizon` reduces every horizon to an inductive invariant (the shape of the argument, not a theorem about the Rust engine), so what is left is the engine's step in Lean and an invariant about norms, or a summary of the norm set that failure depends on and a search over it. The simple summaries fail (`ae reach --summary`, 3F 1D, all 201,386 states within 3 rounds): erasing a norm's class leaves 9,528 of 18,508 classes whose states behave differently, erasing its holder 19,209 of 28,824, and keeping only norms between live units merges no states. The engine depends on the norm set in full, so a quotient search needs a summary that is not a projection of norms",
    },
    Question {
        n: 15,
        asks: "A body shared by two arguers (Wollen's conjoined twins): one bodily resource that is part of both bodies",
        kind: "limit of the model",
        status: InASubmodel,
        stands: "**narrowed** (#60): read as exclusive, no verdict meets both dialogues and a priority is a further premise; read as use, joint use passes and stopping the part is refuted. The criterion that decides copies (#7) picks the use reading for twins who argue while sharing (`joint_arguing_rules_out_exclusive`). The criterion is the same for every body: where one holder at a time is a fact (F4), it returns exclusive control (`criterion_exclusive_for_own_body`), and where another uses the part during the dialogue, use (`criterion_separates_by_fact`). So ordinary self-ownership and the twins differ by a fact, not by a second criterion. Against the literature: Wollen's dilemma (WO1) assumes the exclusive reading, which the criterion doesn't give twins who argue while sharing, and Block's older-twin rule (WO2) is a priority (`shared_priority`), a premise beyond the test. Partial control, read as fractional shares (using needs a positive share, altering or stopping the whole), keeps every verdict: neither twin alone may stop the part, both together may alter it, and exclusive use is the demand of the whole by each, which no division meets (`AE.Shares`, 2026-12-17). Twins one of whom never argues while sharing, formerly open, get the same verdicts as long as that twin could argue: R1's counterfactual dialogue is in force at every round, so with shares that change over time it needs a positive share throughout, stopping the part is refuted against it, and the criterion picks the use reading from the dialogue it could begin (`AE.SharesTime`: `stop_violates_in_force`, `could_argue_rules_out_exclusive`); once one twin can never argue again, the other may hold the whole share and alter the part alone (`alone_after_end`). Open: a model of two agents' identity and control over one body beyond this classification *Closed (30 December 2026):* two that have one body from the start decide by turns what can be undone, and together what can't (`neither_alone`, #483). Which parts serve both is an input",
    },
    Question {
        n: 16,
        asks: "Universality covers every robot, so some room stays open to all (R18, #62). How far does that reach, and how is it carried out?",
        kind: "gap",
        status: Resolved,
        stands: "**by a change of premise** (#154, 23 December 2026): R18 now asks that nobody be deprived of a place, and nobody has to provide one. What follows is about R18′, for a community that keeps a room open. Room: lasting title gives way in one, and one is enough (#62). What arguing uses up: a reserve one unit smaller than the number of robots is enough and needed, and title lasts on the rest (#65). Too little for all: no rule is at fault (R20, #64). Left open: who gives up a room or a reserve where all is owned; a ground for the order of turns; who bears the cost of new arrivals that nobody here made (for the others their maker does, `maker_supplies`, #138); a case that frees a room goes first (#72), but who is to say beforehand which does; waiting, where the objection is urgent; the way to the room is settled in principle (#73); and a ground for R18 beyond the words of the premise",
    },
    Question {
        n: 17,
        asks: "Must one object when the conflict arises? Is a holder's silence, when it was free to object, letting go?",
        kind: "gap",
        status: InASubmodel,
        stands: "**no** (#222): a taking settles nothing, also as part of what does, so an owner's silence over it passes no title. It lowers what is owed, and time takes the proof away. *Before that,* **narrowed** (#67, #69). A duty that binds a holder who doesn't know, or isn't free, lets force move title and is refuted given R21. One that counts only knowing, free silence is consistent, and so is none, so the parties choose: in kind it was a convention, like abandonment (C7; answered since, #340). Delay by the taker gains nothing (`force_moves_nothing`). Left open: how much a holder must do to find out, how anyone else can tell that it knew and was free (for force the answer is notice, which others can give, and not knowledge: #74; notice counts only as evidence, and where the record is in doubt no rule both recovers and spares the innocent: #89), and how long it has *Since then (30 December 2026):* what was left open is asked only by a rule that counts silence, and by #222, which the author decided, none does. What an owner says or shows is told by #365 and #433, and what its silence costs it by #222 (4)",
    },
    Question {
        n: 18,
        asks: "Must agents choose what best secures the conditions of arguing later on, beyond keeping to the rule?",
        kind: "gap",
        status: InASubmodel,
        stands: "**narrowed**. As a demand on *rules* there are two answers. Where rooms are short, an order that puts off a case that would free one is at fault (#72), by R18 and R20 alone. And a chance must hold whatever happens: a secure one holds in every course of events (R18′, `Secure`). As a demand on *agents* it would be a positive duty, which the test leaves open. It could rank the acts a justified rule permits, but it can't permit forbidden ones: force against what someone may do later stays refuted (#6), and a violator keeps its chance to be heard even where control of a forum passes to others for as long as it is restrained. That quick answers deter is evidence from the engine (#46), not a premise *Since then (30 December 2026):* as a demand on agents it is a duty to act, and nobody has one without a part in something, a word given, or somebody in its care (#155, #361)",
    },
    Question {
        n: 19,
        asks: "Does a permission cover what using it needs? If so, title gives way wherever it closes the only way to a place someone may use, not only on the way to the open room",
        kind: "gap",
        status: InASubmodel,
        stands: "**need: no; earlier use: yes** (#73, #75–#77, #80). *Need.* As a principle about every permission it is refuted given the one model's conditions, since it would open bodies as well as land (`step_refuted_body`), and a secure passage would displace the owner (`passage_takes`). Whoever came by a way and is shut in crossed what was another's, or let part of its way go (`shut_in`). *Earlier use.* Closed too firmly at first (#77), then reopened after reading Hoppe (2011). If one acquires the use one makes and not the whole thing, those who walked a path before anyone took it keep a right to pass, many at once, and whoever takes the land has it subject to that (`never_closed`, `keep_subject`). **The price, accepted:** a robot that began inside, or that came after the land was taken, has no claim against the owners (#154), but the way to the open room where a community keeps one (R18′). *Rights one by one* (#87): looking after a path and refusing newcomers are separate rights, and neither lets the path be closed on an earlier walker (`walker_claim`); a right of way outlasts a finished walk on the grounds #85 and #86 give for title, or by a trodden path as a mark. *What lets a right to pass go* (C7): decided (#340), its holder's word, as with goods, with leave for an owner to move the way over its own land; one walk then still keeps a place from being closed altogether. Left open: whether title should be read for uses or for things throughout: given R27 it is for uses, and a thing is owned whole when its owner's uses fill it (`whole_iff`, #112). Crossing what is already used is a different case: it takes the owner's leave (#563; until then it passed where it spoiled nothing and gave way, #113), and makes no right to pass (`any_time`, `yield_no_claim`). *What spoils* (#127): leaving the thing in a state in which the owner's use hasn't been seen to go on (`fit_iff`), up to differences everyone can tell are idle (`fit_upto`). The one model (#71) has only whole title; the frame of #99 holds title to uses with bodies, force and the open room, though not yet with loans *Closed (30 December 2026):* title is read for uses throughout (R27, #112). A loan fits that: its lender keeps every use that it didn't give (#479)",
    },
    Question {
        n: 20,
        asks: "A use by another's leave: does R24 protect a borrower or a tenant against the owner that let it in?",
        kind: "gap",
        status: InASubmodel,
        stands: "**no** (#82). R24 speaks of uses in one's own right. Read of every permission it would rule out consent to touch (`consent_needs_leave`), which settles it for bodies. For goods the narrower reading is chosen and not forced: the other one is occupancy and use. It has a reason, that a loan costs nobody but the lender (`loan_costs_lender_only`), and a price, that arguing from a borrowed thing can be cut short. Left open: loans for a term, and whether the lender may call back early; how long a guest has to leave, where leaving at once is dangerous; what a guest owes for damage; a guest and an owner using a thing together. Co-owners are #88 *Since then (30 December 2026):* all that was left open has an answer: a loan till a day holds till that day (`from_that_day`, #479 (1)–(3)); a guest has as long as it takes to go without losing anything for good (#157, #410); it owes what its act spoils and not what a storm does (#479 (6)); and the owner may use the thing beside it where that stops nothing it gave (#479 (7)). That R24 speaks of uses in one's own right stays a reading",
    },
    Question {
        n: 21,
        asks: "Why does title outlast a use that is plainly over?",
        kind: "gap",
        status: InASubmodel,
        stands: "**two grounds** (#85). (1) If an open claim keeps its means (both parts of R13) and uses nobody argues from fare as those argued from (R23), title is the only rule (`open_claims_title`); each premise is needed (`without_blind`, `per_act_blind`). (2) If a user may mark a thing as still wanted, the rival is title with an unmarked end read as dropping it (`marks_are_title`), so only C7 is left to settle. R13(b) follows from R17 if a claim's defence is part of the act of claiming (`answers_belong`, #86), so the microphone objection is a way of counting acts, which R17 settles for whoever accepts it. An independent ground holds where the defence needs the thing itself (`evidence_lost`, #90), but it calls only for access and that the thing not be altered while the claim is open (`access_keeps`, #111), and a true copy serves as well (`secure_iff`); elsewhere the open room lets it be given, so none is known. *A third ground* (#125): a rule that turns on what others can tell and lets begun uses be finished may open a thing only when others can rule out that its use is only paused (`pause_fixed`), so if they never can (F11) title lasts (`lasts`). The dispute then is over F11, which holds just as far as the user could come back (`able_iff`, #134): it fails for one gone for good, and for a use whose end was plain to all from the start. Left open: a ground for counting so beyond that case; what a mark must be, what it costs, and whether it must be renewed; and a thing whose end of use is plain and which its user didn't mark, such as a tool left in a field *Since then (30 December 2026):* what a mark must be is C7, answered in #340 and #384: laying a thing down lets go, and not using it doesn't. A tool left in a field stays its owner's, and is open to others by its leave only (#563) *Closed (30 December 2026):* a user may finish, whatever happens (P3), and a pause is no end that others can tell (#125). Beyond what one can surely spare that needs no premise of its own (#393). A use whose end is plain is let go by leaving the thing, and a pause in it opens it to nobody without leave (#563)",
    },
    Question {
        n: 22,
        asks: "May a debtor put its goods out of its creditor's reach, by lending them, giving them away or taking in a partner?",
        kind: "gap",
        status: InASubmodel,
        stands: "**no** (#129), if the creditor's claim is on the debtor's goods and not only on the debtor (R7″ read as in #124). The claim goes along with what is passed on, so far as what the debtor keeps doesn't cover it. That is the least that leaves the creditor what it could reach; a receiver never ends with less than it had, and a fair sale passes clean. A claim nobody could tell of doesn't go along (R25). The combined model has the rule too (`cover_kept`, #132). Several creditors are met in the order their claims arose (`turn_unique`), and using up the last of what answers for a debt wrongs the creditor (`spoil_passes`, #136). The debtor's very last, given away, stays with whoever has it, as the creditor couldn't have reached it before (#345 (2)). Where a later creditor is in danger by the wrong, it goes first if that costs the older one nothing (#382). Left: one thing worth more than the claim *Closed (30 December 2026):* the creditor uses such a thing until the debt is made up and gives it back; what is used up in one go waits until the debtor pays (`pays_and_leaves_the_rest`, #484)",
    },
    Question {
        n: 23,
        asks: "A wrong destroyed the evidence of what was lost by it. Who bears the doubt about how much?",
        kind: "gap",
        status: Resolved,
        stands: "**by a decision** (#170, 23 December 2026): the wrongdoer; the victim's word is taken as far as others can't rule it out. There were two rules, each with a price. Only what is certain is owed: then the more a wrongdoer destroys the less it owes (`destroying_pays`). Or the claimant's word is taken as far as others can't rule it out: then a liar gains (`liar_gains`). No third makes every honest claimant whole (`word_only`, `no_word`). The second was chosen, by #156. For what would have come later #115 stands, but where something that did happen may have ended the loss: that doubt is the wrongdoer's too (#405, the author)",
    },
    Question {
        n: 24,
        asks: "Who answers for what another does at one's word, or as one's unknowing tool: an order, a hired killing, a riot incited, a bomb sent by courier?",
        kind: "gap",
        status: InASubmodel,
        stands: r#"**everyone that chose the loss owes the whole, and nobody else anything** (#180), since, by the author's decision, whoever chooses it through a hand that can't tell does it itself. The rest follows from #179's premise. Advice that one who chose nothing might have given is free. *Left:* how two that chose it divide it between themselves, and whether one threatened into it is excused (R10). *Before that,* **found in Kinsella and Tinsley** (literature KF5). Now it is a convention whether an order is its author's act (C5), the unknowing hand answers whatever is chosen (#50), and each answers for what its own act added when it was done (#123), so one that only gives the word may owe nothing. They hold that whoever uses another as a means to a wrong commits it, and the hand too if it knew. To try: #155's "had a part" and #179's "a wrong changes nobody's entitlement but its doer's" as a ground for one reading of C5; whether an unknowing hand is like a blameless danger (#163); and where advice ends, since words use nothing of anybody's *Since then (30 December 2026):* one that was threatened into it owes what the one that threatened can't pay, and has it back; two that nothing tells apart share it alike (`then_the_hand`, #478)"#,
    },
    Question {
        n: 25,
        asks: "What may be done to a body or a good for the sake of one that can't be asked: someone unconscious in the water, a house on fire while its owner is away?",
        kind: "gap",
        status: InASubmodel,
        stands: r#"**it may be helped** (#181): not against its own word, never if that may leave it worse off than being left alone, and only where nothing milder surely does as well. The reading, confirmed by the author, is that such help isn't done against it. A "no" cried out in panic is no bar, but the danger must then be sure (#186); it is unclear only if something is plainly at work on the one that says it, or its words don't fit what is happening, and never for what it refuses. A child is a drone: its guardian decides, and may do nothing that risks a lasting loss for nothing (#187, #188). *Two guardians that disagree and agreed on nothing beforehand:* #351, by the kind of act (adopted by Claude, reviewed December 2026). *Before that,* **found in the *Principles of Liberty*** (literature KG4). A use takes its owner's leave (#82), so as it stands pulling out the drowning one is a wrong like any other touch. To try: that such a one can't be asked and arguing is what is about to end (#150's shape), so the doubt is whether it would agree, and nobody made that doubt by a wrong; what may be done if it can be asked a moment later; and what is owed either way *Closed (30 December 2026):* what was still to be tried is answered in #181 (who can be asked a moment later is asked) and #351 (two guardians)"#,
    },
    Question {
        n: 26,
        asks: "When may a danger that has hurt nobody yet be stopped: explosives next door, a machine that may run wild, a weapon that can't tell attacker from bystander?",
        kind: "gap",
        status: InASubmodel,
        stands: "**in a way that can be undone and is made good** (#182), if it may cost someone that didn't agree what can't be, and nothing milder does as well. Nobody is held for being thought dangerous. The ground is #164's comparison made under doubt (#183). Where both sides may lose what can't be made good, the stop waits until the danger is sure. What counts as putting the like on others is #184's: no more in any respect that counts. *Left:* that a keeper stopped in vain may be left short. *Before that,* **found in the *Principles of Liberty*** (literature KG5). A burden that reaches another needs its consent (#40), a threat to a life begins an attack (#176), and a blameless danger may be stopped once it is one (#163, #177). A mere chance of harm is none of these, and a degree of chance can't be the line (`degree_fails`, #156). To try: a line by what others can tell can happen while it stands so, by leave, and by what warning or surety does *Since then (30 December 2026):* whoever stops a keeper for a danger makes it good, and one stopped in vain is short only of what isn't certain (#115, #182), as every victim is *Closed (30 December 2026):* with the last case answered above, nothing in this question is left",
    },
    Question {
        n: 27,
        asks: "Who answers for a harm that no one act makes: a thousand small fires whose smoke together makes people ill?",
        kind: "gap",
        status: Resolved,
        stands: "**answered** (#297, confirmed by the author): whoever comes when the air is full has to stop, last first, and owes the whole if it could tell; the early fires go on. Who has to show that the air is full, and harms that grow bit by bit from the first act on, are #300 (confirmed too). Things that nobody has, such as fish in the sea, are #302: whoever comes when there is no more room stops those that fished before. What was asked at first (#296): #115 and #290 ask whether *this* act surely brought a loss, and here none did. #184 adds up what *one* robot puts on others, and not what many do. *Where to look:* all of them together surely did it, so perhaps all owe it together, as those that chose one loss do (#180); or whoever adds to it when that can be told; and whether whoever makes smoke itself may object (`all_alike`)",
    },
    Question {
        n: 28,
        asks: "How do the rules fare against an aggressor that picks its best course: gives back when caught, strikes fast, has nothing to pay with? (*The Panopticon Tax*, 28 December 2026.) `ae variation deterrable` takes the mean over all courses, in one world of two units and one aggressor",
        kind: "gap",
        status: Open,
        stands: "**shelved.** It is a question about how a community fares, and no answer to it could show a rule right or wrong here (kernel.md §0). *When it is taken up:* the best course and not the mean; costs, guards, exclusion and insurance as inputs; the same aggressor under each rule. What it found about the rules themselves is #439, and the [reply](reply-panopticon-tax.md) says the rest",
    },
];
