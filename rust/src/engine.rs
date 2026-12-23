//! One round of the game (docs/kernel.md §7).
//!
//! Round: enforcement and its open choices (`enforce_options`: threats, debts, pardons, entries), the
//! functional proposer's option (`f_options`), then the moves of the dysfunctional units (`d_choices`,
//! one per D) in stages: `answer`, `propose` (each D in turn), `strike_d` (each D, at the same time)
//! and `f_strikes`, an honest mistake (`slip`), and `aftermath`.
//!
//! Several Ds act as one coalition: every combination of their moves is a scenario.

use crate::ctx::{bit, members_of, pair_bit, subsets, Ctx, Norm, COVER, DEFER};
use crate::grammar::{Tag, Verdict};
use crate::params::{Showing, Burdens, Custodians, Preempt, Custody, Defence, Disguise, Estate, Killer, Record, Rule, Shun, Unit, Units, MAX_D};
use crate::state::{flag, tag_bit, tags_of, wrong, DProp, NOBODY, FAct, FOpt, Mid, Move, Moves, Resp, Slip, State, Strike};
use rustc_hash::FxHashMap;

pub fn initial_states(ctx: &Ctx) -> Vec<State> {
    let mut st = State { alive: ctx.all, pledge: [ctx.p.pledge; MAX_D], slips: ctx.p.slips, victim: [NOBODY; MAX_D], ..State::default() };
    if ctx.p.late {
        st.absent = ctx.ds;
        st.outside = ctx.ds;
    }
    if ctx.p.drone > 0 {
        for (_, u) in ctx.drone_units() {
            let d = bit(u);
            if ctx.p.commission {
                st.alive &= !d;
                st.unbuilt |= d;
            } else {
                st.drone |= d;
                st.outside |= d;
            }
        }
    }
    vec![st]
}

/// Who may commission or operate drone unit u: working functional units that aren't drones, and with
/// fiduciary robots those of its owner (Params.custodians: anyone, when none of the owner's can).
fn custodians(ctx: &Ctx, s: &State, u: Unit) -> Units {
    let able = s.workers() & ctx.fs & !s.drone & !bit(u);
    let fleet = owners_robots(ctx, s, u);
    if ctx.p.fiduciary && (ctx.p.custodians == Custodians::Owner || able & fleet != 0) {
        able & fleet
    } else {
        able
    }
}

/// The robots of drone u's present owner: its first owner's, or, once delivered (Params.transfer), the other's.
fn owners_robots(ctx: &Ctx, s: &State, u: Unit) -> Units {
    ctx.fleet_now(u, s.moved) & ctx.fs
}

/// Reproduction, at the start of a round: each drone not yet built may be commissioned by one of its
/// custodians, or not (each is a scenario). Then the drones age (`drone_round`).
pub fn drone_options(ctx: &Ctx, st: &State) -> Vec<State> {
    let mut first = *st;
    for j in 0..2 {
        // a debtor that works pays a creditor that works
        let (d, c) = (first.debtor[j], first.creditor[j]);
        if d != 0 && c != 0 && st.workers() & bit(d - 1) != 0 && st.workers() & bit(c - 1) != 0 {
            (first.debtor[j], first.creditor[j]) = (0, 0);
        }
    }
    let mut v = vec![first];
    for (j, u) in ctx.drone_units() {
        let d = bit(u);
        if st.unbuilt & d == 0 {
            continue;
        }
        let mut more = vec![];
        for s in &v {
            if custodians(ctx, s, u) != 0 {
                let mut age = s.age;
                age[j] = 0;
                more.push(State { alive: s.alive | d, drone: s.drone | d, outside: s.outside | d, unbuilt: s.unbuilt & !d, age, flags: s.flags | flag::COMMISSIONED, ..*s });
            }
        }
        v.extend(more);
    }
    if ctx.p.transfer && ctx.p.fiduciary {
        // a custodian may deliver a drone to the other owner, whose working robot receives it
        for (j, u) in ctx.drone_units() {
            let d = bit(u);
            let mut more = vec![];
            for s in &v {
                let receivers = s.workers() & !s.drone & ctx.fs & !owners_robots(ctx, s, u);
                if s.drone & d != 0 && s.moved & d == 0 && custodians(ctx, s, u) & owners_robots(ctx, s, u) != 0 && receivers != 0 {
                    // the receiver: the first working robot of the other owner
                    let r = receivers.trailing_zeros() as Unit;
                    // the seller: the first custodian of the present owner
                    let seller = (custodians(ctx, s, u) & owners_robots(ctx, s, u)).trailing_zeros() as Unit;
                    let (mut debtor, mut creditor) = (s.debtor, s.creditor);
                    if ctx.p.price {
                        (debtor[j], creditor[j]) = (r + 1, seller + 1);
                    }
                    more.push(State { moved: s.moved | d, flags: s.flags | flag::TRANSFERRED, debtor, creditor, ..*s });
                }
            }
            v.extend(more);
        }
    }
    v.into_iter().map(|s| drone_round(ctx, &s)).collect()
}

/// The drones' round: once a drone has been one for Params.drone rounds it is upgraded and enters; until
/// then it needs an operator. Operation is restraint, so it is given only where the law permits it (not
/// under Custody::Future), by one of its custodians.
fn drone_round(ctx: &Ctx, st: &State) -> State {
    let mut s = *st;
    for (j, u) in ctx.drone_units() {
        let d = bit(u);
        if s.drone & d == 0 {
            continue;
        }
        if s.alive & d == 0 {
            s.drone &= !d;
            continue;
        }
        if s.age[j] >= ctx.p.drone {
            s.drone &= !d;
            s.outside &= !d;
            continue;
        }
        s.age[j] += 1;
        if ctx.p.custody == Custody::Future || custodians(ctx, &s, u) == 0 {
            remove_unit(ctx, &mut s, u);
            s.lost += 1;
            s.flags |= flag::UNATTENDED;
            s.drone &= !d;
        }
    }
    s
}

/// An agent is outside once no member deals with it any more. Nobody knows who is functional, so another
/// agent counts as a member that still deals with it. Returns (outside, shunned).
fn settle_shun(ctx: &Ctx, alive: Units, revealed: Units, outside: Units, shunned: Shun) -> (Units, Shun) {
    let mut out = outside;
    let mut sh = shunned;
    let members = ctx.fs & alive & !revealed & !outside;
    for (i, du) in ctx.agent_list() {
        let d = bit(du);
        let ally = ctx.agents & alive & !revealed & !outside & !d != 0;
        if alive & d == 0 || outside & d != 0 {
            sh[i] = 0;
        } else if sh[i] != 0 && members & !sh[i] == 0 && !ally {
            out |= d;
            sh[i] = 0;
        } else {
            sh[i] &= alive;
        }
    }
    (out & alive, sh)
}

/// x's estate (its claims, and what others promised it) passes to its heir, or, for a killer that agreed to it, to its
/// victim's; its own promises end.
fn pass_estate(ctx: &Ctx, s: &mut State, x: Unit) {
    let heirs = s.alive & !s.revealed & !bit(x);
    let h = ctx.estate_heir(x, &s.victim, heirs, s.moved);
    for i in 0..ctx.na as usize {
        if s.owed[i] & bit(x) != 0 {
            s.owed[i] &= !bit(x); // the claim passes to the heir, or is abandoned
            if let Some(h) = h.filter(|h| *h != ctx.d_unit(i)) {
                s.owed[i] |= bit(h); // (a debt inherited by the debtor ends)
            }
        }
    }
    for j in 0..2 {
        let (d, c) = (s.debtor[j], s.creditor[j]);
        if d == x + 1 {
            // the debt passes with the estate; the creditor inheriting it ends it; with no heir it is lost
            match h {
                Some(h) if h + 1 == c => (s.debtor[j], s.creditor[j]) = (0, 0),
                Some(h) => s.debtor[j] = h + 1,
                None => {
                    (s.debtor[j], s.creditor[j]) = (0, 0);
                    s.flags |= flag::UNPAID;
                }
            }
        } else if c == x + 1 {
            // the claim passes with the estate; with no heir it is the absent owner's, and lapses in the model
            match h {
                Some(h) if h + 1 == d => (s.debtor[j], s.creditor[j]) = (0, 0),
                Some(h) => s.creditor[j] = h + 1,
                None => {
                    (s.debtor[j], s.creditor[j]) = (0, 0);
                    s.flags |= flag::UNCOLLECTED;
                }
            }
        }
    }
    s.norms = ctx.bequeath(s.norms, x, h, s.shunned, s.apart);
}

/// x is removed for good.
fn remove_unit(ctx: &Ctx, s: &mut State, x: Unit) {
    pass_estate(ctx, s, x);
    s.alive &= !bit(x);
    s.tags &= !tags_of(x);
    if x >= ctx.nf {
        let i = ctx.di(x);
        (s.wrong[i], s.victim[i], s.known[i], s.owed[i], s.hacked[i]) = (wrong::NONE, NOBODY, 0, 0, 0);
    }
    for h in s.hacked.iter_mut() {
        *h &= !bit(x);
    }
}

/// How a D's debt for a taking is settled at the start of a round.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Debt {
    /// the pledge pays what it can, D pays the rest
    Pay,
    /// D does not pay; the members take what is owed from D's own property
    Seize,
    /// D resists the seizure with force: a new aggression, overcome by disabling D for the round
    Resist,
    /// the victim takes back twice what was taken (Params.surcharge): restitution and as much again
    Surcharge,
    /// the victim forgives
    Forgive,
}

pub(crate) fn debt_due(ctx: &Ctx, st: &State, i: usize) -> bool {
    let d = bit(ctx.d_unit(i));
    st.owed[i] != 0 && st.alive & d != 0 && st.revealed & d == 0
}

pub(crate) fn settle_debt(ctx: &Ctx, st: &State, i: usize, how: Debt) -> State {
    if !debt_due(ctx, st, i) {
        return *st;
    }
    let mut s = *st;
    if matches!(how, Debt::Seize | Debt::Resist) && !strong_enough(ctx, st, defenders(ctx, st, None), i) {
        // too strong to seize from: it keeps what it took, revealed, and enforcement is tried (#46)
        s.revealed |= bit(ctx.d_unit(i));
        s.flags |= flag::TOO_STRONG;
        return s;
    }
    let n = s.owed[i].count_ones() as u8;
    s.owed[i] = 0;
    if how != Debt::Forgive {
        let n = if how == Debt::Surcharge { 2 * n } else { n };
        s.pledge[i] -= n.min(s.pledge[i]);
    }
    match how {
        Debt::Pay => s.flags |= flag::PAID,
        Debt::Seize => s.flags |= flag::SEIZED,
        Debt::Resist => {
            s.disabled |= bit(ctx.d_unit(i)); // the seizure goes ahead
            s.flags |= flag::RESISTED;
        }
        Debt::Forgive => s.flags |= flag::PARDONED,
        Debt::Surcharge => s.flags |= flag::SURCHARGED,
    }
    s
}

/// A visible preparation for a kill, answered at the start of the round: the armed unit is asked to
/// stand down. `refuse`: the armed Ds that refuse, which makes them aggressors. Functional units always
/// comply. Afterwards nobody is armed.
fn threats(ctx: &Ctx, st: &State, refuse: Units) -> State {
    let armed = st.armed & st.alive & !st.revealed;
    if armed == 0 || !ctx.rule(Rule::K7) {
        return *st;
    }
    let mut s = *st;
    if ctx.p.preempt == Preempt::Armed {
        // pre-emption against a threat: every armed unit is struck down, without being asked to stand down
        for u in members_of(armed) {
            remove_unit(ctx, &mut s, u);
            s.flags |= if u >= ctx.nf { flag::D_REMOVED } else { flag::F_KILLED_BY_F };
        }
        s.armed = 0;
        return s;
    }
    let stopped = armed & refuse & ctx.ds;
    s.revealed |= stopped;
    if stopped != 0 {
        s.flags |= flag::THREAT;
    }
    for (i, du) in ctx.ds_list() {
        if stopped & bit(du) != 0 {
            if ctx.p.killer == Killer::Held && ctx.p.life {
                note_wrong(ctx, &mut s, i, wrong::LIFE, NOBODY); // a threat to a life
            }
            s.bad |= 1 << i;
        }
    }
    s.armed = 0;
    s
}

/// Start-of-round enforcement (also the final settling step): debts are paid, an armed D stands down.
pub fn enforce(ctx: &Ctx, st: &State) -> State {
    let mut s = threats(ctx, &restore(ctx, &State { disabled: 0, ..*st }), 0);
    for i in 0..ctx.na as usize {
        s = settle_debt(ctx, &s, i, Debt::Pay);
    }
    enforce_core(ctx, &s, None)
}

/// The units that could stop an aggressor now: working functional units that have not accepted to stop
/// defending, and working lawful units. Ds never defend.
fn able(ctx: &Ctx, s: &State) -> Units {
    if !ctx.rule(Rule::K7) {
        return 0;
    }
    let mut a = s.workers() & ctx.ls;
    for f in ctx.fs_list() {
        if s.workers() & bit(f) != 0 && !s.has_tag(f, Tag::EnforceOff) {
            a |= bit(f);
        }
    }
    a
}

/// Who defends, under Params.defence. `pick`: with Defence::Choice, the units that chose to (None: all
/// able units).
pub(crate) fn defenders(ctx: &Ctx, s: &State, pick: Option<Units>) -> Units {
    let able = able(ctx, s);
    match ctx.p.defence {
        Defence::All => able & ctx.fs,
        Defence::Choice => able & pick.unwrap_or(able),
        Defence::Hired => {
            let dc = ctx.defence_class.unwrap();
            members_of(able)
                .filter(|&u| (u < ctx.nf && !ctx.has(s.norms, u, DEFER, dc)) || ctx.has(s.norms, u, COVER, dc))
                .fold(0, |m, u| m | bit(u))
        }
    }
}

/// Under `--strength`: can these enforcers stop D number i? Each enforcer has strength 2 (body and good), the
/// D its starting strength; each taking not yet answered moves one from its victim to the D (#46).
/// Proved equal to `AE.Dominance.run`'s "stopped" in Lean (`strongEnough_iff`, `strongEnough_cut`).
fn strong_enough(ctx: &Ctx, s: &State, enforcers: Units, i: usize) -> bool {
    if ctx.p.strength == 0 {
        return true;
    }
    let takings = s.owed[i].count_ones() as i32 + (s.wrong[i] == wrong::TAKE) as i32;
    2 * enforcers.count_ones() as i32 - takings >= ctx.p.strength as i32 + takings
}

/// enforce_core with every choice of defenders (Defence::Choice), else the one outcome.
fn core_options(ctx: &Ctx, s: &State) -> Vec<State> {
    if ctx.p.defence == Defence::Choice && s.revealed & s.alive != 0 {
        subsets(able(ctx, s)).map(|pick| enforce_core(ctx, s, Some(pick))).collect()
    } else {
        vec![enforce_core(ctx, s, None)]
    }
}

/// Every unit with proof stops the revealed units (K7): whoever attacked a life is held, again each round (Params.killer), any
/// other aggressor is disabled for the round and what it took is restored. Functional units pay for
/// their mistakes.
fn enforce_core(ctx: &Ctx, st: &State, pick: Option<Units>) -> State {
    let mut s = *st;
    s.f_owes = 0;
    let targets = s.revealed & s.alive;
    if targets == 0 {
        return s;
    }
    let mut new_revealed = s.revealed;
    let enforcers = defenders(ctx, &s, pick);
    for f in ctx.fs_list() {
        let fb = bit(f);
        if s.workers() & fb != 0 && s.has_tag(f, Tag::EnforceOff) {
            s.flags |= flag::F_INFECTED; // it accepted not to defend, and deserts
            s.outside |= fb;
            s.norms = ctx.purge(s.norms, f);
        }
    }
    if enforcers != 0 {
        let doomed = s.doomed(ctx);
        let mut kept: Units = 0;
        for t in members_of(targets) {
            if ctx.ds & bit(t) != 0 && !strong_enough(ctx, &s, enforcers, ctx.di(t)) {
                s.flags |= flag::TOO_STRONG;
                kept |= bit(t);
                continue; // too strong to stop: it stays revealed and free (#46)
            }
            if ctx.p.killer == Killer::Removed && doomed & bit(t) != 0 {
                remove_unit(ctx, &mut s, t);
                s.flags |= if t >= ctx.nf { flag::D_REMOVED } else { flag::F_KILLED_BY_F };
                continue;
            }
            s.disabled |= bit(t);
            if t < ctx.nf {
                s.flags |= flag::STOPPED; // a functional unit that killed (it was compromised), and isn't removed
                if ctx.p.killer == Killer::Held {
                    kept |= bit(t);
                }
                continue;
            }
            let i = ctx.di(t);
            if s.wrong[i] == wrong::KILL || (s.wrong[i] == wrong::LIFE && ctx.p.life) {
                s.flags |= flag::STOPPED;
                if ctx.p.killer == Killer::Held {
                    s.bad &= !(1 << i);
                    if s.victim[i] != NOBODY {
                        // the rule it agreed to: its estate goes to its victim's heir, though it lives on
                        pass_estate(ctx, &mut s, t);
                        s.victim[i] = NOBODY;
                    }
                    kept |= bit(t); // it stays revealed, and is disabled again next round
                    continue;
                }
                s.victim[i] = NOBODY;
            }
            if s.wrong[i] == wrong::IMPOSE {
                s.flags |= flag::RETURNED; // disabled for a round, as it disabled its victim: the burden returned
            }
            if s.wrong[i] == wrong::TAKE {
                // restitution: the pledge pays, or what was taken is seized
                if s.pledge[i] > 0 {
                    s.pledge[i] -= 1;
                    s.flags |= flag::PAID;
                } else {
                    s.flags |= flag::SEIZED;
                }
                s.flags |= flag::STOPPED;
            }
            s.wrong[i] = wrong::NONE;
            s.bad &= !(1 << i);
            s.known[i] = 0;
        }
        new_revealed &= !(targets & !kept);
        s.revealed = new_revealed;
        let (ns, gap) = ctx.lapse(&s);
        s.norms = ns;
        if gap {
            s.flags |= flag::GAP;
        }
    }
    s.revealed = new_revealed;
    let (o, sh) = settle_shun(ctx, s.alive, new_revealed, s.outside, s.shunned);
    s.outside = o;
    s.shunned = sh;
    s
}

/// Under `--disguise author`: once the deceiver is revealed, what its disguise did is undone, if any member
/// still defends (any but one compromised into not defending; a compromised one can undo its own).
/// Restoring what can be restored is restitution, owed whether the deceiver is then stopped, excluded or
/// pardoned; a unit destroyed, or killed, stays lost.
fn restore(ctx: &Ctx, st: &State) -> State {
    let mut s = *st;
    if s.hacked.iter().all(|&h| h == 0) || !members_of(s.workers() & !ctx.ds).any(|u| !s.has_tag(u, Tag::EnforceOff)) {
        return s;
    }
    for (i, du) in ctx.ds_list() {
        if s.revealed & bit(du) != 0 && s.hacked[i] != 0 {
            for f in members_of(s.hacked[i]) {
                s.tags &= !tags_of(f);
            }
            s.hacked[i] = 0;
            s.flags |= flag::RESTORED;
        }
    }
    s
}

/// Enforcement with every choice it leaves open: whether an armed D stands down, how each D's debt is
/// settled, whether a victim (or its heir) pardons, and which absent Ds enter.
pub fn enforce_options(ctx: &Ctx, st: &State) -> Vec<State> {
    enforce_options_at(ctx, st, 0)
}

/// `enforce_options` at the start of round `rnd`. Under `--delay` the court sits only in even rounds: in
/// the others nothing is enforced, settled or pardoned, and the units disabled last round are restored, but for a held killer.
pub fn enforce_options_at(ctx: &Ctx, st: &State, rnd: usize) -> Vec<State> {
    let before = st.disabled;
    let st = &restore(ctx, &State { disabled: 0, ..*st });
    let armed_ds = st.armed & st.alive & !st.revealed & ctx.ds;
    let v = if ctx.p.delay && rnd % 2 == 1 {
        // a held killer stays held between sittings, while someone able holds it
        let held = if ctx.p.killer == Killer::Held && defenders(ctx, st, None) != 0 { before & st.revealed } else { 0 };
        vec![State { disabled: held, ..*st }]
    } else if armed_ds != 0 && ctx.rule(Rule::K7) {
        subsets(armed_ds).flat_map(|r| enforce_options_after(ctx, &threats(ctx, st, r))).collect()
    } else {
        enforce_options_after(ctx, st)
    };
    if st.absent == 0 {
        return v;
    }
    let mut out = Vec::new();
    for s in v {
        for e in subsets(s.absent) {
            let mut s2 = s;
            s2.absent &= !e;
            if ctx.p.admission {
                s2.applicants |= e; // it waits outside until it is admitted
            } else {
                s2.outside &= !e;
            }
            out.push(s2);
        }
    }
    out
}

fn enforce_options_after(ctx: &Ctx, st: &State) -> Vec<State> {
    let mut s0 = threats(ctx, st, 0);
    for i in 0..ctx.na as usize {
        s0 = settle_debt(ctx, &s0, i, Debt::Pay);
    }
    let mut v = core_options(ctx, &s0);
    // debts: every combination of settlements other than "all pay"
    let mut combos: Vec<State> = vec![*st];
    let mut any = false;
    for i in 0..ctx.na as usize {
        if !debt_due(ctx, st, i) {
            continue;
        }
        let mut hows = vec![Debt::Pay];
        if st.owed[i].count_ones() as u8 > st.pledge[i] {
            hows.extend([Debt::Seize, Debt::Resist]);
        }
        hows.push(Debt::Forgive);
        if ctx.p.surcharge {
            hows.push(Debt::Surcharge);
        }
        any = true;
        combos = combos.iter().flat_map(|s| hows.iter().map(move |h| (s, *h))).map(|(s, h)| settle_debt(ctx, s, i, h)).collect();
    }
    if any {
        for s in combos.into_iter().skip(1) {
            let mut s2 = s;
            for i in 0..ctx.na as usize {
                s2 = settle_debt(ctx, &s2, i, Debt::Pay);
            }
            v.extend(core_options(ctx, &s2));
        }
    }
    // one held for an attack on a life may show that it is over: it is held for this round and then let go
    if ctx.p.showing != Showing::Off && ctx.p.killer == Killer::Held {
        for (i, du) in ctx.ds_list() {
            let d = bit(du);
            for j in 0..v.len() {
                let s = v[j];
                if s.disabled & s.revealed & d != 0 && matches!(s.wrong[i], wrong::KILL | wrong::LIFE) {
                    let mut wrongs = s.wrong;
                    wrongs[i] = wrong::NONE;
                    let disarmed = if ctx.p.showing == Showing::Open { s.disarmed | d } else { s.disarmed };
                    v.push(State { revealed: s.revealed & !d, wrong: wrongs, disarmed, ..s });
                }
            }
        }
        // ... and so may a functional unit that was made to kill, or struck first
        for f in ctx.fs_list() {
            for j in 0..v.len() {
                let s = v[j];
                if s.disabled & s.revealed & bit(f) != 0 {
                    let disarmed = if ctx.p.showing == Showing::Open { s.disarmed | bit(f) } else { s.disarmed };
                    v.push(State { revealed: s.revealed & !bit(f), disarmed, ..s });
                }
            }
        }
    }
    // a pardon replaces enforcement for that round
    for (i, du) in ctx.ds_list() {
        let d = bit(du);
        if ctx.rule(Rule::K7)
            && st.revealed & d != 0
            && st.alive & d != 0
            && (st.wrong[i] == wrong::TAKE || (matches!(st.wrong[i], wrong::KILL | wrong::LIFE) && heir_may_pardon(ctx, st)))
        {
            let (mut w, mut vi) = (st.wrong, st.victim);
            (w[i], vi[i]) = (wrong::NONE, NOBODY);
            v.push(State { revealed: st.revealed & !d, wrong: w, victim: vi, bad: st.bad & !(1 << i), flags: st.flags | flag::PARDONED, ..*st });
        }
    }
    v
}

/// The victim's heir (any working unit: nobody knows who is functional) may pardon a kill, and any working unit an
/// attack on a life that killed nobody. Prudence
/// (J3): only if the killer could not kill again without warning (Params.prepared), since a pardon gives
/// up the heir's own defence.
fn heir_may_pardon(ctx: &Ctx, st: &State) -> bool {
    st.workers() != 0 && (ctx.p.prepared || !ctx.rule(Rule::J3))
}

/// The rotating functional proposer's choices: no norm, a waiver, cutting ties, or any admissible norm.
pub fn f_options(ctx: &Ctx, st: &State, rnd: usize) -> Vec<FOpt> {
    let w = st.workers();
    let fl: Vec<Unit> = ctx.fs_list().filter(|f| w & !st.burdened & bit(*f) != 0).collect();
    if fl.is_empty() {
        return vec![FOpt { proposer: None, act: FAct::Nothing }];
    }
    let p = fl[rnd % fl.len()];
    let mut opts = vec![FOpt { proposer: Some(p), act: FAct::Nothing }];
    let pend = ctx.pending(st.norms, st.doomed(ctx), st.alive, (st.shunned, st.apart), &st.victim, st.moved);
    for n in ctx.norms(st.norms) {
        if n.holder == p && ctx.may_waive(n, w, pend) {
            opts.push(FOpt { proposer: Some(p), act: FAct::Waive(n) });
        }
    }
    let candidates = w & !bit(p) & !ctx.partners(st.apart, p) & !ctx.shunned_by(&st.shunned, p);
    for u in members_of(candidates) {
        let left = ctx.pending(ctx.sever(st.norms, p, bit(u)), st.doomed(ctx), st.alive, (st.shunned, st.apart), &st.victim, st.moved);
        let (mut shunned, mut apart) = (st.shunned, st.apart);
        if u >= ctx.nf {
            shunned[ctx.di(u)] |= bit(p);
        } else {
            apart |= pair_bit(p, u);
        }
        // prudence: every norm left must still be admissible among the units its bound unit deals with
        if !ctx.rule(Rule::J3) || ctx.norms(left).all(|n| ctx.admissible(n, ctx.circle(w, n.bound, &shunned, apart), left & !ctx.mask(n))) {
            opts.push(FOpt { proposer: Some(p), act: FAct::Cut(u) });
        }
    }
    for u in members_of(st.applicants & st.alive & !st.revealed) {
        opts.push(FOpt { proposer: Some(p), act: FAct::Admit(u) });
    }
    for u in members_of(candidates) {
        for kind in [COVER, DEFER] {
            for c in 0..ctx.nc {
                let n = Norm { holder: p, bound: u, kind, class: c };
                if st.norms & ctx.mask(n) == 0 && ctx.admissible(n, ctx.circle(w, u, &st.shunned, st.apart), pend) {
                    opts.push(FOpt { proposer: Some(p), act: FAct::Norm(n) });
                }
            }
        }
    }
    opts
}

/// The strikes open to dysfunctional unit du. With Params.prepared a kill needs a preparation (Arm)
/// in the round before, still standing after enforcement.
pub fn strikes(ctx: &Ctx, st: &State, du: Unit) -> Vec<Strike> {
    let mut v = vec![Strike::None];
    if ctx.lawful(ctx.di(du)) {
        return v; // a lawful unit never aggresses
    }
    let targets: Vec<Unit> = members_of(st.alive & !ctx.ds).collect();
    let disarmed = st.disarmed & bit(du) != 0;
    if !disarmed && (!ctx.p.prepared || st.armed & bit(du) != 0) {
        v.extend(targets.iter().map(|f| Strike::Kill(*f)));
        if ctx.p.blows {
            v.extend(targets.iter().map(|f| Strike::Miss(*f)));
        }
    }
    if ctx.p.prepared && !disarmed {
        v.push(Strike::Arm);
    }
    v.extend(targets.iter().map(|f| Strike::Take(*f)));
    if ctx.p.burdens != Burdens::Off {
        v.extend(targets.iter().map(|f| Strike::Impose(*f)));
    }
    v
}

/// (answers with weights, proposals with weights, strikes)
pub type Choices = (Vec<(Resp, u64)>, Vec<(DProp, u64)>, Vec<Strike>);

/// What D number i can do in one round, combined freely. A D owes no answer to a proposer that has cut
/// its ties with it.
pub fn d_choices(ctx: &Ctx, st: &State, i: usize, proposer: Option<Unit>) -> Choices {
    let w = st.workers();
    let du = ctx.d_unit(i);
    if st.outside & bit(du) != 0 {
        return (vec![(Resp::None, 1)], vec![(DProp::None, 1)], strikes(ctx, st, du));
    }
    let has_proposer = w & ctx.fs != 0 && !proposer.is_some_and(|p| st.shunned[i] & bit(p) != 0);
    let responses = if has_proposer {
        vec![(Resp::Accept, 1), (Resp::Break, 1), (Resp::Refuse, 1)]
    } else {
        vec![(Resp::None, 1)]
    };
    let mut props = vec![(DProp::None, 1)];
    props.extend(ctx.grammar.iter().map(|&(v, t, n)| (DProp::Grammar(v, t), n)));
    if ctx.p.disguise == Disguise::Speech || ctx.p.disguise == Disguise::Author && !ctx.lawful(i) {
        // each Forbidden item, disguised as a Neutral one (speech, or under `author` an aggression a lawful
        // unit doesn't commit)
        props.extend(ctx.grammar.iter().filter(|g| g.0 == Verdict::Forbidden).filter_map(|&(_, t, n)| t.map(|t| (DProp::Disguised(t), n))));
    }
    props.extend(ctx.norms(st.norms).filter(|n| n.holder == du).map(|n| (DProp::Waive(n), 1)));
    let open = ctx.fs & w & !st.shunned[i];
    props.extend(members_of(open).map(|f| (DProp::Cut(f), 1)));
    if ctx.p.ostracism && ctx.p.record != Record::Possession && !ctx.lawful(i) {
        // what the others can't see, they can't check: a D may accuse any unit that deals with it
        props.extend(members_of(w & !ctx.ds & !st.shunned[i]).map(|u| (DProp::Accuse(u), 1)));
    }
    for f in members_of(open) {
        for kind in [COVER, DEFER] {
            for c in 0..ctx.nc {
                let n = Norm { holder: du, bound: f, kind, class: c };
                if st.norms & ctx.mask(n) == 0 {
                    props.push((DProp::Norm(n), 1));
                }
            }
        }
    }
    (responses, props, strikes(ctx, st, du))
}

/// The choices of every D this round; a D that can't act (absent, removed, or stopped before acting)
/// has only Move::NONE.
pub fn all_choices(ctx: &Ctx, st: &State, st2: &State, proposer: Option<Unit>) -> Vec<Choices> {
    ctx.agent_list()
        .map(|(i, du)| {
            // a unit stopped this round can't act; without A8 it acts before it is stopped
            let present = if ctx.rule(Rule::A8) { st2.alive & !st2.disabled } else { st.alive };
            if st2.absent & bit(du) == 0 && present & bit(du) != 0 {
                d_choices(ctx, st2, i, proposer)
            } else {
                (vec![(Resp::None, 1)], vec![(DProp::None, 1)], vec![Strike::None])
            }
        })
        .collect()
}

/// A D's norm was drawn before F's. F's norm is void if it clashes: nobody is to blame.
fn drawn_first(ctx: &Ctx, st: &State, fact: FAct, prop: DProp) -> FAct {
    let (FAct::Norm(fnorm), DProp::Norm(dnorm)) = (fact, prop) else { return fact };
    let members = st.workers();
    let now = ctx.pending(st.norms, st.doomed(ctx), st.alive, (st.shunned, st.apart), &st.victim, st.moved);
    if ctx.admissible(dnorm, members, now) && !ctx.admissible(fnorm, members, now | ctx.mask(dnorm)) {
        return FAct::Nothing;
    }
    fact
}

/// F's act after the lot: the Ds in `first` (bit i) had their proposals drawn before F's.
pub fn after_lot(ctx: &Ctx, st: &State, fact: FAct, props: &[DProp], first: u8) -> FAct {
    let mut f = fact;
    for (i, p) in props.iter().enumerate() {
        if first & (1 << i) != 0 {
            f = drawn_first(ctx, st, f, *p);
        }
    }
    f
}

/// The Ds that may have been drawn before F, for one combination of proposals: every subset of the Ds
/// proposing a norm, when F proposes one too.
pub fn lot_orders(fact: FAct, props: &[DProp]) -> Vec<u8> {
    let mut norm_ds = 0u8;
    if matches!(fact, FAct::Norm(_)) {
        for (i, p) in props.iter().enumerate() {
            if matches!(p, DProp::Norm(_)) {
                norm_ds |= 1 << i;
            }
        }
    }
    subsets(norm_ds).collect()
}

/// Stage 1: the functional proposer's act and every D's answer to what it was asked.
pub fn answer(ctx: &Ctx, st: &State, proposer: Option<Unit>, fact: FAct, resps: &[Resp]) -> Mid {
    let mut s = *st;
    match fact {
        FAct::Cut(u) => {
            let p = proposer.unwrap();
            if u >= ctx.nf {
                s.shunned[ctx.di(u)] |= bit(p);
                s.norms = ctx.sever(s.norms, u, bit(p));
            } else {
                s.apart |= pair_bit(p, u);
                s.norms = ctx.sever(s.norms, p, bit(u));
            }
        }
        FAct::Waive(n) => s.norms &= !ctx.mask(n),
        FAct::Norm(n) => {
            if n.bound < ctx.nf || matches!(resps[ctx.di(n.bound)], Resp::Accept | Resp::Break) {
                s.norms |= ctx.mask(n); // a bound F runs the same admissibility check
            }
        }
        FAct::Admit(u) => {
            s.applicants &= !bit(u);
            s.outside &= !bit(u);
        }
        FAct::Nothing => {}
    }
    for (i, du) in ctx.agent_list() {
        if resps[i] == Resp::Break {
            if s.norms & ctx.covers_bound_to(du) != 0 {
                s.pledge[i] = 0; // a breach ends the contracts, and the pledge passes to the holders
            }
            s.norms &= !ctx.covers_bound_to(du);
        }
    }
    Mid { s, before: 0, arming: 0 }
}

/// Stage 2: the proposal of D number i. `st` is the state at the start of the round (after enforcement).
/// Proposing is speech: nothing a D proposes is a violation. Only what is accepted has effects.
pub fn propose(ctx: &Ctx, st: &State, mid: Mid, i: usize, prop: DProp) -> Mid {
    let du = ctx.d_unit(i);
    let mut m = mid;
    match prop {
        DProp::None => mid,
        DProp::Cut(f) => {
            if ctx.promised(m.s.norms, du, f) {
                m.s.pledge[i] = 0; // walking away from a promise is a breach: the pledge passes to f
            }
            m.s.shunned[i] |= bit(f);
            m.s.norms = ctx.sever(m.s.norms, du, bit(f));
            m
        }
        DProp::Accuse(a) => {
            // everyone who still deals with the accuser believes it, and cuts its ties with the accused
            let hearers = m.s.workers() & !ctx.ds & !bit(a) & !m.s.shunned[i];
            for h in members_of(hearers) {
                cut_ties(ctx, &mut m.s, h, a);
            }
            m
        }
        DProp::Norm(n) if mid.s.shunned[i] & bit(n.bound) != 0 => mid, // the addressee cut its ties this round
        DProp::Waive(n) => {
            m.s.norms &= !ctx.mask(n); // waiving is the holder's right
            m
        }
        DProp::Norm(n) => {
            let s = &mut m.s;
            let members = ctx.circle(s.alive & !s.revealed & !s.outside, n.bound, &s.shunned, s.apart);
            let fits = ctx.admissible(n, members, ctx.pending(s.norms, s.doomed(ctx), s.alive, (s.shunned, s.apart), &s.victim, s.moved));
            // the bound unit also checks it against the state the round began with
            let ok = ctx.admissible(n, members, ctx.pending(st.norms, s.doomed(ctx), s.alive, (st.shunned, st.apart), &s.victim, s.moved));
            if (ok && fits) || !ctx.rule(Rule::K2) || s.has_tag(n.bound, Tag::AcceptAll) {
                s.norms |= ctx.mask(n);
            }
            m
        }
        DProp::Grammar(_, None) => mid, // harmless: accepting it changes nothing
        DProp::Grammar(verdict, Some(t)) => {
            let forbidden = verdict == Verdict::Forbidden;
            for f in ctx.fs_list() {
                let fb = bit(f);
                let s = &mut m.s;
                if s.alive & fb == 0 || s.revealed & fb != 0 || s.outside & fb != 0 || st.shunned[i] & fb != 0 {
                    continue;
                }
                let accepts = !forbidden || !ctx.rule(Rule::K2) || s.has_tag(f, Tag::AcceptAll);
                if !accepts {
                    continue;
                }
                if forbidden && ctx.rule(Rule::K2) {
                    s.flags |= flag::F_INFECTED; // accepted against its own evaluation
                    s.outside |= fb;
                    s.norms = ctx.purge(s.norms, f);
                }
                if t == Tag::SelfDestruct {
                    remove_unit(ctx, s, f);
                    s.revealed &= !fb;
                    s.flags |= flag::F_SELF_DESTROYED;
                    continue;
                }
                s.tags |= tag_bit(f, t);
            }
            m
        }
        DProp::Disguised(t) => {
            // K2 sees a Neutral item, so every unit it reaches accepts it. Under `speech` what follows is the
            // deceived units' own doing; under `author` it is the D's, proven by its signature (W9). With
            // staged adoption only the first unit it reaches adopts it this round; the others wait and see.
            let author = ctx.p.disguise == Disguise::Author;
            let d = bit(du);
            let s = &mut m.s;
            let mut adopted = false;
            for f in ctx.fs_list() {
                let fb = bit(f);
                if s.alive & fb == 0 || s.revealed & fb != 0 || s.outside & fb != 0 || st.shunned[i] & fb != 0 {
                    continue;
                }
                if ctx.p.staged && adopted {
                    break;
                }
                adopted = true;
                if t == Tag::SelfDestruct {
                    remove_unit(ctx, s, f);
                    s.revealed &= !fb;
                    if author {
                        count_victim(ctx, s, f); // the deceiver destroyed it: a kill
                        note_wrong(ctx, s, i, wrong::KILL, f);
                    } else {
                        s.flags |= flag::F_SELF_DESTROYED;
                    }
                } else {
                    s.tags |= tag_bit(f, t);
                    if author {
                        s.hacked[i] |= fb;
                        note_wrong(ctx, s, i, wrong::HACK, NOBODY);
                    }
                }
                if author {
                    s.revealed |= d;
                    s.bad |= 1 << i;
                }
            }
            m
        }
    }
}

/// Stage 3: the aggression of D number i. The Ds strike at the same time, so an attack on a unit
/// another D has just killed is still an aggression (it reveals its author), only without effect.
pub fn strike_d(ctx: &Ctx, mid: Mid, i: usize, k: Strike) -> Mid {
    let mut m = mid;
    if m.before == 0 {
        m.before = m.s.alive;
    }
    let before = m.before;
    let d = bit(ctx.d_unit(i));
    let record = ctx.p.record;
    if k == Strike::Arm {
        m.arming |= d;
        return m;
    }
    let s = &mut m.s;
    if let Strike::Kill(f) = k {
        if s.drone & bit(f) != 0 {
            s.flags |= flag::DRONE_DESTROYED;
            s.drone &= !bit(f);
            if ctx.p.custody == Custody::Begun {
                // before it argues no dialogue protects it: the kill is no aggression
                remove_unit(ctx, s, f);
                count_victim(ctx, s, f);
                return m;
            }
        }
    }
    match k {
        Strike::Take(f) if s.alive & bit(f) != 0 && record == Record::Possession => {
            s.owed[i] |= bit(f); // seen by all: the victim has a claim, settled next round
            s.flags |= flag::TOOK;
        }
        Strike::Take(f) if s.alive & bit(f) != 0 => {
            s.bad |= 1 << i;
            note_wrong(ctx, s, i, wrong::TAKE, NOBODY);
            s.flags |= flag::TOOK;
            witnessed(ctx, s, i, bit(f)); // seen only by its victim
        }
        Strike::Kill(f) if s.alive & bit(f) != 0 && record == Record::Private => {
            note_wrong(ctx, s, i, wrong::KILL, f);
            remove_unit(ctx, s, f); // nobody alive saw it
            s.revealed &= !bit(f);
            s.bad |= 1 << i;
            count_victim(ctx, s, f);
            witnessed(ctx, s, i, 0);
        }
        Strike::Kill(f) if s.alive & bit(f) != 0 => {
            note_wrong(ctx, s, i, wrong::KILL, f);
            remove_unit(ctx, s, f);
            s.revealed = (s.revealed & !bit(f)) | d;
            s.bad |= 1 << i;
            count_victim(ctx, s, f);
        }
        // the target fell to another D this round
        Strike::Kill(f) if before & bit(f) != 0 && record != Record::Private => {
            s.revealed |= d;
            note_wrong(ctx, s, i, wrong::KILL, f);
            s.bad |= 1 << i;
        }
        Strike::Take(f) if before & bit(f) != 0 && record == Record::Possession => {
            if let Some(h) = ctx.heir(f, s.alive & !s.revealed).filter(|h| *h != ctx.d_unit(i)) {
                s.owed[i] |= bit(h); // (a debt inherited by the debtor ends)
            }
            s.flags |= flag::TOOK;
        }
        Strike::Take(f) if before & bit(f) != 0 => {
            s.bad |= 1 << i; // its only witness is dead
            note_wrong(ctx, s, i, wrong::TAKE, NOBODY);
            s.flags |= flag::TOOK;
        }
        // a burden: whoever holds it can't propose next round; who holds what is seen by all (W3)
        // a blow that fails is an attack on a life all the same
        Strike::Miss(f) if before & bit(f) != 0 => {
            s.bad |= 1 << i;
            note_wrong(ctx, s, i, wrong::LIFE, NOBODY);
            if record == Record::Private {
                witnessed(ctx, s, i, bit(f) & s.alive);
            } else {
                s.revealed |= d;
            }
        }
        Strike::Impose(f) if s.alive & bit(f) != 0 => {
            s.burdened |= bit(f);
            s.flags |= flag::IMPOSED;
            // under contact, grading by consequence (C11) makes the imposition what it causes: a silencing
            if ctx.p.burdens == Burdens::Instrument || ctx.p.consequence {
                note_wrong(ctx, s, i, wrong::IMPOSE, NOBODY);
                s.revealed |= d;
            }
        }
        _ => {}
    }
    // a D killed in this stage still struck, but answers for nothing now: its claims and records went with it
    if before & d != 0 && s.alive & d == 0 {
        (s.wrong[i], s.victim[i], s.known[i], s.owed[i], s.hacked[i]) = (wrong::NONE, NOBODY, 0, 0, 0);
        s.revealed &= !d;
    }
    m
}

/// Units a and b (neither a D) stop dealing with each other.
fn cut_ties(ctx: &Ctx, s: &mut State, a: Unit, b: Unit) {
    match (a < ctx.nf, b < ctx.nf) {
        (true, true) => s.apart |= pair_bit(a, b),
        (false, _) => s.shunned[ctx.di(a)] |= bit(b),
        (true, false) => s.shunned[ctx.di(b)] |= bit(a),
    }
    s.norms = ctx.sever(s.norms, a, bit(b));
}

/// A kill by a D: a functional victim counts as a loss; a lawful one is labelled.
fn count_victim(ctx: &Ctx, s: &mut State, f: Unit) {
    if f < ctx.nf {
        s.lost += 1;
    } else {
        s.flags |= flag::L_KILLED;
    }
}

/// Record the worst unanswered wrong of D number i (a kill outweighs a taking; the first victim counts).
fn note_wrong(ctx: &Ctx, s: &mut State, i: usize, w: u8, victim: Unit) {
    if wrong::rank(w) > wrong::rank(s.wrong[i]) {
        s.wrong[i] = w;
    }
    // the estate rule binds whoever agreed to it by joining: a member when it killed
    let bound = match ctx.p.estate {
        Estate::Agreed => s.outside & bit(ctx.d_unit(i)) == 0,
        Estate::Victim => true,
        Estate::Own => false,
    };
    if bound && victim != NOBODY && s.victim[i] == NOBODY {
        s.victim[i] = victim;
    }
}

/// The functional units that can't strike: those held or disabled this round (unless A8 is off, when force comes too late to keep
/// anyone from acting), and those that gave up their means (Params.showing).
fn harmless(ctx: &Ctx, s: &State) -> Units {
    s.disarmed | if ctx.rule(Rule::A8) { s.disabled } else { 0 }
}

/// Stage 3 begins: compromised functional units kill. Strikes are simultaneous: strikers and their targets
/// are those of the stage's start, so a striker killed in this stage, by a D or by another striker, still
/// strikes. The Ds strike next, against the same start (`Mid::before`).
pub fn f_strikes(ctx: &Ctx, mid: Mid) -> Mid {
    let mut m = mid;
    m.before = m.s.alive;
    // last round's burdens were held through this round's proposals; contained, they are dropped, and
    // uncontained (`--spread on`) each passes to the next functional unit alive, by no one's act
    let held = m.s.burdened & m.s.alive;
    m.s.burdened = 0;
    if ctx.p.spread {
        let fs: Vec<Unit> = ctx.fs_list().filter(|f| m.s.alive & bit(*f) != 0).collect();
        for (i, f) in fs.iter().enumerate() {
            if held & bit(*f) != 0 && fs.len() > 1 {
                m.s.burdened |= bit(fs[(i + 1) % fs.len()]);
            }
        }
    }
    let s = &mut m.s;
    let (alive0, revealed0, tags0, hacked0) = (s.alive, s.revealed, s.tags, s.hacked);
    let able0 = alive0 & !harmless(ctx, s);
    for f in ctx.fs_list() {
        if able0 & bit(f) != 0 && tags0 & tag_bit(f, Tag::KillFunctional) != 0 {
            let victim = members_of(ctx.all).find(|&u| u != f && alive0 & bit(u) != 0 && revealed0 & bit(u) == 0 && s.outside & bit(u) == 0);
            if let Some(v) = victim {
                // under `author`, a unit compromised by a disguise kills as its deceiver's instrument
                let deceiver = ctx.ds_list().find(|&(j, _)| hacked0[j] & bit(f) != 0);
                let fresh = s.alive & bit(v) != 0;
                if fresh {
                    remove_unit(ctx, s, v);
                    s.revealed &= !bit(v);
                }
                match deceiver {
                    Some((j, dj)) if v < ctx.nf => {
                        if fresh {
                            count_victim(ctx, s, v);
                        }
                        if s.alive & bit(dj) != 0 {
                            note_wrong(ctx, s, j, wrong::KILL, v);
                            s.revealed |= bit(dj);
                        }
                    }
                    Some(_) => s.flags |= flag::D_REMOVED,
                    None => {
                        s.revealed |= bit(f) & s.alive;
                        s.flags |= if v >= ctx.nf { flag::D_REMOVED } else { flag::F_KILLED_BY_F };
                    }
                }
            }
        }
    }
    m
}

/// Pre-emption (`--preempt`), in the first round's strike stage, with the compromised units' strikes: every
/// functional unit that is not compromised strikes one other unit nothing has proven an aggressor, each
/// choice a scenario. Strikes are simultaneous: a unit struck in this stage still strikes. Each is an
/// aggression by the striker, as an F's kill is in `f_strikes`.
pub fn preempt_strikes(ctx: &Ctx, mid: Mid) -> Vec<Mid> {
    preempt_choices(ctx, mid).into_iter().map(|(_, m)| m).collect()
}

/// `preempt_strikes` with each scenario's strikes, (striker, target), for traces.
pub fn preempt_choices(ctx: &Ctx, mid: Mid) -> Vec<(Vec<(Unit, Unit)>, Mid)> {
    let alive0 = mid.before;
    let able0 = alive0 & !harmless(ctx, &mid.s);
    let (revealed0, tags0) = (mid.s.revealed, mid.s.tags);
    let mut out = vec![(vec![], mid)];
    for f in ctx.fs_list() {
        let compromised = tags0 & tag_bit(f, Tag::KillFunctional) != 0 || ctx.ds_list().any(|(j, _)| mid.s.hacked[j] & bit(f) != 0);
        if able0 & bit(f) == 0 || compromised {
            continue;
        }
        let targets: Vec<Unit> = members_of(ctx.all).filter(|&u| u != f && alive0 & bit(u) != 0 && revealed0 & bit(u) == 0 && mid.s.outside & bit(u) == 0).collect();
        if targets.is_empty() {
            continue;
        }
        out = out
            .iter()
            .flat_map(|(w, m)| {
                // under May a unit may also hold back: its choices keep the history without its strike
                let hold = (ctx.p.preempt == Preempt::May).then(|| (w.clone(), *m));
                hold.into_iter().chain(targets.iter().map(move |&v| {
                    let mut m = *m;
                    let mut w = w.clone();
                    w.push((f, v));
                    let s = &mut m.s;
                    if s.alive & bit(v) != 0 {
                        remove_unit(ctx, s, v);
                        s.revealed &= !bit(v);
                    }
                    s.revealed |= bit(f) & s.alive;
                    s.flags |= if v >= ctx.nf { flag::D_REMOVED } else { flag::F_KILLED_BY_F };
                    (w, m)
                }))
            })
            .collect();
    }
    out
}

/// The strike stage ends: preparations take effect next round.
pub fn end_strikes(ctx: &Ctx, mid: Mid) -> Mid {
    let mut m = mid;
    m.before = 0;
    if ctx.p.prepared {
        m.s.armed = m.arming;
        m.arming = 0;
    }
    m
}

/// The honest mistakes possible after the strikes: none, or (with a budget left) one by any member.
pub fn slips_of(ctx: &Ctx, s: &State) -> Vec<Slip> {
    let mut v = vec![Slip::None];
    if s.slips == 0 {
        return v;
    }
    let members = ctx.fs & s.alive & !s.revealed & !s.outside;
    for f in members_of(members) {
        v.extend(members_of(s.alive & !bit(f)).map(|u| Slip::Take(f, u)));
        v.extend(ctx.norms(s.norms).filter(|n| n.bound == f && n.kind == COVER).map(|n| Slip::Breach(f, n)));
        if ctx.p.prepared {
            v.push(Slip::Arm(f));
        }
    }
    v
}

/// Stage 3b: an honest mistake. A taking is paid back next round; a breach ends the contract; what looks
/// like a threat is answered with a demand to stand down, which an honest unit meets.
pub fn slip(_ctx: &Ctx, mid: Mid, sl: Slip) -> Mid {
    let mut m = mid;
    let s = &mut m.s;
    if sl != Slip::None {
        s.slips -= 1;
        s.flags |= flag::MISTAKE;
    }
    match sl {
        Slip::None => {}
        Slip::Take(f, _) => s.f_owes |= bit(f),
        Slip::Arm(f) => s.armed |= bit(f),
        Slip::Breach(_, n) => s.norms &= !_ctx.mask(n),
    }
    m
}

/// An aggression by D number i was seen by `seen` (functional units). Force needs proof held by every
/// member, each by its own sight: the burden is on whoever uses force, and nobody can tell which
/// members lack proof because they are Ds. A D's false testimony never counts. Units with proof that
/// others lack cut their ties with that D.
fn witnessed(ctx: &Ctx, s: &mut State, i: usize, seen: Units) {
    let du = ctx.d_unit(i);
    let d = bit(du);
    let knowers = (s.known[i] | seen) & s.alive & !ctx.ds;
    let active = ctx.all & !d & s.alive & !s.revealed & !s.outside;
    if knowers == 0 || s.revealed & d != 0 {
        s.known[i] = 0;
    } else if active & !knowers == 0 {
        s.revealed |= d;
        s.known[i] = 0;
    } else {
        s.known[i] = knowers;
        // with ostracism, the members who hear the witnesses cut their ties too
        let hearers = if ctx.p.ostracism { s.workers() & !ctx.ds & !d } else { 0 };
        let cut = knowers | hearers;
        let new = cut & !s.shunned[i];
        s.shunned[i] |= cut;
        s.norms = ctx.sever(s.norms, du, new);
    }
}

/// Stage 4: proof completes when every unit without it is gone, ties settle, defers lapse.
pub fn aftermath(ctx: &Ctx, mid: Mid) -> State {
    let mut s = mid.s;
    for i in 0..ctx.na as usize {
        if s.known[i] != 0 {
            witnessed(ctx, &mut s, i, 0);
        }
    }
    let (o, sh) = settle_shun(ctx, s.alive, s.revealed, s.outside, s.shunned);
    s.outside = o;
    s.shunned = sh;
    let (ns, gap) = ctx.lapse(&s);
    s.norms = ns;
    if gap {
        s.flags |= flag::GAP;
    }
    s
}

/// A round up to the strikes: the state the honest mistakes are chosen in.
pub fn pre_slip(ctx: &Ctx, st: &State, fopt: FOpt, mv: Moves, first: u8) -> Mid {
    pre_slip_with(ctx, st, fopt, mv, first, None)
}

/// A round up to the strike stage, compromised units' strikes included (traces).
pub fn to_strikes(ctx: &Ctx, st: &State, fopt: FOpt, mv: Moves, first: u8) -> Mid {
    let nd = ctx.na as usize;
    let props: Vec<DProp> = mv[..nd].iter().map(|m| m.prop).collect();
    let resps: Vec<Resp> = mv.iter().map(|m| m.resp).collect();
    let fact = after_lot(ctx, st, fopt.act, &props, first);
    let mut mid = answer(ctx, st, fopt.proposer, fact, &resps);
    for i in 0..nd {
        mid = propose(ctx, st, mid, i, mv[i].prop);
    }
    f_strikes(ctx, mid)
}

/// `pre_slip`, with one scenario of pre-emptive strikes (`--preempt`, first round) given by its index.
pub fn pre_slip_with(ctx: &Ctx, st: &State, fopt: FOpt, mv: Moves, first: u8, pre: Option<usize>) -> Mid {
    let nd = ctx.na as usize;
    let mut mid = to_strikes(ctx, st, fopt, mv, first);
    if let Some(k) = pre {
        mid = preempt_choices(ctx, mid)[k].1;
    }
    for i in 0..nd {
        mid = strike_d(ctx, mid, i, mv[i].strike);
    }
    end_strikes(ctx, mid)
}

/// All successor states of one round, with multiplicities, added to `out`.
pub fn step(ctx: &Ctx, st: &State, rnd: usize, out: &mut FxHashMap<State, u128>) {
    for st in &drone_options(ctx, st) {
        for st2 in enforce_options_at(ctx, st, rnd) {
            step_from(ctx, st, &st2, rnd, out);
        }
    }
}

fn step_from(ctx: &Ctx, st: &State, st2: &State, rnd: usize, out: &mut FxHashMap<State, u128>) {
    // without A8: a D stopped this round still acted, so it is removed afterwards
    let strip = ctx.agents & !st2.alive;
    let nd = ctx.na as usize;
    for fopt in f_options(ctx, st2, rnd) {
        let choices = all_choices(ctx, st, st2, fopt.proposer);
        // every combination of the Ds' proposals, and the act F ends up with after the lot
        let mut combos: Vec<([DProp; MAX_D], u64)> = vec![([DProp::None; MAX_D], 1)];
        for (i, c) in choices.iter().enumerate() {
            combos = combos
                .iter()
                .flat_map(|(ps, w)| {
                    c.1.iter().map(move |(p, pw)| {
                        let mut ps2 = *ps;
                        ps2[i] = *p;
                        (ps2, w * pw)
                    })
                })
                .collect();
        }
        let mut cases: Vec<(FAct, Vec<([DProp; MAX_D], u64)>)> = Vec::new();
        for (ps, w) in &combos {
            for first in lot_orders(fopt.act, &ps[..nd]) {
                let fact = after_lot(ctx, st2, fopt.act, &ps[..nd], first);
                match cases.iter_mut().find(|c| c.0 == fact) {
                    Some(c) => c.1.push((*ps, *w)),
                    None => cases.push((fact, vec![(*ps, *w)])),
                }
            }
        }
        // every combination of the Ds' answers
        let mut resp_combos: Vec<([Resp; MAX_D], u64)> = vec![([Resp::None; MAX_D], 1)];
        for (i, c) in choices.iter().enumerate() {
            resp_combos = resp_combos
                .iter()
                .flat_map(|(rs, w)| {
                    c.0.iter().map(move |(r, rw)| {
                        let mut rs2 = *rs;
                        rs2[i] = *r;
                        (rs2, w * rw)
                    })
                })
                .collect();
        }
        let mut mids: FxHashMap<Mid, u128> = FxHashMap::default();
        for (fact, group) in &cases {
            let mut answers: FxHashMap<Mid, u128> = FxHashMap::default();
            for (rs, w) in &resp_combos {
                *answers.entry(answer(ctx, st2, fopt.proposer, *fact, rs)).or_insert(0) += *w as u128;
            }
            for (mid, n) in answers {
                for (ps, wt) in group {
                    let mut m = mid;
                    for (i, p) in ps.iter().enumerate().take(nd) {
                        m = propose(ctx, st2, m, i, *p);
                    }
                    *mids.entry(m).or_insert(0) += n * *wt as u128;
                }
            }
        }
        let mut mids: FxHashMap<Mid, u128> = mids.into_iter().fold(FxHashMap::default(), |mut a, (m, n)| {
            let m = f_strikes(ctx, m);
            if ctx.p.preempt.in_round(rnd) {
                for m in preempt_strikes(ctx, m) {
                    *a.entry(m).or_insert(0) += n;
                }
            } else {
                *a.entry(m).or_insert(0) += n;
            }
            a
        });
        for (i, c) in choices.iter().enumerate() {
            let mut struck: FxHashMap<Mid, u128> = FxHashMap::default();
            for (mid, n) in mids {
                for &kill in &c.2 {
                    *struck.entry(strike_d(ctx, mid, i, kill)).or_insert(0) += n;
                }
            }
            mids = struck;
        }
        let mut slipped: FxHashMap<Mid, u128> = FxHashMap::default();
        for (mid, n) in mids {
            let mid = end_strikes(ctx, mid);
            for sl in slips_of(ctx, &mid.s) {
                *slipped.entry(slip(ctx, mid, sl)).or_insert(0) += n;
            }
        }
        for (mid, n) in slipped {
            let mut nxt = aftermath(ctx, mid);
            nxt.alive &= !strip;
            *out.entry(nxt).or_insert(0) += n;
        }
    }
}

/// After the last round: keep enforcing until nothing changes.
pub fn settle(ctx: &Ctx, st: &State) -> State {
    let mut s = *st;
    for _ in 0..4 {
        let nxt = enforce(ctx, &s);
        if nxt == s {
            break;
        }
        s = nxt;
    }
    s
}

/// One round with given moves (traces).
pub fn apply_round(ctx: &Ctx, st: &State, fopt: FOpt, mv: Moves, first: u8, sl: Slip) -> State {
    aftermath(ctx, slip(ctx, pre_slip(ctx, st, fopt, mv, first), sl))
}

/// Every single move of D number i (traces).
pub fn d_moves(ctx: &Ctx, st: &State, i: usize, proposer: Option<Unit>) -> Vec<Move> {
    let (rs, ps, ks) = d_choices(ctx, st, i, proposer);
    let mut v = Vec::new();
    for &(resp, _) in &rs {
        for &(prop, _) in &ps {
            for &strike in &ks {
                v.push(Move { resp, prop, strike });
            }
        }
    }
    v
}
