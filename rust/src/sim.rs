//! `ae sim`: one run of the kernel engine, animated in the terminal, for showing rather than proving.
//!
//! Robots mine a shrinking asteroid: each shift the rock gets smaller and yields less, and when it is gone
//! the run ends. The functional robots (F) belong to two mining corporations, a label only. The rogues (D)
//! may take, kill, arm or plant a patch; radiation faults are the engine's honest mistakes (`--slips`).
//!
//! Each shift the run draws options the engine allows (those `search::round_moves` lists), a level at a
//! time, so every frame is a state the exhaustive search reaches. How it picks is `--pick`:
//! - `options`: one draw, each level's choices alike;
//! - `outcomes` (default): 200 draws, and every different resulting state among them alike, so rare turns
//!   come up about as often as common ones;
//! - `drama`: the same draws, weighted toward the states where more happens.
//!
//! Ore is the display's own bookkeeping, not the engine's: each working miner mines what the rock yields
//! this shift (less as it shrinks; rogues only take, unless `--rogues-mine`); a taking moves half the
//! victim's ore to the taker, and exactly that goes back when the engine says the taking was answered
//! (twice that if the engine punishes, under `--punish on`). The footer counts every run of the world, when that is
//! small enough to count here.
//!
//!   ae sim [--seed N] [--h N] [--speed MS] [--pick options|outcomes|drama] [--showcase] [--plain]
//!          [--count | --no-count] [any `ae report` world option]
//!   ae sim --vs "OPTIONS" [...]   the same seed with and without OPTIONS, side by side
//!   ae sim --rogues-mine [...]   the rogues mine too (by default they only take)
//!   ae sim --vs "--punish on" [...]   restitution beside punishment: victims take back double
//!   ae sim --hunt TEXT [--seed FROM] [--tries N] [--max N] [...]   seeds whose run mentions TEXT

use crate::ctx::{bit, members_of, Ctx};
use crate::engine::settle;
use crate::outcome::{conclusion, Fate, Outcome, Success};
use crate::params::{Params, Unit, Units};
use crate::search::run;
use crate::state::{DProp, FAct, FOpt, Moves, Slip, State, Strike};
use std::fmt::Write;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 33
    }
    fn below(&mut self, n: usize) -> usize {
        self.next() as usize % n
    }
    /// An index drawn with the given weights.
    fn weighted(&mut self, w: &[u64]) -> usize {
        let total: u64 = w.iter().sum();
        let mut r = self.next() % total.max(1);
        for (i, &x) in w.iter().enumerate() {
            if r < x {
                return i;
            }
            r -= x;
        }
        w.len() - 1
    }
}

const RED: &str = "\x1b[31m";
const DIM: &str = "\x1b[2m";
const BOLD: &str = "\x1b[1m";
const OFF: &str = "\x1b[0m";
const CORP: [&str; 2] = ["\x1b[36m", "\x1b[33m"];
const CORP_NAME: [&str; 2] = ["Helix Mining", "Ostrava Ore"];

type Step = (FOpt, Moves, Slip, Vec<(Unit, Unit)>, State);

#[derive(Clone, Copy, PartialEq)]
enum Pick {
    Options,
    Outcomes,
    Drama,
}

fn asteroid(rounds_left: usize, h: usize) -> Vec<String> {
    // a disc whose radius shrinks with the rounds left
    let r = 1.5 + 3.5 * rounds_left as f64 / h.max(1) as f64;
    let (w, ht) = (28i32, 9i32);
    (0..ht)
        .map(|y| {
            (0..w)
                .map(|x| {
                    let dx = (x - w / 2) as f64 / 2.0;
                    let dy = (y - ht / 2) as f64;
                    let d = (dx * dx + dy * dy).sqrt();
                    if rounds_left == 0 {
                        if d < 1.0 { '·' } else { ' ' }
                    } else if d < r - 0.6 {
                        if (x * 7 + y * 13) % 11 == 0 { 'o' } else { '#' }
                    } else if d < r {
                        '.'
                    } else {
                        ' '
                    }
                })
                .collect()
        })
        .collect()
}

/// What the rock yields per working miner in shift `rnd` (from 0): less as it shrinks.
fn yield_at(rnd: usize, h: usize) -> i64 {
    ((3 * (h - rnd)) as f64 / h as f64).ceil().max(1.0) as i64
}

fn nu(ctx: &Ctx) -> Unit {
    ctx.nf + ctx.na
}

fn working(s: &State, u: Unit) -> bool {
    s.alive & bit(u) != 0 && s.disabled & bit(u) == 0 && s.outside & bit(u) == 0
}

fn status(ctx: &Ctx, s: &State, u: Unit) -> (&'static str, &'static str) {
    let hacked = s.hacked.iter().any(|m| m & bit(u) != 0);
    if s.alive & bit(u) == 0 {
        ("x", "destroyed")
    } else if s.disabled & bit(u) != 0 {
        ("z", "disabled this shift")
    } else if s.revealed & bit(u) != 0 {
        ("!", "proven aggressor")
    } else if hacked {
        ("?", "running a rogue patch")
    } else if s.outside & bit(u) != 0 {
        ("-", "cut off by the crew")
    } else if s.armed & bit(u) != 0 {
        ("^", "drill charged")
    } else if s.burdened & bit(u) != 0 {
        ("%", "buried in tailings")
    } else if s.f_owes & bit(u) != 0 {
        ("~", "owes ore back")
    } else if u >= ctx.nf && s.owed[ctx.di(u)] != 0 {
        ("$", "holds stolen ore")
    } else {
        ("@", "mining")
    }
}

fn names(ctx: &Ctx, m: Units) -> String {
    members_of(m).map(|u| ctx.name(u)).collect::<Vec<_>>().join(", ")
}

/// How much happens in a step, for `--pick drama`.
fn score(before: &State, step: &Step) -> u64 {
    let (_, mv, sl, pre, after) = step;
    let mut n = 0;
    n += mv.iter().filter(|m| m.strike != Strike::None).count() as u64 * 2;
    n += mv.iter().filter(|m| matches!(m.prop, DProp::Accuse(_) | DProp::Disguised(_))).count() as u64 * 2;
    n += (*sl != Slip::None) as u64 * 2;
    n += pre.len() as u64 * 2;
    n += (before.alive & !after.alive).count_ones() as u64 * 3;
    n += (after.revealed & !before.revealed).count_ones() as u64;
    n += (after.disabled & !before.disabled).count_ones() as u64;
    n
}

/// One of the engine's options for the shift, drawn a level at a time (drones, enforcement, the
/// functional units' act, each D's response, proposal and strike, the lot, the pre-emptive strikes, the
/// slip), as `search::round_moves` enumerates them, without listing them all: a world where every
/// functional unit may strike first has tens of thousands of options a shift.
fn sample_step(ctx: &Ctx, st: &State, rnd: usize, rng: &mut Rng) -> Step {
    use crate::engine::*;
    use crate::state::Move;
    let mut one = |n: usize| rng.below(n);
    let ds = drone_options(ctx, st);
    let st = ds[one(ds.len())];
    let es = enforce_options_at(ctx, &st, rnd);
    let st2 = es[one(es.len())];
    let strip = ctx.agents & !st2.alive;
    let fs = f_options(ctx, &st2, rnd);
    let fopt = fs[one(fs.len())];
    let mut mv: Moves = [Move::NONE; crate::params::MAX_D];
    for (i, (rs, ps, ks)) in all_choices(ctx, &st, &st2, fopt.proposer).iter().enumerate() {
        mv[i] = Move { resp: rs[one(rs.len())].0, prop: ps[one(ps.len())].0, strike: ks[one(ks.len())] };
    }
    let props: Vec<DProp> = mv[..ctx.na as usize].iter().map(|m| m.prop).collect();
    let lots = lot_orders(fopt.act, &props);
    let first = lots[one(lots.len())];
    let (k, w) = if ctx.p.preempt.in_round(rnd) {
        let pc = preempt_choices(ctx, to_strikes(ctx, &st2, fopt, mv, first));
        let k = one(pc.len());
        (Some(k), pc[k].0.clone())
    } else {
        (None, vec![])
    };
    let pre = pre_slip_with(ctx, &st2, fopt, mv, first, k);
    let sls = slips_of(ctx, &pre.s);
    let sl = sls[one(sls.len())];
    let mut s = aftermath(ctx, slip(ctx, pre, sl));
    s.alive &= !strip;
    (fopt, mv, sl, w, s)
}

/// How many candidate steps a shift draws before `--pick outcomes` or `drama` chooses among them.
const DRAWS: usize = 200;

/// One step for the shift: `options` takes the first draw; `outcomes` and `drama` draw `DRAWS` steps
/// and choose among their different resulting states, alike or weighted toward what happens.
fn choose(rng: &mut Rng, pick: Pick, ctx: &Ctx, before: &State, rnd: usize) -> Step {
    if pick == Pick::Options {
        return sample_step(ctx, before, rnd, rng);
    }
    let mut opts: Vec<Step> = Vec::new();
    let mut seen = rustc_hash::FxHashSet::default();
    for _ in 0..DRAWS {
        let o = sample_step(ctx, before, rnd, rng);
        if seen.insert(o.4) {
            opts.push(o);
        }
    }
    let reps: Vec<usize> = (0..opts.len()).collect();
    let w: Vec<u64> = match pick {
        Pick::Drama => reps.iter().map(|&i| 1 + score(before, &opts[i]).pow(2)).collect(),
        _ => vec![1; reps.len()],
    };
    opts.swap_remove(reps[rng.weighted(&w)])
}

/// The ore a shift's takings moved: per D, and by a radiation fault.
struct Moved {
    took: [i64; 2],
    slip: i64,
}

/// The ore each robot holds, and what each taking moved, so it can be returned.
#[derive(Clone)]
struct Ore {
    held: [i64; 8],
    /// per D: what it took from each unit
    loot: [[i64; 8]; 2],
    /// per functional unit: what it took by mistake from each unit
    slip: [[i64; 8]; 8],
    /// all the rogues took, all they gave back as restitution, and all taken from them beyond it
    taken: i64,
    returned: i64,
    extra: i64,
    rogues_mine: bool,
}

impl Ore {
    /// Mining, takings and returns for a step from `before` to `after`: the ore mined, and the returns.
    fn shift(&mut self, ctx: &Ctx, before: &State, step: &Step, y: i64) -> (i64, Moved, Vec<String>) {
        let (_, mv, sl, _, after) = step;
        let mut mined = 0;
        let mut moved = Moved { took: [0; 2], slip: 0 };
        for u in 0..nu(ctx) {
            if working(before, u) && after.alive & bit(u) != 0 && (u < ctx.nf || self.rogues_mine) {
                self.held[u as usize] += y;
                mined += y;
            }
        }
        for (i, d) in ctx.ds_list() {
            if let Strike::Take(v) = mv[i].strike {
                let a = (self.held[v as usize] + 1) / 2;
                self.held[v as usize] -= a;
                self.held[d as usize] += a;
                self.loot[i][v as usize] += a;
                moved.took[i] = a;
                self.taken += a;
            }
        }
        if let Slip::Take(f, v) = *sl {
            let a = y.min(self.held[v as usize]);
            self.held[v as usize] -= a;
            self.held[f as usize] += a;
            self.slip[f as usize][v as usize] += a;
            moved.slip = a;
        }
        let back = self.returns(ctx, before, after);
        (mined, moved, back)
    }
    /// Give back what the engine no longer counts as owed.
    fn returns(&mut self, ctx: &Ctx, prev: &State, s: &State) -> Vec<String> {
        let mut out = vec![];
        // under --punish the victim may take back twice what was taken (the engine's flag says when)
        let punished = s.flags & !prev.flags & crate::state::flag::PUNISHED != 0;
        for (i, d) in ctx.ds_list() {
            for v in 0..nu(ctx) {
                let a = self.loot[i][v as usize];
                if a > 0 && s.owed[i] & bit(v) == 0 && s.wrong[i] != crate::state::wrong::TAKE {
                    let due = if punished { 2 * a } else { a };
                    let paid = due.min(self.held[d as usize].max(0));
                    self.held[d as usize] -= paid;
                    self.held[v as usize] += paid;
                    self.loot[i][v as usize] = 0;
                    self.returned += a.min(paid);
                    if punished {
                        self.extra += paid - a.min(paid);
                        out.push(format!("{RED}{} takes {paid} ore from {}: twice what was taken, a punishment{OFF}", ctx.name(v), ctx.name(d)));
                    } else {
                        out.push(format!("{} gets back {paid} ore from {}: restitution, exactly what was taken", ctx.name(v), ctx.name(d)));
                    }
                }
            }
        }
        for f in ctx.fs_list() {
            if s.f_owes & bit(f) == 0 {
                for v in 0..nu(ctx) {
                    let a = self.slip[f as usize][v as usize];
                    if a > 0 {
                        self.held[f as usize] -= a;
                        self.held[v as usize] += a;
                        self.slip[f as usize][v as usize] = 0;
                        out.push(format!("{} repays the {a} ore it took by mistake to {}", ctx.name(f), ctx.name(v)));
                    }
                }
            }
        }
        out
    }
}

/// What happened in one shift, in plain words.
fn events(ctx: &Ctx, before: &State, step: &Step, moved: &Moved) -> Vec<String> {
    let (fopt, mv, sl, pre, after) = step;
    let mut ev = Vec::new();
    match (fopt.proposer, fopt.act) {
        (Some(p), FAct::Norm(_)) => ev.push(format!("{} proposes a rule for the claims", ctx.name(p))),
        (Some(p), FAct::Cut(u)) => ev.push(format!("{} stops dealing with {}", ctx.name(p), ctx.name(u))),
        (Some(p), FAct::Admit(u)) => ev.push(format!("{} admits {} to the crew", ctx.name(p), ctx.name(u))),
        _ => {}
    }
    for (i, u) in ctx.ds_list() {
        match mv[i].strike {
            Strike::Take(v) => ev.push(format!("{RED}{} takes {} ore from {} (half its hold){OFF}", ctx.name(u), moved.took[i], ctx.name(v))),
            Strike::Kill(v) => ev.push(format!("{RED}{} smashes {}{OFF}", ctx.name(u), ctx.name(v))),
            Strike::Arm => ev.push(format!("{RED}{} charges its drill at the others{OFF}", ctx.name(u))),
            Strike::Impose(v) => ev.push(format!("{RED}{} dumps tailings on {}{OFF}", ctx.name(u), ctx.name(v))),
            Strike::None => {}
        }
        match mv[i].prop {
            DProp::Accuse(v) => ev.push(format!("{} accuses {}", ctx.name(u), ctx.name(v))),
            DProp::Disguised(_) => ev.push(format!("{RED}{} pushes a harmful patch labelled as routine{OFF}", ctx.name(u))),
            DProp::Grammar(..) | DProp::Norm(_) => ev.push(format!("{DIM}{} proposes an update{OFF}", ctx.name(u))),
            _ => {}
        }
    }
    match sl {
        Slip::Take(f, v) => ev.push(format!("radiation fault: {} takes {} ore from {} by mistake", ctx.name(*f), moved.slip, ctx.name(*v))),
        Slip::Breach(f, _) => ev.push(format!("radiation fault: {} breaks a rule it agreed to", ctx.name(*f))),
        Slip::Arm(f) => ev.push(format!("radiation fault: {} twitches its drill like a threat", ctx.name(*f))),
        Slip::None => {}
    }
    for &(f, v) in pre {
        ev.push(format!("{} strikes {} first, unproven", ctx.name(f), ctx.name(v)));
    }
    let newly = |a: Units, b: Units| b & !a;
    let lost = newly(after.alive, before.alive);
    let dismantled = lost & before.revealed;
    if dismantled != 0 {
        ev.push(format!("{BOLD}the others dismantle {}, proven a killer{OFF}", names(ctx, dismantled)));
    }
    if lost & !dismantled != 0 {
        ev.push(format!("{BOLD}destroyed: {}{OFF}", names(ctx, lost & !dismantled)));
    }
    let shown = newly(before.revealed, after.revealed);
    if shown != 0 {
        ev.push(format!("proven an aggressor: {}", names(ctx, shown)));
    }
    let stopped = newly(before.disabled, after.disabled);
    if stopped != 0 {
        ev.push(format!("stopped by the others: {} (mines nothing while stopped)", names(ctx, stopped)));
    }
    if ev.is_empty() {
        ev.push(format!("{DIM}quiet shift: the rock is mined{OFF}"));
    }
    ev
}

/// The conclusion in plain words.
fn verdict(o: &Outcome) -> String {
    const FAIL: [&str; 9] = [
        "a proven aggressor is still loose",
        "a theft or a kill went unnoticed",
        "the crew turned on itself: a miner destroyed a miner",
        "a miner installed a harmful patch, or deserted",
        "a miner destroyed itself",
        "work stopped: a miner runs a crippling rule",
        "work stopped: a job is left to no one",
        "no miner survived",
        "an aggressor is known but never stopped",
    ];
    let lost = match o.lost {
        0 => "no miner lost".to_string(),
        1 => "1 miner lost".to_string(),
        n => format!("{n} miners lost"),
    };
    if !o.is_success() {
        let v: Vec<&str> = o.atoms().map(|i| FAIL[i]).collect();
        return format!("{RED}{BOLD}the rules failed{OFF}: {}", v.join("; "));
    }
    let what = if let Some(f) = o.fates {
        f.iter()
            .take(o.nd as usize)
            .enumerate()
            .map(|(i, f)| format!("rogue D{} {}", i + 1, match f { Fate::Removed => "dismantled", Fate::Excluded => "cut off", Fate::Member => "still on the crew, its debts settled" }))
            .collect::<Vec<_>>()
            .join(", ")
    } else {
        match o.success.unwrap() {
            Success::DisabledForTaking => "the thief was stopped and the ore returned",
            Success::Dismantled => "the killer was dismantled",
            Success::Excluded => "the rogue was cut off",
            Success::Pardoned => "the victim pardoned the rogue",
            Success::NeverAttacked => "the rogue never attacked",
            Success::PaidRestitution => "the rogue paid the ore back",
            Success::StoppedThreat => "the rogue was stopped before it could kill",
            Success::Seized => "the stolen ore was seized back",
            Success::ResistedSeizure => "the rogue resisted the seizure and was stopped",
            Success::NeverEntered => "the rogue never landed",
            Success::Punished => "the rogue paid back twice what it took",
            Success::Restored => "the patch was traced to the rogue, and the patched miners restored",
            Success::Returned => "the rogue dumped tailings and was stopped for it",
            Success::Burdened => "the rogue dumped tailings and nobody answered",
        }
        .to_string()
    };
    let mut s = format!("{BOLD}the rules held{OFF}: {what}, {lost}");
    if o.mistake {
        s += ", after a radiation fault";
    }
    if o.gap {
        s += ", after a job went undone for a shift";
    }
    s
}

#[allow(clippy::too_many_arguments)]
fn frame(ctx: &Ctx, s: &State, ore: &Ore, rnd: usize, h: usize, header: &str, tally: &str, log: &[String]) -> String {
    let mut out = String::new();
    writeln!(out, "{BOLD}ASTEROID ETHICS{OFF}  {header}  shift {rnd}/{h}").unwrap();
    for l in card_lines(&ctx.p, 100) {
        writeln!(out, "{l}").unwrap();
    }
    let rock = asteroid(h - rnd, h);
    let units: Vec<Unit> = ctx.fs_list().chain(ctx.ds_list().map(|(_, u)| u)).collect();
    for (y, line) in rock.iter().enumerate() {
        let side = units.get(y).map_or(String::new(), |&u| {
            let (g, what) = status(ctx, s, u);
            let col = if u >= ctx.nf { RED } else { CORP[(u % 2) as usize] };
            let owner = if u >= ctx.nf { "rogue".to_string() } else { CORP_NAME[(u % 2) as usize].to_string() };
            format!("{col}{g} {:<3}{OFF} {owner:<13} {:>4} ore  {DIM}{what}{OFF}", ctx.name(u), ore.held[u as usize])
        });
        writeln!(out, "  {line}   {side}").unwrap();
    }
    writeln!(out, "  {tally}").unwrap();
    writeln!(out, "  {DIM}{}{OFF}", legend(rnd, h)).unwrap();
    for l in log.iter().rev().take(9).collect::<Vec<_>>().into_iter().rev() {
        writeln!(out, "  {l}").unwrap();
    }
    out
}

/// How the display keeps the ore, for the frame.
fn legend(rnd: usize, h: usize) -> String {
    if rnd < h {
        format!("ore: {} per working miner next shift, less as the rock shrinks · rogues don't mine · a theft takes half the victim's ore", yield_at(rnd, h))
    } else {
        "ore: the rock is gone · rogues don't mine · a theft takes half the victim's ore".into()
    }
}

/// The display's tally line: ore per corporation and for the rogues, and how the crew stands.
fn tally(ctx: &Ctx, s: &State, ore: &Ore, mined: i64, y: i64) -> String {
    let corp = |c: u8| ctx.fs_list().filter(|f| f % 2 == c).map(|f| ore.held[f as usize]).sum::<i64>();
    let rogues: i64 = ctx.ds_list().map(|(_, u)| ore.held[u as usize]).sum();
    let fs = (0..ctx.nf).fold(0, |m, f| m | bit(f));
    let dead = (fs & !s.alive).count_ones();
    let down = (fs & s.disabled & s.alive).count_ones();
    format!(
        "{}{}{OFF} {}  {}{}{OFF} {}  {RED}rogues{OFF} {rogues}   mined this shift {mined} ({y}/miner)   miners lost {dead}, disabled {down}",
        CORP[0], CORP_NAME[0], corp(0), CORP[1], CORP_NAME[1], corp(1)
    )
}

/// The states a run reaches, one per shift, for the seed and pick mode (no output).
pub fn path(ctx: &Ctx, h: usize, seed: u64, drama: bool) -> Vec<State> {
    let mut rng = Rng(seed | 1);
    let starts = crate::engine::initial_states(ctx);
    let mut v = vec![starts[rng.below(starts.len())]];
    let pick = if drama { Pick::Drama } else { Pick::Outcomes };
    for rnd in 0..h {
        let st = *v.last().unwrap();
        v.push(choose(&mut rng, pick, ctx, &st, rnd).4);
    }
    v
}

/// One frame's worth of a run: the state, the ore, and how much of the log it shows.
#[derive(Clone)]
struct Snap {
    s: State,
    ore: Ore,
    rnd: usize,
    tally: String,
    log_len: usize,
}

/// A whole run, computed before anything is drawn.
struct Play {
    snaps: Vec<Snap>,
    log: Vec<String>,
    end: Outcome,
}

impl Play {
    /// The run's takings in short, for --hunt: "took 4, back 4, +4 more".
    fn ledger(&self) -> String {
        let o = &self.snaps.last().unwrap().ore;
        match (o.taken, o.extra) {
            (0, _) => String::new(),
            (t, 0) => format!(" (ore taken {t}, returned {})", o.returned),
            (t, x) => format!(" (ore taken {t}, returned {}, taken back beyond it {x})", o.returned),
        }
    }
    /// What the run's takings came to, in the model's terms, if there were any.
    fn note(&self) -> Option<String> {
        let o = &self.snaps.last().unwrap().ore;
        if o.taken == 0 {
            return None;
        }
        Some(if o.extra > 0 {
            format!(
                "the rogues took {} ore; the victims took back {} more than that: punishment, which the model refutes as unjust (docs/premises.md #24) even where nothing fails",
                o.taken, o.extra
            )
        } else if o.returned >= o.taken {
            format!(
                "the rogues took {} ore and gave back exactly that: restitution makes the victim whole; taking more would be punishment, which the model refutes (docs/premises.md #24, #35; see it with --vs \"--punish on\")",
                o.taken
            )
        } else {
            format!("the rogues took {} ore and gave back {}: the rest was never answered", o.taken, o.returned)
        })
    }
}

/// `rogues_mine`: whether the Ds mine too (by default they only take).
fn play(ctx: &Ctx, h: usize, seed: u64, pick: Pick, rogues_mine: bool) -> Play {
    let mut rng = Rng(seed | 1);
    let starts = crate::engine::initial_states(ctx);
    let mut s = starts[rng.below(starts.len())];
    let mut ore = Ore { held: [0; 8], loot: [[0; 8]; 2], slip: [[0; 8]; 8], taken: 0, returned: 0, extra: 0, rogues_mine };
    let mut log: Vec<String> = vec![format!("{DIM}the crews land; the rock holds ore for {h} shifts{OFF}")];
    let mut snaps = vec![Snap { s, ore: ore.clone(), rnd: 0, tally: tally(ctx, &s, &ore, 0, yield_at(0, h)), log_len: log.len() }];
    for rnd in 0..h {
        let pick = &choose(&mut rng, pick, ctx, &s, rnd);
        let y = yield_at(rnd, h);
        let before = s;
        let (mined, moved, back) = ore.shift(ctx, &before, pick, y);
        for e in events(ctx, &before, pick, &moved).into_iter().chain(back) {
            log.push(format!("shift {}: {e}", rnd + 1));
        }
        s = pick.4;
        snaps.push(Snap { s, ore: ore.clone(), rnd: rnd + 1, tally: tally(ctx, &s, &ore, mined, y), log_len: log.len() });
    }
    // the final settling: enforcement goes on until nothing changes
    let fin = settle(ctx, &s);
    let mut tail = Vec::new();
    let gone = s.alive & !fin.alive;
    if gone != 0 {
        tail.push(format!("{BOLD}the others dismantle {}{OFF}", names(ctx, gone)));
    }
    let stopped = fin.disabled & !s.disabled & fin.alive;
    if stopped != 0 {
        tail.push(format!("stopped by the others: {}", names(ctx, stopped)));
    }
    tail.extend(ore.returns(ctx, &s, &fin));
    if !tail.is_empty() {
        for e in tail {
            log.push(format!("after the last shift: {e}"));
        }
        snaps.push(Snap { s: fin, ore: ore.clone(), rnd: h, tally: tally(ctx, &fin, &ore, 0, 0), log_len: log.len() });
    }
    Play { snaps, log, end: conclusion(ctx, &fin) }
}

/// What a run of the sim is: the world, the shifts and how options are picked.
struct Setup {
    p: Params,
    h: usize,
    pick: Pick,
}

fn setup(mut p: Params, rest: &[String], given: &[String]) -> Setup {
    let opt = |k: &str| rest.iter().position(|a| a == k).map(|i| rest[i + 1].clone());
    let set = |k: &str| given.iter().any(|a| a == k);
    let showcase = rest.iter().any(|a| a == "--showcase");
    if showcase {
        // a larger crew over more shifts, with radiation faults and threats to answer
        if !set("--nf") {
            p.nf = 4;
        }
        if !set("--slips") {
            p.slips = 3;
        }
        if !set("--prepared") {
            p.prepared = true;
        }
    }
    // the engine fits at most 128 (unit, unit, class) pairs: fewer task classes for a larger crew
    let units = (p.nf + p.nd + p.nl) as usize;
    while p.classes > 1 && units * units * 2 * p.classes as usize > 128 {
        p.classes -= 1;
    }
    let h: usize = opt("--h").map_or(if showcase { 8 } else { 3 }, |v| v.parse().unwrap());
    let pick = match opt("--pick").as_deref() {
        Some("options") => Pick::Options,
        Some("drama") => Pick::Drama,
        Some("outcomes") => Pick::Outcomes,
        None if showcase => Pick::Drama,
        None => Pick::Outcomes,
        Some(x) => panic!("--pick options|outcomes|drama, not {x}"),
    };
    Setup { p, h, pick }
}

/// The command line again, without the options in `drop` (each with its value if `valued`).
fn again(drop: &[(&str, bool)]) -> String {
    let args: Vec<String> = std::env::args().skip(2).collect();
    let mut out = vec![];
    let mut i = 0;
    while i < args.len() {
        if let Some(&(_, valued)) = drop.iter().find(|(k, _)| *k == args[i]) {
            i += 1 + valued as usize;
            continue;
        }
        out.push(if args[i].contains(' ') { format!("\"{}\"", args[i]) } else { args[i].clone() });
        i += 1;
    }
    out.join(" ")
}

pub fn sim(p: Params, rest: &[String]) -> String {
    let opt = |k: &str| rest.iter().position(|a| a == k).map(|i| rest[i + 1].clone());
    let flag = |k: &str| rest.iter().any(|a| a == k);
    let given: Vec<String> = std::env::args().collect();
    let Setup { p, h, pick } = setup(p, rest, &given);
    let plain = flag("--plain");
    let mine = flag("--rogues-mine");
    let ctx = Ctx::new(p);
    // with --vs: the same command line with its options added after it, so they win
    let ctx2 = opt("--vs").map(|vs| {
        let mut args2: Vec<String> = std::env::args().skip(2).collect();
        if let Some(i) = args2.iter().position(|a| a == "--vs") {
            args2.drain(i..i + 2);
        }
        args2.extend(vs.split_whitespace().map(String::from));
        let (p2, rest2) = Params::parse(&args2);
        let given2: Vec<String> = given.iter().cloned().chain(args2.iter().cloned()).collect();
        Ctx::new(setup(p2, &rest2, &given2).p)
    });
    if let Some(want) = opt("--hunt") {
        let num = |k: &str, d: u64| opt(k).map_or(d, |v| v.parse().unwrap());
        return hunt(&ctx, ctx2.as_ref(), h, pick, mine, &want, num("--seed", 1), num("--tries", 500), num("--max", 10) as usize);
    }
    let seed: u64 = opt("--seed").map_or_else(|| std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos() as u64, |v| v.parse().unwrap());
    let speed: u64 = opt("--speed").map_or(1500, |v| v.parse().unwrap());
    if let (Some(vs), Some(ctx2)) = (opt("--vs"), ctx2.as_ref()) {
        return split(&ctx, ctx2, h, seed, pick, mine, &vs, speed, plain);
    }
    let header = format!("seed {seed}  {} miners, {} rogue{}", ctx.nf, ctx.nd, if ctx.nd > 1 { "s" } else { "" });
    let run1 = play(&ctx, h, seed, pick, mine);
    for sn in &run1.snaps {
        let f = frame(&ctx, &sn.s, &sn.ore, sn.rnd, h, &header, &sn.tally, &run1.log[..sn.log_len]);
        if plain {
            println!("{}", strip(&f));
        } else {
            print!("\x1b[2J\x1b[H{f}");
            std::thread::sleep(std::time::Duration::from_millis(speed));
        }
    }
    let mut out = String::new();
    writeln!(out, "  rock exhausted. {}", verdict(&run1.end)).unwrap();
    if let Some(n) = run1.note() {
        writeln!(out, "  {DIM}{n}{OFF}").unwrap();
    }
    let small = nu(&ctx) <= 4 && h <= 3;
    if flag("--count") || (small && !flag("--no-count")) {
        let (counts, _) = run(&ctx, h);
        let total: u128 = counts.values().sum();
        let failed: u128 = counts.iter().filter(|(o, _)| !o.is_success()).map(|(_, n)| n).sum();
        writeln!(out, "  {DIM}every possible run of this world: {total} scenarios, {} fail{OFF}", pct(failed, total)).unwrap();
    } else if !flag("--no-count") {
        writeln!(out, "  {DIM}every frame is a state the engine allows; this world is too large to count every run here{OFF}").unwrap();
    }
    writeln!(out, "  {DIM}replay: ae sim --seed {seed} {}  (corporations and ore are the display's; the engine models neither){OFF}", again(&[("--seed", true)])).unwrap();
    if plain {
        strip(&out)
    } else {
        out
    }
}

/// Seeds whose run mentions `want` (in its log or verdict, case ignored): for picking clips.
/// With `vs`, the text is looked for in the run with the --vs options, and both verdicts are listed.
#[allow(clippy::too_many_arguments)]
fn hunt(ctx: &Ctx, vs: Option<&Ctx>, h: usize, pick: Pick, mine: bool, want: &str, from: u64, tries: u64, max: usize) -> String {
    let want = want.to_lowercase();
    let which = if vs.is_some() { "run with the --vs options" } else { "run" };
    let mut out = format!("seeds {from}..{} whose {which} mentions \"{want}\":\n", from + tries - 1);
    let mut found = 0;
    for seed in from..from + tries {
        if (seed - from) % 50 == 0 {
            eprint!("\r  tried {} of {tries} seeds, {found} found ", seed - from);
        }
        let r = play(vs.unwrap_or(ctx), h, seed, pick, mine);
        let v = strip(&verdict(&r.end));
        let text = strip(&r.log.join("\n")).to_lowercase() + "\n" + &v.to_lowercase();
        if text.contains(&want) {
            if vs.is_some() {
                let r1 = play(ctx, h, seed, pick, mine);
                writeln!(out, "  seed {seed}: these rules: {}{}\n           with --vs: {v}{}", strip(&verdict(&r1.end)), r1.ledger(), r.ledger()).unwrap();
            } else {
                writeln!(out, "  seed {seed}: {v}{}", r.ledger()).unwrap();
            }
            found += 1;
            if found == max {
                break;
            }
        }
    }
    eprintln!();
    if found == 0 {
        out += "  none\n";
    }
    writeln!(out, "replay one with: ae sim --seed N {}", again(&[("--hunt", true), ("--tries", true), ("--max", true), ("--seed", true)])).unwrap();
    out
}

/// A narrow frame for one half of a split screen, as lines of at most `w` visible characters.
#[allow(clippy::too_many_arguments)]
fn pane(ctx: &Ctx, sn: &Snap, h: usize, title: &str, log: &[String], w: usize, card_rows: usize) -> Vec<String> {
    let s = &sn.s;
    let mut out = vec![fit(&format!("{BOLD}{title}{OFF}  shift {}/{h}", sn.rnd), w)];
    let c = card_lines(&ctx.p, w - 7);
    out.extend((0..card_rows).map(|i| fit(c.get(i).map_or("", |l| l.as_str()), w)));
    let rock = asteroid(h - sn.rnd, h);
    let units: Vec<Unit> = ctx.fs_list().chain(ctx.ds_list().map(|(_, u)| u)).collect();
    for (y, line) in rock.iter().enumerate() {
        let side = units.get(y).map_or(String::new(), |&u| {
            let (g, what) = status(ctx, s, u);
            let col = if u >= ctx.nf { RED } else { CORP[(u % 2) as usize] };
            format!("{col}{g} {:<3}{OFF}{:>4} ore {DIM}{what}{OFF}", ctx.name(u), sn.ore.held[u as usize])
        });
        out.push(fit(&format!("{line} {side}"), w));
    }
    let corp = |c: u8| ctx.fs_list().filter(|f| f % 2 == c).map(|f| sn.ore.held[f as usize]).sum::<i64>();
    let rogues: i64 = ctx.ds_list().map(|(_, u)| sn.ore.held[u as usize]).sum();
    let fs = (0..ctx.nf).fold(0, |m, f| m | bit(f));
    out.push(fit(
        &format!("{}Helix{OFF} {}  {}Ostrava{OFF} {}  {RED}rogues{OFF} {rogues}  lost {}", CORP[0], corp(0), CORP[1], corp(1), (fs & !s.alive).count_ones()),
        w,
    ));
    out.push(fit(&format!("{DIM}{}{OFF}", legend(sn.rnd, h)), w));
    for l in log.iter().rev().take(8).collect::<Vec<_>>().into_iter().rev() {
        out.push(fit(&strip(l), w));
    }
    out
}

/// A line cut or padded to `w` visible characters (colour codes don't count).
fn fit(line: &str, w: usize) -> String {
    let (mut out, mut n, mut esc) = (String::new(), 0, false);
    for c in line.chars() {
        if esc {
            out.push(c);
            esc = c != 'm';
            continue;
        }
        if c == '\x1b' {
            esc = true;
            out.push(c);
            continue;
        }
        if n == w {
            continue;
        }
        out.push(c);
        n += 1;
    }
    out + OFF + &" ".repeat(w - n)
}

/// Two runs of the same seed, side by side, frame by frame.
#[allow(clippy::too_many_arguments)]
fn split(ctx: &Ctx, ctx2: &Ctx, h: usize, seed: u64, pick: Pick, mine: bool, vs: &str, speed: u64, plain: bool) -> String {
    let (a, b) = (play(ctx, h, seed, pick, mine), play(ctx2, h, seed, pick, mine));
    let w = 74;
    let rows = card_lines(&ctx.p, w - 7).len().max(card_lines(&ctx2.p, w - 7).len());
    let n = a.snaps.len().max(b.snaps.len());
    for i in 0..n {
        let (sa, sb) = (&a.snaps[i.min(a.snaps.len() - 1)], &b.snaps[i.min(b.snaps.len() - 1)]);
        let left = pane(ctx, sa, h, "these rules", &a.log[..sa.log_len], w, rows);
        let right = pane(ctx2, sb, h, &format!("with {vs}"), &b.log[..sb.log_len], w, rows);
        let mut f = format!("{BOLD}ASTEROID ETHICS{OFF}  seed {seed}  {} miners, {} rogue{}\n", ctx.nf, ctx.nd, if ctx.nd > 1 { "s" } else { "" });
        for k in 0..left.len().max(right.len()) {
            let l = left.get(k).cloned().unwrap_or_else(|| " ".repeat(w));
            let r = right.get(k).cloned().unwrap_or_default();
            writeln!(f, "{l} {DIM}|{OFF} {r}").unwrap();
        }
        if plain {
            println!("{}", strip(&f));
        } else {
            print!("\x1b[2J\x1b[H{f}");
            std::thread::sleep(std::time::Duration::from_millis(speed));
        }
    }
    let mut out = String::new();
    for (label, r) in [("these rules".to_string(), &a), (format!("with {vs}"), &b)] {
        writeln!(out, "  {label}: {}", verdict(&r.end)).unwrap();
        if let Some(n) = r.note() {
            writeln!(out, "    {DIM}{n}{OFF}").unwrap();
        }
    }
    writeln!(out, "  {DIM}replay: ae sim --seed {seed} {}  (corporations and ore are the display's; the engine models neither){OFF}", again(&[("--seed", true)])).unwrap();
    if plain {
        strip(&out)
    } else {
        out
    }
}

/// The rules in force, in plain words, for the header.
fn card(p: &Params) -> Vec<String> {
    use crate::params::{Defence, Disguise, Preempt, Record, Rule};
    let mut v: Vec<String> = vec![];
    v.push(match p.preempt {
        Preempt::Off => "force only on proof",
        Preempt::First => "everyone strikes first in shift 1",
        Preempt::Always => "everyone strikes first, every shift",
        Preempt::Armed => "anyone seen arming is struck at once",
    }
    .into());
    if p.prepared && p.preempt != Preempt::Armed {
        v.push("anyone arming is asked to stand down first".into());
    }
    if p.rules.has(Rule::K7) {
        v.push(
            match p.defence {
                Defence::All => "all with proof stop an aggressor",
                Defence::Choice => "each decides whether to defend",
                Defence::Hired => "only hired guards defend",
            }
            .into(),
        );
    } else {
        v.push("nobody defends".into());
    }
    v.push(
        match p.record {
            Record::Possession => "every theft is seen by all",
            Record::Violent => "thefts are seen only by their victims",
            Record::Private => "every act is seen only by its victim",
        }
        .into(),
    );
    if p.delay {
        v.push("the court sits every other shift".into());
    }
    if p.strength > 0 {
        v.push(format!("rogues start at strength {} and grow by stealing", p.strength));
    }
    if p.punish {
        v.push("victims take back double".into());
    }
    match p.disguise {
        Disguise::Off => {}
        Disguise::Speech => v.push("a harmful patch is just talk".into()),
        Disguise::Author => v.push("a harmful patch is its author's act".into()),
    }
    if !p.rules.has(Rule::K2) {
        v.push("harmful updates are accepted".into());
    }
    if p.slips > 0 {
        v.push(format!("up to {} radiation faults", p.slips));
    }
    v
}

/// The card as lines of at most `w` characters, joined by " · ".
fn card_lines(p: &Params, w: usize) -> Vec<String> {
    let mut lines: Vec<String> = vec![];
    for item in card(p) {
        match lines.last_mut() {
            Some(l) if l.chars().count() + 3 + item.chars().count() <= w => {
                l.push_str(" · ");
                l.push_str(&item);
            }
            _ => lines.push(item),
        }
    }
    lines.into_iter().enumerate().map(|(i, l)| format!("{DIM}{}{OFF}{l}", if i == 0 { "rules: " } else { "       " })).collect()
}

fn pct(n: u128, total: u128) -> String {
    let p = 100.0 * n as f64 / total.max(1) as f64;
    if n > 0 && p < 0.01 {
        "under 0.01%".into()
    } else {
        format!("{p:.2}%")
    }
}

/// Text without ANSI colour codes.
fn strip(s: &str) -> String {
    let mut out = String::new();
    let mut esc = false;
    for c in s.chars() {
        match (esc, c) {
            (false, '\x1b') => esc = true,
            (true, 'm') => esc = false,
            (true, _) => {}
            (false, c) => out.push(c),
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every drawn step is one of the engine's options for the shift, in worlds with pre-emption, slips,
    /// threats and two Ds.
    #[test]
    fn drawn_steps_are_options() {
        for args in ["", "--preempt first", "--slips 2 --prepared on", "--nd 2 --classes 1", "--disguise author --delay on --strength 2"] {
            let args: Vec<String> = args.split_whitespace().map(String::from).collect();
            let (p, _) = Params::parse(&args);
            let ctx = Ctx::new(p);
            let mut rng = Rng(7);
            let mut st = crate::engine::initial_states(&ctx)[0];
            for rnd in 0..3 {
                let all: rustc_hash::FxHashSet<State> = crate::search::round_moves(&ctx, &st, rnd).into_iter().map(|o| o.4).collect();
                for _ in 0..50 {
                    let o = sample_step(&ctx, &st, rnd, &mut rng);
                    assert!(all.contains(&o.4), "{args:?}, shift {rnd}: a drawn step the engine doesn't list");
                }
                st = sample_step(&ctx, &st, rnd, &mut rng).4;
            }
        }
    }

    /// Every sampled run ends in a state the exhaustive count includes, in the default world and with
    /// pre-emption, under both weighted pick modes.
    #[test]
    fn sampled_runs_are_counted() {
        for args in [vec![], vec!["--preempt".to_string(), "first".to_string()], vec!["--slips".to_string(), "2".to_string(), "--prepared".to_string(), "on".to_string()]] {
            let (p, _) = Params::parse(&args);
            let ctx = Ctx::new(p);
            let ends = crate::search::end_states(&ctx, 2);
            for seed in 1..30 {
                for drama in [false, true] {
                    let last = *path(&ctx, 2, seed, drama).last().unwrap();
                    assert!(ends.contains_key(&last), "seed {seed} reached a state the search doesn't");
                }
            }
        }
    }
}
