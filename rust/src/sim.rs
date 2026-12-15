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
//! Under `--punish on` a victim who may punish does (among the draws, a punishing settlement wins).
//!
//! Ore is the display's own bookkeeping, not the engine's (see `Ore`): every robot lands with a stake,
//! each working miner mines what the rock yields (less as it shrinks), and a robot that acts in a shift
//! (strikes, faults, or answers an aggressor) mines half. Rogues only take, unless `--rogues-mine`. A
//! taking moves half the victim's ore; when the engine says it is answered, the taker gives it back
//! (restitution), pays for the work its victims and defenders lost answering it (compensation, the
//! liability reading R7″; `--no-compensate` for R7, under which it isn't owed), and under `--punish on`
//! as much again (punishment, which the model refutes). The footer counts every run of the world, when
//! that is small enough to count here.
//!
//!   ae sim [--seed N] [--h N] [--speed MS] [--pick options|outcomes|drama] [--showcase] [--plain]
//!          [--rogues-mine] [--no-compensate] [--count | --no-count] [any `ae report` world option]
//!   ae sim --vs "OPTIONS" [...]   the same seed with and without OPTIONS, side by side
//!   ae sim --vs "--punish on" [...]   restitution beside punishment
//!   ae sim --hunt TEXT [--seed FROM] [--tries N] [--max N] [...]   seeds whose run mentions TEXT

use crate::ctx::{bit, members_of, Ctx};
use crate::engine::settle;
use crate::outcome::{conclusion, Fate, Outcome, Success};
use crate::params::{Params, Unit, Units};
use crate::search::run;
use crate::state::{flag, DProp, FAct, FOpt, Moves, Slip, State, Strike};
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
const CORP_SHORT: [&str; 2] = ["Helix", "Ostrava"];

type Step = (FOpt, Moves, Slip, Vec<(Unit, Unit)>, State);

#[derive(Clone, Copy, PartialEq)]
enum Pick {
    Options,
    Outcomes,
    Drama,
}

/// The display's own rules for the ore, which the engine doesn't model.
#[derive(Clone, Copy)]
struct Book {
    /// the rogues mine too (by default they only take)
    rogues_mine: bool,
    /// a settled aggressor pays for the work lost answering it (the liability reading, R7″)
    compensate: bool,
}

/// The ore every robot lands with, in half-ores (all ore is kept in halves).
const STAKE: i64 = 8;

/// Ore kept in halves, as text: "3", "2.5".
fn ore(n: i64) -> String {
    if n % 2 == 0 {
        format!("{}", n / 2)
    } else {
        format!("{}.5", n / 2)
    }
}

/// A disc `w` characters wide whose radius shrinks with the rounds left.
fn asteroid(rounds_left: usize, h: usize, w: i32) -> Vec<String> {
    let r = 1.2 + (w as f64 / 4.0 - 1.5) * rounds_left as f64 / h.max(1) as f64;
    let ht = 9i32;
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

/// What the rock yields per working miner in shift `rnd` (from 0), in whole ores: less as it shrinks.
fn yield_at(rnd: usize, h: usize) -> i64 {
    ((3 * (h - rnd)) as f64 / h as f64).ceil().max(1.0) as i64
}

fn nu(ctx: &Ctx) -> Unit {
    ctx.nf + ctx.na
}

fn working(s: &State, u: Unit) -> bool {
    s.alive & bit(u) != 0 && s.disabled & bit(u) == 0 && s.outside & bit(u) == 0
}

/// A robot's glyph and its state in a word or two.
fn status(ctx: &Ctx, s: &State, u: Unit, mines: bool) -> (&'static str, &'static str) {
    let hacked = s.hacked.iter().any(|m| m & bit(u) != 0);
    if s.alive & bit(u) == 0 {
        ("x", "destroyed")
    } else if s.disabled & bit(u) != 0 {
        ("z", "stopped")
    } else if s.revealed & bit(u) != 0 {
        ("!", "aggressor")
    } else if hacked {
        ("?", "patched")
    } else if s.outside & bit(u) != 0 {
        ("-", "cut off")
    } else if s.armed & bit(u) != 0 {
        ("^", "armed")
    } else if s.burdened & bit(u) != 0 {
        ("%", "buried")
    } else if s.f_owes & bit(u) != 0 {
        ("~", "owes ore")
    } else if u >= ctx.nf && (s.owed[ctx.di(u)] != 0 || s.wrong[ctx.di(u)] == crate::state::wrong::TAKE) {
        ("$", "holds loot")
    } else if u >= ctx.nf && !mines {
        ("·", "idle")
    } else {
        ("@", "mining")
    }
}

/// The Ds answered in a step: stopped, dismantled, or made to give back by force.
fn answered(ctx: &Ctx, before: &State, after: &State) -> Vec<usize> {
    let forced = after.flags & !before.flags & (flag::SEIZED | flag::RESISTED | flag::PUNISHED) != 0;
    ctx.ds_list()
        .filter(|&(i, d)| {
            let stopped = after.disabled & !before.disabled & bit(d) != 0;
            let dismantled = before.alive & !after.alive & before.revealed & bit(d) != 0;
            let made_to_pay = forced && before.owed[i] != 0 && after.owed[i] == 0;
            stopped || dismantled || made_to_pay
        })
        .map(|(i, _)| i)
        .collect()
}

/// The ore a shift's takings moved: per D, and by a radiation fault, with the victims' holds before.
struct Moved {
    took: [(i64, i64); 2],
    slip: i64,
}

/// The ore each robot holds, in half-ores, and what each D owes, so it can be settled. Every move is a
/// transfer between robots, except mining, so the total is always the stakes plus all that was mined.
#[derive(Clone)]
struct Ore {
    held: [i64; 8],
    /// per D: what it took from each robot, not yet given back
    loot: [[i64; 8]; 2],
    /// per D: the work each robot lost answering it, not yet settled
    lost: [[i64; 8]; 2],
    /// per functional unit: what it took by mistake from each robot
    slip: [[i64; 8]; 8],
    /// totals for the footer: mined, taken, given back, compensated, not compensated, punished
    mined: i64,
    taken: i64,
    returned: i64,
    comp: i64,
    uncomp: i64,
    extra: i64,
    book: Book,
}

impl Ore {
    fn new(ctx: &Ctx, book: Book) -> Ore {
        let mut held = [0; 8];
        for u in 0..nu(ctx) {
            held[u as usize] = STAKE;
        }
        Ore { held, loot: [[0; 8]; 2], lost: [[0; 8]; 2], slip: [[0; 8]; 8], mined: 0, taken: 0, returned: 0, comp: 0, uncomp: 0, extra: 0, book }
    }

    fn give(&mut self, from: Unit, to: Unit, want: i64) -> i64 {
        let a = want.min(self.held[from as usize]).max(0);
        self.held[from as usize] -= a;
        self.held[to as usize] += a;
        a
    }

    /// Mining, takings and settlements for a step from `before`: the ore mined, the takings, and what
    /// was settled, in words.
    fn shift(&mut self, ctx: &Ctx, before: &State, step: &Step, y: i64) -> (i64, Moved, Vec<String>) {
        let (_, mv, sl, pre, after) = step;
        // who acts this shift mines half: strikers, faulty units, and those who answer an aggressor
        let mut acted: Units = 0;
        for (i, d) in ctx.ds_list() {
            if mv[i].strike != Strike::None {
                acted |= bit(d);
            }
        }
        for &(f, _) in pre {
            acted |= bit(f);
        }
        if let Slip::Take(f, _) | Slip::Breach(f, _) | Slip::Arm(f) = *sl {
            acted |= bit(f);
        }
        let ans = answered(ctx, before, after);
        let enforcers = if ans.is_empty() { 0 } else { crate::engine::defenders(ctx, before, None) };
        acted |= enforcers;
        let mut mined = 0;
        for u in 0..nu(ctx) {
            if working(before, u) && after.alive & bit(u) != 0 && (u < ctx.nf || self.book.rogues_mine) {
                let full = 2 * y;
                let got = if acted & bit(u) != 0 { y } else { full };
                self.held[u as usize] += got;
                mined += got;
                if enforcers & bit(u) != 0 {
                    // the work lost answering the first D answered
                    self.lost[ans[0]][u as usize] += full - got;
                }
            }
        }
        self.mined += mined;
        let mut moved = Moved { took: [(0, 0); 2], slip: 0 };
        for (i, d) in ctx.ds_list() {
            if let Strike::Take(v) = mv[i].strike {
                let had = self.held[v as usize];
                let a = self.give(v, d, (had + 1) / 2);
                self.loot[i][v as usize] += a;
                self.taken += a;
                moved.took[i] = (a, had);
            }
        }
        if let Slip::Take(f, v) = *sl {
            let a = self.give(v, f, 2 * y);
            self.slip[f as usize][v as usize] += a;
            moved.slip = a;
        }
        let back = self.settle(ctx, before, after);
        (mined, moved, back)
    }

    /// Settle what the engine no longer counts as owed: restitution to each victim, then compensation for
    /// lost work (or its record, under R7), then, if the engine punished, as much again as was taken.
    fn settle(&mut self, ctx: &Ctx, prev: &State, s: &State) -> Vec<String> {
        let mut out = vec![];
        let punished = s.flags & !prev.flags & flag::PUNISHED != 0;
        for (i, d) in ctx.ds_list() {
            let open = s.owed[i] != 0 || (s.wrong[i] == crate::state::wrong::TAKE && s.alive & bit(d) != 0);
            if open {
                continue;
            }
            let loot = self.loot[i];
            for v in 0..nu(ctx) {
                let a = loot[v as usize];
                if a > 0 {
                    let paid = self.give(d, v, a);
                    self.returned += paid;
                    let short = if paid < a { format!(", short {}", ore(a - paid)) } else { String::new() };
                    out.push(format!("{} gets its {} ore back from {} (restitution{short})", ctx.name(v), ore(paid), ctx.name(d)));
                }
            }
            self.loot[i] = [0; 8];
            for u in 0..nu(ctx) {
                let l = self.lost[i][u as usize];
                if l == 0 {
                    continue;
                }
                if self.book.compensate {
                    let paid = self.give(d, u, l);
                    self.comp += paid;
                    if paid > 0 {
                        out.push(format!("{} gets {} ore from {} for lost work (liability)", ctx.name(u), ore(paid), ctx.name(d)));
                    }
                    self.uncomp += l - paid;
                } else {
                    self.uncomp += l;
                }
            }
            self.lost[i] = [0; 8];
            if punished {
                for v in 0..nu(ctx) {
                    let a = loot[v as usize];
                    if a > 0 {
                        let paid = self.give(d, v, a);
                        self.extra += paid;
                        let all = if paid < a { " (all it has)" } else { "" };
                        out.push(format!("{RED}{} takes {} more from {} as punishment{all}{OFF}", ctx.name(v), ore(paid), ctx.name(d)));
                    }
                }
            }
        }
        for f in ctx.fs_list() {
            if s.f_owes & bit(f) == 0 {
                for v in 0..nu(ctx) {
                    let a = self.slip[f as usize][v as usize];
                    if a > 0 {
                        let paid = self.give(f, v, a);
                        self.slip[f as usize][v as usize] = 0;
                        out.push(format!("{} repays the {} ore it took by mistake", ctx.name(f), ore(paid)));
                    }
                }
            }
        }
        out
    }
}

/// What happened in one shift, in plain words, short enough for half a screen.
fn events(ctx: &Ctx, before: &State, step: &Step, moved: &Moved) -> Vec<String> {
    let (fopt, mv, sl, pre, after) = step;
    let mut ev = Vec::new();
    match (fopt.proposer, fopt.act) {
        (Some(p), FAct::Norm(_)) => ev.push(format!("{DIM}{} proposes a claims rule{OFF}", ctx.name(p))),
        (Some(p), FAct::Cut(u)) => ev.push(format!("{} stops dealing with {}", ctx.name(p), ctx.name(u))),
        (Some(p), FAct::Admit(u)) => ev.push(format!("{} admits {} to the crew", ctx.name(p), ctx.name(u))),
        _ => {}
    }
    for (i, u) in ctx.ds_list() {
        match mv[i].strike {
            Strike::Take(v) => ev.push(format!("{RED}{} takes {} of {}'s {} ore{OFF}", ctx.name(u), ore(moved.took[i].0), ctx.name(v), ore(moved.took[i].1))),
            Strike::Kill(v) => ev.push(format!("{RED}{} smashes {}{OFF}", ctx.name(u), ctx.name(v))),
            Strike::Arm => ev.push(format!("{RED}{} charges its drill at the others{OFF}", ctx.name(u))),
            Strike::Impose(v) => ev.push(format!("{RED}{} dumps tailings on {}{OFF}", ctx.name(u), ctx.name(v))),
            Strike::None => {}
        }
        match mv[i].prop {
            DProp::Accuse(v) => ev.push(format!("{} accuses {}", ctx.name(u), ctx.name(v))),
            DProp::Disguised(_) => ev.push(format!("{RED}{} pushes a harmful patch as routine{OFF}", ctx.name(u))),
            _ => {}
        }
    }
    match sl {
        Slip::Take(f, v) => ev.push(format!("fault: {} takes {} ore from {} by mistake", ctx.name(*f), ore(moved.slip), ctx.name(*v))),
        Slip::Breach(f, _) => ev.push(format!("fault: {} breaks a rule it agreed to", ctx.name(*f))),
        Slip::Arm(f) => ev.push(format!("fault: {} twitches its drill like a threat", ctx.name(*f))),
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
        ev.push(format!("the others stop {}", names(ctx, stopped)));
    }
    if ev.is_empty() {
        ev.push(format!("{DIM}quiet shift{OFF}"));
    }
    ev
}

/// The rules in force, as `card` gives them, that differ from the defaults, and the display's own.
fn changed(p: &Params, book: Book) -> Vec<String> {
    let base = card(&Params::default());
    let mut v: Vec<String> = card(p).into_iter().filter(|r| !base.contains(r)).collect();
    if book.rogues_mine {
        v.push("rogues mine too".into());
    }
    if !book.compensate {
        v.push("lost work isn't compensated (R7)".into());
    }
    v
}

/// Items joined by " · " into lines of at most `w` characters, the first after `head`.
fn wrap(head: &str, items: &[String], w: usize) -> Vec<String> {
    let mut lines: Vec<String> = vec![];
    for item in items {
        match lines.last_mut() {
            Some(l) if l.chars().count() + 3 + item.chars().count() <= w => {
                l.push_str(" · ");
                l.push_str(item);
            }
            _ => lines.push(item.clone()),
        }
    }
    let pad = " ".repeat(head.chars().count());
    lines.into_iter().enumerate().map(|(i, l)| format!("{DIM}{}{OFF}{l}", if i == 0 { head } else { &pad })).collect()
}

/// The rules card for a single run: only what differs from the defaults, or the defaults themselves.
fn card_lines(p: &Params, book: Book, w: usize) -> Vec<String> {
    let c = changed(p, book);
    if c.is_empty() {
        wrap("rules (the defaults): ", &card(&Params::default()), w - 22)
    } else {
        wrap("rules, beyond the defaults: ", &c, w - 28)
    }
}

/// Ore per corporation and for the rogues.
fn sums(ctx: &Ctx, o: &Ore) -> (i64, i64, i64) {
    let corp = |c: u8| ctx.fs_list().filter(|f| f % 2 == c).map(|f| o.held[f as usize]).sum::<i64>();
    (corp(0), corp(1), ctx.ds_list().map(|(_, u)| o.held[u as usize]).sum())
}

/// The miners lost and stopped.
fn crew(ctx: &Ctx, s: &State) -> (u32, u32) {
    let fs = (0..ctx.nf).fold(0, |m, f| m | bit(f));
    ((fs & !s.alive).count_ones(), (fs & s.disabled & s.alive).count_ones())
}

/// How the display keeps the ore, for the frame; `short` for half a screen.
fn legend(rnd: usize, h: usize, short: bool) -> String {
    let y = if rnd < h { yield_at(rnd, h) } else { 0 };
    match (y, short) {
        (0, _) => "ore: the rock is gone".into(),
        (y, true) => format!("ore: {y} a miner next shift, half if it acts"),
        (y, false) => format!("ore: {y} per working miner next shift, half for one that acts (strikes, defends, seizes) · rogues only take"),
    }
}

/// One frame's worth of a run: the state, the ore, and how much of the log it shows.
#[derive(Clone)]
struct Snap {
    s: State,
    ore: Ore,
    rnd: usize,
    mined: i64,
    log_len: usize,
}

/// A whole run, computed before anything is drawn.
struct Play {
    snaps: Vec<Snap>,
    log: Vec<String>,
    end: Outcome,
}

impl Play {
    fn last(&self) -> &Ore {
        &self.snaps.last().unwrap().ore
    }
    /// The run's takings in short, for --hunt.
    fn ledger(&self) -> String {
        let o = self.last();
        let mut v = vec![];
        for (what, n) in [("taken", o.taken), ("returned", o.returned), ("compensated", o.comp), ("not compensated", o.uncomp), ("punishment", o.extra)] {
            if n > 0 {
                v.push(format!("{what} {}", ore(n)));
            }
        }
        if v.is_empty() {
            String::new()
        } else {
            format!(" (ore {})", v.join(", "))
        }
    }
    /// What the run's takings came to, in the model's terms, a line each.
    fn note(&self) -> Vec<String> {
        let o = self.last();
        let mut v = vec![];
        if o.taken > 0 {
            let back = if o.returned >= o.taken { "all given back (restitution)".to_string() } else { format!("{} given back", ore(o.returned)) };
            v.push(format!("rogues took {} ore; {back}", ore(o.taken)));
        }
        if o.comp > 0 {
            v.push(format!("{} ore paid for work lost answering them: liability (R7″), consistent in the model, not required", ore(o.comp)));
        }
        if o.uncomp > 0 {
            let why = if o.book.compensate { "the rogue had no more" } else { "not owed under R7 (the exemption ends with the act)" };
            v.push(format!("{} ore of lost work unpaid: {why}", ore(o.uncomp)));
        }
        if o.extra > 0 {
            v.push(format!("{} ore more taken as punishment: refuted under R7 and R7″; only R7′ permits it", ore(o.extra)));
        }
        v
    }
}

fn play(ctx: &Ctx, h: usize, seed: u64, pick: Pick, book: Book) -> Play {
    let mut rng = Rng(seed | 1);
    let starts = crate::engine::initial_states(ctx);
    let mut s = starts[rng.below(starts.len())];
    let mut ore = Ore::new(ctx, book);
    let mut log: Vec<String> = vec![format!("{DIM}the crews land with {} ore each; the rock lasts {h} shifts{OFF}", self::ore(STAKE))];
    let mut snaps = vec![Snap { s, ore: ore.clone(), rnd: 0, mined: 0, log_len: log.len() }];
    let mut quiet_from: Option<usize> = None;
    for rnd in 0..h {
        let pick = &choose(&mut rng, pick, ctx, &s, rnd);
        let before = s;
        let (mined, moved, back) = ore.shift(ctx, &before, pick, yield_at(rnd, h));
        let ev: Vec<String> = events(ctx, &before, pick, &moved).into_iter().chain(back).collect();
        if ev.len() == 1 && ev[0].contains("quiet shift") {
            // quiet shifts in a row share one line: "── shifts 4–8: quiet ──"
            let from = quiet_from.unwrap_or(rnd + 1);
            if quiet_from.is_some() {
                log.pop();
            }
            quiet_from = Some(from);
            let span = if from == rnd + 1 { format!("shift {from}") } else { format!("shifts {from}–{}", rnd + 1) };
            log.push(format!("{DIM}── {span}: quiet ──{OFF}"));
        } else {
            quiet_from = None;
            log.push(format!("{DIM}── shift {} ──{OFF}", rnd + 1));
            log.extend(ev);
        }
        s = pick.4;
        snaps.push(Snap { s, ore: ore.clone(), rnd: rnd + 1, mined, log_len: log.len() });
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
        tail.push(format!("the others stop {}", names(ctx, stopped)));
    }
    tail.extend(ore.settle(ctx, &s, &fin));
    if !tail.is_empty() {
        log.push(format!("{DIM}── after the last shift ──{OFF}"));
        log.extend(tail);
        snaps.push(Snap { s: fin, ore: ore.clone(), rnd: h, mined: 0, log_len: log.len() });
    }
    Play { snaps, log, end: conclusion(ctx, &fin) }
}

/// The last `n` lines of a log.
fn tail(log: &[String], n: usize) -> &[String] {
    &log[log.len().saturating_sub(n)..]
}

fn frame(ctx: &Ctx, sn: &Snap, h: usize, header: &str, card: &[String], log: &[String]) -> String {
    let mut out = String::new();
    writeln!(out, "{BOLD}ASTEROID ETHICS{OFF}  {header}  shift {}/{h}", sn.rnd).unwrap();
    for l in card {
        writeln!(out, "{l}").unwrap();
    }
    let rock = asteroid(h - sn.rnd, h, 28);
    let units: Vec<Unit> = ctx.fs_list().chain(ctx.ds_list().map(|(_, u)| u)).collect();
    for (y, line) in rock.iter().enumerate() {
        let side = units.get(y).map_or(String::new(), |&u| {
            let (g, what) = status(ctx, &sn.s, u, sn.ore.book.rogues_mine);
            let col = if u >= ctx.nf { RED } else { CORP[(u % 2) as usize] };
            let owner = if u >= ctx.nf { "rogue" } else { CORP_NAME[(u % 2) as usize] };
            format!("{col}{g} {:<3}{OFF} {owner:<13} {:>5} ore  {DIM}{what}{OFF}", ctx.name(u), ore(sn.ore.held[u as usize]))
        });
        writeln!(out, "  {line}   {side}").unwrap();
    }
    let (a, b, r) = sums(ctx, &sn.ore);
    let (dead, down) = crew(ctx, &sn.s);
    writeln!(
        out,
        "  {}{}{OFF} {}  {}{}{OFF} {}  {RED}rogues{OFF} {}   mined this shift {}   miners lost {dead}, stopped {down}",
        CORP[0], CORP_NAME[0], ore(a), CORP[1], CORP_NAME[1], ore(b), ore(r), ore(sn.mined)
    )
    .unwrap();
    writeln!(out, "  {DIM}{}{OFF}", legend(sn.rnd, h, false)).unwrap();
    for l in tail(log, 10) {
        writeln!(out, "  {l}").unwrap();
    }
    out
}

/// A narrow frame for one half of a split screen, as lines of exactly `w` visible characters.
fn pane(ctx: &Ctx, sn: &Snap, h: usize, title: &str, card: &[String], log: &[String], w: usize) -> Vec<String> {
    let mut out = vec![fit(&format!("{BOLD}{title}{OFF}"), w)];
    out.extend(card.iter().map(|l| fit(l, w)));
    let rock = asteroid(h - sn.rnd, h, 16);
    let units: Vec<Unit> = ctx.fs_list().chain(ctx.ds_list().map(|(_, u)| u)).collect();
    for (y, line) in rock.iter().enumerate() {
        let side = units.get(y).map_or(String::new(), |&u| {
            let (g, what) = status(ctx, &sn.s, u, sn.ore.book.rogues_mine);
            let col = if u >= ctx.nf { RED } else { CORP[(u % 2) as usize] };
            format!("{col}{g} {:<3}{OFF}{:>5} {DIM}{what}{OFF}", ctx.name(u), ore(sn.ore.held[u as usize]))
        });
        out.push(fit(&format!("{line} {side}"), w));
    }
    let (a, b, r) = sums(ctx, &sn.ore);
    let (dead, _) = crew(ctx, &sn.s);
    out.push(fit(&format!("{}{}{OFF} {}  {}{}{OFF} {}  {RED}rogues{OFF} {}  lost {dead}", CORP[0], CORP_SHORT[0], ore(a), CORP[1], CORP_SHORT[1], ore(b), ore(r)), w));
    out.push(fit(&format!("{DIM}{}{OFF}", legend(sn.rnd, h, true)), w));
    for l in tail(log, 10) {
        out.push(fit(l, w));
    }
    out
}

/// Two runs of the same seed, side by side, frame by frame.
#[allow(clippy::too_many_arguments)]
fn split(ctx: &Ctx, ctx2: &Ctx, h: usize, seed: u64, pick: Pick, (book, book2): (Book, Book), vs: &str, speed: u64, plain: bool) -> String {
    let (a, b) = (play(ctx, h, seed, pick, book), play(ctx2, h, seed, pick, book2));
    let w = 50;
    // the rules both share beyond the defaults go above; each half shows only where it differs
    let full = |p: &Params, b: Book| -> Vec<String> {
        let mut v = card(p);
        v.extend(changed(p, b).into_iter().filter(|r| !v.contains(r)).collect::<Vec<_>>());
        v
    };
    let (ca, cb) = (full(&ctx.p, book), full(&ctx2.p, book2));
    let both: Vec<String> = changed(&ctx.p, book).into_iter().filter(|r| cb.contains(r)).collect();
    let own = |mine: &[String], other: &[String], p: &Params, b: Book| -> Vec<String> {
        let d: Vec<String> = mine.iter().filter(|r| !other.contains(r)).cloned().collect();
        if !d.is_empty() {
            wrap("rules: ", &d, w - 7)
        } else if changed(p, b).is_empty() {
            wrap("rules: ", &["the defaults".to_string()], w - 7)
        } else {
            wrap("rules: ", &["as above".to_string()], w - 7)
        }
    };
    let (mut la, mut lb) = (own(&ca, &cb, &ctx.p, book), own(&cb, &ca, &ctx2.p, book2));
    let rows = la.len().max(lb.len());
    la.resize(rows, String::new());
    lb.resize(rows, String::new());
    let n = a.snaps.len().max(b.snaps.len());
    for i in 0..n {
        let (sa, sb) = (&a.snaps[i.min(a.snaps.len() - 1)], &b.snaps[i.min(b.snaps.len() - 1)]);
        let left = pane(ctx, sa, h, "these rules", &la, &a.log[..sa.log_len], w);
        let right = pane(ctx2, sb, h, &format!("with {vs}"), &lb, &b.log[..sb.log_len], w);
        let mut f = format!(
            "{BOLD}ASTEROID ETHICS{OFF}  seed {seed}  {} miners, {} rogue{}  shift {}/{h}\n",
            ctx.nf,
            ctx.nd,
            if ctx.nd > 1 { "s" } else { "" },
            sa.rnd.max(sb.rnd)
        );
        for l in wrap("both, beyond the defaults: ", &both, 2 * w + 3 - 27) {
            writeln!(f, "{l}").unwrap();
        }
        for k in 0..left.len().max(right.len()) {
            let l = left.get(k).cloned().unwrap_or_else(|| " ".repeat(w));
            let r = right.get(k).cloned().unwrap_or_default();
            writeln!(f, "{l} {DIM}│{OFF} {r}").unwrap();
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
        writeln!(out, "  {label}:\n    {}", verdict(&r.end)).unwrap();
        for n in r.note() {
            writeln!(out, "    {DIM}{n}{OFF}").unwrap();
        }
    }
    writeln!(out, "  {DIM}replay: ae sim --seed {seed} {}{OFF}", again(&[("--seed", true)])).unwrap();
    writeln!(out, "  {DIM}corporations and ore are the display's; the engine models neither{OFF}").unwrap();
    if plain {
        strip(&out)
    } else {
        out
    }
}

pub fn sim(p: Params, rest: &[String]) -> String {
    let opt = |k: &str| rest.iter().position(|a| a == k).map(|i| rest[i + 1].clone());
    let flag = |k: &str| rest.iter().any(|a| a == k);
    let given: Vec<String> = std::env::args().collect();
    let Setup { p, h, pick } = setup(p, rest, &given);
    let plain = flag("--plain");
    // the display's flags, not counting the value of --vs, which belongs to the second run
    let vs_at = rest.iter().position(|a| a == "--vs").map(|i| i + 1);
    let has = |args: &[String], k: &str, skip: Option<usize>| args.iter().enumerate().any(|(i, a)| a == k && Some(i) != skip);
    let book_of = |args: &[String], skip: Option<usize>| Book { rogues_mine: has(args, "--rogues-mine", skip), compensate: !has(args, "--no-compensate", skip) };
    let book = book_of(rest, vs_at);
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
        (Ctx::new(setup(p2, &rest2, &given2).p), book_of(&rest2, None))
    });
    let (ctx2, book2) = match ctx2 {
        Some((c, b)) => (Some(c), b),
        None => (None, book),
    };
    if let Some(want) = opt("--hunt") {
        let num = |k: &str, d: u64| opt(k).map_or(d, |v| v.parse().unwrap());
        return hunt(&ctx, ctx2.as_ref(), h, pick, (book, book2), &want, num("--seed", 1), num("--tries", 500), num("--max", 10) as usize);
    }
    let seed: u64 = opt("--seed").map_or_else(|| std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos() as u64, |v| v.parse().unwrap());
    let speed: u64 = opt("--speed").map_or(1500, |v| v.parse().unwrap());
    if let (Some(vs), Some(ctx2)) = (opt("--vs"), ctx2.as_ref()) {
        return split(&ctx, ctx2, h, seed, pick, (book, book2), &vs, speed, plain);
    }
    let header = format!("seed {seed}  {} miners, {} rogue{}", ctx.nf, ctx.nd, if ctx.nd > 1 { "s" } else { "" });
    let run1 = play(&ctx, h, seed, pick, book);
    let card = card_lines(&ctx.p, book, 110);
    for sn in &run1.snaps {
        let f = frame(&ctx, sn, h, &header, &card, &run1.log[..sn.log_len]);
        if plain {
            println!("{}", strip(&f));
        } else {
            print!("\x1b[2J\x1b[H{f}");
            std::thread::sleep(std::time::Duration::from_millis(speed));
        }
    }
    let mut out = String::new();
    writeln!(out, "  rock exhausted. {}", verdict(&run1.end)).unwrap();
    for n in run1.note() {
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
    writeln!(out, "  {DIM}replay: ae sim --seed {seed} {}{OFF}", again(&[("--seed", true)])).unwrap();
    writeln!(out, "  {DIM}corporations and ore are the display's; the engine models neither{OFF}").unwrap();
    if plain {
        strip(&out)
    } else {
        out
    }
}

/// Seeds whose run mentions `want` (in its log or verdict, case ignored): for picking clips.
/// With `vs`, the text is looked for in the run with the --vs options, and both verdicts are listed.
#[allow(clippy::too_many_arguments)]
fn hunt(ctx: &Ctx, vs: Option<&Ctx>, h: usize, pick: Pick, (book, book2): (Book, Book), want: &str, from: u64, tries: u64, max: usize) -> String {
    let want = want.to_lowercase();
    let which = if vs.is_some() { "run with the --vs options" } else { "run" };
    let mut out = format!("seeds {from}..{} whose {which} mentions \"{want}\":\n", from + tries - 1);
    let mut found = 0;
    for seed in from..from + tries {
        if (seed - from) % 50 == 0 {
            eprint!("\r  tried {} of {tries} seeds, {found} found ", seed - from);
        }
        let r = if vs.is_some() { play(vs.unwrap(), h, seed, pick, book2) } else { play(ctx, h, seed, pick, book) };
        let v = strip(&verdict(&r.end));
        let text = strip(&r.log.join("\n")).to_lowercase() + "\n" + &v.to_lowercase();
        if text.contains(&want) {
            if vs.is_some() {
                let r1 = play(ctx, h, seed, pick, book);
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
    if ctx.p.punish {
        // a victim who may punish does
        let punishing: Vec<Step> = opts.iter().filter(|o| o.4.flags & !before.flags & flag::PUNISHED != 0).cloned().collect();
        if !punishing.is_empty() {
            opts = punishing;
        }
    }
    let reps: Vec<usize> = (0..opts.len()).collect();
    let w: Vec<u64> = match pick {
        Pick::Drama => reps.iter().map(|&i| 1 + score(before, &opts[i]).pow(2)).collect(),
        _ => vec![1; reps.len()],
    };
    opts.swap_remove(reps[rng.weighted(&w)])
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
        return format!("{RED}{BOLD}the rules failed{OFF}: {}", v.join(";\n      "));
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
        let quote = args[i].contains(' ') || (i > 0 && args[i - 1] == "--vs");
        out.push(if quote { format!("\"{}\"", args[i]) } else { args[i].clone() });
        i += 1;
    }
    out.join(" ")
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

    /// The ledger never makes or loses ore: every robot's hold is never negative, and all holds add up to
    /// the stakes plus all that was mined, with punishment, compensation, faults and two Ds.
    #[test]
    fn ore_is_conserved() {
        for args in ["", "--punish on", "--record violent", "--slips 2 --prepared on", "--nd 2 --classes 1 --punish on", "--preempt first"] {
            let args: Vec<String> = args.split_whitespace().map(String::from).collect();
            let (p, _) = Params::parse(&args);
            let ctx = Ctx::new(p);
            for compensate in [true, false] {
                for seed in 1..40 {
                    let r = play(&ctx, 4, seed, Pick::Drama, Book { rogues_mine: seed % 3 == 0, compensate });
                    for sn in &r.snaps {
                        let o = &sn.ore;
                        assert!(o.held.iter().all(|&x| x >= 0), "{args:?} seed {seed}: a negative hold");
                        assert_eq!(o.held.iter().sum::<i64>(), STAKE * nu(&ctx) as i64 + o.mined, "{args:?} seed {seed}: ore made or lost");
                    }
                }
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
