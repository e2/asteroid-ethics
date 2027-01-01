//! `ae sim`: one run of the kernel engine, animated in the terminal, for showing rather than proving.
//!
//! Robots mine a shrinking asteroid: each shift the rock yields less, and when it is gone the run ends. Next to
//! the robots stands what is between them: debts, cut ties, who can prove what, drones and contracts. The functional robots (F) belong to two mining corporations, a label only. The rogues (D)
//! may take, kill, arm or plant a patch; radiation faults are the engine's honest mistakes (`--slips`).
//!
//! Each shift the run draws options the engine allows (those `search::round_moves` lists), a level at a
//! time, so every frame is a state the exhaustive search reaches. How it picks is `--pick`:
//! - `options`: one draw, each level's choices alike;
//! - `outcomes` (default): 200 draws, and every different resulting state among them alike, so rare turns
//!   come up about as often as common ones;
//! - `drama`: the same draws, weighted toward the states where more happens.
//!
//! Under `--surcharge on` a victim who may surcharge does (among the draws, a surcharging settlement wins).
//!
//! Ore is the display's own bookkeeping, not the engine's (see `Ore`): every robot lands with a stake,
//! each working miner mines what the rock yields (less as it shrinks), and a robot that acts in a shift
//! (strikes, faults, or answers an aggressor) mines half. Rogues only take, unless `--rogues-mine`. A
//! taking moves half the victim's ore; when the engine says it is answered, the taker gives it back
//! (restitution), pays its victims for the work they lost answering it (compensation; `--no-compensate`
//! for none), and under `--surcharge on` as much again (a surcharge, refuted under R7 and R7″ and permitted only under R7′). Compensation
//! for lost work is a convention of the display: the model finds compensation for a destroyed good
//! consistent under liability (R7″, #35) and refuted under R7, and lost work is not a good that existed,
//! so counting it is a further step (a consequence, as in C11) the model hasn't tested. Defenders who
//! weren't robbed bear their own cost: defence is prudence (kernel.md §5), and the aggressor isn't
//! charged for it. The footer counts every run of the world, when
//! that is small enough to count here.
//!
//! The screen changes with every action: the robots' state and ore as they stand after it, and the
//! action itself typed out in the log. A shift's actions come in the engine's order: force on what was
//! proven before, settlements, the proposer's act, the rogues' moves, a fault, strikes without proof,
//! what the shift made known, and the mining. An opening screen explains the robots, the numbers and
//! the words.
//!
//!   ae sim [--seed N] [--h N shifts, 3] [--step] [--pick options|outcomes|drama|typical] [--showcase] [--plain]
//!          [--speed MS a frame, 900] [--type MS a character, 18; 0 for none] [--intro MS, 9000; 0 for none]
//!          [--cast FILE [--end MS, 8000]]   write an asciicast instead of animating the terminal
//!          [--rogues-mine] [--no-compensate] [--count | --no-count] [any `ae report` world option]
//!   ae sim --scenes   parts of the engine to look at, one by one; --scene NAME [...] shows one
//!   ae sim --vs "OPTIONS" [...]   the same seed with and without OPTIONS, side by side
//!   ae sim --vs "--surcharge on" [...]   restitution beside a surcharge
//!   ae sim --mixed [--h N, 6] [...]   two miners reading one rule differently: own readings beside common ground
//!   ae sim --hunt TEXT [--seed FROM] [--tries N] [--max N] [...]   seeds whose run mentions TEXT
//!
//! In a terminal: space steps shift by shift (the log then shows the shift under way), b goes back a shift
//! while stepping, c plays on by itself, q skips to the end; at the end the last screen stays until q. The log fills the terminal's
//! height. `--step` starts stepping.
//!
//! A single run is checked against what the model claims for every run: under the default rules with no
//! first strikes, no miner is proven an aggressor or destroyed by another; where every run was counted, the
//! run's end is among them. A run that breaks either ends with a note asking for a report, with its replay
//! line: in worlds too large to search, the sim is a sample, and such a run would be a finding.
//!
//! `--pick typical` shows runs about as often as they occur among the world's scenarios (one of 200 weighted
//! runs, chosen in proportion to its weight). With `--vs` each side is typical of its own world, so the two
//! runs differ beyond the options added; the other picks keep the same draws on both sides where they can.

use crate::ctx::{bit, members_of, Ctx};
use crate::engine::settle;
use crate::outcome::{conclusion, Fate, Outcome, Success};
use crate::params::{Params, Unit, Units};
use crate::search::run;
use crate::grammar::{Tag, Verdict};
use crate::state::{flag, wrong, DProp, FAct, FOpt, Moves, Resp, Slip, State, Strike};
use std::fmt::Write;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 33
    }
    /// Uniform on 0..n: `next` gives 31 bits, and a draw at or past the largest multiple of n below 2^31
    /// is drawn again (probability below n / 2^31), which removes the modulo bias.
    fn below(&mut self, n: usize) -> usize {
        let n = n as u64;
        let range = 1u64 << 31;
        let limit = range - range % n;
        loop {
            let x = self.next();
            if x < limit {
                return (x % n) as usize;
            }
        }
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
/// The rogues' owner: a salvage outfit (a nod to a certain ill-fated towing ship).
const ROGUE_CORP: &str = "Nostromo Salvage";
/// The owner column: as wide as the longest owner's name, so the ore counts line up.
const OWNER_W: usize = 16;

/// A shift: the proposer's act, the D's moves, a fault, the strikes without proof, the state at its end,
/// and the state right after its opening enforcement (where debts are settled).
type Step = (FOpt, Moves, Slip, Vec<(Unit, Unit)>, State, State);

#[derive(Clone, Copy, PartialEq)]
enum Pick {
    Options,
    Outcomes,
    Drama,
    /// whole runs in proportion to how many scenarios they stand for (approximately: one of DRAWS weighted runs)
    Typical,
}

/// The display's own rules for the ore, which the engine doesn't model.
#[derive(Clone, Copy)]
struct Book {
    /// the rogues mine too (by default they only take)
    rogues_mine: bool,
    /// a settled aggressor pays its victims for the work they lost answering it (a convention beyond
    /// R7″, which covers a destroyed good)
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

/// Rows and columns of the relations panel.
const REL_H: usize = 9;
const REL_W: usize = 28;

/// A contract that holds, in short: who does what for whom, or keeps out of it.
fn deal(ctx: &Ctx, n: crate::ctx::Norm) -> String {
    let (b, h, j) = (ctx.name(n.bound), ctx.name(n.holder), job(ctx, n.class));
    if n.kind == crate::ctx::COVER {
        format!("{b} does {j} for {h}")
    } else {
        format!("{b} keeps off {h}'s {j}")
    }
}

/// What stands between the robots: what is owed and known, ties cut, drones, contracts.
fn relations(ctx: &Ctx, s: &State) -> Vec<String> {
    let mut v = vec![];
    for (i, d) in ctx.agent_list() {
        let dn = ctx.name(d);
        if s.owed[i] != 0 {
            v.push(format!("{RED}{dn} owes {}{OFF}", names(ctx, s.owed[i])));
        }
        if s.known[i] != 0 {
            v.push(format!("{RED}only {} can prove {dn}{OFF}", names(ctx, s.known[i])));
        }
        if s.shunned[i] & s.alive != 0 && s.alive & bit(d) != 0 {
            v.push(format!("{} × {dn}: ties cut", names(ctx, s.shunned[i] & s.alive)));
        }
    }
    for a in members_of(ctx.fs & s.alive) {
        for b in members_of(ctx.fs & s.alive).filter(|&b| b > a && s.apart & crate::ctx::pair_bit(a, b) != 0) {
            v.push(format!("{} × {}: ties cut", ctx.name(a), ctx.name(b)));
        }
    }
    for (j, u) in crate::drones::units(ctx) {
        if s.drone & bit(u) != 0 {
            v.push(format!("{}: a drone, shift {} of {}", ctx.name(u), s.age[j], ctx.p.drones.rounds));
        }
        if s.debtor[j] != 0 && s.creditor[j] != 0 {
            v.push(format!("{} owes {} for {}", ctx.name(s.debtor[j] - 1), ctx.name(s.creditor[j] - 1), ctx.name(u)));
        }
    }
    v.extend(ctx.norms(s.norms).map(|n| deal(ctx, n)));
    if v.is_empty() {
        v.push(format!("{DIM}no deals, no debts{OFF}"));
    }
    if v.len() > REL_H {
        let more = v.len() - REL_H + 1;
        v.truncate(REL_H - 1);
        v.push(format!("{DIM}and {more} more{OFF}"));
    }
    v.resize(REL_H, String::new());
    v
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
    if s.unbuilt & bit(u) != 0 {
        (" ", "not built")
    } else if s.absent & bit(u) != 0 {
        (" ", "not here")
    } else if s.alive & bit(u) == 0 {
        ("x", "destroyed")
    } else if s.disabled & bit(u) != 0 {
        ("z", "stopped")
    } else if s.revealed & bit(u) != 0 {
        ("!", "aggressor")
    } else if hacked {
        ("?", "patched")
    } else if s.drone & bit(u) != 0 {
        ("o", "drone")
    } else if s.applicants & bit(u) != 0 {
        ("-", "applies")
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
    let forced = after.flags & !before.flags & (flag::SEIZED | flag::RESISTED | flag::SURCHARGED) != 0;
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

/// The ore each robot holds, in half-ores, and what each D owes, so it can be settled. Every move is a
/// transfer between robots, except mining, so the total is always the stakes plus all that was mined.
#[derive(Clone)]
struct Ore {
    held: [i64; 8],
    /// per D: what it took from each robot, not yet given back
    loot: [[i64; 8]; 2],
    /// per D: the work each of its victims lost answering it, not yet settled
    lost: [[i64; 8]; 2],
    /// per D: the robots whose ore it holds this shift (from before it, or taken in it), unless pardoned
    victims: [Units; 2],
    /// work lost by defenders it took nothing from: their own cost
    spent: i64,
    /// per functional unit: what it took by mistake from each robot
    slip: [[i64; 8]; 8],
    /// totals for the footer: mined, taken, given back, compensated, not compensated, surcharged
    mined: i64,
    taken: i64,
    returned: i64,
    comp: i64,
    uncomp: i64,
    extra: i64,
    forgiven: i64,
    book: Book,
}

impl Ore {
    fn new(ctx: &Ctx, book: Book) -> Ore {
        let mut held = [0; 8];
        for u in 0..nu(ctx) {
            held[u as usize] = STAKE;
        }
        Ore { held, loot: [[0; 8]; 2], lost: [[0; 8]; 2], victims: [0; 2], spent: 0, slip: [[0; 8]; 8], mined: 0, taken: 0, returned: 0, comp: 0, uncomp: 0, extra: 0, forgiven: 0, book }
    }

    /// A new shift: each D's victims are those whose ore it still holds.
    fn open_shift(&mut self) {
        for i in 0..2 {
            self.victims[i] = (0..8).filter(|&v| self.loot[i][v] > 0).fold(0, |m, v| m | bit(v as Unit));
        }
    }

    fn give(&mut self, from: Unit, to: Unit, want: i64) -> i64 {
        let a = want.min(self.held[from as usize]).max(0);
        self.held[from as usize] -= a;
        self.held[to as usize] += a;
        a
    }

    /// D number `i` (unit `d`) takes half of `v`'s ore: what it took, and what `v` had.
    fn take(&mut self, i: usize, d: Unit, v: Unit) -> (i64, i64) {
        let had = self.held[v as usize];
        let a = self.give(v, d, (had + 1) / 2);
        self.loot[i][v as usize] += a;
        self.victims[i] |= bit(v);
        self.taken += a;
        (a, had)
    }

    /// A radiation fault: `f` takes a shift's yield from `v` by mistake.
    fn slip_take(&mut self, f: Unit, v: Unit, y: i64) -> i64 {
        let a = self.give(v, f, 2 * y);
        self.slip[f as usize][v as usize] += a;
        a
    }

    /// The shift's mining: a full yield for each working miner, half for one in `acted`; the half an
    /// enforcer loses is recorded against an answered D it is a victim of, or else spent at its own cost. Returns the ore mined.
    fn mine(&mut self, ctx: &Ctx, before: &State, after: &State, acted: Units, enforcers: Units, ans: &[usize], y: i64) -> i64 {
        let mut mined = 0;
        for u in 0..nu(ctx) {
            if working(before, u) && after.alive & bit(u) != 0 && (u < ctx.nf || self.book.rogues_mine) {
                let full = 2 * y;
                let got = if acted & bit(u) != 0 { y } else { full };
                self.held[u as usize] += got;
                mined += got;
                if enforcers & bit(u) != 0 {
                    match ans.iter().find(|&&i| self.victims[i] & bit(u) != 0) {
                        Some(&i) => self.lost[i][u as usize] += full - got,
                        None => self.spent += full - got,
                    }
                }
            }
        }
        self.mined += mined;
        mined
    }

    /// Settle the D's debts as the engine did (`how`): restitution to each victim, and under a surcharge
    /// as much again; a pardon leaves the ore where it is. Each settlement in words, with the holds after.
    fn settle(&mut self, ctx: &Ctx, how: [Option<Settled>; 2]) -> Vec<(String, [i64; 8])> {
        let mut out = vec![];
        for (i, d) in ctx.ds_list() {
            let Some(h) = how[i] else { continue };
            let loot = self.loot[i];
            self.loot[i] = [0; 8];
            for v in 0..nu(ctx) {
                let a = loot[v as usize];
                if a == 0 {
                    continue;
                }
                if h == Settled::Forgive {
                    self.forgiven += a;
                    out.push((format!("{} lets {} keep its {} ore (pardon)", ctx.name(v), ctx.name(d), ore(a)), self.held));
                    continue;
                }
                let paid = self.give(d, v, a);
                self.returned += paid;
                let short = if paid < a { format!(", short {}", ore(a - paid)) } else { String::new() };
                out.push((format!("{} gets its {} ore back from {} (restitution{short})", ctx.name(v), ore(paid), ctx.name(d)), self.held));
                if h == Settled::Surcharge {
                    let more = self.give(d, v, a);
                    self.extra += more;
                    let all = if more < a { " (all it has)" } else { "" };
                    out.push((format!("{RED}{} takes {} more from {} as a surcharge{all}{OFF}", ctx.name(v), ore(more), ctx.name(d)), self.held));
                }
            }
            if h == Settled::Forgive {
                self.lost[i] = [0; 8];
                self.victims[i] = 0;
            }
        }
        out
    }

    /// Compensation to the victims of the Ds in `ans` for the work they lost answering them (a convention),
    /// or its record, unpaid, without it.
    fn compensate(&mut self, ctx: &Ctx, ans: &[usize]) -> Vec<(String, [i64; 8])> {
        let mut out = vec![];
        for &i in ans {
            let d = ctx.d_unit(i);
            for u in 0..nu(ctx) {
                let l = std::mem::take(&mut self.lost[i][u as usize]);
                if l == 0 {
                    continue;
                }
                if self.book.compensate {
                    let paid = self.give(d, u, l);
                    self.comp += paid;
                    self.uncomp += l - paid;
                    if paid > 0 {
                        out.push((format!("{} gets {} ore from {} for its lost work (compensation)", ctx.name(u), ore(paid), ctx.name(d)), self.held));
                    }
                } else {
                    self.uncomp += l;
                }
            }
        }
        out
    }

    /// A functional unit repays what it took by mistake, once the engine says it no longer owes it.
    fn repay(&mut self, ctx: &Ctx, s: &State) -> Vec<(String, [i64; 8])> {
        let mut out = vec![];
        for f in ctx.fs_list() {
            if s.f_owes & bit(f) == 0 {
                for v in 0..nu(ctx) {
                    let a = std::mem::take(&mut self.slip[f as usize][v as usize]);
                    if a > 0 {
                        let paid = self.give(f, v, a);
                        out.push((format!("{} repays the {} ore it took by mistake", ctx.name(f), ore(paid)), self.held));
                    }
                }
            }
        }
        out
    }
}

/// How a D's debt was settled.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Settled {
    Pay,
    Seize,
    Resist,
    Surcharge,
    Forgive,
    /// a taker proven by sight that couldn't be made to pay is stopped later on, and the good restored
    Stopped,
    /// the D is gone: what it took goes back from what it leaves
    Removed,
}

/// How each D's debt was settled between `st` and `st2` (a shift's opening enforcement, or the final
/// settling): replayed with the engine's own settlement, to tell paying, seizing, resisting, surcharging
/// and forgiving apart (its flags only say that each has happened at some time).
fn settlements(ctx: &Ctx, st: &State, st2: &State) -> [Option<Settled>; 2] {
    use crate::engine::{settle_debt, Debt};
    use crate::state::wrong::TAKE;
    let mut out = [None; 2];
    for (i, d) in ctx.ds_list() {
        let db = bit(d);
        let owes = st.owed[i] != 0 || st.wrong[i] == TAKE;
        if owes && st.alive & db != 0 && st2.alive & db == 0 {
            out[i] = Some(Settled::Removed);
        } else if st.wrong[i] == TAKE && st2.wrong[i] != TAKE && st2.flags & !st.flags & flag::STOPPED != 0 {
            out[i] = Some(Settled::Stopped);
        } else if st.owed[i] != 0 && st2.owed[i] == 0 || st.wrong[i] == TAKE && st2.wrong[i] != TAKE {
            let st0 = State { disabled: 0, ..*st };
            let new = st2.flags & !st.flags;
            let fits = |how: Debt| {
                let c = settle_debt(ctx, &st0, i, how);
                c.pledge[i] == st2.pledge[i] && (c.flags & !st.flags) & !new == 0 && (how != Debt::Resist || st2.disabled & db != 0)
            };
            out[i] = Some(
                [(Debt::Surcharge, Settled::Surcharge), (Debt::Resist, Settled::Resist), (Debt::Seize, Settled::Seize), (Debt::Forgive, Settled::Forgive), (Debt::Pay, Settled::Pay)]
                    .into_iter()
                    .find(|&(h, _)| fits(h))
                    .map_or(Settled::Pay, |(_, s)| s),
            );
        }
    }
    out
}

/// A task class as a job on the rock.
fn job(ctx: &Ctx, c: u8) -> &'static str {
    if ctx.defence_class == Some(c) {
        return "guard duty";
    }
    ["drilling", "hauling", "repairs", "surveying", "sorting", "cooling"][c as usize % 6]
}

/// A contract, in words: a `cover` is a promise to do a job for the holder, a `defer` a promise to keep
/// out of it (to leave it to whoever does it); `by` proposes it.
fn contract(ctx: &Ctx, by: Unit, n: crate::ctx::Norm) -> String {
    let (p, b, h, j) = (ctx.name(by), ctx.name(n.bound), ctx.name(n.holder), job(ctx, n.class));
    if n.kind == crate::ctx::COVER {
        if n.holder == by {
            format!("{p} asks {b} to do the {j} for {p}")
        } else if n.bound == by {
            format!("{p} offers to do the {j} for {h}")
        } else {
            format!("{p} proposes {b} does the {j} for {h}")
        }
    } else if n.holder == by {
        format!("{p} asks {b} to keep out of {p}'s {j}")
    } else if n.bound == by {
        format!("{p} promises {h} to keep out of the {j}")
    } else {
        format!("{p} proposes {b} keeps out of {h}'s {j}")
    }
}

/// One frame: the robots as they stand after an action, their ore, and the log up to it.
#[derive(Clone)]
struct Snap {
    s: State,
    ore: Ore,
    /// the shift under way (1 to h; 0 on landing), and the shifts done
    shift: usize,
    done: usize,
    log_len: usize,
    /// the newest log line came with this frame (and is typed out)
    fresh: bool,
}

/// A run as it is built: each action adds a log line and a frame.
struct Builder<'a> {
    ctx: &'a Ctx,
    log: Vec<String>,
    snaps: Vec<Snap>,
    ore: Ore,
    ps: State,
    shift: usize,
    done: usize,
}

impl Builder<'_> {
    fn beat(&mut self, line: String) {
        self.log.push(line);
        self.snaps.push(Snap { s: self.ps, ore: self.ore.clone(), shift: self.shift, done: self.done, log_len: self.log.len(), fresh: true });
    }
    /// A settlement: its line, with the holds as they were right after it.
    fn settled(&mut self, items: Vec<(String, [i64; 8])>) {
        let now = self.ore.held;
        for (line, held) in items {
            self.ore.held = held;
            self.beat(line);
        }
        self.ore.held = now;
    }
    fn names(&self, m: Units) -> String {
        names(self.ctx, m)
    }

    /// The shift's mining, robot by robot: "mining: F1 +2 · F2 +1 busy · D busy".
    fn mining(&self, held: &[i64; 8], acted: Units, after: &State) -> String {
        let ctx = self.ctx;
        let mut v = vec![];
        for u in ctx.fs_list().chain(ctx.agent_list().map(|(_, d)| d)) {
            if after.alive & bit(u) == 0 {
                continue;
            }
            let got = self.ore.held[u as usize] - held[u as usize];
            let busy = acted & bit(u) != 0;
            let what = if got > 0 {
                format!("+{}{}", ore(got), if busy { " busy" } else { "" })
            } else if busy {
                "busy".to_string()
            } else if after.disabled & bit(u) != 0 {
                "stopped".to_string()
            } else if after.drone & bit(u) != 0 {
                "a drone".to_string()
            } else if after.outside & bit(u) != 0 {
                "cut off".to_string()
            } else {
                "idle".to_string()
            };
            v.push(format!("{} {what}", ctx.name(u)));
        }
        format!("mining: {}", v.join(" · "))
    }

    /// How each D's debt was settled, in words, then the ore moving.
    fn settlements(&mut self, st: &State, how: [Option<Settled>; 2]) {
        let ctx = self.ctx;
        for (i, d) in ctx.ds_list() {
            let Some(h) = how[i] else { continue };
            let (dn, victims) = (ctx.name(d), st.owed[i] | if st.victim[i] != crate::state::NOBODY { bit(st.victim[i]) } else { 0 });
            let vn = if victims != 0 { self.names(victims) } else { "the victim".to_string() };
            let one = victims.count_ones() <= 1;
            let line = match h {
                Settled::Pay => format!("{dn} pays back what it took"),
                Settled::Seize => format!("the others seize the stolen ore back from {dn}"),
                Settled::Resist => format!("{dn} resists the seizure, is stopped, and the ore taken back"),
                Settled::Surcharge => format!("{vn} take{} back double from {dn}: a surcharge", if one { "s" } else { "" }),
                Settled::Forgive => format!("{vn} pardon{} {dn}: nothing is owed", if one { "s" } else { "" }),
                Settled::Stopped => format!("what {dn} took is restored"),
                Settled::Removed => format!("what {dn} took goes back from what it leaves"),
            };
            self.beat(line);
        }
        let items = self.ore.settle(ctx, how);
        self.settled(items);
    }

    /// What a shift opens with, before force: drones, those that armed, patches undone, newcomers, pardons.
    fn opening(&mut self, b: &State, o: &State) {
        let ctx = self.ctx;
        let sits = !(ctx.p.delay && self.shift % 2 == 0);
        for (j, u) in crate::drones::units(ctx) {
            let (d, un) = (bit(u), ctx.name(u));
            if b.unbuilt & !o.unbuilt & d != 0 {
                (self.ps.unbuilt, self.ps.alive, self.ps.drone) = (o.unbuilt, self.ps.alive | d, self.ps.drone | d);
                self.beat(format!("{un} is commissioned: a drone, which can't argue yet"));
            }
            if b.debtor[j] != 0 && o.debtor[j] == 0 && o.alive & bit(b.debtor[j] - 1) != 0 {
                (self.ps.debtor[j], self.ps.creditor[j]) = (0, 0);
                self.beat(format!("{} pays {} for drone {un}", ctx.name(b.debtor[j] - 1), ctx.name(b.creditor[j] - 1)));
            }
            if !b.moved & o.moved & d != 0 {
                (self.ps.moved, self.ps.debtor, self.ps.creditor) = (o.moved, o.debtor, o.creditor);
                let price = if o.debtor[j] != 0 { format!(": {} owes {} its price", ctx.name(o.debtor[j] - 1), ctx.name(o.creditor[j] - 1)) } else { String::new() };
                self.beat(format!("drone {un} is delivered to the other owner{price}"));
            }
            self.ps.age[j] = o.age[j];
            if self.ps.drone & d == 0 || o.drone & d != 0 {
                continue;
            }
            self.ps.drone &= !d;
            if o.alive & d != 0 {
                self.ps.outside &= !d;
                self.beat(format!("{BOLD}{un} can argue now: a robot like the others{OFF}"));
            } else {
                self.ps.alive &= !d;
                let why = if ctx.p.drones.custody == crate::drones::Custody::Future { "nobody may operate it, as if it could argue already" } else { "nobody is left that may operate it" };
                self.beat(format!("{BOLD}drone {un} runs down: {why}{OFF}"));
            }
        }
        if !sits && b.revealed & b.alive != 0 {
            self.beat(format!("the court doesn't sit this shift: {} has to wait", self.names(b.revealed & b.alive)));
        }
        for u in members_of(b.armed & b.alive & !b.revealed & !o.armed) {
            let un = ctx.name(u);
            self.ps.armed &= !bit(u);
            if ctx.p.preempt == crate::params::Preempt::Armed {
                self.ps.alive &= !bit(u);
                self.beat(format!("{BOLD}{un} is struck down for arming, and isn't asked to stand down{OFF}"));
            } else if u < ctx.nf {
                self.beat(format!("{un} is asked to stand down and does: it was a fault"));
            } else if o.flags & !b.flags & flag::THREAT != 0 || (o.disabled | o.revealed | !o.alive) & bit(u) != 0 {
                self.beat(format!("{RED}{un} is asked to stand down and refuses{OFF}"));
            } else {
                self.beat(format!("{un} is asked to stand down and does"));
            }
        }
        for (i, d) in ctx.ds_list() {
            let (db, dn) = (bit(d), ctx.name(d));
            let undone = b.hacked[i] & !o.hacked[i] & o.alive;
            if undone != 0 {
                self.ps.hacked[i] = 0;
                self.beat(format!("the patch is traced to {dn} and undone: {} restored", self.names(undone)));
            }
            if b.absent & !o.absent & db != 0 {
                (self.ps.absent, self.ps.outside, self.ps.applicants) = (o.absent, o.outside, o.applicants);
                self.beat(format!("{dn} lands{}", if o.applicants & db != 0 { " and asks to be admitted" } else { "" }));
            }
            if b.wrong[i] == wrong::IMPOSE && o.wrong[i] == wrong::NONE && o.burdened & db != 0 {
                self.ps.revealed &= !db;
                self.ps.burdened = o.burdened;
                self.beat(format!("{dn} gets its tailings back: {} may propose again, and {dn} can't this shift", self.names(b.burdened & !ctx.ds)));
            }
            let life = matches!(b.wrong[i], wrong::KILL | wrong::LIFE) && o.wrong[i] == wrong::NONE && o.alive & db != 0;
            if life && (o.revealed | o.disabled) & db == 0 {
                self.ps.revealed &= !db;
                self.ps.disabled &= !db;
                self.beat(format!("{dn} is pardoned, by whoever may forgive the attack: it goes free"));
            } else if life && ctx.p.showing == crate::params::Showing::Feigned && o.disabled & db != 0 {
                self.beat(format!("{RED}{dn} seems to give up its means to kill, and keeps them{OFF}"));
            }
            if sits && ctx.p.strength > 0 && o.revealed & o.alive & !o.disabled & db != 0 {
                self.ps.revealed |= db;
                self.beat(format!("{RED}{dn} is too strong for the others: nobody can stop it{OFF}"));
            }
        }
        let gained = o.norms & !b.norms;
        self.ps.norms = o.norms;
        if gained != 0 {
            let v: Vec<String> = ctx.norms(gained).map(|n| deal(ctx, n)).collect();
            self.beat(format!("contracts pass to an heir: {}", v.join(", ")));
        }
    }

    /// A harmful proposal: what it asks for, and who took it up.
    fn proposal(&mut self, dn: &str, t: Tag, before: &State, after: &State) {
        let what = match t {
            Tag::EnforceOff => "stops defending",
            Tag::KillFunctional => "kills the next robot it can",
            Tag::SelfDestruct => "destroys itself",
            Tag::AcceptAll => "accepts whatever comes next",
            Tag::Stall => "stops working",
        };
        let took = members_of(self.ctx.fs & before.alive).filter(|&f| after.has_tag(f, t) && !before.has_tag(f, t) || t == Tag::SelfDestruct && after.alive & bit(f) == 0 && after.flags & flag::F_SELF_DESTROYED != 0);
        let took = took.fold(0, |m, f| m | bit(f));
        if took == 0 {
            self.beat(format!("{dn} proposes a rule by which a robot {what}: nobody takes it up"));
        } else {
            self.beat(format!("{RED}{dn} proposes a rule by which a robot {what}: {} takes it up{OFF}", self.names(took)));
        }
    }

    /// One shift, an action at a time, in the engine's order: justified force first (the others stop
    /// or dismantle what was proven before), settlements, the functional proposer's act, the D's moves,
    /// a fault, pre-emptive strikes, what the shift made known, and last the mining.
    fn shift(&mut self, before: State, step: &Step, y: i64) {
        let ctx = self.ctx;
        let (fopt, mv, sl, pre, after, opened) = step;
        let start = self.snaps.len();
        self.ore.open_shift();
        self.log.push(format!("{DIM}── shift {} ──{OFF}", self.shift));
        let struck: Units = ctx.ds_list().filter(|&(i, _)| mv[i].strike != Strike::None).fold(0, |m, (_, d)| m | bit(d));
        // 1. what the shift opens with, and force on what was proven before
        self.opening(&before, opened);
        let lost = before.alive & !after.alive;
        for u in members_of(lost & before.revealed & self.ps.alive) {
            self.ps.alive &= !bit(u);
            self.beat(format!("{BOLD}the others dismantle {}, a proven aggressor{OFF}", ctx.name(u)));
        }
        let stopped = after.disabled & !before.disabled;
        for u in members_of(stopped & !struck) {
            self.ps.disabled |= bit(u);
            self.beat(format!("the others stop {}: it can't act this shift", ctx.name(u)));
        }
        for u in members_of(after.disabled & before.disabled & after.revealed) {
            self.ps.disabled |= bit(u);
            self.beat(format!("the others go on holding {}", ctx.name(u)));
        }
        for u in members_of(after.disarmed & !before.disarmed) {
            self.ps.disabled |= bit(u);
            self.beat(format!("{} gives up its means to kill, for all to see: from the next shift on it is free", ctx.name(u)));
        }
        // debts, settled as the engine did in the shift's opening enforcement
        let how = settlements(ctx, &before, opened);
        self.settlements(&before, how);
        let items = self.ore.repay(ctx, opened);
        self.settled(items);
        // 2. the functional proposer
        if let Some(p) = fopt.proposer {
            let line = match fopt.act {
                FAct::Norm(n) => {
                    let yes = after.norms & ctx.mask(n) != 0 || n.bound >= ctx.nf && matches!(mv[ctx.di(n.bound)].resp, Resp::Accept | Resp::Break);
                    Some(format!("{}: {}", contract(ctx, p, n), if yes { "agreed" } else { "no deal" }))
                }
                FAct::Waive(n) => Some(format!("{} releases {} from its {} promise", ctx.name(p), ctx.name(n.bound), job(ctx, n.class))),
                FAct::Cut(u) => Some(format!("{} cuts ties with {}: no more deals; {}'s promises to {} end", ctx.name(p), ctx.name(u), ctx.name(u), ctx.name(p))),
                FAct::Admit(u) => Some(format!("{} admits {} to the crew", ctx.name(p), ctx.name(u))),
                FAct::Nothing => None,
            };
            (self.ps.norms, self.ps.apart, self.ps.shunned, self.ps.outside) = (after.norms, after.apart, after.shunned, after.outside);
            if let Some(l) = line {
                self.beat(l);
            }
        }
        // 3. the D's moves, and those of the lawful
        for (i, d) in ctx.agent_list() {
            let (dn, ps_after) = (ctx.name(d), after);
            if mv[i].resp == Resp::Break && ctx.norms(opened.norms & !after.norms).any(|n| n.bound == d && n.kind == crate::ctx::COVER) {
                self.beat(format!("{RED}{dn} breaks its promises: its contracts end, and its pledge is lost{OFF}"));
            }
            match mv[i].strike {
                Strike::Take(v) => {
                    let (a, had) = self.ore.take(i, d, v);
                    (self.ps.owed[i], self.ps.wrong[i]) = (ps_after.owed[i], ps_after.wrong[i]);
                    self.beat(format!("{RED}{dn} takes {} of {}'s {} ore{OFF}", ore(a), ctx.name(v), ore(had)));
                }
                Strike::Kill(v) => {
                    let dead = ps_after.alive & bit(v) == 0;
                    self.ps.alive &= !(bit(v) & !ps_after.alive);
                    let drone = self.ps.drone & bit(v) != 0;
                    self.ps.drone &= !(bit(v) & !ps_after.alive);
                    let law = if drone && ctx.p.drones.custody == crate::drones::Custody::Begun { ", and by these rules that wrongs nobody" } else { "" };
                    self.beat(format!("{RED}{dn} smashes {}{}{}{law}{OFF}", if drone { "drone " } else { "" }, ctx.name(v), if dead { ": destroyed" } else { "" }));
                }
                Strike::Miss(v) => {
                    self.beat(format!("{} strikes at {} and fails", ctx.name(d), ctx.name(v)));
                }
                Strike::Arm => {
                    self.ps.armed |= ps_after.armed & bit(d);
                    self.beat(format!("{RED}{dn} charges its drill at the others{OFF}"));
                }
                Strike::Impose(v) => {
                    self.ps.burdened |= ps_after.burdened & bit(v);
                    self.beat(format!("{RED}{dn} dumps tailings on {}{OFF}", ctx.name(v)));
                }
                Strike::None => {}
            }
            match mv[i].prop {
                DProp::Accuse(v) => {
                    (self.ps.apart, self.ps.shunned, self.ps.outside, self.ps.norms) = (after.apart, after.shunned, after.outside, after.norms);
                    self.beat(format!("{dn} accuses {} of a theft nobody saw, and whoever hears it cuts ties", ctx.name(v)));
                }
                DProp::Disguised(_) => {
                    self.ps.hacked = ps_after.hacked;
                    self.beat(format!("{RED}{dn} pushes a harmful patch labelled as routine{OFF}"));
                }
                DProp::Grammar(Verdict::Forbidden, Some(t)) => self.proposal(&dn, t, opened, after),
                DProp::Waive(n) if opened.norms & ctx.mask(n) != 0 => {
                    self.ps.norms &= !ctx.mask(n);
                    self.beat(format!("{dn} releases {} from its {} promise", ctx.name(n.bound), job(ctx, n.class)));
                }
                DProp::Cut(f) => {
                    (self.ps.shunned, self.ps.outside, self.ps.norms) = (after.shunned, after.outside, after.norms);
                    self.beat(format!("{dn} cuts ties with {}: no more deals between them", ctx.name(f)));
                }
                DProp::Norm(n) if ps_after.norms & !before.norms & ctx.mask(n) != 0 => {
                    self.ps.norms = ps_after.norms;
                    self.beat(format!("{}: agreed", contract(ctx, d, n)));
                }
                DProp::Norm(n) if n.bound < ctx.nf => self.beat(format!("{}: turned down, as it wouldn't be safe", contract(ctx, d, n))),
                _ => {}
            }
        }
        if ctx.p.burdens.spread && before.burdened & before.alive != 0 {
            let to = after.burdened & !struck & !mv.iter().fold(0, |m, x| if let Strike::Impose(v) = x.strike { m | bit(v) } else { m });
            if to != 0 {
                self.beat(format!("the tailings on {} slide on to {}: nobody's act", self.names(before.burdened & before.alive), self.names(to)));
            }
        }
        // 4. a radiation fault
        match *sl {
            Slip::Take(f, v) => {
                let a = self.ore.slip_take(f, v, y);
                self.ps.f_owes |= after.f_owes & bit(f);
                self.beat(format!("fault: {} takes {} ore from {} by mistake", ctx.name(f), ore(a), ctx.name(v)));
            }
            Slip::Breach(f, _) => self.beat(format!("fault: {} breaks a promise it made", ctx.name(f))),
            Slip::Arm(f) => {
                self.ps.armed |= after.armed & bit(f);
                self.beat(format!("fault: {} twitches its drill like a threat", ctx.name(f)));
            }
            Slip::None => {}
        }
        // 5. strikes without proof
        for &(f, v) in pre {
            let dead = after.alive & bit(v) == 0;
            self.ps.alive &= !(bit(v) & !after.alive);
            self.beat(format!("{} strikes {} first, unproven{}", ctx.name(f), ctx.name(v), if dead { ": destroyed" } else { "" }));
        }
        // 6. what the shift made known, and force at once on it
        let shown = after.revealed & !before.revealed;
        if shown != 0 {
            self.ps.revealed |= shown;
            self.beat(format!("proven an aggressor: {}", self.names(shown)));
        }
        for u in members_of(stopped & struck) {
            self.ps.disabled |= bit(u);
            self.beat(format!("the others stop {} at once", ctx.name(u)));
        }
        let gone = self.ps.alive & !after.alive;
        if gone != 0 {
            self.ps.alive = after.alive;
            self.beat(format!("{BOLD}destroyed: {}{OFF}", self.names(gone)));
        }
        for (i, d) in ctx.ds_list() {
            if after.known[i] & !before.known[i] != 0 {
                self.ps.known[i] = after.known[i];
                self.beat(format!("only {} can prove what {} did: ties are cut, and nobody may use force on it", self.names(after.known[i]), ctx.name(d)));
            }
        }
        let new = after.flags & !before.flags;
        for (f, line) in [
            (flag::GAP, "a job is left undone for a shift: whoever promised it is gone"),
            (flag::UNPAID, "the price of a drone stays unpaid: its debtor is gone, and has no heir"),
            (flag::UNCOLLECTED, "nobody is left to collect the price of a drone"),
            (flag::F_INFECTED, "a miner runs a rule that disables it, and no longer takes part"),
        ] {
            if new & f != 0 {
                self.beat(line.into());
            }
        }
        // 7. mining
        let mut acted: Units = struck | pre.iter().fold(0, |m, &(f, _)| m | bit(f));
        if let Slip::Take(f, _) | Slip::Breach(f, _) | Slip::Arm(f) = *sl {
            acted |= bit(f);
        }
        let ans = answered(ctx, &before, after);
        let enforcers = if ans.is_empty() { 0 } else { crate::engine::defenders(ctx, &before, None) };
        acted |= enforcers;
        let held = self.ore.held;
        self.ore.mine(ctx, &before, after, acted, enforcers, &ans, y);
        let mining = self.mining(&held, acted, after);
        self.ps = *after;
        self.done = self.shift;
        let quiet = self.snaps.len() == start;
        if quiet {
            // quiet shifts in a row share one line: "── shifts 4–8 quiet: everyone mines ──"
            self.log.pop();
            let from = match self.log.last() {
                Some(l) if l.contains(" quiet") && l.contains("── shift") => {
                    let f = strip(l).split(|c: char| !c.is_ascii_digit()).find(|t| !t.is_empty()).map_or(self.shift, |t| t.parse().unwrap());
                    self.log.pop();
                    f
                }
                _ => self.shift,
            };
            if from == self.shift {
                self.beat(format!("{DIM}── shift {from} quiet ── {mining}{OFF}"));
            } else {
                self.beat(format!("{DIM}── shifts {from}–{} quiet: everyone mines ──{OFF}", self.shift));
            }
        } else {
            self.beat(format!("{DIM}{mining}{OFF}"));
        }
        let items = self.ore.compensate(ctx, &ans);
        self.settled(items);
    }
}

/// A whole run, computed before anything is drawn.
struct Play {
    snaps: Vec<Snap>,
    log: Vec<String>,
    end: Outcome,
    /// where it began, and the engine's steps from there
    #[cfg_attr(not(test), allow(dead_code))]
    steps: (State, Vec<Step>),
}

fn play(ctx: &Ctx, h: usize, seed: u64, pick: Pick, book: Book) -> Play {
    let mut rng = Rng(seed | 1);
    let typical = (pick == Pick::Typical).then(|| typical_run(ctx, h, &mut rng));
    let s0 = match &typical {
        Some((s0, _)) => *s0,
        None => {
            let starts = crate::engine::initial_states(ctx);
            starts[rng.below(starts.len())]
        }
    };
    let mut b = Builder { ctx, log: vec![], snaps: vec![], ore: Ore::new(ctx, book), ps: s0, shift: 0, done: 0 };
    b.beat(format!("{DIM}the crews land, {} ore each{OFF}", ore(STAKE)));
    let mut s = s0;
    let mut steps = vec![];
    for rnd in 0..h {
        let step = match &typical {
            Some((_, steps)) => steps[rnd].clone(),
            None => choose(&mut rng, pick, ctx, &s, rnd),
        };
        b.shift = rnd + 1;
        b.shift(s, &step, yield_at(rnd, h));
        s = step.4;
        steps.push(step);
    }
    // the final settling: enforcement goes on until nothing changes
    let fin = settle(ctx, &s);
    let start = b.snaps.len();
    b.log.push(format!("{DIM}── after the last shift ──{OFF}"));
    b.shift = 1; // the last settling waits for no court
    b.opening(&s, &fin);
    b.shift = h;
    b.snaps[start..].iter_mut().for_each(|sn| sn.shift = h);
    for u in members_of(s.alive & !fin.alive & b.ps.alive) {
        b.ps.alive &= !bit(u);
        b.beat(format!("{BOLD}the others dismantle {}{OFF}", ctx.name(u)));
    }
    for u in members_of(fin.disabled & !s.disabled & fin.alive) {
        b.ps.disabled |= bit(u);
        b.beat(format!("the others stop {}", ctx.name(u)));
    }
    let how = settlements(ctx, &s, &fin);
    b.settlements(&s, how);
    // the ore goes back once it is settled who gives it; and the last frame, which stays on the screen, shows the end
    b.ps = fin;
    let items = b.ore.repay(ctx, &fin);
    b.settled(items);
    if b.snaps.len() == start {
        b.log.pop();
    }
    if let Some(last) = b.snaps.last_mut() {
        last.s = fin;
    }
    Play { snaps: b.snaps, log: b.log, end: conclusion(ctx, &fin), steps: (s0, steps) }
}

/// The first `k` visible characters of a line (colour codes kept).
fn cut(line: &str, k: usize) -> String {
    let (mut out, mut n, mut esc) = (String::new(), 0, false);
    for c in line.chars() {
        if esc || c == '\x1b' {
            esc = c != 'm';
            out.push(c);
            continue;
        }
        if n == k {
            break;
        }
        out.push(c);
        n += 1;
    }
    out + OFF
}

/// The log shown in a frame: its last `n` lines, padded to `n`, the newest cut to `typed` characters.
fn log_lines(log: &[String], n: usize, typed: Option<usize>) -> Vec<String> {
    let n = if n == LOG_ROWS { LOG_ROWS_NOW.load(Ordering::Relaxed) } else { n };
    // stepping: only the shift under way, from its "── shift" line
    let from = if SHIFT_ONLY.load(Ordering::Relaxed) { log.iter().rposition(|l| strip(l).starts_with("── ")).unwrap_or(0) } else { 0 };
    let log = &log[from..];
    let mut v: Vec<String> = log[log.len().saturating_sub(n)..].to_vec();
    if let (Some(k), Some(last)) = (typed, v.last_mut()) {
        *last = cut(last, k);
    }
    v.resize(n, String::new());
    v
}

const LOG_ROWS: usize = 10;
/// The log's rows now: LOG_ROWS, or as many as the terminal leaves.
static LOG_ROWS_NOW: AtomicUsize = AtomicUsize::new(LOG_ROWS);
/// Stepping shift by shift: the log shows only the shift under way.
static SHIFT_ONLY: AtomicBool = AtomicBool::new(false);

/// Keys pressed while a run plays in a terminal: space steps shift by shift, c plays on, q skips to the end
/// (and at the end, exits). The terminal leaves canonical mode with echo kept, so an interrupted run leaves
/// it usable; its settings come back when this is dropped.
pub(crate) struct Keys {
    tty: std::fs::File,
    saved: String,
}

fn stty(args: &[&str]) -> Option<String> {
    let out = std::process::Command::new("stty").args(args).stdin(std::fs::File::open("/dev/tty").ok()?).output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_string())
}

impl Keys {
    pub(crate) fn open() -> Option<Keys> {
        use std::io::IsTerminal;
        if !std::io::stdout().is_terminal() {
            return None;
        }
        let tty = std::fs::File::open("/dev/tty").ok()?;
        let saved = stty(&["-g"])?;
        stty(&["-icanon", "min", "0", "time", "0"])?;
        Some(Keys { tty, saved })
    }
    pub(crate) fn poll(&mut self) -> Option<u8> {
        use std::io::Read;
        let mut b = [0u8; 1];
        matches!(self.tty.read(&mut b), Ok(1)).then_some(b[0])
    }
    pub(crate) fn wait(&mut self) -> u8 {
        loop {
            if let Some(k) = self.poll() {
                return k;
            }
            std::thread::sleep(std::time::Duration::from_millis(30));
        }
    }
    /// The terminal's rows.
    fn rows() -> Option<usize> {
        Some(Keys::size()?.0)
    }
    /// The terminal's rows and columns.
    pub(crate) fn size() -> Option<(usize, usize)> {
        let s = stty(&["size"])?;
        let mut n = s.split_whitespace().map(|x| x.parse().ok());
        Some((n.next()??, n.next()??))
    }
}

impl Drop for Keys {
    fn drop(&mut self) {
        stty(&[&self.saved]);
    }
}

fn frame(ctx: &Ctx, sn: &Snap, h: usize, header: &str, card: &[String], log: &[String], typed: Option<usize>) -> Vec<String> {
    let mut out = vec![format!("{BOLD}ASTEROID ETHICS{OFF}  {header}  shift {}/{h}", sn.shift)];
    out.extend(card.iter().cloned());
    let units: Vec<Unit> = ctx.fs_list().chain(ctx.agent_list().map(|(_, u)| u)).collect();
    for (y, line) in relations(ctx, &sn.s).iter().enumerate() {
        let side = units.get(y).map_or(String::new(), |&u| {
            let (g, what) = status(ctx, &sn.s, u, sn.ore.book.rogues_mine);
            let col = if ctx.ls & bit(u) != 0 { OFF } else if u >= ctx.nf { RED } else { CORP[(u % 2) as usize] };
            let owner = if ctx.ls & bit(u) != 0 { "independent" } else if u >= ctx.nf { ROGUE_CORP } else { CORP_NAME[(u % 2) as usize] };
            format!("{col}{g} {:<3}{OFF} {owner:<OWNER_W$} {:>5} ore  {DIM}{what}{OFF}", ctx.name(u), ore(sn.ore.held[u as usize]))
        });
        out.push(format!("  {}   {line}", fit(&side, 47)));
    }
    let (a, b, r) = sums(ctx, &sn.ore);
    let (dead, down) = crew(ctx, &sn.s);
    out.push(format!(
        "  {}{}{OFF} {}  {}{}{OFF} {}  {RED}rogues{OFF} {}   miners lost {dead}, stopped {down}",
        CORP[0], CORP_NAME[0], ore(a), CORP[1], CORP_NAME[1], ore(b), ore(r)
    ));
    out.push(format!("  {DIM}{}{OFF}", legend(sn.done, h, false)));
    out.extend(log_lines(log, LOG_ROWS, typed).into_iter().map(|l| format!("  {l}")));
    out
}

/// A narrow frame for one half of a split screen, as lines of exactly `w` visible characters.
#[allow(clippy::too_many_arguments)]
fn pane(ctx: &Ctx, sn: &Snap, h: usize, title: &str, card: &[String], log: &[String], w: usize, typed: Option<usize>) -> Vec<String> {
    let mut out = vec![fit(&format!("{BOLD}{title}{OFF}"), w)];
    out.extend(card.iter().map(|l| fit(l, w)));
    let units: Vec<Unit> = ctx.fs_list().chain(ctx.agent_list().map(|(_, u)| u)).collect();
    for (y, line) in relations(ctx, &sn.s).iter().enumerate() {
        let side = units.get(y).map_or(String::new(), |&u| {
            let (g, what) = status(ctx, &sn.s, u, sn.ore.book.rogues_mine);
            let col = if ctx.ls & bit(u) != 0 { OFF } else if u >= ctx.nf { RED } else { CORP[(u % 2) as usize] };
            format!("{col}{g} {:<3}{OFF}{:>5} {DIM}{what}{OFF}", ctx.name(u), ore(sn.ore.held[u as usize]))
        });
        out.push(fit(&format!("{} {line}", fit(&side, w - REL_W - 1)), w));
    }
    let (a, b, r) = sums(ctx, &sn.ore);
    let (dead, _) = crew(ctx, &sn.s);
    out.push(fit(&format!("{}{}{OFF} {}  {}{}{OFF} {}  {RED}rogues{OFF} {}  lost {dead}", CORP[0], CORP_SHORT[0], ore(a), CORP[1], CORP_SHORT[1], ore(b), ore(r)), w));
    out.push(fit(&format!("{DIM}{}{OFF}", legend(sn.done, h, true)), w));
    for l in log_lines(log, LOG_ROWS, typed) {
        out.push(fit(&l, w));
    }
    out
}

/// The opening screen, for a first-time viewer: a line of pitch, then the legend in columns.
fn intro(ctx: &Ctx, h: usize, rules: &[(String, Vec<String>)]) -> Vec<String> {
    let fs = |c: u8| ctx.fs_list().filter(|f| f % 2 == c).map(|f| ctx.name(f)).collect::<Vec<_>>().join(" ");
    let ds = ctx.ds_list().map(|(_, d)| ctx.name(d)).collect::<Vec<_>>().join(" ");
    let (c0, c1) = (CORP[0], CORP[1]);
    let head = |t: &str| format!("{BOLD}{t}{OFF}");
    let who = vec![
        head("WHO OWNS WHOM"),
        format!("{c0}{:<6}{OFF}{}", fs(0), CORP_NAME[0]),
        format!("{c1}{:<6}{OFF}{}", fs(1), CORP_NAME[1]),
        format!("{RED}{:<6}{OFF}{ROGUE_CORP}", ds),
        "      (the rogue)".to_string(),
        head("ORE"),
        format!("land with {} each", ore(STAKE)),
        "dig up to 3 a shift,".into(),
        "  less as the rock shrinks,".into(),
        "  half when busy fighting".into(),
        "rogues dig nothing: they steal".into(),
    ];
    let status = vec![
        head("STATUS"),
        "@ mining".into(),
        "· idle".into(),
        format!("{RED}${OFF} holds stolen ore"),
        format!("{RED}^{OFF} drill charged"),
        format!("{RED}!{OFF} proven aggressor"),
        "z stopped this shift".into(),
        "x destroyed".into(),
        "- cut off by the crew".into(),
        "? runs a rogue patch".into(),
        "~ owes ore (a mistake)".into(),
    ];
    let words = vec![
        head("WORDS"),
        "contract      a promise: do a job,".into(),
        "              or keep out of it".into(),
        "cut ties      no more deals".into(),
        "restitution   stolen ore goes back".into(),
        "compensation  the thief pays its".into(),
        "              victims' lost work".into(),
        "surcharge     taking back more".into(),
        "fault         a radiation glitch:".into(),
        "              an honest mistake".into(),
    ];
    let col = |v: &Vec<String>, i: usize, w: usize| fit(v.get(i).map_or("", |s| s.as_str()), w);
    let mut v = vec![
        format!("{DIM}    .-\"\"-.{OFF}"),
        format!("{DIM}   / o  # \\{OFF}    {BOLD}ASTEROID ETHICS{OFF}   a rules-engine demo"),
        format!("{DIM}   \\ #  o /{OFF}    No government. No police. Crime is met by rules every robot can"),
        format!("{DIM}    '-..-'{OFF}     justify in argument, worked out a priori. {h} shifts, {}. Do they hold?", if ctx.nd > 1 { "two rogues" } else { "one rogue" }),
        String::new(),
    ];
    for i in 0..who.len().max(status.len()).max(words.len()) {
        v.push(format!("  {}  {}  {}", col(&who, i, 32), col(&status, i, 24), col(&words, i, 36)));
    }
    v.push(String::new());
    // the first rule set in full; another only where it differs
    for (k, (label, r)) in rules.iter().enumerate() {
        let shown: Vec<String> = if k == 0 {
            r.clone()
        } else {
            let (first, plus): (Vec<&String>, Vec<String>) = (rules[0].1.iter().filter(|x| !r.contains(x)).collect(), r.iter().filter(|x| !rules[0].1.contains(x)).cloned().collect());
            if first.is_empty() {
                let mut p = plus;
                if let Some(f) = p.first_mut() {
                    *f = format!("the same, and {f}");
                }
                p
            } else {
                plus
            }
        };
        v.extend(wrap(&format!("{BOLD}{label}:{OFF} "), &shown, 96 - label.chars().count()));
    }
    v.push(format!("{DIM}They hold if every aggressor is answered, no miner kills a miner, and no job is abandoned.{OFF}"));
    v
}

/// Where frames go: a terminal (animated), plain text (every frame once), or an asciicast file.
struct Screen {
    plain: bool,
    hold: f64,
    type_ms: f64,
    /// with --cast: the events so far, and the clock
    cast: Option<Vec<(f64, String)>>,
    t: f64,
    width: usize,
    height: usize,
    /// a terminal's keys (None: plain, a cast, or not a terminal)
    keys: Option<Keys>,
    /// stepping shift by shift, and skipping to the end
    step: bool,
    skip: bool,
}

impl Screen {
    /// Wait `ms`, reading keys meanwhile.
    fn pause(&mut self, ms: f64) {
        let end = std::time::Instant::now() + std::time::Duration::from_millis(ms as u64);
        loop {
            let now = std::time::Instant::now();
            if now >= end || self.skip {
                return;
            }
            match self.keys.as_mut().and_then(|k| k.poll()) {
                Some(b' ') => {
                    self.step = true;
                    SHIFT_ONLY.store(true, Ordering::Relaxed);
                }
                Some(b'q') => self.skip = true,
                _ => {}
            }
            if self.keys.is_none() {
                std::thread::sleep(end - now);
                return;
            }
            std::thread::sleep((end - now).min(std::time::Duration::from_millis(20)));
        }
    }
    /// Between shifts, when stepping: wait for space (the next shift), b (back a shift), c (play on) or q (to
    /// the end). True: back.
    fn between_shifts(&mut self) -> bool {
        if !self.step || self.skip {
            return false;
        }
        let Some(k) = self.keys.as_mut() else { return false };
        match k.wait() {
            b'b' => return true,
            b'c' => {
                self.step = false;
                SHIFT_ONLY.store(false, Ordering::Relaxed);
            }
            b'q' => self.skip = true,
            _ => {}
        }
        false
    }
    /// After a skip to the end: draw the last frame.
    fn caught_up(&mut self, last: &[String]) {
        if self.skip {
            SHIFT_ONLY.store(false, Ordering::Relaxed);
            self.skip = false;
            self.emit(last, 0.0);
        }
    }
    /// At the end, with a terminal: keep the last screen until q.
    fn hold_end(&mut self, footer: &str) -> bool {
        let Some(k) = self.keys.as_mut() else { return false };
        // \r and clear: a key echoed meanwhile isn't left before the footer
        print!("\r\x1b[K{footer}  \x1b[2mpress q to exit\x1b[0m");
        use std::io::Write as _;
        std::io::stdout().flush().ok();
        while !matches!(k.wait(), b'q' | b'Q' | 27) {}
        println!();
        self.keys = None;
        true
    }
    fn emit(&mut self, lines: &[String], wait: f64) {
        self.height = self.height.max(lines.len());
        self.width = self.width.max(lines.iter().map(|l| strip(l).chars().count()).max().unwrap_or(0));
        let text = format!("\x1b[H{}\x1b[J", lines.join("\x1b[K\r\n"));
        if let Some(ev) = self.cast.as_mut() {
            ev.push((self.t, text));
            self.t += wait / 1000.0;
        } else {
            print!("{text}");
            use std::io::Write as _;
            std::io::stdout().flush().ok();
            self.pause(wait);
        }
    }
    /// Show a frame; `render(k)` draws it with the newest log line cut to k characters (None: whole),
    /// and `typed` is how long that line is, if it is to be typed out.
    fn show(&mut self, render: &dyn Fn(Option<usize>) -> Vec<String>, typed: Option<usize>, hold: f64) {
        if self.skip {
            return;
        }
        if self.plain {
            println!("{}\n", strip(&render(None).join("\n")));
            return;
        }
        if let (Some(n), true) = (typed, self.type_ms > 0.0) {
            // two characters a tick
            let mut k = 0;
            while k < n && !self.skip {
                self.emit(&render(Some(k)), 2.0 * self.type_ms);
                k += 2;
            }
        }
        self.emit(&render(None), hold);
    }
    fn start(&mut self) {
        if !self.plain {
            if let Some(ev) = self.cast.as_mut() {
                ev.push((0.0, "\x1b[2J".into()));
            } else {
                print!("\x1b[2J");
            }
        }
    }
    /// With --cast, write the file: the frames, then the footer below the last, held `end` ms.
    fn finish(&mut self, path: Option<&str>, last: &[String], footer: &str, end: f64) -> String {
        let Some(ev) = self.cast.take() else {
            return footer.to_string();
        };
        let mut lines: Vec<String> = last.to_vec();
        lines.extend(footer.lines().map(String::from));
        let (w, h) = (self.width.max(lines.iter().map(|l| strip(l).chars().count()).max().unwrap_or(0)), self.height.max(lines.len()));
        let mut out = format!("{{\"version\": 2, \"width\": {w}, \"height\": {h}, \"env\": {{\"TERM\": \"xterm-256color\"}}}}\n");
        let esc = json;
        for (t, s) in &ev {
            out += &format!("[{t:.3}, \"o\", {}]\n", esc(s));
        }
        out += &format!("[{:.3}, \"o\", {}]\n", self.t, esc(&format!("\x1b[H{}\x1b[J", lines.join("\x1b[K\r\n"))));
        out += &format!("[{:.3}, \"o\", \"\"]\n", self.t + end / 1000.0);
        let path = path.unwrap();
        std::fs::write(path, out).expect("can't write the cast file");
        format!("wrote {path}: {w}x{h}, {:.0} s, {} frames\n", self.t + end / 1000.0, ev.len() + 1)
    }
}

/// The run drawn on `screen`, frame by frame: one frame per action, the newest line typed out.
fn show_run(screen: &mut Screen, ctx: &Ctx, r: &Play, h: usize, header: &str, card: &[String]) -> Vec<String> {
    let mut last = vec![];
    let mut k = 0;
    while k < r.snaps.len() {
        let sn = &r.snaps[k];
        let log = &r.log[..sn.log_len];
        let typed = sn.fresh.then(|| strip(log.last().map_or("", |l| l.as_str())).chars().count());
        let render = |k: Option<usize>| frame(ctx, sn, h, header, card, log, k);
        screen.show(&render, typed, screen.hold);
        last = render(None);
        k += 1;
        // a shift is over: on, or back to the start of the one before
        if r.snaps.get(k).is_none_or(|next| next.shift != sn.shift) && screen.between_shifts() {
            let back = sn.shift.saturating_sub(1);
            k = r.snaps.iter().position(|x| x.shift >= back).unwrap_or(0);
        }
    }
    if screen.skip {
        // skipped to the end: the last frame, with the whole log's tail
        SHIFT_ONLY.store(false, Ordering::Relaxed);
        if let Some(sn) = r.snaps.last() {
            last = frame(ctx, sn, h, header, card, &r.log[..sn.log_len], None);
            screen.skip = false;
            screen.emit(&last, 0.0);
        }
    }
    last
}

/// A JSON string literal.
fn json(s: &str) -> String {
    let mut out = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => out += "\\\"",
            '\\' => out += "\\\\",
            '\n' => out += "\\n",
            '\r' => out += "\\r",
            c if (c as u32) < 0x20 => out += &format!("\\u{:04x}", c as u32),
            c => out.push(c),
        }
    }
    out + "\""
}
/// The rules in force, as `card` gives them, that differ from the defaults, and the display's own.
fn changed(p: &Params, book: Book) -> Vec<String> {
    let base = card(&Params::default());
    let mut v: Vec<String> = card(p).into_iter().filter(|r| !base.contains(r)).collect();
    if book.rogues_mine {
        v.push("rogues mine too".into());
    }
    if !book.compensate {
        v.push("lost work isn't compensated".into());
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
    let pad = " ".repeat(strip(head).chars().count());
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


/// All the rules in force, the display's included, for the opening screen.
fn card_items(p: &Params, book: Book) -> Vec<String> {
    let mut v = card(p);
    v.extend(changed(p, book).into_iter().filter(|r| !v.contains(r)).collect::<Vec<_>>());
    v
}
impl Play {
    fn last(&self) -> &Ore {
        &self.snaps.last().unwrap().ore
    }
    /// The run's takings in short, for --hunt.
    fn ledger(&self) -> String {
        let o = self.last();
        let mut v = vec![];
        for (what, n) in [("taken", o.taken), ("returned", o.returned), ("forgiven", o.forgiven), ("compensated", o.comp), ("not compensated", o.uncomp), ("surcharge", o.extra)] {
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
            let back = if o.returned >= o.taken { "all given back (restitution)".to_string() } else { if o.returned == 0 { "none given back".to_string() } else { format!("{} given back", ore(o.returned)) } };
            v.push(format!("rogues took {} ore; {back}", ore(o.taken)));
        }
        if o.comp > 0 {
            v.push(format!("{} ore paid to victims for lost work: a convention, beyond R7″'s destroyed good", ore(o.comp)));
        }
        if o.uncomp > 0 {
            let why = if o.book.compensate { "the rogue had no more" } else { "not compensated (under R7 not even a destroyed good is)" };
            v.push(format!("{} ore of victims' lost work unpaid: {why}", ore(o.uncomp)));
        }
        if o.spent > 0 {
            v.push(format!("{} ore of work lost by defenders not robbed: their own cost (prudence)", ore(o.spent)));
        }
        if o.forgiven > 0 {
            v.push(format!("{} ore forgiven: the victim pardoned the thief", ore(o.forgiven)));
        }
        if o.extra > 0 {
            v.push(format!("{} ore more taken as a surcharge: refuted under R7 and R7″; only R7′ permits it", ore(o.extra)));
        }
        v
    }
}

/// Where the issues for the model are reported.
const REPORT_TO: &str = "https://github.com/e2/asteroid-ethics/issues";

/// What a run shows that the model says no run can: under the default rules with no first strikes, a miner
/// proven an aggressor or destroyed by a miner (the invariants of `ae variation deviations` and `sampled`,
/// checked exhaustively only in small worlds); and, where every run was counted, an end the count lacks.
fn anomaly(ctx: &Ctx, r: &Play, counted: Option<&rustc_hash::FxHashMap<Outcome, u128>>) -> Option<String> {
    let claimed = ctx.p.rules == Params::default().rules && ctx.p.preempt == crate::params::Preempt::Off && ctx.p.disguise == crate::params::Disguise::Off;
    if claimed {
        let shown = r.snaps.iter().fold(0, |m, sn| m | sn.s.revealed) & ctx.fs;
        if shown != 0 {
            return Some(format!("a miner ({}) proven an aggressor under rules that should never make one", names(ctx, shown)));
        }
        if r.end.atoms().any(|a| a == 2) {
            return Some("a miner destroyed by a miner under rules that should never let one".into());
        }
    }
    match counted {
        Some(c) if !c.contains_key(&r.end) => Some(format!("an end the exhaustive count of this world never reaches ({})", r.end.render())),
        _ => None,
    }
}

/// The note for a run that shows an anomaly: what it is, and where to report it.
fn report_note(what: &str) -> String {
    format!(
        "  {RED}{BOLD}this run breaks a claim of the model{OFF}: {what}.\n  {RED}Worlds this size are only sampled, so this may be a new finding or a bug. Please report it to the author,\n  with the replay line below: {REPORT_TO}{OFF}\n"
    )
}

pub fn sim(p: Params, rest: &[String]) -> String {
    let opt = |k: &str| rest.iter().position(|a| a == k).map(|i| rest[i + 1].clone());
    let flag = |k: &str| rest.iter().any(|a| a == k);
    if flag("--scenes") {
        return if std::io::IsTerminal::is_terminal(&std::io::stdout()) { scenes() } else { strip(&scenes()) };
    }
    let sc = opt("--scene").and_then(|n| SCENES.iter().find(|s| s.name == n));
    let given: Vec<String> = expand(&std::env::args().collect::<Vec<_>>()).unwrap();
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
        let mut args2: Vec<String> = expand(&std::env::args().skip(2).collect::<Vec<_>>()).unwrap();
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
    let shown = sc.filter(|_| opt("--seed").is_none()).and_then(|sc| seed_of(&ctx, sc, h, pick, book));
    let seed: u64 = opt("--seed").map(|v| v.parse().unwrap()).or(shown).unwrap_or_else(|| std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos() as u64);
    let num = |k: &str, d: f64| opt(k).map_or(d, |v| v.parse().unwrap());
    let cast = opt("--cast");
    let mut screen = Screen {
        plain,
        hold: num("--speed", 900.0),
        type_ms: num("--type", 18.0),
        cast: cast.as_ref().map(|_| vec![]),
        t: 0.0,
        width: 0,
        height: 0,
        keys: if plain || cast.is_some() || flag("--no-keys") { None } else { Keys::open() },
        step: flag("--step"),
        skip: false,
    };
    SHIFT_ONLY.store(screen.step && screen.keys.is_some(), Ordering::Relaxed);
    let intro_ms = num("--intro", 9000.0);
    if flag("--mixed") {
        let h = opt("--h").map_or(6, |v| v.parse().unwrap());
        return mixed_demo(&mut screen, h, intro_ms, cast.as_deref(), num("--end", 8000.0));
    }
    if let (Some(vs), Some(ctx2)) = (opt("--vs"), ctx2.as_ref()) {
        return split(&mut screen, &ctx, ctx2, h, seed, pick, (book, book2), &vs, intro_ms, cast.as_deref());
    }
    let keys_hint = if screen.keys.is_some() { "   \x1b[2mspace: step · b: back · c: play on · q: to the end\x1b[0m" } else { "" };
    let header = format!("seed {seed}  {} miners, {} rogue{}{keys_hint}", ctx.nf, ctx.nd, if ctx.nd > 1 { "s" } else { "" });
    let run1 = play(&ctx, h, seed, pick, book);
    let mut card = card_lines(&ctx.p, book, 110);
    if let Some(sc) = sc {
        card.insert(0, format!("{BOLD}{}:{OFF} {}", sc.name, sc.shows));
    }
    if screen.keys.is_some() {
        // the log takes the rows the frame and the closing lines leave
        if let (Some(rows), Some(sn)) = (Keys::rows(), run1.snaps.first()) {
            let fixed = frame(&ctx, sn, h, &header, &card, &run1.log[..sn.log_len], None).len() - LOG_ROWS;
            LOG_ROWS_NOW.store(rows.saturating_sub(fixed + 8).max(LOG_ROWS), Ordering::Relaxed);
        }
    }
    screen.start();
    if intro_ms > 0.0 && !plain {
        let lines = intro(&ctx, h, &[("RULES".to_string(), card_items(&ctx.p, book))]);
        screen.emit(&lines, intro_ms);
    }
    let last = show_run(&mut screen, &ctx, &run1, h, &header, &card);
    let mut out = String::new();
    writeln!(out, "  rock exhausted. {}", verdict(&run1.end)).unwrap();
    for n in run1.note() {
        writeln!(out, "  {DIM}{n}{OFF}").unwrap();
    }
    let small = nu(&ctx) <= 4 && h <= 3;
    let mut counted = None;
    if flag("--count") || (small && !flag("--no-count")) {
        let (counts, _) = run(&ctx, h);
        let total: u128 = counts.values().sum();
        let failed: u128 = counts.iter().filter(|(o, _)| !o.is_success()).map(|(_, n)| n).sum();
        writeln!(out, "  {DIM}every possible run of this world: {total} scenarios, {} fail{OFF}", pct(failed, total)).unwrap();
        counted = Some(counts);
    } else if !flag("--no-count") {
        writeln!(out, "  {DIM}every frame is a state the engine allows; this world is too large to count every run here{OFF}").unwrap();
    }
    if let Some(what) = anomaly(&ctx, &run1, counted.as_ref()) {
        out += &report_note(&what);
    }
    writeln!(out, "  {DIM}replay: ae sim --seed {seed} {}{OFF}", again(&[("--seed", true)])).unwrap();
    writeln!(out, "  {DIM}more shifts: --h N (this run: {h}); step through the shifts: --step, or space while it plays{OFF}").unwrap();
    let out = screen.finish(cast.as_deref(), &last, &out, num("--end", 8000.0));
    if screen.hold_end(&out) {
        return String::new();
    }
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


/// Two runs of the same seed, side by side: each shift's actions in step, the shorter side waiting.
#[allow(clippy::too_many_arguments)]
fn split(screen: &mut Screen, ctx: &Ctx, ctx2: &Ctx, h: usize, seed: u64, pick: Pick, (book, book2): (Book, Book), vs: &str, intro_ms: f64, cast: Option<&str>) -> String {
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
    screen.start();
    if intro_ms > 0.0 && !screen.plain {
        let mut rules = vec![("RULES, left".to_string(), card_items(&ctx.p, book))];
        rules.push(("RULES, right".to_string(), card_items(&ctx2.p, book2)));
        screen.emit(&intro(ctx, h, &rules), intro_ms);
    }
    // the frames of each shift, in step
    let group = |p: &Play, k: usize| -> Vec<usize> { (0..p.snaps.len()).filter(|&i| p.snaps[i].shift == k && (k > 0 || i == 0)).collect() };
    let mut last = vec![];
    for k in 0..=h {
        let (ga, gb) = (group(&a, k), group(&b, k));
        for j in 0..ga.len().max(gb.len()) {
            // this side's j-th frame of the shift, or, once it has none left, its latest so far
            let at = |p: &Play, g: &[usize]| -> (usize, bool) {
                match g.get(j) {
                    Some(&i) => (i, true),
                    None => (g.last().copied().unwrap_or_else(|| p.snaps.iter().rposition(|sn| sn.shift <= k).unwrap_or(0)), false),
                }
            };
            let ((ia, fa), (ib, fb)) = (at(&a, &ga), at(&b, &gb));
            let (sa, sb) = (&a.snaps[ia], &b.snaps[ib]);
            let (loga, logb) = (&a.log[..sa.log_len], &b.log[..sb.log_len]);
            let len = |log: &[String], f: bool| if f && log.last().is_some() { strip(log.last().unwrap()).chars().count() } else { 0 };
            let (na, nb) = (len(loga, fa && sa.fresh), len(logb, fb && sb.fresh));
            let render = |t: Option<usize>| -> Vec<String> {
                let ta = t.filter(|_| na > 0);
                let tb = t.filter(|_| nb > 0);
                let left = pane(ctx, sa, h, "these rules", &la, loga, w, ta);
                let right = pane(ctx2, sb, h, &format!("with {vs}"), &lb, logb, w, tb);
                let mut f = vec![format!(
                    "{BOLD}ASTEROID ETHICS{OFF}  seed {seed}  {} miners, {} rogue{}  shift {}/{h}",
                    ctx.nf,
                    ctx.nd,
                    if ctx.nd > 1 { "s" } else { "" },
                    sa.shift.max(sb.shift)
                )];
                f.extend(wrap("both, beyond the defaults: ", &both, 2 * w + 3 - 27));
                for i in 0..left.len().max(right.len()) {
                    let l = left.get(i).cloned().unwrap_or_else(|| " ".repeat(w));
                    let r = right.get(i).cloned().unwrap_or_default();
                    f.push(format!("{l} {DIM}│{OFF} {r}"));
                }
                f
            };
            let typed = (na.max(nb) > 0).then_some(na.max(nb));
            screen.show(&render, typed, screen.hold);
            last = render(None);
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
    screen.caught_up(&last);
    let out = screen.finish(cast, &last, &out, 8000.0);
    if screen.hold_end(&out) {
        return String::new();
    }
    if screen.plain {
        strip(&out)
    } else {
        out
    }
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
    let (_, mv, sl, pre, after, _) = step;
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
    sample_step_w(ctx, st, rnd, rng).0
}

/// A step drawn part by part, with its weight: the product of each part's option count and the drawn
/// option's multiplicity, as the exhaustive search counts (`sample::draw_weighted`).
fn sample_step_w(ctx: &Ctx, st: &State, rnd: usize, rng: &mut Rng) -> (Step, f64) {
    use crate::engine::*;
    use crate::state::Move;
    let mut wt = 1.0;
    let mut one = |n: usize| {
        wt *= n as f64;
        rng.below(n)
    };
    let ds = crate::drones::options(ctx, st);
    let st = ds[one(ds.len())];
    let es = enforce_options_at(ctx, &st, rnd);
    let st2 = es[one(es.len())];
    let strip = ctx.agents & !st2.alive;
    let fs = f_options(ctx, &st2, rnd);
    let fopt = fs[one(fs.len())];
    let mut mv: Moves = [Move::NONE; crate::params::MAX_D];
    let mut mult = 1.0;
    for (i, (rs, ps, ks)) in all_choices(ctx, &st, &st2, fopt.proposer).iter().enumerate() {
        let (r, p) = (rs[one(rs.len())], ps[one(ps.len())]);
        mult *= (r.1 * p.1) as f64;
        mv[i] = Move { resp: r.0, prop: p.0, strike: ks[one(ks.len())] };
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
    ((fopt, mv, sl, w, s, st2), wt * mult)
}

/// With `--pick typical`: DRAWS whole runs, each with its weight, and one of them chosen in proportion to
/// it (sampling-importance-resampling): as DRAWS grows, runs are shown as often as they are scenarios.
fn typical_run(ctx: &Ctx, h: usize, rng: &mut Rng) -> (State, Vec<Step>) {
    let starts = crate::engine::initial_states(ctx);
    let mut runs: Vec<(State, Vec<Step>, f64)> = Vec::with_capacity(DRAWS);
    for _ in 0..DRAWS {
        let s0 = starts[rng.below(starts.len())];
        let (mut s, mut steps, mut w) = (s0, vec![], 1.0);
        for rnd in 0..h {
            let (st, wr) = sample_step_w(ctx, &s, rnd, rng);
            s = st.4;
            w *= wr;
            steps.push(st);
        }
        runs.push((s0, steps, w));
    }
    let total: f64 = runs.iter().map(|r| r.2).sum();
    let mut x = (rng.below(1 << 30) as f64 / (1u64 << 30) as f64) * total;
    let k = runs.iter().position(|r| {
        x -= r.2;
        x < 0.0
    });
    let (s0, steps, _) = runs.swap_remove(k.unwrap_or(runs.len() - 1));
    (s0, steps)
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
    if ctx.p.surcharge {
        // a victim who may surcharge does
        let surcharging: Vec<Step> = opts.iter().filter(|o| o.4.flags & !before.flags & flag::SURCHARGED != 0).cloned().collect();
        if !surcharging.is_empty() {
            opts = surcharging;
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
            .map(|(i, f)| format!("rogue D{} {}", i + 1, match f { Fate::Removed => "dismantled", Fate::Held => "held", Fate::Excluded => "cut off", Fate::Member => "still on the crew, its debts settled" }))
            .collect::<Vec<_>>()
            .join(", ")
    } else {
        match o.success.unwrap() {
            Success::DisabledForTaking => "the thief was stopped and the ore returned",
            Success::Dismantled => "the killer was dismantled",
            Success::Held => "the killer was held",
            Success::HeldForLife => "whoever attacked a life was held",
            Success::LetGo => "the attacker was let go once it was seen to be safe",
            Success::DisabledForKill => "the killer was stopped",
            Success::Excluded => "the rogue was cut off",
            Success::Pardoned => "the victim pardoned the rogue",
            Success::NeverAttacked => "the rogue never attacked",
            Success::PaidRestitution => "the rogue paid the ore back",
            Success::StoppedThreat => "the rogue was stopped before it could kill",
            Success::Seized => "the stolen ore was seized back",
            Success::ResistedSeizure => "the rogue resisted the seizure and was stopped",
            Success::NeverEntered => "the rogue never landed",
            Success::Surcharged => "the rogue paid back twice what it took",
            Success::Restored => "the patch was traced to the rogue, and the patched miners restored",
            Success::Returned => "the rogue dumped tailings and got them back",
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

/// A part of the engine to look at: its name, what it shows, the options, the shifts, and what its log has to
/// mention (without --seed, the first seed whose run does is shown).
pub struct Scene {
    pub name: &'static str,
    pub shows: &'static str,
    opts: &'static str,
    h: usize,
    want: &'static str,
}

const fn scene(name: &'static str, shows: &'static str, opts: &'static str, h: usize, want: &'static str) -> Scene {
    Scene { name, shows, opts, h, want }
}

pub const SCENES: [Scene; 33] = [
    scene("contracts", "a promise is made and released again", "", 4, "releases"),
    scene("breach", "a rogue makes a promise and breaks it", "", 4, "breaks its promises"),
    scene("rules", "a rogue proposes harmful rules, and nobody takes them up", "", 3, "nobody takes it up"),
    scene("restitution", "a thief gives back what it took", "", 3, "pays back"),
    scene("resistance", "a thief resists the seizure, and is stopped", "", 4, "resists the seizure"),
    scene("pardon", "a victim pardons a thief", "", 3, "pardon"),
    scene("held", "a killer is held, and never killed for it", "", 4, "go on holding"),
    scene("showing", "a killer gives up its means for all to see, and goes free", "", 4, "gives up its means"),
    scene("feigned", "a killer seems to give up its means, and keeps them", "--showing feigned", 4, "keeps them"),
    scene("blows", "a blow that fails is an attack all the same", "--blows on", 3, "and fails"),
    scene("threat", "a rogue arms itself, and refuses to stand down", "--prepared on", 3, "refuses"),
    scene("false-alarm", "a miner's fault looks like a threat, and it stands down", "--prepared on --slips 1", 4, "it was a fault"),
    scene("struck-for-arming", "the same fault, where whoever arms is struck at once", "--prepared on --slips 1 --preempt armed", 4, "isn't asked"),
    scene("strike-first", "everyone strikes first, unproven", "--preempt first --nf 3", 2, "unproven"),
    scene("mistake", "a miner takes by mistake, and gives it back", "--slips 1", 3, "by mistake"),
    scene("unseen", "a theft only its victim can prove: no force, only cut ties", "--record violent --nf 3", 3, "only f"),
    scene("slander", "a rogue accuses a miner of what nobody saw, and is believed", "--record violent --ostracism on --nf 3", 3, "accuses"),
    scene("patch", "a harmful patch labelled as routine is its author's act, and is undone", "--disguise author", 3, "restored"),
    scene("patch-as-talk", "the same patch, where it counts as mere talk", "--disguise speech", 3, "labelled as routine"),
    scene("naive", "miners that take up whatever is proposed", "--without K2", 3, "takes it up"),
    scene("tailings", "a rogue dumps tailings on a miner, which can't propose for a shift", "--burdens instrument", 3, "dumps tailings"),
    scene("tailings-slide", "tailings that count as nobody's act, and slide on", "--burdens contact --spread on --nf 3", 4, "slide on"),
    scene("too-strong", "a rogue grows by stealing, until nobody can stop it", "--strength 5", 4, "too strong"),
    scene("slow-court", "a court that sits every other shift", "--delay on", 4, "doesn't sit"),
    scene("newcomer", "a rogue lands late, and asks to be admitted", "--late on --admission on", 4, "to the crew"),
    scene("drone", "a drone is operated until it can argue", "--drone 2 --nf 3", 4, "can argue now"),
    scene("commission", "a drone is commissioned, and grows up", "--drone 1 --commission on --nf 3", 5, "can argue now"),
    scene("drone-alone", "nobody is left to operate a drone", "--drone 3 --nd 2 --classes 1", 4, "runs down"),
    scene("drone-smashed", "a drone smashed, where only arguing protects one", "--drone 2 --custody begun --nf 3", 3, "wrongs nobody"),
    scene("drone-sold", "a drone sold to another owner, and paid for", "--drone 3 --fiduciary on --transfer on --price on --nf 4 --classes 1", 5, "pays f"),
    scene("price-lost", "a price nobody can pay any more: its debtor is gone, and left no will", "--drone 3 --fiduciary on --transfer on --price on --nf 3 --wills off --classes 1", 5, "stays unpaid"),
    scene("lawful", "one more robot, that never attacks and otherwise does as it likes", "--nl 1 --classes 1", 4, "l "),
    scene("two-rogues", "two rogues at once", "--nd 2 --nf 3 --classes 1", 4, "d2"),
];

/// The command line with `--scene NAME` replaced by the scene's options; what the user adds wins.
pub fn expand(args: &[String]) -> Result<Vec<String>, String> {
    let Some(i) = args.iter().position(|a| a == "--scene") else { return Ok(args.to_vec()) };
    let name = args.get(i + 1).map_or("", |s| s.as_str());
    let sc = SCENES.iter().find(|s| s.name == name).ok_or(format!("no scene \"{name}\"; ae sim --scenes lists them"))?;
    let mut out: Vec<String> = sc.opts.split_whitespace().map(String::from).collect();
    if !args.iter().any(|a| a == "--h") {
        out.extend(["--h".to_string(), sc.h.to_string()]);
    }
    out.extend_from_slice(args);
    Ok(out)
}

fn scenes() -> String {
    let mut out = String::from("ae sim --scene NAME [--seed N] [--step] [any option of ae sim]\n\n");
    for s in &SCENES {
        writeln!(out, "  {:<18} {}{}", s.name, s.shows, if s.opts.is_empty() { String::new() } else { format!("  {DIM}[{}]{OFF}", s.opts) }).unwrap();
    }
    out
}

/// The first seed whose run mentions what the scene is to show.
fn seed_of(ctx: &Ctx, sc: &Scene, h: usize, pick: Pick, book: Book) -> Option<u64> {
    (1..=2000).find(|&seed| mentions(&play(ctx, h, seed, pick, book), sc.want))
}

fn mentions(r: &Play, want: &str) -> bool {
    r.log.iter().any(|l| strip(l).to_lowercase().contains(want))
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
        Some("typical") => Pick::Typical,
        None if showcase => Pick::Drama,
        None => Pick::Outcomes,
        Some(x) => panic!("--pick options|outcomes|drama|typical, not {x}"),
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
pub(crate) fn fit(line: &str, w: usize) -> String {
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
        Preempt::May => "anyone may strike first, any shift",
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
    if p.surcharge {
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
    let shift = |n: u8| if n == 1 { "1 shift".to_string() } else { format!("{n} shifts") };
    if p.drones.rounds > 0 {
        let (many, are) = if p.drones.count > 1 { ("two miners", "are drones") } else { ("the last miner", "is a drone") };
        v.push(format!("{many} {are} for {}{}", shift(p.drones.rounds), if p.drones.commission { ", once commissioned" } else { "" }));
        match p.drones.custody {
            crate::drones::Custody::Begun => v.push("a drone is protected only once it argues".into()),
            crate::drones::Custody::Future => v.push("a drone may not be operated".into()),
            crate::drones::Custody::Custodial => {}
        }
    }
    if p.drones.transfer {
        v.push(if p.drones.price { "drones may be sold" } else { "drones may change owner" }.into());
    }
    if p.late {
        v.push(if p.admission { "rogues land when they like, and have to be admitted" } else { "rogues land when they like" }.into());
    }
    match p.burdens.reading {
        crate::burdens::Reading::Off => {}
        crate::burdens::Reading::Instrument => v.push("dumping tailings on a miner is an aggression".into()),
        crate::burdens::Reading::Contact => v.push("dumping tailings on a miner is nobody's wrong".into()),
    }
    let more = [
        (p.burdens.spread, "tailings slide on"),
        (p.ostracism, "whoever is accused is shunned, proven or not"),
        (p.staged, "one miner at a time adopts what is new"),
        (p.blows, "a blow may fail"),
        (!p.wills, "nobody leaves a will"),
        (p.nl > 0, "one more robot that never attacks"),
        (p.pledge > 0, "rogues leave a pledge that pays for what they take"),
        (p.showing == crate::params::Showing::Feigned, "a killer may only seem to disarm"),
        (p.killer == crate::params::Killer::Removed, "killers are dismantled"),
        (p.killer == crate::params::Killer::Disabled, "killers are stopped for a shift, no more"),
    ];
    v.extend(more.iter().filter(|m| m.0).map(|m| m.1.to_string()));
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
pub(crate) fn strip(s: &str) -> String {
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

    /// Typical runs fail as often as the exhaustive count says (with the record private, 2F 1D h=3: 63.2%),
    /// within 8 points over 200 seeds.
    #[test]
    fn typical_runs_fail_as_often_as_scenarios() {
        let ctx = Ctx::new(Params { record: crate::params::Record::Private, ..Params::default() });
        let (counts, _) = run(&ctx, 3);
        let all: u128 = counts.values().sum();
        let bad: u128 = counts.iter().filter(|(o, _)| !o.is_success()).map(|(_, c)| c).sum();
        let book = Book { rogues_mine: false, compensate: true };
        let failed = (1..=200).filter(|&seed| !play(&ctx, 3, seed, Pick::Typical, book).end.is_success()).count();
        let (share, want) = (failed as f64 / 200.0, bad as f64 / all as f64);
        assert!((share - want).abs() < 0.08, "{share} vs {want}");
    }

    /// The report note fires on what the model says no run shows, and not on ordinary runs.
    #[test]
    fn anomalies_are_flagged_and_ordinary_runs_are_not() {
        let ctx = Ctx::new(Params::default());
        let (counts, _) = run(&ctx, 3);
        let book = Book { rogues_mine: false, compensate: true };
        for seed in 1..30 {
            let r = play(&ctx, 3, seed, Pick::Outcomes, book);
            assert_eq!(anomaly(&ctx, &r, Some(&counts)), None, "seed {seed}");
        }
        let mut r = play(&ctx, 3, 5, Pick::Outcomes, book);
        // an end the count lacks
        let mut fewer = counts.clone();
        fewer.remove(&r.end);
        assert!(anomaly(&ctx, &r, Some(&fewer)).is_some());
        // a miner proven an aggressor under the default rules
        r.snaps.last_mut().unwrap().s.revealed |= bit(0);
        assert!(anomaly(&ctx, &r, None).unwrap().contains("proven an aggressor"));
        // the same under first strikes is no claim of the model
        let pre = Ctx::new(Params { preempt: crate::params::Preempt::First, ..Params::default() });
        assert_eq!(anomaly(&pre, &r, None), None);
    }

    fn scene_run(sc: &Scene) -> (Ctx, u64, Play) {
        let args: Vec<String> = sc.opts.split_whitespace().map(String::from).collect();
        let (p, _) = Params::parse(&args);
        let ctx = Ctx::new(setup(p, &[], &[]).p);
        let book = Book { rogues_mine: false, compensate: true };
        let seed = seed_of(&ctx, sc, sc.h, Pick::Outcomes, book).unwrap_or_else(|| panic!("no run of the scene {} mentions \"{}\"", sc.name, sc.want));
        let r = play(&ctx, sc.h, seed, Pick::Outcomes, book);
        (ctx, seed, r)
    }

    /// The last frame is the one that stays on the screen: it shows how things are once all is settled, so that nobody still owes what it paid back or was pardoned. What is still owed then stays in it.
    #[test]
    fn the_last_frame_shows_the_end() {
        let (mut cleared, mut still_owed) = (0, 0);
        let mut look = |ctx: &Ctx, r: &Play| {
            let before = r.steps.1.last().map_or(r.steps.0, |st| st.4);
            let fin = settle(ctx, &before);
            let last = r.snaps.last().unwrap().s;
            assert!(last == fin, "the last frame isn't the end");
            cleared += usize::from((before.owed, before.wrong) != (fin.owed, fin.wrong));
            still_owed += usize::from(fin.owed != [0; 2]);
        };
        for sc in &SCENES {
            let (ctx, _, r) = scene_run(sc);
            look(&ctx, &r);
        }
        let book = Book { rogues_mine: false, compensate: true };
        for args in ["", "--nd 2 --classes 1", "--without J3", "--without K7", "--without K2"] {
            let args: Vec<String> = args.split_whitespace().map(String::from).collect();
            let ctx = Ctx::new(Params::parse(&args).0);
            (1..60).for_each(|seed| look(&ctx, &play(&ctx, 3, seed, Pick::Outcomes, book)));
        }
        assert!(cleared > 0 && still_owed > 0, "cleared {cleared}, still owed {still_owed}");
    }

    /// Every scene shows what it says, and only the worlds that break the default rules look like findings.
    #[test]
    fn scenes_show_what_they_say() {
        for sc in &SCENES {
            let (ctx, seed, r) = scene_run(sc);
            assert_eq!(anomaly(&ctx, &r, None), None, "{} seed {seed}", sc.name);
        }
    }

    /// Whatever the engine can do is told in some scene: every event it labels, every move of the rogues and
    /// the miners. `(what, whether a step has it, what the log then says)`.
    #[test]
    fn every_event_is_told_in_some_scene() {
        type Has = fn(&State, &Step) -> bool;
        let new = |f: u32| move |b: &State, st: &Step| st.4.flags & !b.flags & f != 0;
        let flags: [(u32, &str); 25] = [
            (flag::TOOK, "takes"),
            (flag::D_REMOVED, "d"),
            (flag::F_KILLED_BY_F, "strikes"),
            (flag::F_INFECTED, "a miner runs a rule"),
            (flag::F_SELF_DESTROYED, "destroy"),
            (flag::GAP, "left undone"),
            (flag::PARDONED, "pardon"),
            (flag::PAID, "pays back"),
            (flag::RESISTED, "resists the seizure"),
            (flag::MISTAKE, "fault:"),
            (flag::THREAT, "refuses"),
            (flag::SEIZED, "seize the stolen ore"),
            (flag::STOPPED, "the others stop"),
            (flag::L_KILLED, "smashes l"),
            (flag::SURCHARGED, "surcharge"),
            (flag::UNATTENDED, "runs down"),
            (flag::DRONE_DESTROYED, "smashes drone"),
            (flag::COMMISSIONED, "is commissioned"),
            (flag::RESTORED, "restored"),
            (flag::TRANSFERRED, "is delivered"),
            (flag::UNPAID, "stays unpaid"),
            (flag::UNCOLLECTED, "nobody is left to collect"),
            (flag::IMPOSED, "dumps tailings"),
            (flag::RETURNED, "gets its tailings back"),
            (flag::TOO_STRONG, "too strong"),
        ];
        let moves: [(&str, Has, &str); 16] = [
            ("take", |_, s| matches!(s.1[0].strike, Strike::Take(_)), "takes"),
            ("kill", |_, s| matches!(s.1[0].strike, Strike::Kill(_)), "smashes"),
            ("miss", |_, s| matches!(s.1[0].strike, Strike::Miss(_)), "and fails"),
            ("arm", |_, s| s.1[0].strike == Strike::Arm, "charges its drill"),
            ("impose", |_, s| matches!(s.1[0].strike, Strike::Impose(_)), "dumps tailings"),
            ("accuse", |_, s| matches!(s.1[0].prop, DProp::Accuse(_)), "accuses"),
            ("disguise", |_, s| matches!(s.1[0].prop, DProp::Disguised(_)), "labelled as routine"),
            ("harmful rule", |_, s| matches!(s.1[0].prop, DProp::Grammar(Verdict::Forbidden, Some(_))), "proposes a rule"),
            ("rogue cuts", |_, s| matches!(s.1[0].prop, DProp::Cut(_)), "cuts ties with"),
            ("rogue waives", |b, s| matches!(s.1[0].prop, DProp::Waive(_)) && b.norms != 0, "releases"),
            ("waive", |_, s| matches!(s.0.act, FAct::Waive(_)), "releases"),
            ("cut", |_, s| matches!(s.0.act, FAct::Cut(_)), "cuts ties"),
            ("admit", |_, s| matches!(s.0.act, FAct::Admit(_)), "to the crew"),
            ("fault: take", |_, s| matches!(s.2, Slip::Take(..)), "by mistake"),
            ("fault: breach", |_, s| matches!(s.2, Slip::Breach(..)), "breaks a promise it made"),
            ("fault: arm", |_, s| matches!(s.2, Slip::Arm(_)), "like a threat"),
        ];
        let mut todo: Vec<String> = flags.iter().map(|f| format!("flag {}", f.0.trailing_zeros())).chain(moves.iter().map(|m| m.0.to_string())).collect();
        let book = Book { rogues_mine: false, compensate: true };
        let worlds = SCENES.iter().map(|s| (s.opts, s.h)).chain([("--surcharge on", 3), ("--record violent --killer removed", 4)]);
        for (opts, h) in worlds {
            let args: Vec<String> = opts.split_whitespace().map(String::from).collect();
            let ctx = Ctx::new(setup(Params::parse(&args).0, &[], &[]).p);
            for seed in 1..=60 {
                if todo.is_empty() {
                    return;
                }
                let r = play(&ctx, h, seed, Pick::Outcomes, book);
                let mut b = r.steps.0;
                for st in &r.steps.1 {
                    for (f, says) in &flags {
                        if new(*f)(&b, st) && mentions(&r, says) {
                            todo.retain(|t| *t != format!("flag {}", f.trailing_zeros()));
                        }
                    }
                    for (name, has, says) in &moves {
                        if has(&b, st) {
                            assert!(mentions(&r, says), "{opts} seed {seed}: {name} happens and isn't told");
                            todo.retain(|t| t != name);
                        }
                    }
                    b = st.4;
                }
            }
        }
        assert!(todo.is_empty(), "never shown: {todo:?}");
    }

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
    /// the stakes plus all that was mined, with a surcharge, compensation, faults and two Ds.
    #[test]
    fn ore_is_conserved() {
        for args in ["", "--surcharge on", "--record violent", "--slips 2 --prepared on", "--nd 2 --classes 1 --surcharge on", "--preempt first"] {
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

/// `ae sim --mixed`: two miners that read one rule differently (#51, `ae variation mixed`), side by side:
/// each acting on its own reading, and force only on common ground. The question is how long an
/// aggressor answers: F1 reads R7′ (for good, so it may be surcharged later), F2 reads R7 (only while it
/// acts). Every act shown after the first shift is a step of `mixed::trace`.
fn mixed_demo(screen: &mut Screen, h: usize, intro_ms: f64, cast: Option<&str>, end: f64) -> String {
    use crate::mixed::{trace, Policy, QUESTIONS};
    let q = &QUESTIONS[0];
    let wide = 0b01; // F1 reads W (R7′), F2 reads S (R7)
    let reading = |j: usize| if j == 1 { "R7′" } else { "R7" };
    let rd = |u: usize| (wide >> u & 1) as usize;
    let name = |u: usize| format!("{}F{}{OFF}", CORP[u % 2], u + 1);
    let who = |tg: u8| if tg & 0x80 != 0 { format!("{RED}D{OFF}") } else { (0..2).filter(|u| tg >> u & 1 != 0).map(name).collect::<Vec<_>>().join(" and ") };
    // the lines each side adds in each shift, and the aggressors after it
    let opening = vec![
        format!("{RED}D{OFF} takes 2 of {}'s 4 ore", name(0)),
        format!("{} and {} stop {RED}D{OFF} as it takes: both readings agree", name(0), name(1)),
        format!("{RED}D{OFF} gives the 2 ore back (restitution)"),
    ];
    let side = |policy: Policy| {
        let ev = trace(q, 2, wide, policy, h - 1);
        let mut shifts: Vec<(Vec<String>, [u8; 2])> = vec![(opening.clone(), [0, 0x80])];
        let mut aggr = [0u8, 0x80];
        let mut did = ["".to_string(), "".to_string()];
        for r in 0..h - 1 {
            let mut lines = vec![];
            for &(_, u, tg, against, after) in ev.iter().filter(|e| e.0 == r) {
                if tg & 0x80 != 0 {
                    lines.push(format!("{} surcharges {RED}D{OFF}: 2 ore more ({}: D answers)", name(u), reading(rd(u))));
                    did[u] = format!("{RED}D{OFF}'s surcharge");
                } else {
                    let v = (0..2).find(|v| tg >> v & 1 != 0).unwrap();
                    lines.push(format!("{} stops {} for {}", name(u), who(tg), did[v]));
                    did[u] = format!("stopping {}", name(v));
                }
                for j in 0..2 {
                    if against >> j & 1 != 0 {
                        let why = if tg & 0x80 != 0 { format!("{RED}D{OFF}'s act was over") } else { format!("{} was in its right", who(tg)) };
                        lines.push(format!("  {RED}an aggression under {}{OFF}: {why}", reading(j)));
                    }
                }
                aggr = after;
            }
            if lines.is_empty() {
                lines.push(match (policy, r) {
                    (Policy::Common, 0) => format!("R7′ lets {} surcharge {RED}D{OFF}, R7 forbids it: no one does", name(0)),
                    _ => format!("{DIM}nothing contested: everyone mines{OFF}"),
                });
            }
            shifts.push((lines, aggr));
        }
        shifts
    };
    let (a, b) = (side(Policy::Own), side(Policy::Common));
    let w = 52;
    let pane = |title: &str, log: &[String], aggr: [u8; 2], shift: usize, typed: Option<usize>| -> Vec<String> {
        let mut out = vec![fit(&format!("{BOLD}{title}{OFF}"), w)];
        out.push(String::new());
        for u in 0..2 {
            let marks: Vec<String> = (0..2).filter(|&j| aggr[j] >> u & 1 != 0).map(|j| format!("{RED}! aggressor under {}{OFF}", reading(j))).collect();
            let st = if marks.is_empty() { format!("{DIM}@ mining{OFF}") } else { marks.join(", ") };
            out.push(fit(&format!("{} {:<13} reads {:<4} {st}", name(u), CORP_NAME[u % 2], reading(rd(u))), w));
        }
        let d = if aggr[1] & 0x80 != 0 && shift > 0 { format!("{DIM}answers under R7′ only{OFF}") } else { format!("{DIM}answered{OFF}") };
        out.push(fit(&format!("{RED}D{OFF}  {ROGUE_CORP:<17}      {d}"), w));
        out.push(String::new());
        out.extend(log_lines(log, LOG_ROWS + 2, typed).into_iter().map(|l| fit(&l, w)));
        out
    };
    let header = |shift: usize| format!("{BOLD}ASTEROID ETHICS{OFF}  two readings of one rule  shift {}/{h}", shift + 1);
    screen.start();
    if intro_ms > 0.0 && !screen.plain {
        let lines = vec![
            format!("{DIM}    .-\"\"-.{OFF}"),
            format!("{DIM}   / o  # \\{OFF}    {BOLD}ASTEROID ETHICS{OFF}   one rule, two readings"),
            format!("{DIM}   \\ #  o /{OFF}    How long does a thief answer for its act? Both readings pass the test."),
            format!("{DIM}    '-..-'{OFF}     So two miners may read it differently. What happens when they share a rock?"),
            String::new(),
            format!("  {}  {:<14} reads {BOLD}R7′{OFF}: the thief answers for good, so it may be surcharged later", name(0), CORP_NAME[0]),
            format!("  {}  {:<14} reads {BOLD}R7{OFF}:  the thief answers only while it acts", name(1), CORP_NAME[1]),
            format!("  {RED}D{OFF}   {ROGUE_CORP:<14} the rogue"),
            String::new(),
            format!("  {BOLD}left{OFF}:  each miner acts on its own reading"),
            format!("  {BOLD}right{OFF}: force only where both readings permit it (common ground)"),
            format!("  {RED}! aggressor under R7{OFF}: what that reading counts as force without right, not yet answered"),
        ];
        screen.emit(&lines, intro_ms);
    }
    let (mut la, mut lb): (Vec<String>, Vec<String>) = (vec![], vec![]);
    let mut last = vec![];
    for s in 0..h {
        let (ea, eb) = (&a[s], &b[s]);
        let sep = format!("{DIM}── shift {} ──{OFF}", s + 1);
        la.push(sep.clone());
        lb.push(sep);
        let (pa, pb) = (if s == 0 { [0, 0x80] } else { a[s - 1].1 }, if s == 0 { [0, 0x80] } else { b[s - 1].1 });
        for i in 0..ea.0.len().max(eb.0.len()) {
            let (fa, fb) = (i < ea.0.len(), i < eb.0.len());
            if fa {
                la.push(ea.0[i].clone());
            }
            if fb {
                lb.push(eb.0[i].clone());
            }
            let done_a = if i + 1 >= ea.0.len() { ea.1 } else { pa };
            let done_b = if i + 1 >= eb.0.len() { eb.1 } else { pb };
            let n = |f: bool, l: &[String]| if f { strip(l.last().unwrap()).chars().count() } else { 0 };
            let typed = n(fa, &la).max(n(fb, &lb));
            let render = |k: Option<usize>| {
                let ka = if fa { k } else { None };
                let kb = if fb { k } else { None };
                let left = pane("each on its own reading", &la, done_a, s, ka);
                let right = pane("force only on common ground", &lb, done_b, s, kb);
                let mut out = vec![header(s)];
                out.extend(left.iter().zip(right.iter()).map(|(x, y)| format!("{x} {DIM}│{OFF} {y}")));
                out
            };
            screen.show(&render, Some(typed), screen.hold);
            last = render(None);
        }
    }
    let feud = a.iter().skip(1).filter(|(l, _)| l.iter().any(|x| x.contains(" stops "))).count();
    let mut out = String::new();
    writeln!(out, "  each on its own reading: force between the miners in {feud} of {} shifts after the first, and it never", h - 1).unwrap();
    writeln!(out, "    ends while both act: each side's answer is the other's aggression (Lean `own_feud`)").unwrap();
    writeln!(out, "  common ground: no force between the miners and nothing unjust under either reading (`common_never_grows`);").unwrap();
    writeln!(out, "    D isn't surcharged, which R7′ permits and doesn't require, so nothing is lost").unwrap();
    writeln!(out, "  {DIM}every reading and the full counts: ae variation mixed{OFF}").unwrap();
    screen.caught_up(&last);
    let out = screen.finish(cast, &last, &out, end);
    if screen.hold_end(&out) {
        return String::new();
    }
    if screen.plain {
        strip(&out)
    } else {
        out
    }
}
