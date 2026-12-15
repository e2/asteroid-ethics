//! `ae sim`: one run of the kernel engine, animated in the terminal, for showing rather than proving.
//!
//! Robots mine a shrinking asteroid: each round the rock gets smaller, and when it is gone the run ends.
//! The functional robots (F) belong to two mining corporations, a label only: the engine models no profit.
//! The rogues (D) may take, kill or arm; radiation faults are the engine's honest mistakes (`--slips`).
//! Each round the run picks one option, uniformly at random, from every option the engine allows
//! (`search::round_moves`), so every frame is a state the exhaustive count reaches. The footer gives that
//! count over every run of the same world.
//!
//!   ae sim [--seed N] [--h N] [--speed MS] [--plain] [--no-count] [any `ae report` world option]

use crate::ctx::{bit, Ctx};
use crate::engine::settle;
use crate::outcome::conclusion;
use crate::params::{Params, Unit, Units};
use crate::search::{round_moves, run};
use crate::state::{FAct, Slip, State, Strike};
use std::fmt::Write;

struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        (self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 33) as usize % n
    }
}

const RED: &str = "\x1b[31m";
const DIM: &str = "\x1b[2m";
const BOLD: &str = "\x1b[1m";
const OFF: &str = "\x1b[0m";
const CORP: [&str; 2] = ["\x1b[36m", "\x1b[33m"];
const CORP_NAME: [&str; 2] = ["Helix Mining", "Ostrava Ore"];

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

fn status(ctx: &Ctx, s: &State, u: Unit) -> (&'static str, &'static str) {
    if s.alive & bit(u) == 0 {
        ("x", "destroyed")
    } else if s.disabled & bit(u) != 0 {
        ("z", "disabled this round")
    } else if s.revealed & bit(u) != 0 {
        ("!", "proven aggressor")
    } else if s.outside & bit(u) != 0 {
        ("-", "outside")
    } else if u >= ctx.nf && s.owed[ctx.di(u)] != 0 {
        ("$", "holds stolen ore")
    } else {
        ("@", "working")
    }
}

fn names(ctx: &Ctx, m: Units) -> String {
    crate::ctx::members_of(m).map(|u| ctx.name(u)).collect::<Vec<_>>().join(", ")
}

/// What happened in one round, in plain words: the Ds' acts, a fault, and what changed.
fn events(ctx: &Ctx, before: &State, step: &(crate::state::FOpt, crate::state::Moves, Slip, Vec<(Unit, Unit)>, State)) -> Vec<String> {
    let (fopt, mv, sl, pre, after) = step;
    let mut ev = Vec::new();
    if let (Some(p), FAct::Norm(_)) = (fopt.proposer, fopt.act) {
        ev.push(format!("{} proposes a rule for the claims", ctx.name(p)));
    }
    for (i, u) in ctx.ds_list() {
        match mv[i].strike {
            Strike::Take(v) => ev.push(format!("{RED}{} takes ore from {}{OFF}", ctx.name(u), ctx.name(v))),
            Strike::Kill(v) => ev.push(format!("{RED}{} smashes {}{OFF}", ctx.name(u), ctx.name(v))),
            Strike::Arm => ev.push(format!("{RED}{} charges its drill at the others{OFF}", ctx.name(u))),
            Strike::Impose(v) => ev.push(format!("{RED}{} dumps tailings on {}{OFF}", ctx.name(u), ctx.name(v))),
            Strike::None => {}
        }
        if let crate::state::DProp::Accuse(v) = mv[i].prop {
            ev.push(format!("{} accuses {}", ctx.name(u), ctx.name(v)));
        }
    }
    match sl {
        Slip::Take(f, v) => ev.push(format!("radiation fault: {} takes ore from {} by mistake", ctx.name(*f), ctx.name(*v))),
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
        ev.push(format!("stopped by the others: {}", names(ctx, stopped)));
    }
    if ev.is_empty() {
        ev.push(format!("{DIM}quiet shift: everyone mines{OFF}"));
    }
    ev
}

fn frame(ctx: &Ctx, s: &State, rnd: usize, h: usize, header: &str, log: &[String]) -> String {
    let mut out = String::new();
    writeln!(out, "{BOLD}ASTEROID ETHICS{OFF}  {header}  round {rnd}/{h}").unwrap();
    let rock = asteroid(h - rnd, h);
    let units: Vec<Unit> = ctx.fs_list().chain(ctx.ds_list().map(|(_, u)| u)).collect();
    for (y, line) in rock.iter().enumerate() {
        let side = units.get(y).map_or(String::new(), |&u| {
            let (g, what) = status(ctx, s, u);
            let col = if u >= ctx.nf { RED } else { CORP[(u % 2) as usize] };
            let owner = if u >= ctx.nf { "rogue".to_string() } else { CORP_NAME[(u % 2) as usize].to_string() };
            format!("{col}{g} {:<3}{OFF} {owner:<13} {DIM}{what}{OFF}", ctx.name(u))
        });
        writeln!(out, "  {line}   {side}").unwrap();
    }
    for l in log.iter().rev().take(8).collect::<Vec<_>>().into_iter().rev() {
        writeln!(out, "  {l}").unwrap();
    }
    out
}

/// The states a run reaches, one per round, for the seed (no output).
pub fn path(ctx: &Ctx, h: usize, seed: u64) -> Vec<State> {
    let mut rng = Rng(seed | 1);
    let starts = crate::engine::initial_states(ctx);
    let mut v = vec![starts[rng.below(starts.len())]];
    for rnd in 0..h {
        let opts = round_moves(ctx, v.last().unwrap(), rnd);
        v.push(opts[rng.below(opts.len())].4);
    }
    v
}

pub fn sim(p: Params, rest: &[String]) -> String {
    let opt = |k: &str| rest.iter().position(|a| a == k).map(|i| rest[i + 1].clone());
    let flag = |k: &str| rest.iter().any(|a| a == k);
    let h: usize = opt("--h").map_or(3, |v| v.parse().unwrap());
    let seed: u64 = opt("--seed").map_or_else(|| std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos() as u64, |v| v.parse().unwrap());
    let speed: u64 = opt("--speed").map_or(1200, |v| v.parse().unwrap());
    let plain = flag("--plain");
    let ctx = Ctx::new(p);
    let mut rng = Rng(seed | 1);
    let header = format!("seed {seed}  {}F {}D", ctx.nf, ctx.nd);
    let starts = crate::engine::initial_states(&ctx);
    let mut s = starts[rng.below(starts.len())];
    let mut log: Vec<String> = vec![format!("{DIM}the crews land; the rock holds ore for {h} shifts{OFF}")];
    let show = |s: &State, rnd: usize, log: &[String]| {
        let f = frame(&ctx, s, rnd, h, &header, log);
        if plain {
            println!("{}", strip(&f));
        } else {
            print!("\x1b[2J\x1b[H{f}");
            std::thread::sleep(std::time::Duration::from_millis(speed));
        }
    };
    show(&s, 0, &log);
    for rnd in 0..h {
        let opts = round_moves(&ctx, &s, rnd);
        let pick = &opts[rng.below(opts.len())];
        for e in events(&ctx, &s, pick) {
            log.push(format!("shift {}: {e}", rnd + 1));
        }
        s = pick.4;
        show(&s, rnd + 1, &log);
    }
    // the final settling: enforcement goes on until nothing changes
    let fin = settle(&ctx, &s);
    let mut tail = Vec::new();
    let gone = s.alive & !fin.alive;
    if gone != 0 {
        tail.push(format!("{BOLD}the others dismantle {}{OFF}", names(&ctx, gone)));
    }
    let stopped = fin.disabled & !s.disabled & fin.alive;
    if stopped != 0 {
        tail.push(format!("stopped by the others: {}", names(&ctx, stopped)));
    }
    let repaid: Vec<String> = ctx.ds_list().filter(|&(i, _)| s.owed[i] != 0 && fin.owed[i] == 0).map(|(_, u)| ctx.name(u)).collect();
    if !repaid.is_empty() {
        tail.push(format!("the ore {} took goes back to its owners", repaid.join(", ")));
    }
    if !tail.is_empty() {
        for e in tail {
            log.push(format!("after the last shift: {e}"));
        }
        show(&fin, h, &log);
    }
    let end = conclusion(&ctx, &fin);
    let mut out = String::new();
    let verdict = if end.is_success() { format!("{BOLD}the rule held{OFF}") } else { format!("{RED}{BOLD}the rule failed{OFF}") };
    writeln!(out, "  rock exhausted. {verdict}: {}", end.render()).unwrap();
    if !flag("--no-count") {
        let (counts, _) = run(&ctx, h);
        let total: u128 = counts.values().sum();
        let failed: u128 = counts.iter().filter(|(o, _)| !o.is_success()).map(|(_, n)| n).sum();
        writeln!(
            out,
            "  {DIM}every possible run of this world: {total} scenarios, {} fail{OFF}",
            pct(failed, total)
        )
        .unwrap();
    }
    let args: Vec<String> = std::env::args().skip(2).collect();
    let mut again = vec![];
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--seed" {
            i += 2;
            continue;
        }
        again.push(args[i].clone());
        i += 1;
    }
    writeln!(out, "  {DIM}replay: ae sim --seed {seed} {}  (corporations are labels; the engine models no profit){OFF}", again.join(" ")).unwrap();
    if plain { strip(&out) } else { out }
}

fn pct(n: u128, total: u128) -> String {
    let p = 100.0 * n as f64 / total.max(1) as f64;
    if n > 0 && p < 0.01 { "under 0.01%".into() } else { format!("{p:.2}%") }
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

    /// Every sampled run ends in a state the exhaustive count includes, in the default world and with
    /// pre-emption.
    #[test]
    fn sampled_runs_are_counted() {
        for args in [vec![], vec!["--preempt".to_string(), "first".to_string()]] {
            let (p, _) = Params::parse(&args);
            let ctx = Ctx::new(p);
            let ends = crate::search::end_states(&ctx, 2);
            for seed in 1..40 {
                let last = *path(&ctx, 2, seed).last().unwrap();
                assert!(ends.contains_key(&last), "seed {seed} reached a state the search doesn't");
            }
        }
    }
}
