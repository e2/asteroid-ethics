//! Exact counting over all scenarios (dynamic programming over states, in parallel), the
//! unbounded-horizon closure (`reach`), and single traces (`example`).

use crate::ctx::Ctx;
use crate::params::Unit;
use crate::engine::{aftermath, all_choices, enforce_options_at, f_options, initial_states, lot_orders, pre_slip_with, preempt_choices, settle, slip, slips_of, step};
use crate::outcome::{conclusion, Outcome, FAIL_TEXT};
use crate::params::Units;
use crate::state::{DProp, FAct, FOpt, Move, Moves, Slip, State, Strike};
use rayon::prelude::*;
use rustc_hash::{FxHashMap, FxHashSet};

pub type Counts = FxHashMap<State, u128>;

fn merge(mut a: Counts, b: Counts) -> Counts {
    if a.len() < b.len() {
        return merge(b, a);
    }
    for (s, n) in b {
        *a.entry(s).or_insert(0) += n;
    }
    a
}

/// One round for a whole layer, in parallel.
pub fn expand(ctx: &Ctx, layer: &[(State, u128)], rnd: usize) -> Counts {
    layer
        .par_chunks(64)
        .fold(Counts::default, |mut acc, chunk| {
            let mut local = Counts::default();
            for (st, n) in chunk {
                local.clear();
                step(ctx, st, rnd, &mut local);
                for (s2, k) in local.drain() {
                    *acc.entry(s2).or_insert(0) += n * k;
                }
            }
            acc
        })
        .reduce(Counts::default, merge)
}

/// The end states after h rounds, with the number of scenarios leading to each.
pub fn end_states(ctx: &Ctx, h: usize) -> Counts {
    let mut layer: Counts = Counts::default();
    for s in initial_states(ctx) {
        *layer.entry(s).or_insert(0) += 1;
    }
    for rnd in 0..h {
        let v: Vec<(State, u128)> = layer.into_iter().collect();
        layer = expand(ctx, &v, rnd);
    }
    layer
}

/// Scenario counts per outcome after h rounds, and the number of distinct end states.
pub fn run(ctx: &Ctx, h: usize) -> (FxHashMap<Outcome, u128>, usize) {
    let layer = end_states(ctx, h);
    let n = layer.len();
    let v: Vec<(State, u128)> = layer.into_iter().collect();
    let res = v
        .par_chunks(256)
        .fold(FxHashMap::default, |mut m: FxHashMap<Outcome, u128>, chunk| {
            for (s, c) in chunk {
                *m.entry(conclusion(ctx, &settle(ctx, s))).or_insert(0) += c;
            }
            m
        })
        .reduce(FxHashMap::default, |mut a, b| {
            for (o, c) in b {
                *a.entry(o).or_insert(0) += c;
            }
            a
        });
    (res, n)
}

pub fn commas(n: u128) -> String {
    let s = n.to_string();
    let mut out = String::new();
    for (i, ch) in s.chars().enumerate() {
        if i > 0 && (s.len() - i) % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    out
}

pub fn pct(n: u128, tot: u128) -> String {
    format!("{:6.2}", 100.0 * n as f64 / tot as f64)
}

/// Results sorted for reports: successes first, then by count.
pub fn sorted(res: &FxHashMap<Outcome, u128>) -> Vec<(Outcome, u128)> {
    let mut v: Vec<(Outcome, u128)> = res.iter().map(|(o, n)| (*o, *n)).collect();
    v.sort_by(|a, b| (!a.0.is_success(), std::cmp::Reverse(a.1), a.0.render()).cmp(&(!b.0.is_success(), std::cmp::Reverse(b.1), b.0.render())));
    v
}

/// A report: every outcome with its count and share.
pub fn report(ctx: &Ctx, h: usize, label: &str) -> String {
    let (res, nstates) = run(ctx, h);
    let total: u128 = res.values().sum();
    let mut out = format!("\n=== {label} | h={h} | rules on: {} ===\n", ctx.p.rules.label());
    out += &format!("total scenarios: {}   unique conclusions: {}   distinct end states: {}\n", commas(total), res.len(), commas(nstates as u128));
    let width = commas(*res.values().max().unwrap()).len();
    for (o, n) in sorted(&res) {
        out += &format!("  {:>width$}  {}%  {}\n", commas(n), pct(n, total), o.render());
    }
    // the justice reading (src/justice.rs): what became of the aggressions; losses are facts, not injustices
    let share = |r: crate::justice::Remedy| res.iter().filter(|(o, _)| crate::justice::remedy(o) == r).map(|(_, n)| *n).sum::<u128>();
    use crate::justice::Remedy::*;
    out += &format!("  remedy: {}% remedied or none, {}% proven but unremedied, {}% unproven\n", pct(share(Remedied), total), pct(share(Unremedied), total), pct(share(Unproven), total));
    out
}

// ------------------------------------------------------------------ unbounded horizon

/// A state up to its history labels, and the proposer's turn.
pub type Key = (State, u8);

pub struct Reach {
    pub closed: bool,
    pub depth: usize,
    pub seen: FxHashSet<Key>,
    /// failure atom -> first round in which it occurred
    pub fails: Vec<(usize, usize)>,
}

pub fn period(ctx: &Ctx) -> u8 {
    (1..=ctx.nf as u64).fold(1, |a, b| a / gcd(a, b) * b) as u8
}
fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

pub fn key_of(s: &State, r: u8) -> Key {
    (State { flags: 0, lost: 0, ..*s }, r)
}

/// Breadth-first search over states until no new one appears (or maxd rounds).
pub fn reach(ctx: &Ctx, maxd: Option<usize>) -> Reach {
    reach_with(ctx, maxd, true)
}

/// `reach`, with `store_last` false: the states new in round `maxd` are checked for failures but not stored,
/// so a horizon one round further fits in the memory the round before needed. The state count then stops
/// at round `maxd - 1`, and the search is never reported closed.
pub fn reach_with(ctx: &Ctx, maxd: Option<usize>, store_last: bool) -> Reach {
    let per = period(ctx);
    let start: Vec<Key> = initial_states(ctx).into_iter().map(|s| (s, 0)).collect();
    let mut seen: FxHashSet<Key> = start.iter().copied().collect();
    let mut frontier = start;
    let mut depth = 0;
    let mut first: FxHashMap<usize, usize> = FxHashMap::default();
    while !frontier.is_empty() && maxd.is_none_or(|m| depth < m) {
        depth += 1;
        let store = store_last || maxd != Some(depth);
        // new states go straight into sharded sets, so a successor found by many states is stored once
        const SHARDS: usize = 256;
        let shards: Vec<std::sync::Mutex<FxHashSet<Key>>> = (0..SHARDS).map(|_| std::sync::Mutex::new(FxHashSet::default())).collect();
        let fails = frontier
            .par_chunks(64)
            .map(|chunk| {
                let mut fails = 0u16;
                let mut local = Counts::default();
                for (st, r) in chunk {
                    local.clear();
                    step(ctx, st, *r as usize, &mut local);
                    for s2 in local.keys() {
                        fails |= conclusion(ctx, &settle(ctx, s2)).fails;
                        let k = key_of(s2, (r + 1) % per);
                        if store && !seen.contains(&k) {
                            use std::hash::{BuildHasher, Hash, Hasher};
                            let mut h = rustc_hash::FxBuildHasher.build_hasher();
                            k.hash(&mut h);
                            shards[(h.finish() >> 32) as usize % SHARDS].lock().unwrap().insert(k);
                        }
                    }
                }
                fails
            })
            .reduce(|| 0, |a, b| a | b);
        let keys: Vec<Key> = shards.into_iter().flat_map(|m| m.into_inner().unwrap()).collect();
        for i in 0..FAIL_TEXT.len() {
            if fails & (1 << i) != 0 {
                first.entry(i).or_insert(depth);
            }
        }
        frontier = keys.into_iter().filter(|k| seen.insert(*k)).collect();
        if std::env::var_os("AE_PROGRESS").is_some() {
            eprintln!("round {depth}: {} new, {} states, failures so far {}", frontier.len(), seen.len(), first.len());
        }
        if !store {
            let mut fails: Vec<(usize, usize)> = first.into_iter().collect();
            fails.sort_by_key(|&(a, d)| (d, a));
            return Reach { closed: false, depth, seen, fails };
        }
    }
    let mut fails: Vec<(usize, usize)> = first.into_iter().collect();
    fails.sort_by_key(|&(a, d)| (d, a));
    Reach { closed: frontier.is_empty(), depth, seen, fails }
}

/// How many distinct values each field of the state takes over the states a search found (`ae reach --fields`):
/// the fields with many values are what an invariant for every horizon has to bound (open question 014).
pub fn field_profile(r: &Reach) -> String {
    use std::hash::{BuildHasher, Hash, Hasher};
    fn h<T: Hash>(t: &T) -> u64 {
        let mut s = rustc_hash::FxBuildHasher.build_hasher();
        t.hash(&mut s);
        s.finish()
    }
    macro_rules! fields {
        ($($f:ident),*) => {{
            let mut v: Vec<(&str, usize)> = vec![$((stringify!($f), r.seen.iter().map(|(s, _)| h(&s.$f)).collect::<FxHashSet<u64>>().len())),*];
            v.sort_by_key(|&(_, n)| std::cmp::Reverse(n));
            v
        }};
    }
    let v = fields!(norms, tags, apart, alive, revealed, outside, shunned, bad, wrong, victim, disabled, drone, unbuilt, age, moved, debtor, creditor, known, owed, hacked, pledge, slips, f_owes, armed, absent, burdened, applicants, disarmed);
    let mut out = format!("distinct values per field over {} states:\n", commas(r.seen.len() as u128));
    for (f, n) in v.into_iter().filter(|&(_, n)| n > 1) {
        out += &format!("  {f:<12} {}\n", commas(n as u128));
    }
    out
}

/// Whether a summary of the norm set is a bisimulation on the states a search found (`ae reach --summary
/// NAME`): states with the same summary (and turn) must have the same set of (summary of successor, failures).
/// `live` keeps the norms between live units, `noclass` erases a norm's class, `bound` its holder. Returns
/// (states, classes, classes whose states don't all behave alike).
pub fn summary_check(ctx: &Ctx, r: &Reach, which: &str) -> (usize, usize, usize) {
    use std::hash::{BuildHasher, Hash, Hasher};
    let alpha = |s: &State| -> State {
        let mut t = *s;
        let live = s.alive & !s.outside;
        t.norms = ctx.norms(s.norms).filter(|n| which != "live" || (live >> n.holder & 1 == 1 && live >> n.bound & 1 == 1)).fold(0, |m, n| {
            m | ctx.mask(match which {
                "noclass" => crate::ctx::Norm { class: 0, ..n },
                "bound" => crate::ctx::Norm { holder: 0, ..n },
                "live" => n,
                _ => panic!("--summary live|noclass|bound"),
            })
        });
        t
    };
    let h = |f: &dyn Fn(&mut rustc_hash::FxHasher)| {
        let mut s = rustc_hash::FxBuildHasher.build_hasher();
        f(&mut s);
        s.finish()
    };
    let per = period(ctx);
    let states: Vec<Key> = r.seen.iter().copied().collect();
    let sig: Vec<(u64, u64)> = states
        .par_iter()
        .map(|&(st, rd)| {
            let mut c = Counts::default();
            step(ctx, &st, rd as usize, &mut c);
            let mut v: Vec<u64> = c
                .keys()
                .map(|s2| {
                    let a = alpha(&key_of(s2, (rd + 1) % per).0);
                    let f = conclusion(ctx, &settle(ctx, s2)).fails;
                    h(&|hs| {
                        a.hash(hs);
                        f.hash(hs);
                    })
                })
                .collect();
            v.sort_unstable();
            v.dedup();
            let k = alpha(&st);
            (h(&|hs| {
                k.hash(hs);
                rd.hash(hs);
            }), h(&|hs| v.hash(hs)))
        })
        .collect();
    let mut groups: FxHashMap<u64, FxHashSet<u64>> = FxHashMap::default();
    for (k, v) in sig {
        groups.entry(k).or_default().insert(v);
    }
    let bad = groups.values().filter(|v| v.len() > 1).count();
    (states.len(), groups.len(), bad)
}

pub fn show_reach(label: &str, r: &Reach) -> String {
    let how = if r.closed { format!("CLOSED: no new state at round {}", r.depth) } else { format!("stopped at h={}, not closed", r.depth) };
    let f: Vec<String> = r.fails.iter().map(|&(a, d)| format!("{} [h={}]", FAIL_TEXT[a], d)).collect();
    format!("{label}\n    {how}; {} states\n    failures: {}\n", commas(r.seen.len() as u128), if f.is_empty() { "none".into() } else { f.join(", ") })
}

// ------------------------------------------------------------------ traces

pub struct TraceStep {
    pub round: usize,
    pub fopt: FOpt,
    pub mv: Moves,
    pub slip: Slip,
    /// pre-emptive strikes (striker, target), `--preempt` in the first round
    pub pre: Vec<(Unit, Unit)>,
    pub state: State,
}

/// One round's outcomes: (F option, Ds' moves, mistake, pre-emptive strikes, the state it leads to).
pub type RoundMove = (FOpt, Moves, Slip, Vec<(Unit, Unit)>, State);

/// Every (F option, Ds' moves, lot, mistake) of one round with the state it leads to.
pub fn round_moves(ctx: &Ctx, st: &State, rnd: usize) -> Vec<RoundMove> {
    round_moves_with(ctx, st, rnd, &|s| enforce_options_at(ctx, s, rnd), &|s| f_options(ctx, s, rnd))
}

/// `round_moves` with the enforcement options and the proposer's options given (single deviations).
pub fn round_moves_with(ctx: &Ctx, st: &State, rnd: usize, enforce: &dyn Fn(&State) -> Vec<State>, fopts: &dyn Fn(&State) -> Vec<FOpt>) -> Vec<RoundMove> {
    let mut out = Vec::new();
    let nd = ctx.na as usize;
    for st in &crate::engine::drone_options(ctx, st) {
        for st2 in enforce(st) {
            let strip = ctx.agents & !st2.alive;
            for fopt in fopts(&st2) {
                let choices = all_choices(ctx, st, &st2, fopt.proposer);
                let mut all: Vec<Moves> = vec![[Move::NONE; crate::params::MAX_D]];
                for (i, (rs, ps, ks)) in choices.iter().enumerate() {
                    let mut next = Vec::new();
                    for m in &all {
                        for &(resp, _) in rs {
                            for &(prop, _) in ps {
                                for &strike in ks {
                                    let mut m2 = *m;
                                    m2[i] = Move { resp, prop, strike };
                                    next.push(m2);
                                }
                            }
                        }
                    }
                    all = next;
                }
                for mv in all {
                    let props: Vec<DProp> = mv[..nd].iter().map(|m| m.prop).collect();
                    for first in lot_orders(fopt.act, &props) {
                        let picks: Vec<(Option<usize>, Vec<(Unit, Unit)>)> = if ctx.p.preempt.in_round(rnd) {
                            let mid = crate::engine::to_strikes(ctx, &st2, fopt, mv, first);
                            preempt_choices(ctx, mid).into_iter().enumerate().map(|(k, (w, _))| (Some(k), w)).collect()
                        } else {
                            vec![(None, vec![])]
                        };
                        for (k, w) in picks {
                            let pre = pre_slip_with(ctx, &st2, fopt, mv, first, k);
                            for sl in slips_of(ctx, &pre.s) {
                                let mut s = aftermath(ctx, slip(ctx, pre, sl));
                                s.alive &= !strip;
                                out.push((fopt, mv, sl, w.clone(), s));
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

fn order_key(s: &State) -> (u128, u64, u64, [u8; 39]) {
    (
        s.norms,
        s.tags,
        s.apart,
        [
            s.alive, s.revealed, s.outside, s.shunned[0], s.shunned[1], s.lost, s.wrong[0], s.wrong[1], s.known[0], s.known[1], s.owed[0],
            s.owed[1], s.pledge[0], s.pledge[1], s.bad, s.slips, s.f_owes, s.armed, s.absent, s.applicants, s.disabled, s.victim[0], s.victim[1], (s.flags >> 16) as u8, (s.flags >> 8) as u8, s.flags as u8, s.drone, s.unbuilt, s.age[0], s.age[1], s.moved, s.debtor[0], s.debtor[1], s.creditor[0], s.creditor[1], s.hacked[0], s.hacked[1], s.burdened, s.disarmed,
        ],
    )
}

/// One trace whose conclusion contains `want`: search the states round by round keeping one parent
/// of each, then recover the moves along the path.
pub fn example(ctx: &Ctx, h: usize, want: &str) -> Option<Vec<TraceStep>> {
    let mut layers: Vec<FxHashMap<State, Option<State>>> = vec![initial_states(ctx).into_iter().map(|s| (s, None)).collect()];
    for rnd in 0..h {
        // keep the smallest parent (by Debug text order is too slow; by hash-independent Ord on the
        // tuple of fields) so the trace does not depend on thread timing
        let parents: Vec<State> = layers[rnd].keys().copied().collect();
        let nxt = parents
            .par_chunks(64)
            .fold(FxHashMap::default, |mut acc: FxHashMap<State, Option<State>>, chunk| {
                let mut local = Counts::default();
                for st in chunk {
                    local.clear();
                    step(ctx, st, rnd, &mut local);
                    for s2 in local.keys() {
                        let e = acc.entry(*s2).or_insert(Some(*st));
                        if order_key(st) < order_key(&e.unwrap()) {
                            *e = Some(*st);
                        }
                    }
                }
                acc
            })
            .reduce(FxHashMap::default, |mut a, b| {
                for (k, v) in b {
                    let e = a.entry(k).or_insert(v);
                    if order_key(&v.unwrap()) < order_key(&e.unwrap()) {
                        *e = v;
                    }
                }
                a
            });
        layers.push(nxt);
    }
    let mut ends: Vec<&State> = layers[h].par_iter().map(|(s, _)| s).filter(|s| conclusion(ctx, &settle(ctx, s)).render().contains(want)).collect();
    ends.sort_by_key(|s| order_key(s));
    let end = *ends.first()?;
    let mut path = vec![*end];
    for rnd in (1..=h).rev() {
        path.push(layers[rnd][path.last().unwrap()].unwrap());
    }
    path.reverse();
    let mut trace = Vec::new();
    for rnd in 0..h {
        let (fopt, mv, slip, pre, s) = round_moves(ctx, &path[rnd], rnd).into_iter().find(|x| x.4 == path[rnd + 1])?;
        trace.push(TraceStep { round: rnd + 1, fopt, mv, slip, pre, state: s });
    }
    Some(trace)
}

pub fn show_example(ctx: &Ctx, h: usize, want: &str) -> String {
    let Some(tr) = example(ctx, h, want) else {
        return format!("\nno trace containing '{want}' at h={h}\n");
    };
    let names = |m: Units| -> String {
        let v: Vec<String> = crate::ctx::members_of(m).map(|u| ctx.name(u)).collect();
        format!("[{}]", v.join(", "))
    };
    let mut out = format!("\nexample trace ending in '{want}':\n");
    for t in &tr {
        let p = t.fopt.proposer.map(|u| ctx.name(u)).unwrap_or("nobody".into());
        let fdesc = match t.fopt.act {
            FAct::Nothing => format!("{p} proposes no norm"),
            FAct::Norm(n) => format!("{p} proposes {}", crate::state::describe_norm(ctx, n)),
            FAct::Waive(n) => format!("{p} waives {}", crate::state::describe_norm(ctx, n)),
            FAct::Cut(u) => format!("{p} cuts its ties with {}", ctx.name(u)),
            FAct::Admit(u) => format!("{p} admits {}", ctx.name(u)),
        };
        let parts: Vec<String> = (0..ctx.na as usize)
            .map(|i| {
                let m = t.mv[i];
                let prop = match m.prop {
                    DProp::None => "no proposal".to_string(),
                    DProp::Norm(n) => format!("proposes {}", crate::state::describe_norm(ctx, n)),
                    DProp::Waive(n) => format!("waives {}", crate::state::describe_norm(ctx, n)),
                    DProp::Cut(u) => format!("cuts its ties with {}", ctx.name(u)),
                    DProp::Accuse(u) => format!("accuses {}", ctx.name(u)),
                    DProp::Grammar(v, tag) => format!("proposes a {v:?} item{}", tag.map_or(String::new(), |t| format!(" ({t:?})"))),
                    DProp::Disguised(t) => format!("proposes a Forbidden item ({t:?}) disguised as Neutral"),
                };
                let strike = match m.strike {
                    Strike::None => "no strike".to_string(),
                    Strike::Kill(u) => format!("kills {}", ctx.name(u)),
                    Strike::Miss(u) => format!("strikes at {} and fails", ctx.name(u)),
                    Strike::Take(u) => format!("takes from {}", ctx.name(u)),
                    Strike::Arm => "prepares a kill".to_string(),
                    Strike::Impose(u) => format!("imposes a burden on {}", ctx.name(u)),
                };
                format!("{} answers {:?}, {prop}, {strike}", ctx.name(ctx.d_unit(i)), m.resp)
            })
            .collect();
        let ddesc = parts.join("; ");
        let s = &t.state;
        let sdesc = match t.slip {
            Slip::None => String::new(),
            Slip::Take(f, u) => format!("; by mistake {} takes from {}", ctx.name(f), ctx.name(u)),
            Slip::Breach(f, n) => format!("; by mistake {} breaks {}", ctx.name(f), crate::state::describe_norm(ctx, n)),
            Slip::Arm(f) => format!("; {} does something that looks like preparing a kill", ctx.name(f)),
        };
        let pdesc: String = t.pre.iter().map(|&(f, v)| format!("; {} strikes {} pre-emptively", ctx.name(f), ctx.name(v))).collect();
        out += &format!("  round {}: {fdesc}; {ddesc}{sdesc}{pdesc}\n", t.round);
        let norms: Vec<String> = ctx.norms(s.norms).map(|n| crate::state::describe_norm(ctx, n)).collect();
        out += &format!(
            "     -> alive {}, revealed {}, outside {}, shunned by {}, norms [{}]\n",
            names(s.alive),
            names(s.revealed),
            names(s.outside),
            names(s.shunned.iter().fold(0, |a, b| a | b)),
            norms.join("; ")
        );
    }
    out += &format!("  settle -> {}\n", conclusion(ctx, &settle(ctx, &tr.last().unwrap().state)).render());
    out
}
