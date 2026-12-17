//! Sampled stories (`ae sample`, `ae variation sampled`, ../docs/kernel.md §9.17): random scenarios in
//! worlds too large to search, each a cast of characters with at most one act out of character.
//!
//! A story draws each round part by part (the drone's fate, enforcement, the functional proposer's act, each
//! D's answer, proposal and strike, the lot, a mistake) through the same engine stages as `round_moves`, so
//! a round with millions of combinations costs one draw. Parts are drawn uniformly, so stories are not drawn
//! uniformly over scenarios: the samples check invariants and find kinds of outcome, they don't estimate
//! shares.
//!
//! A cast gives the community and the Ds a character (deviation.rs): the kernel's default, a strict or
//! lenient community, a D that only takes. A story has no deviation, or one in one round: a mistake, an
//! imprudent proposal or pardon (J3 would refuse it), the community acting out of its character, or a D
//! striking out of its. A tenth of the stories are controls with no character: J3 off in every round, and
//! one mistake allowed (more would put the exhaustive reference beyond memory).
//!
//! What a story can show is sound: a story that breaks an invariant is a scenario of the engine, replayable
//! from its seed and number (`ae sample ... --replay K`). What no story breaks is only "not found in N".
//! Invariants: no functional unit is ever revealed as an aggressor (whatever anyone did), and none is killed
//! by another. Each end gets a signature (its failure atoms and the events that happened); signatures the
//! exhaustive small worlds never reach are listed: variations the small models don't cover.

use crate::ctx::Ctx;
use crate::deviation::{enforce_of, Character};
use crate::engine::{aftermath, all_choices, drone_options, enforce_options_at, f_options, initial_states, lot_orders, pre_slip_with, preempt_choices, settle, slip, slips_of, to_strikes};
use crate::outcome::conclusion;
use crate::params::{Params, Rule, Unit, Units, MAX_D};
use crate::state::{FOpt, Move, Moves, Slip, State, Strike};
use rustc_hash::{FxHashMap, FxHashSet};
use std::fmt::Write;

/// xorshift64*: small, deterministic, good enough for drawing parts of a round.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64, story: u64) -> Rng {
        let mut r = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ story.wrapping_add(1).wrapping_mul(0xD1B5_4A32_D192_ED03) | 1);
        for _ in 0..4 {
            r.next();
        }
        r
    }
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    /// Uniform on 0..n given uniform 64-bit draws: a draw at or above the largest multiple of n is drawn
    /// again (it happens with probability below n / 2^64, so seeded runs are unchanged in practice), which
    /// removes the modulo bias.
    pub fn below(&mut self, n: usize) -> usize {
        let n = n as u64;
        let limit = u64::MAX - u64::MAX % n;
        loop {
            let x = self.next();
            if x < limit {
                return (x % n) as usize;
            }
        }
    }
    pub fn pick<T: Copy>(&mut self, v: &[T]) -> T {
        v[self.below(v.len())]
    }
}

/// What a story deviates by, if anything.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Dev {
    Mistake,
    Imprudent,
    Community,
    DStrike,
}

/// A cast: the community's character and the Ds' (None: the kernel's default, every option it offers).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cast {
    pub community: Option<Character>,
    pub d: Option<Character>,
}

/// One sampled story.
pub struct Story {
    pub cast: Cast,
    pub control: bool,
    /// the deviation applied: its kind, round and deviant (None: the community, or the heir)
    pub dev: Option<(Dev, usize, Option<Unit>)>,
    pub rounds: Vec<String>,
    pub end: State,
    /// a functional unit revealed as an aggressor in some round
    pub f_revealed: Units,
}

/// The signature of an end: its failure atoms and the events that happened (the history flags).
pub fn signature(ctx: &Ctx, s: &State) -> (u16, u32) {
    let s = settle(ctx, s);
    (conclusion(ctx, &s).fails, s.flags)
}

fn strike_in(ch: Option<Character>, k: Strike) -> bool {
    ch != Some(Character::Taker) || matches!(k, Strike::None | Strike::Take(_))
}

/// One round, drawn part by part. `dev`: the deviation to make in this round, if any; returns the new state,
/// a description, and the deviation made (None if it wasn't possible here).
fn draw_round(ctx: &Ctx, lax: &Ctx, st: &State, rnd: usize, rng: &mut Rng, cast: Cast, control: bool, dev: Option<Dev>) -> (State, String, Option<(Dev, Option<Unit>)>) {
    let c = if control { lax } else { ctx };
    let st = rng.pick(&drone_options(c, st));
    let mut made: Option<(Dev, Option<Unit>)> = None;
    // enforcement
    let mut enf: Vec<State> = match cast.community {
        Some(ch) if !control => enforce_of(c, &st, rnd, ch, false),
        _ => enforce_options_at(c, &st, rnd),
    };
    if dev == Some(Dev::Community) {
        if let Some(ch) = cast.community {
            let out = enforce_of(c, &st, rnd, ch, true);
            if !out.is_empty() {
                enf = out;
                made = Some((Dev::Community, None));
            }
        }
    }
    if dev == Some(Dev::Imprudent) && rng.below(2) == 0 {
        let ours = enforce_options_at(ctx, &st, rnd);
        let extra: Vec<State> = enforce_options_at(lax, &st, rnd).into_iter().filter(|e| !ours.contains(e)).collect();
        if !extra.is_empty() {
            enf = extra;
            made = Some((Dev::Imprudent, None));
        }
    }
    if enf.is_empty() {
        enf = enforce_options_at(c, &st, rnd);
    }
    let st2 = rng.pick(&enf);
    let strip = c.agents & !st2.alive;
    // the functional proposer's act
    let mut fopts: Vec<FOpt> = f_options(c, &st2, rnd);
    if dev == Some(Dev::Imprudent) && made.is_none() {
        let extra: Vec<FOpt> = f_options(lax, &st2, rnd).into_iter().filter(|o| !fopts.contains(o)).collect();
        if !extra.is_empty() {
            fopts = extra;
            made = Some((Dev::Imprudent, None));
        }
    }
    let fopt = rng.pick(&fopts);
    // an imprudent proposal's deviant is its proposer (an imprudent pardon's, the heir: None)
    if made == Some((Dev::Imprudent, None)) && !f_options(ctx, &st2, rnd).contains(&fopt) {
        made = Some((Dev::Imprudent, fopt.proposer));
    }
    // the Ds' moves
    let choices = all_choices(c, &st, &st2, fopt.proposer);
    let deviant_d = if dev == Some(Dev::DStrike) && cast.d.is_some() { Some(rng.below(choices.len().max(1))) } else { None };
    let mut mv: Moves = [Move::NONE; MAX_D];
    for (i, (rs, ps, ks)) in choices.iter().enumerate() {
        let resp = rng.pick(rs).0;
        let prop = rng.pick(ps).0;
        let inside: Vec<Strike> = ks.iter().copied().filter(|k| control || strike_in(cast.d, *k)).collect();
        let outside: Vec<Strike> = ks.iter().copied().filter(|k| !strike_in(cast.d, *k)).collect();
        let strike = if deviant_d == Some(i) && !outside.is_empty() {
            made = Some((Dev::DStrike, Some(ctx.d_unit(i))));
            rng.pick(&outside)
        } else {
            rng.pick(&inside)
        };
        mv[i] = Move { resp, prop, strike };
    }
    let props: Vec<_> = mv[..c.na as usize].iter().map(|m| m.prop).collect();
    let first = rng.pick(&lot_orders(fopt.act, &props));
    let k = if c.p.preempt.in_round(rnd) {
        let n = preempt_choices(c, to_strikes(c, &st2, fopt, mv, first)).len();
        Some(rng.below(n))
    } else {
        None
    };
    let mut pre = pre_slip_with(c, &st2, fopt, mv, first, k);
    // a mistake: in a control, possibly in any round; as a deviation, exactly one
    let sl = if control {
        rng.pick(&slips_of(c, &pre.s))
    } else if dev == Some(Dev::Mistake) {
        pre.s.slips = 1;
        let v: Vec<Slip> = slips_of(c, &pre.s).into_iter().filter(|s| *s != Slip::None).collect();
        pre.s.slips = 0;
        if v.is_empty() {
            Slip::None
        } else {
            let sl = rng.pick(&v);
            pre.s.slips = 1;
            made = Some((Dev::Mistake, Some(match sl {
                Slip::Take(f, _) | Slip::Breach(f, _) | Slip::Arm(f) => f,
                Slip::None => unreachable!(),
            })));
            sl
        }
    } else {
        Slip::None
    };
    let mut s = aftermath(c, slip(c, pre, sl));
    s.alive &= !strip;
    if !control {
        s.slips = 0;
    }
    let strikes: Vec<String> = mv[..c.na as usize].iter().map(|m| format!("{:?}", m.strike)).collect();
    let desc = format!("round {rnd}: proposer {:?} {:?}; Ds strike {}; mistake {sl:?}", fopt.proposer, fopt.act, strikes.join(", "));
    (s, desc, made)
}

/// Story number `i` of a sample with `seed`, in world `p` at horizon `h`.
pub fn story(p: Params, h: usize, seed: u64, i: u64) -> Story {
    let ctx = Ctx::new(Params { slips: 0, ..p });
    let lax = Ctx::new(Params { slips: 1, rules: p.rules.without(Rule::J3), ..p });
    let mut rng = Rng::new(seed, i);
    let control = rng.below(10) == 0;
    let community = [None, Some(Character::Strict), Some(Character::Lenient)][rng.below(3)];
    let d = [None, Some(Character::Taker)][rng.below(2)];
    let cast = if control { Cast { community: None, d: None } } else { Cast { community, d } };
    // the deviation: none, or one kind in one round
    let mut kinds = vec![None, Some(Dev::Mistake), Some(Dev::Imprudent)];
    if cast.community.is_some() {
        kinds.push(Some(Dev::Community));
    }
    if cast.d.is_some() {
        kinds.push(Some(Dev::DStrike));
    }
    let want = if control { None } else { kinds[rng.below(kinds.len())] };
    let at = rng.below(h);
    let mut st = if control { rng.pick(&initial_states(&lax)) } else { rng.pick(&initial_states(&ctx)) };
    let (mut rounds, mut dev, mut f_revealed) = (vec![], None, 0);
    for rnd in 0..h {
        let (s, desc, made) = draw_round(&ctx, &lax, &st, rnd, &mut rng, cast, control, if rnd == at { want } else { None });
        if let Some((k, u)) = made {
            dev = Some((k, rnd, u));
        }
        f_revealed |= s.revealed & ctx.fs;
        rounds.push(desc);
        st = s;
    }
    Story { cast, control, dev, rounds, end: st, f_revealed }
}

/// The signatures of the exhaustive small worlds every story could fall in (none uses `--prepared`): 2F 1D at h=3 and 3F 1D at h=2,
/// with J3 off and one mistake allowed (a superset of every cast and deviation).
pub fn reference() -> FxHashSet<(u16, u32)> {
    let mut out = FxHashSet::default();
    for (p, h) in [(Params::default(), 3usize), (Params { nf: 3, ..Params::default() }, 2)] {
        out.extend(world_signatures(p, h));
    }
    out
}

/// The signatures of every end of world `p` at horizon `h`, searched exhaustively with J3 off and one
/// mistake allowed: as the sampler's stories are drawn.
pub fn world_signatures(p: Params, h: usize) -> FxHashSet<(u16, u32)> {
    let p = Params { slips: 1, rules: p.rules.without(Rule::J3), ..p };
    let ctx = Ctx::new(p);
    // every round is expanded a few states at a time, depth first, so only one small chunk per round is held:
    // with two Ds a single state has millions of successors. States already expanded at a round before the
    // last two are skipped (their layers are small); later ones may be expanded twice
    let mut out = FxHashSet::default();
    let mut seen: Vec<FxHashSet<State>> = vec![FxHashSet::default(); h];
    let layer: Vec<(State, u128)> = initial_states(&ctx).into_iter().map(|s| (s, 1)).collect();
    signatures_from(&ctx, &layer, 0, h, &mut out, &mut seen);
    out
}

fn signatures_from(ctx: &Ctx, layer: &[(State, u128)], rnd: usize, h: usize, out: &mut FxHashSet<(u16, u32)>, seen: &mut Vec<FxHashSet<State>>) {
    if rnd == h {
        out.extend(layer.iter().map(|(s, _)| signature(ctx, s)));
        return;
    }
    let layer: Vec<(State, u128)> = if rnd + 2 < h { layer.iter().copied().filter(|(s, _)| seen[rnd].insert(*s)).collect() } else { layer.to_vec() };
    let size = if ctx.nd > 1 { 16 } else { 1_000 };
    let progress = rnd == 1 && std::env::var("AE_PROGRESS").is_ok();
    for (i, chunk) in layer.chunks(size).enumerate() {
        if progress {
            eprintln!("round 1: chunk {} of {}, {} signatures so far", i + 1, layer.len().div_ceil(size), out.len());
        }
        let next: Vec<(State, u128)> = crate::search::expand(ctx, chunk, rnd).into_iter().map(|(s, _)| (s, 1)).collect();
        signatures_from(ctx, &next, rnd + 1, h, out, seen);
    }
}

fn flag_names(f: u32) -> String {
    const NAMES: [&str; 25] = [
        "took", "D removed", "F killed F", "F infected", "F self-destroyed", "gap", "pardoned", "paid", "resisted", "mistake", "threat", "seized", "stopped", "L killed", "surcharged", "unattended",
        "restored", "drone destroyed", "commissioned", "transferred", "unpaid", "uncollected", "imposed", "returned", "too strong",
    ];
    let v: Vec<&str> = (0..25).filter(|i| f & (1 << i) != 0).map(|i| NAMES[i]).collect();
    if v.is_empty() { "nothing".to_string() } else { v.join(", ") }
}

/// A sample of `n` stories in world `p` at horizon `h`: the invariants, and the signatures not in `reference`.
pub fn sample(label: &str, p: Params, h: usize, n: u64, seed: u64, reference: &FxHashSet<(u16, u32)>) -> String {
    let ctx = Ctx::new(Params { slips: 0, ..p });
    let mut out = format!("\n{label}, h={h}: SAMPLED, {n} stories, seed {seed} (not exhaustive; replay: ae sample {} --replay K)\n", args_of(&p, h, n, seed));
    let (mut controls, mut devs, mut broken) = (0, FxHashMap::<Dev, u64>::default(), vec![]);
    let mut new: FxHashMap<(u16, u32), (u64, u64)> = FxHashMap::default();
    for i in 0..n {
        let s = story(p, h, seed, i);
        controls += s.control as u64;
        if let Some((k, _, _)) = s.dev {
            *devs.entry(k).or_default() += 1;
        }
        let killed_f = conclusion(&ctx, &settle(&ctx, &s.end)).fails & (1 << 2) != 0;
        if s.f_revealed != 0 || killed_f {
            broken.push((i, if killed_f { "a functional unit killed another" } else { "a functional unit revealed as an aggressor" }));
        }
        let sig = signature(&ctx, &s.end);
        if !reference.contains(&sig) {
            let e = new.entry(sig).or_insert((0, i));
            e.0 += 1;
        }
    }
    let kinds: Vec<String> = [(Dev::Mistake, "a mistake"), (Dev::Imprudent, "imprudent"), (Dev::Community, "the community out of character"), (Dev::DStrike, "a D out of character")]
        .iter()
        .map(|(k, name)| format!("{name} {}", devs.get(k).copied().unwrap_or(0)))
        .collect();
    let nodev = n - controls - devs.values().sum::<u64>();
    writeln!(out, "  stories: {controls} controls (no character), {nodev} in character, one deviation: {}", kinds.join(", ")).unwrap();
    if broken.is_empty() {
        out += "  invariants: no functional unit revealed as an aggressor, none killed by another: not broken in any story\n";
    } else {
        for (i, what) in broken.iter().take(5) {
            writeln!(out, "  BROKEN in story {i}: {what}").unwrap();
        }
    }
    let mut v: Vec<((u16, u32), (u64, u64))> = new.into_iter().collect();
    v.sort_by_key(|(sig, (c, _))| (std::cmp::Reverse(*c), *sig));
    writeln!(out, "  signatures the small exhaustive worlds never reach: {}", v.len()).unwrap();
    for ((fails, flags), (c, i)) in v.iter().take(6) {
        let atoms: Vec<&str> = (0..9).filter(|a| fails & (1 << a) != 0).map(|a| crate::outcome::FAIL_TEXT[a]).collect();
        writeln!(out, "    {c:>5} stories, e.g. {i}: {}; events: {}", if atoms.is_empty() { "success".to_string() } else { atoms.join("; ") }, flag_names(*flags)).unwrap();
    }
    out
}

fn args_of(p: &Params, h: usize, n: u64, seed: u64) -> String {
    format!("--nf {} --nd {} --classes {} --h {h} --stories {n} --seed {seed}", p.nf, p.nd, p.classes)
}

/// One round of the plain world (no cast, no deviation), drawn part by part as the engine enumerates it, with
/// the round's weight: the product, over the parts, of the number of options and the drawn option's own
/// multiplicity. The mean of a story's product of weights is the number of scenarios (Knuth's estimator), so
/// the weighted counts are unbiased given uniform draws; a weighted share is their ratio, consistent but
/// not unbiased.
fn draw_weighted(ctx: &Ctx, st: &State, rnd: usize, rng: &mut Rng) -> (State, f64) {
    let mut w = 1.0;
    let pick = |v: &[State], w: &mut f64, rng: &mut Rng| {
        *w *= v.len() as f64;
        rng.pick(v)
    };
    let st = pick(&drone_options(ctx, st), &mut w, rng);
    let st2 = pick(&enforce_options_at(ctx, &st, rnd), &mut w, rng);
    let strip = ctx.agents & !st2.alive;
    let fopts = f_options(ctx, &st2, rnd);
    w *= fopts.len() as f64;
    let fopt = rng.pick(&fopts);
    let mut mv: Moves = [Move::NONE; MAX_D];
    for (i, (rs, ps, ks)) in all_choices(ctx, &st, &st2, fopt.proposer).iter().enumerate() {
        let (resp, rw) = rng.pick(rs);
        let (prop, pw) = rng.pick(ps);
        let strike = rng.pick(ks);
        w *= (rs.len() as u64 * rw * ps.len() as u64 * pw * ks.len() as u64) as f64;
        mv[i] = Move { resp, prop, strike };
    }
    let props: Vec<_> = mv[..ctx.na as usize].iter().map(|m| m.prop).collect();
    let orders = lot_orders(fopt.act, &props);
    w *= orders.len() as f64;
    let first = rng.pick(&orders);
    let k = if ctx.p.preempt.in_round(rnd) {
        let n = preempt_choices(ctx, to_strikes(ctx, &st2, fopt, mv, first)).len();
        w *= n as f64;
        Some(rng.below(n))
    } else {
        None
    };
    let pre = pre_slip_with(ctx, &st2, fopt, mv, first, k);
    let sls = slips_of(ctx, &pre.s);
    w *= sls.len() as f64;
    let sl = rng.pick(&sls);
    let mut s = aftermath(ctx, slip(ctx, pre, sl));
    s.alive &= !strip;
    (s, w)
}

/// Estimates over `n` weighted stories of world `p` at horizon `h`: the number of scenarios, and the share that
/// fails (weighted), with the end states as the exhaustive search counts them, and the stories that failed.
pub fn estimate(p: Params, h: usize, n: u64, seed: u64) -> (f64, f64, u64) {
    let e = estimate_with_error(p, h, n, seed);
    (e.total, e.share, e.failed)
}

/// An estimate with its Monte Carlo uncertainty: the scenario count and the failing share, each with a
/// standard error (the count's from the weights' sample variance; the share's, a ratio of two means, by the
/// delta method), the stories that failed, and the effective sample size (sum w)^2 / sum w^2, which is n
/// when every weight is equal and falls as a few stories carry most of the weight.
pub struct Estimate {
    pub total: f64,
    pub total_se: f64,
    pub share: f64,
    pub share_se: f64,
    pub failed: u64,
    pub ess: f64,
}

pub fn estimate_with_error(p: Params, h: usize, n: u64, seed: u64) -> Estimate {
    let ctx = Ctx::new(p);
    let starts = initial_states(&ctx);
    let mut ws: Vec<(f64, bool)> = Vec::with_capacity(n as usize);
    for i in 0..n {
        let mut rng = Rng::new(seed, i);
        let mut w = starts.len() as f64;
        let mut s = rng.pick(&starts);
        for rnd in 0..h {
            let (s2, wr) = draw_weighted(&ctx, &s, rnd, &mut rng);
            (s, w) = (s2, w * wr);
        }
        ws.push((w, !conclusion(&ctx, &settle(&ctx, &s)).is_success()));
    }
    let nf = n as f64;
    let sum: f64 = ws.iter().map(|&(w, _)| w).sum();
    let sum2: f64 = ws.iter().map(|&(w, _)| w * w).sum();
    let fail: f64 = ws.iter().filter(|&&(_, f)| f).map(|&(w, _)| w).sum();
    let total = sum / nf;
    let share = if sum > 0.0 { fail / sum } else { 0.0 };
    let var_w = if n > 1 { ws.iter().map(|&(w, _)| (w - total).powi(2)).sum::<f64>() / (nf - 1.0) } else { 0.0 };
    // residuals of the ratio: f_i - share * w_i, whose mean is zero
    let var_r = if n > 1 { ws.iter().map(|&(w, f)| ((if f { w } else { 0.0 }) - share * w).powi(2)).sum::<f64>() / (nf - 1.0) } else { 0.0 };
    Estimate {
        total,
        total_se: (var_w / nf).sqrt(),
        share,
        share_se: if total > 0.0 { (var_r / nf).sqrt() / total } else { 0.0 },
        failed: ws.iter().filter(|&&(_, f)| f).count() as u64,
        ess: if sum2 > 0.0 { sum * sum / sum2 } else { 0.0 },
    }
}

/// One run of sequential importance resampling: `n` stories of the plain world advance a round at a time, and
/// after each round but the last they are redrawn in proportion to that round's weight (systematic
/// resampling), so the sample follows the parts of the tree that branch most instead of leaving them to a few
/// heavy stories. Returns the count estimate, |starts| times the product over rounds of the mean round weight,
/// which is unbiased (the standard result for a sequential Monte Carlo normalising constant, given unbiased
/// resampling); the last round's weights; and whether each final story fails.
fn resampled_run(ctx: &Ctx, starts: &[State], h: usize, n: usize, rng: &mut Rng) -> (f64, Vec<f64>, Vec<bool>) {
    let mut z = starts.len() as f64;
    let mut ss: Vec<State> = (0..n).map(|_| rng.pick(starts)).collect();
    let mut ws = vec![1.0; n];
    for rnd in 0..h {
        if rnd > 0 {
            // systematic resampling: one uniform offset, n evenly spaced points on the cumulative weights
            let sum: f64 = ws.iter().sum();
            let u = (rng.next() >> 11) as f64 / (1u64 << 53) as f64;
            let (mut next, mut acc, mut i) = (Vec::with_capacity(n), ws[0], 0);
            for j in 0..n {
                let t = (u + j as f64) / n as f64 * sum;
                while acc < t && i + 1 < n {
                    i += 1;
                    acc += ws[i];
                }
                next.push(ss[i]);
            }
            ss = next;
        }
        for (s, w) in ss.iter_mut().zip(ws.iter_mut()) {
            let (s2, wr) = draw_weighted(ctx, s, rnd, rng);
            (*s, *w) = (s2, wr);
        }
        z *= ws.iter().sum::<f64>() / n as f64;
    }
    let fails = ss.iter().map(|s| !conclusion(ctx, &settle(ctx, s)).is_success()).collect();
    (z, ws, fails)
}

/// The count and failing share by `reps` independent runs of sequential importance resampling, `n` stories in
/// all (`n / reps` a run). A run's share is its last round's weighted failure share. The count is the mean of
/// the runs' counts, the share their count-weighted mean, and the standard errors are those of `reps`
/// independent estimates (the share's by the delta method), which, unlike a single run's, need no model of
/// how resampling correlates the stories. The effective sample size is the last round's, summed over runs.
pub fn estimate_resampled(p: Params, h: usize, n: u64, reps: u64, seed: u64) -> Estimate {
    let ctx = Ctx::new(p);
    let starts = initial_states(&ctx);
    let per = (n / reps).max(1) as usize;
    let (mut runs, mut failed, mut ess) = (Vec::new(), 0, 0.0);
    for r in 0..reps {
        let mut rng = Rng::new(seed, (1 << 40) + r);
        let (z, ws, fails) = resampled_run(&ctx, &starts, h, per, &mut rng);
        let (sum, sum2): (f64, f64) = (ws.iter().sum(), ws.iter().map(|w| w * w).sum());
        let fail: f64 = ws.iter().zip(&fails).filter(|(_, &f)| f).map(|(w, _)| w).sum();
        runs.push((z, if sum > 0.0 { fail / sum } else { 0.0 }));
        failed += fails.iter().filter(|&&f| f).count() as u64;
        ess += if sum2 > 0.0 { sum * sum / sum2 } else { 0.0 };
    }
    let rf = runs.len() as f64;
    let total = runs.iter().map(|&(z, _)| z).sum::<f64>() / rf;
    let share = if total > 0.0 { runs.iter().map(|&(z, s)| z * s).sum::<f64>() / rf / total } else { 0.0 };
    let var_z = if runs.len() > 1 { runs.iter().map(|&(z, _)| (z - total).powi(2)).sum::<f64>() / (rf - 1.0) } else { 0.0 };
    let var_r = if runs.len() > 1 { runs.iter().map(|&(z, s)| (z * s - share * z).powi(2)).sum::<f64>() / (rf - 1.0) } else { 0.0 };
    Estimate {
        total,
        total_se: (var_z / rf).sqrt(),
        share,
        share_se: if total > 0.0 { (var_r / rf).sqrt() / total } else { 0.0 },
        failed,
        ess,
    }
}

/// `ae variation sampled`
pub fn report() -> String {
    let refs = reference();
    let mut out = String::from("sampled stories: casts of characters with at most one act out of character, in worlds too large to\n");
    out += "search. Each round is drawn part by part; a broken invariant is a real, replayable scenario, and none\n";
    out += "found proves nothing\n";
    writeln!(out, "reference: {} signatures in the exhaustive small worlds (2F 1D h=3, 3F 1D h=2; J3 off, one mistake\nallowed)", refs.len()).unwrap();
    out += &sample("4F 1D", Params { nf: 4, ..Params::default() }, 4, 2000, 1, &refs);
    out += &sample("5F 2D, one class", Params { nf: 5, nd: 2, classes: 1, ..Params::default() }, 3, 1000, 2, &refs);
    out += &sample("6F 2D, one class", Params { nf: 6, nd: 2, classes: 1, ..Params::default() }, 3, 1000, 3, &refs);
    out += "\nsignatures: an end's failure atoms and the events that happened; those listed are reached here and in no\n";
    out += "exhaustive small world: kinds of story the small models don't cover\n";
    out
}

/// `ae sample [params] --h H --stories N --seed S [--replay K]`
pub fn cli(p: Params, rest: &[String]) -> String {
    let get = |k: &str, d: u64| rest.iter().position(|a| a == k).map_or(d, |i| rest[i + 1].parse().expect(k));
    let (h, n, seed) = (get("--h", 3) as usize, get("--stories", 1000), get("--seed", 1));
    if let Some(i) = rest.iter().position(|a| a == "--replay") {
        let k: u64 = rest[i + 1].parse().expect("--replay K");
        let s = story(p, h, seed, k);
        let ctx = Ctx::new(Params { slips: 0, ..p });
        let mut out = format!("story {k} (seed {seed}): cast {:?}{}; deviation {:?}\n", s.cast, if s.control { ", control" } else { "" }, s.dev);
        for r in &s.rounds {
            writeln!(out, "  {r}").unwrap();
        }
        let end = settle(&ctx, &s.end);
        writeln!(out, "  end: {}; events: {}", conclusion(&ctx, &end).render(), flag_names(end.flags)).unwrap();
        return out;
    }
    // --estimate: weighted stories of the plain world; --check: against the exhaustive count
    if rest.iter().any(|a| a == "--estimate") {
        // --resample R: sequential importance resampling, R independent runs sharing the N stories
        let reps = get("--resample", 0);
        let (e, how) = if reps > 0 {
            (estimate_resampled(p, h, n, reps, seed), format!("{n} stories resampled each round, in {reps} runs"))
        } else {
            (estimate_with_error(p, h, n, seed), format!("{n} weighted stories"))
        };
        let mut out = format!(
            "estimate from {how} (seed {seed}, h={h}): {:.4e} ± {:.1e} scenarios, {:.3}% ± {:.3} fail ({} stories failed; effective sample size {:.0})\n",
            e.total, e.total_se, 100.0 * e.share + 0.0, 100.0 * e.share_se, e.failed, e.ess
        );
        if rest.iter().any(|a| a == "--check") {
            let (counts, _) = crate::search::run(&Ctx::new(p), h);
            let all: u128 = counts.values().sum();
            let bad: u128 = counts.iter().filter(|(o, _)| !o.is_success()).map(|(_, c)| c).sum();
            out += &format!("exhaustive: {all} scenarios ({:.4e}), {:.3}% fail\n", all as f64, 100.0 * bad as f64 / all as f64);
        }
        return out;
    }
    // --reference-world NF H [--reference-nd ND, 1]: a further exhaustive world for the reference, to confirm
    // sampled signatures
    let mut refs = reference();
    if let Some(i) = rest.iter().position(|a| a == "--reference-world") {
        let (nf, rh): (Unit, usize) = (rest[i + 1].parse().expect("--reference-world NF H"), rest[i + 2].parse().expect("--reference-world NF H"));
        let nd: Unit = rest.iter().position(|a| a == "--reference-nd").map_or(1, |j| rest[j + 1].parse().expect("--reference-nd ND"));
        let rp = Params { nf, nd, ..Params::default() };
        let units = (rp.nf + rp.nd + rp.nl) as usize;
        let rp = Params { classes: if units * units * 2 * rp.classes as usize > 128 { 1 } else { rp.classes }, ..rp };
        let more = world_signatures(rp, rh);
        let before = refs.len();
        refs.extend(more.iter().copied());
        let mut out = format!("reference with {nf}F {nd}D (classes {}) h={rh}:", rp.classes);
        out += &format!(" {} signatures, {} not in the small worlds\n", more.len(), refs.len() - before);
        out += &sample("sample", p, h, n, seed, &refs);
        return out;
    }
    sample("sample", p, h, n, seed, &refs)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Weighted stories estimate the exhaustive count and its failure share (Knuth's estimator): within 3% of
    /// the count and 2 points of the share, at 50,000 stories, where the share is far from 0 and 100%.
    #[test]
    fn weighted_stories_estimate_the_exhaustive_counts() {
        let p = Params { record: crate::params::Record::Private, ..Params::default() };
        let (counts, _) = crate::search::run(&Ctx::new(p), 2);
        let all: u128 = counts.values().sum();
        let bad: u128 = counts.iter().filter(|(o, _)| !o.is_success()).map(|(_, c)| c).sum();
        let (total, fail, _) = estimate(p, 2, 50_000, 9);
        assert!((total / all as f64 - 1.0).abs() < 0.03, "{total} vs {all}");
        assert!((fail - bad as f64 / all as f64).abs() < 0.02, "{fail} vs {}", bad as f64 / all as f64);
        // the exact values lie within four standard errors of the estimates
        let e = estimate_with_error(p, 2, 50_000, 9);
        assert!((e.total - all as f64).abs() < 4.0 * e.total_se, "{} ± {} vs {all}", e.total, e.total_se);
        assert!((e.share - bad as f64 / all as f64).abs() < 4.0 * e.share_se, "{} ± {} vs {}", e.share, e.share_se, bad as f64 / all as f64);
    }

    /// Resampling where plain weighting fails: at h=3 (2F 1D, record private; exhaustively 1,369,430,389,401
    /// scenarios, 63.200% failing, by `ae sample --record private --h 3 --estimate --check`), 20,000 stories
    /// in 20 runs put the exact count and share within four standard errors, with an effective sample over
    /// ten times plain weighting's at the same cost.
    #[test]
    fn resampled_stories_estimate_the_exhaustive_counts_at_h3() {
        let p = Params { record: crate::params::Record::Private, ..Params::default() };
        let (all, share) = (1_369_430_389_401.0, 0.632);
        let e = estimate_resampled(p, 3, 20_000, 20, 1);
        assert!((e.total - all).abs() < 4.0 * e.total_se, "{} ± {} vs {all}", e.total, e.total_se);
        assert!((e.share - share).abs() < 4.0 * e.share_se + 0.0005, "{} ± {} vs {share}", e.share, e.share_se);
        let plain = estimate_with_error(p, 3, 20_000, 1);
        assert!(e.ess > 10.0 * plain.ess, "{} vs {}", e.ess, plain.ess);
        assert!(e.share_se < plain.share_se, "{} vs {}", e.share_se, plain.share_se);
    }

    /// In a world small enough to search, every sampled end lies among the exhaustive ends: the sampler draws
    /// only scenarios the engine has.
    #[test]
    fn sampled_ends_are_engine_ends() {
        let p = Params::default();
        let h = 3;
        let lax = Ctx::new(Params { slips: 1, rules: p.rules.without(Rule::J3), ..p });
        let all: FxHashSet<State> = crate::search::end_states(&lax, h).into_keys().map(|s| State { slips: 0, ..s }).collect();
        for i in 0..300 {
            let s = story(p, h, 7, i);
            assert!(all.contains(&State { slips: 0, ..s.end }), "story {i}");
            assert_eq!(s.f_revealed, 0, "story {i}");
        }
    }
}
