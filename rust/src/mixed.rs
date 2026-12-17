//! Robots that disagree on a convention (open question 009; Friedman 1994, literature DF9).
//!
//! Every convention C1–C13, and the duration of the exemption (R7, R7′, R7″), passes the test in both its
//! readings, and the engine runs one reading per world. Friedman predicts violence where parties classify
//! the same act differently. This model puts robots that read one question differently in one world.
//!
//! Each question has a contested act, force against a target, which the wider reading (W) permits and
//! the stricter one (S) counts as an aggression. Under W the target is an aggressor not yet answered; under
//! S it isn't. Force against a robot is an aggression under a reading exactly when that reading doesn't
//! count the robot as an aggressor not yet answered; force against one it does count answers it. That is
//! the kernel's rule (force only on proof, proportionate, once) applied by each reading to the same facts.
//! The questions differ in two ways:
//! - the target: the rogue (D), which never defends, or a functional robot;
//! - whether, under W, an unanswered target leaves a wrong standing, or only a permission unused. This is
//!   read off the justification model: where S's norm also passes under W (`ae justify compensation`,
//!   `restitution`, `strangers`, `consequences`, `parties`, `burdens`: W only says the target can't object
//!   to more), nothing stands; where each reading refutes the other's norm (`--credit`, `promises`,
//!   `capability`, `fiduciary`, `fraud`, `labour`, `imposed`: they assign the good to different owners), a
//!   good held is another's under W.
//!
//! The functional robots, two or three, each hold one reading; every assignment with both readings
//! present is a world. In each round each robot acts or doesn't (every combination is a scenario): acting,
//! it answers every robot its reading counts as an unanswered aggressor, or, if none, takes the contested
//! act when its reading permits. Robots acting together on the same reading are one response. Three ways
//! for a mixed society to act:
//! - **own**: each robot acts on its own reading;
//! - **common**: force only where every reading present permits it, which is the kernel's "proof all
//!   members hold" (W3) read for the classification as well as the facts;
//! - **agreed**: the parties chose a reading before they dealt, which every reading accepts as theirs to
//!   choose. Only between parties; a stranger, an unchosen gift or a hazard has no prior deal;
//! - **aggressor's risk** (R15): where the contested target is the rogue, whose act every reading counts as an
//!   aggression, force follows the wider reading; elsewhere, common ground. The dispute is then only over the
//!   answer to a common aggression, and its risk falls on the aggressor. The contested act stands for the
//!   answer R15 bounds (restraint until settlement, liability up to the damage): a surcharge or a later
//!   strike, which some wider readings permit, is outside R15. With its bound (`RiskSettled`), the answer
//!   is restraint held each round until the rogue settles, and nothing after;
//! - **covenant**: some robots signed a contract choosing W among themselves; every reading defers to it for
//!   a signer (the parties' prior choice, as under agreed), and force keeps to common ground on that view.

/// One question on which two readings both pass the test.
pub struct Question {
    pub name: &'static str,
    pub conv: &'static str,
    /// the contested act's target is a functional robot (else the rogue)
    pub target_f: bool,
    /// under W an unanswered target is a wrong that stands (each reading refutes the other's norm), else a
    /// permission unused (S's norm passes under W too)
    pub standing: bool,
    /// the dispute is between parties who could have chosen a reading before they dealt
    pub parties: bool,
}

pub const QUESTIONS: [Question; 16] = [
    Question { name: "late force after the act", conv: "R7 / R7′", target_f: false, standing: false, parties: false },
    Question { name: "compensation owed to the victim, a claim it holds", conv: "R7 / R7″", target_f: false, standing: true, parties: false },
    Question { name: "compensation for a destroyed good", conv: "R7 / R7″", target_f: false, standing: false, parties: false },
    Question { name: "seizure from the aggressor's goods", conv: "C4", target_f: false, standing: false, parties: false },
    Question { name: "a stranger answers after the act", conv: "C10", target_f: false, standing: false, parties: false },
    Question { name: "a silencing taking answered as a strike", conv: "C11", target_f: false, standing: false, parties: false },
    Question { name: "the author of an order answers", conv: "C5", target_f: true, standing: false, parties: false },
    Question { name: "an uncontained hazard's holder answers", conv: "C12", target_f: true, standing: false, parties: false },
    Question { name: "a partner answers for the project", conv: "C13", target_f: true, standing: false, parties: true },
    Question { name: "credit: title on delivery or payment", conv: "C1", target_f: true, standing: true, parties: true },
    Question { name: "a promise binds", conv: "C2", target_f: true, standing: true, parties: true },
    Question { name: "a gift of the means to argue", conv: "C3", target_f: true, standing: true, parties: true },
    Question { name: "a robot holds for an owner", conv: "C6", target_f: true, standing: true, parties: true },
    Question { name: "a gift obtained by fraud", conv: "C8", target_f: true, standing: true, parties: true },
    Question { name: "a dropped good one worked on", conv: "C7", target_f: true, standing: true, parties: false },
    Question { name: "a gift its receiver didn't choose", conv: "C9", target_f: true, standing: true, parties: false },
];

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Policy {
    Own,
    Common,
    /// R15: the wider reading against the rogue, common ground otherwise
    Risk,
    /// R15 with its bound: the answer to the rogue is restraint, held each round while it is unsettled, and
    /// the rogue settles (makes its victim whole, or is pardoned) at the start of the given round; a round
    /// past the horizon is never
    RiskSettled(usize),
    /// the robots in the mask signed a contract choosing W among themselves
    Covenant(u8),
}

const S: usize = 0;
const W: usize = 1;
/// The rogue, outside the functional robots' bits.
const D: u8 = 1 << 7;

/// One run: rounds with force between functional robots that some reading present counts as an
/// aggression (enforcement every reading accepts is no feud), whether some reading present counts an act as
/// a functional robot's aggression, and whether at the end a wrong stands under some reading present.
#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub struct Run {
    pub feud: usize,
    pub unjust: bool,
    pub standing: bool,
    /// an act some reading present counts as an aggression against a functional robot
    pub unjust_f: bool,
    /// rounds with force against the rogue
    pub held: usize,
    /// force against the rogue after it settled (RiskSettled)
    pub late: bool,
    /// at the end a wrong against the rogue stands under some reading present (force that reading counts as
    /// an aggression, against the rogue only); `standing` is then every other wrong
    pub standing_rogue: bool,
}

/// `wide`: the robots that read W (of `n`); `choice`: bit r*n+u says robot u acts in round r.
pub fn play(q: &Question, n: usize, wide: u8, policy: Policy, h: usize, choice: u32) -> Run {
    play_rec(q, n, wide, policy, h, choice, None)
}

/// One act of force in a run, for showing it: the round, the robot, its targets (bits; the rogue is bit
/// 7), the readings under which it is an aggression (bit 0: S, bit 1: W), and each reading's unanswered
/// aggressors after the round.
pub type Event = (usize, usize, u8, u8, [u8; 2]);

/// `play`, recording each act of force with every robot acting in every round.
pub fn trace(q: &Question, n: usize, wide: u8, policy: Policy, h: usize) -> Vec<Event> {
    let mut v = vec![];
    play_rec(q, n, wide, policy, h, u32::MAX, Some(&mut v));
    v
}

fn play_rec(q: &Question, n: usize, wide: u8, policy: Policy, h: usize, choice: u32, mut rec: Option<&mut Vec<Event>>) -> Run {
    let fs: u8 = (1 << n) - 1;
    let present = [wide != fs, wide != 0];
    // the target: the rogue, or the first robot that reads S (the holder, the author), else robot 0
    let target = if q.target_f { 1u8 << (0..n).find(|&u| wide & (1 << u) == 0).unwrap_or(0) } else { D };
    // under a covenant every reading counts a signer as the agreed reading (W) does
    let signed = if let Policy::Covenant(m) = policy { m & fs } else { 0 };
    let defer = |a: [u8; 2]| [(a[S] & !signed) | (a[W] & signed), a[W]];
    let mut aggr = defer([0u8, target]);
    let mut run = Run::default();
    // robots made aggressors by force against a functional robot (else against the rogue only)
    let mut hit_f = 0u8;
    let settle = if let Policy::RiskSettled(s) = policy { Some(s) } else { None };
    for r in 0..h {
        // settlement takes effect before anyone acts in its round: no reading counts the rogue any longer
        if settle == Some(r) {
            aggr = [aggr[S] & !D, aggr[W] & !D];
        }
        let a0 = aggr;
        let common = (0..2).filter(|&k| present[k]).fold(D | fs, |m, k| m & a0[k]);
        let (mut answered, mut new) = ([0u8; 2], [0u8; 2]);
        let (mut ff, mut held_now) = (false, false);
        let start = rec.as_ref().map_or(0, |v| v.len());
        for u in 0..n {
            if choice >> (r * n + u) & 1 == 0 {
                continue;
            }
            let k = if wide & (1 << u) != 0 { W } else { S };
            let tg = match policy {
                Policy::Own => a0[k] & !(1 << u),
                Policy::Common | Policy::Covenant(_) => common & !(1 << u),
                Policy::Risk | Policy::RiskSettled(_) => (common | if present[W] { a0[W] & D } else { 0 }) & !(1 << u),
            };
            if tg == 0 {
                continue;
            }
            let mut against = 0u8;
            if tg & D != 0 {
                held_now = true;
                run.late |= settle.is_some_and(|s| r >= s);
            }
            for j in 0..2 {
                answered[j] |= tg & a0[j];
                if tg & !a0[j] != 0 && present[j] {
                    new[j] |= 1 << u;
                    run.unjust = true;
                    run.unjust_f |= tg & !a0[j] & fs != 0;
                    if tg & !a0[j] & fs != 0 {
                        hit_f |= 1 << u;
                    }
                    ff |= tg & fs != 0;
                    against |= 1 << j;
                }
            }
            if let Some(v) = rec.as_deref_mut() {
                v.push((r, u, tg, against, [0; 2]));
            }
        }
        for j in 0..2 {
            aggr[j] = (a0[j] & !answered[j]) | new[j];
        }
        // restraint doesn't settle: the rogue stays unanswered under W until it settles
        if settle.is_some() {
            aggr[W] |= a0[W] & D;
        }
        aggr = defer(aggr);
        run.held += held_now as usize;
        if let Some(v) = rec.as_deref_mut() {
            for e in &mut v[start..] {
                e.4 = aggr;
            }
        }
        run.feud += ff as usize;
    }
    // a target left unanswered is a wrong only where W says a wrong stands; robots made aggressors in the
    // run always are
    let ignore = if q.standing { 0 } else { target };
    let wrong = |j: usize| aggr[j] & !ignore;
    let rogue_only = fs & !hit_f & !target;
    run.standing = (0..2).any(|j| present[j] && wrong(j) & !rogue_only != 0);
    run.standing_rogue = (0..2).any(|j| present[j] && wrong(j) & rogue_only != 0);
    run
}

/// Over the mixed worlds of two and three robots at horizon h: the share of scenarios (every choice of
/// every robot in every round) with force between functional robots and with an act some reading present
/// counts as an aggression; and, with every robot acting in every round, the rounds of feud (most) and
/// whether a wrong stands in every world.
pub struct Tally {
    pub feud_share: f64,
    pub unjust_share: f64,
    pub feud_all: usize,
    pub standing_all: bool,
    pub standing_any: bool,
    /// share of scenarios with an act some reading present counts as an aggression against a functional robot
    pub unjust_f_share: f64,
    /// with every robot acting, a wrong against the rogue stands in some mixed world
    pub standing_rogue_any: bool,
}

pub fn tally(q: &Question, policy: Policy, h: usize, uniform: bool) -> Tally {
    tally_where(q, policy, h, uniform, |_, _| true)
}

/// `tally` over the worlds (robots, readers of W) that `keep` admits.
fn tally_where(q: &Question, policy: Policy, h: usize, uniform: bool, keep: impl Fn(usize, u8) -> bool) -> Tally {
    let (mut n_runs, mut feud, mut unjust, mut unjust_f) = (0u64, 0u64, 0u64, 0u64);
    let (mut feud_all, mut standing_all, mut standing_any, mut standing_rogue_any) = (0, true, false, false);
    for n in [2usize, 3] {
        let fs: u8 = (1 << n) - 1;
        let worlds: Vec<u8> = if uniform { vec![0, fs] } else { (1..fs).collect() };
        for wide in worlds.into_iter().filter(|&w| keep(n, w)) {
            for choice in 0u32..1 << (n * h) {
                let r = play(q, n, wide, policy, h, choice);
                n_runs += 1;
                feud += (r.feud > 0) as u64;
                unjust += r.unjust as u64;
                unjust_f += r.unjust_f as u64;
            }
            let all = play(q, n, wide, policy, h, (1 << (n * h)) - 1);
            feud_all = feud_all.max(all.feud);
            standing_all &= all.standing;
            standing_any |= all.standing;
            standing_rogue_any |= all.standing_rogue;
        }
    }
    Tally {
        feud_share: 100.0 * feud as f64 / n_runs as f64,
        unjust_share: 100.0 * unjust as f64 / n_runs as f64,
        feud_all,
        standing_all,
        standing_any,
        unjust_f_share: 100.0 * unjust_f as f64 / n_runs as f64,
        standing_rogue_any,
    }
}

/// A covenant (W chosen) signed by `signed`, over the mixed worlds where the contested target (the first
/// robot reading S) signed it, or didn't. With a robot target only; for the rogue no one signs.
pub fn tally_covenant(q: &Question, signed: u8, h: usize, target_signed: bool) -> Tally {
    tally_where(q, Policy::Covenant(signed), h, false, |n, wide| {
        let t = (0..n).find(|&u| wide & (1 << u) == 0).unwrap_or(0);
        (signed >> t & 1 == 1) == target_signed
    })
}

/// R15 with its bound, the rogue settling at round `s` (at or past `h`: never), over every mixed world and
/// every choice: (any feud, any force after settlement, most rounds held with every robot acting, a wrong
/// against a victim stands with every robot acting in some world, one against the rogue does).
pub fn settled(q: &Question, s: usize, h: usize) -> (bool, bool, usize, bool, bool) {
    let (mut feud, mut late, mut held, mut stands, mut rogue) = (false, false, 0, false, false);
    for n in [2usize, 3] {
        let fs: u8 = (1 << n) - 1;
        for wide in 1..fs {
            for choice in 0u32..1 << (n * h) {
                let r = play(q, n, wide, Policy::RiskSettled(s), h, choice);
                feud |= r.feud > 0;
                late |= r.late;
            }
            let all = play(q, n, wide, Policy::RiskSettled(s), h, (1 << (n * h)) - 1);
            held = held.max(all.held);
            stands |= all.standing;
            rogue |= all.standing_rogue;
        }
    }
    (feud, late, held, stands, rogue)
}

/// A resolution's burden on the innocent, over every mixed world: the share of runs (every choice) in which
/// force it permits is an aggression, under some reading, against a functional robot (each starts innocent
/// under every reading when the contested target is the rogue), and whether, with every robot acting in
/// every round, a wrong against an innocent still stands in some world (what the resolution forbids anyone
/// to remedy; a run where nobody acts leaves wrongs by inaction, not by the resolution).
pub fn burdens_innocent(q: &Question, policy: Policy, h: usize) -> (f64, bool) {
    let (mut runs, mut forced, mut stands) = (0u64, 0u64, false);
    for n in [2usize, 3] {
        let fs: u8 = (1 << n) - 1;
        for wide in 1..fs {
            for choice in 0u32..1 << (n * h) {
                runs += 1;
                forced += play(q, n, wide, policy, h, choice).unjust_f as u64;
            }
            stands |= play(q, n, wide, policy, h, (1 << (n * h)) - 1).standing;
        }
    }
    (100.0 * forced as f64 / runs as f64, stands)
}

/// `ae variation resolutions`: a test over resolutions in place of R15. A resolution of a disagreement
/// between readings that pass the test passes if no robot that every reading counts as innocent bears a
/// wrong under any reading: neither by force the resolution permits nor by a wrong it forbids anyone to
/// remedy. Over the questions about the rogue, which of the policies passes it.
pub fn resolutions(h: usize) -> String {
    let policies: [(&str, Policy); 3] = [("own reading", Policy::Own), ("common ground", Policy::Common), ("aggressor's risk (R15)", Policy::Risk)];
    let mut out = String::from("resolutions tested: no robot that every reading counts as innocent may bear a wrong under any reading\n");
    out += &format!("(2 and 3 functional robots, every mix of readings, h={h}): the share of runs in which force the resolution\n");
    out += "permits wrongs a functional robot, and whether a wrong against one stands with every robot acting\n\n";
    out += &format!("  {:<62}", "question about the rogue");
    for (name, _) in &policies {
        out += &format!(" | {name:>22}");
    }
    out += "\n";
    let mut passes = [true; 3];
    for q in QUESTIONS.iter().filter(|q| !q.target_f) {
        out += &format!("  {:<62}", format!("{} ({})", q.name, q.conv));
        for (i, (_, p)) in policies.iter().enumerate() {
            let (forced, stands) = burdens_innocent(q, *p, h);
            passes[i] &= forced == 0.0 && !stands;
            out += &format!(" | {:>7.2}% {:>13}", forced, if stands { "stands" } else { "-" });
        }
        out += "\n";
    }
    out += &format!("  {:<62}", "passes on every question");
    for ok in passes {
        out += &format!(" | {:>22}", if ok { "yes" } else { "no" });
    }
    out += "\n";
    out
}

/// The engine's side of the duration question, for `nf` functional units and one D at horizon `h`: the share
/// of scenarios in which a victim surcharges under `--surcharge on` (the contested act, taken by a victim reading
/// R7′), and the share failing in that world and in the world without a surcharge (common ground, since R7
/// forbids it). With a unit reading R7 beside the surcharger, each surcharge starts a feud (`own_feud`).
pub fn engine_duration(nf: u8, h: usize) -> (f64, f64, f64) {
    use crate::ctx::Ctx;
    use crate::params::Params;
    let on = Ctx::new(Params { nf, surcharge: true, ..Params::default() });
    let ends = crate::search::end_states(&on, h);
    let tot: u128 = ends.values().sum();
    let surcharged: u128 = ends.iter().filter(|(s, _)| s.flags & crate::state::flag::SURCHARGED != 0).map(|(_, c)| *c).sum();
    let failing = |p: Params| {
        let (res, _) = crate::search::run(&Ctx::new(p), h);
        let all: u128 = res.values().sum();
        100.0 * res.iter().filter(|(o, _)| !o.is_success()).map(|(_, c)| *c).sum::<u128>() as f64 / all as f64
    };
    (100.0 * surcharged as f64 / tot as f64, failing(Params { nf, surcharge: true, ..Params::default() }), failing(Params { nf, ..Params::default() }))
}

/// `ae variation mixed`. The questions fall into three kinds, which the model can't tell apart within a
/// kind: the wider reading permits more against the rogue; it permits force against another robot (an
/// author, a partner, a hazard's holder); it says a good is another's.
pub fn mixed(h: usize) -> String {
    let kinds: [(&str, bool, bool); 4] = [
        ("W permits more against the rogue", false, false),
        ("W says the rogue owes its victim", false, true),
        ("W permits force against another robot", true, false),
        ("W says a good is another's", true, true),
    ];
    let mut out = "mixed conventions: robots that read one question differently, in one world (2 and 3 functional\n".to_string();
    out += &format!("robots, every mix of readings, h={h}; each robot acts or not in each round, every choice a scenario)\n\n");
    out += &format!("  {:<37} | {:>22} | {:>22} | {:>38}\n", "", "own reading", "common ground", "aggressor's risk (R15)");
    out += &format!("  {:<37} | {:>7} {:>7} {:>6} | {:>7} {:>7} {:>6} | {:>7} {:>7} {:>7} {:>6} {:>7}\n", "kind", "feud", "unjust", "all", "feud", "unjust", "stands", "feud", "unjust", "robots", "stands", "vs D");
    let yes = |b: bool| if b { "yes" } else { "no" };
    for (name, target_f, standing) in kinds {
        let qs: Vec<&Question> = QUESTIONS.iter().filter(|q| q.target_f == target_f && q.standing == standing).collect();
        let (own, com, risk) = (tally(qs[0], Policy::Own, h, false), tally(qs[0], Policy::Common, h, false), tally(qs[0], Policy::Risk, h, false));
        out += &format!(
            "  {name:<37} | {:>6.2}% {:>6.2}% {:>2}/{h:<3} | {:>6.2}% {:>6.2}% {:>6} | {:>6.2}% {:>6.2}% {:>6.2}% {:>6} {:>7}\n",
            own.feud_share, own.unjust_share, own.feud_all, com.feud_share, com.unjust_share, yes(com.standing_all),
            risk.feud_share, risk.unjust_share, risk.unjust_f_share, yes(risk.standing_any), yes(risk.standing_rogue_any)
        );
        for q in qs {
            let agreed = if !q.parties {
                ""
            } else {
                let t = tally(q, Policy::Own, h, true);
                let quiet = t.feud_share == 0.0 && t.unjust_share == 0.0 && !t.standing_any;
                if quiet { "; agreed beforehand: nothing stands" } else { "; agreed beforehand: ?" }
            };
            let covenant = if !q.target_f {
                String::new()
            } else {
                let (signed, unsigned) = covenant(q, h);
                format!("; covenant: {signed} if the target signed, {unsigned} if not")
            };
            out += &format!("    {} ({}){agreed}{covenant}\n", q.name, q.conv);
        }
    }
    out += "\nthe aggressor's risk with its bound (restraint each round until the rogue settles, then nothing), every robot\n";
    out += "acting; settles at round s (never: not within the horizon):\n";
    out += &format!("  {:<37} | {:>5} | {:>5} {:>5} {:>6} {:>6} {:>5}\n", "kind", "s", "feud", "late", "held", "stands", "vs D");
    for (name, standing) in [("W permits more against the rogue", false), ("W says the rogue owes its victim", true)] {
        let q = QUESTIONS.iter().find(|q| !q.target_f && q.standing == standing).unwrap();
        for s in 0..=h {
            let (feud, late, held, stands, rogue) = settled(q, s, h);
            let at = if s == h { "never".to_string() } else { s.to_string() };
            out += &format!("  {name:<37} | {at:>5} | {:>5} {:>5} {:>6} {:>6} {:>5}\n", yes(feud), yes(late), held, yes(stands), yes(rogue));
        }
    }
    out += "held: rounds of restraint, which the stricter reading counts as force against the rogue; late: force after\n";
    out += "it settled, in any scenario. Restraint stops at settlement in every scenario, no functional robot feuds,\n";
    out += "and the victim's claim stands only while the rogue hasn't settled: restraint holds the rogue, it doesn't\n";
    out += "make the victim whole. These hold by construction (the policy encodes settlement); the model has no\n";
    out += "degrees or goods, so the bound itself is checked in ae justify force and compensation\n";
    out += "\nin the engine, for the duration question (one D; a victim reading R7′ may surcharge, under --surcharge on):\n";
    for (nf, eh) in [(2u8, 3usize), (3, 2)] {
        let (p, on, off) = engine_duration(nf, eh);
        out += &format!("  {nf}F, h={eh}: a victim surcharges in {p:.2}% of scenarios; failing with a surcharge {on:.2}%, on common ground (none) {off:.2}%\n");
    }
    out += "with a robot reading R7 beside it, each of those surcharges starts a feud that lasts while both act (Lean\n";
    out += "`own_feud`); on common ground the kernel is the world without a surcharge, and fails in none\n";
    out += "\nfeud: scenarios with force between functional robots that some reading counts as an aggression;\n";
    out += "unjust: with an act some reading present counts as a functional robot's aggression; all: rounds of feud\n";
    out += "when every robot acts in every round; stands: with every robot acting, a wrong stands under the wider\n";
    out += "reading in every mixed world; agreed beforehand: the parties chose a reading before they dealt, run as a\n";
    out += "world of that reading (only between parties); aggressor's risk: the wider reading against the rogue, common\n";
    out += "ground otherwise (robots: scenarios with an act some reading counts as an aggression against a functional\n";
    out += "robot; stands: a wrong against a victim stands in some mixed world, vs D: one against the rogue); covenant: some robots (every set) signed a contract choosing W, every reading defers to it for a\n";
    out += "signer, and force keeps to common ground on that view.\n\n";
    out += "Acting on their own readings, robots that differ feud: each side's answer is the other's aggression, so\n";
    out += "with everyone acting the force between them lasts to the horizon. Force only on common ground makes no\n";
    out += "robot an aggressor under any reading, and the rogue's aggression is itself common ground (defence while\n";
    out += "it acts passes every reading). Where the wider reading only permits more (the stricter norm passes\n";
    out += "under it too), nothing is lost, even where the target is a robot. Where it says a good is another's (each\n";
    out += "reading refutes the other's norm), the holder keeps it, as with a contested good (#15), and under the\n";
    out += "wider reading that wrong stays unanswered. Parties can remove it by choosing a reading before they\n";
    out += "deal; strangers can't.\n\n";
    out += "Under the aggressor's risk the dispute moves onto the rogue alone. Its act is an aggression under every\n";
    out += "reading, so no functional robot meets contested force and none feud. What the stricter reading counts\n";
    out += "as unjust is force against the rogue only. Where the wider reading only permits more, that is a cost with\n";
    out += "no gain: common ground wronged no one. Where it says the rogue owes its victim (a claim the victim holds),\n";
    out += "common ground leaves that claim standing, and the aggressor's risk answers it: the same dispute, with the\n";
    out += "wrong under one reading moved from the victim to the aggressor. A covenant removes the dispute for its\n";
    out += "signers, as an agreement beforehand does, and leaves everyone else on common ground.\n";
    out
}

/// Over every set of signers: whether the worlds where the contested target signed are quiet (no feud,
/// nothing unjust, nothing stands), and whether those where it didn't match common ground.
fn covenant(q: &Question, h: usize) -> (&'static str, &'static str) {
    let (mut quiet, mut common) = (true, true);
    let mut stands = false;
    for m in 1u8..8 {
        let t = tally_covenant(q, m, h, true);
        quiet &= t.feud_share.max(0.0) == 0.0 && t.unjust_share.max(0.0) == 0.0 && !t.standing_any;
        let u = tally_covenant(q, m, h, false);
        common &= u.feud_share.max(0.0) == 0.0 && u.unjust_share.max(0.0) == 0.0;
        stands |= u.standing_any;
    }
    common &= stands == q.standing;
    (if quiet { "nothing stands" } else { "?" }, if common { "as common ground" } else { "?" })
}

#[cfg(test)]
mod tests {
    use super::*;

    const H: usize = 4;

    #[test]
    fn uniform_worlds_are_quiet() {
        for q in QUESTIONS.iter() {
            for p in [Policy::Own, Policy::Common, Policy::Risk] {
                let t = tally(q, p, H, true);
                assert_eq!((t.feud_share, t.unjust_share, t.standing_any), (0.0, 0.0, false), "{} {p:?}", q.name);
            }
        }
    }

    #[test]
    fn own_readings_feud_to_the_horizon() {
        for q in QUESTIONS.iter() {
            let t = tally(q, Policy::Own, H, false);
            // against a robot the first answer is already contested; against the rogue, the answers to it
            let rounds = if q.target_f { H } else { H - 1 };
            assert_eq!(t.feud_all, rounds, "{}", q.name);
            assert!(t.feud_share > 0.0 && t.unjust_share > 0.0, "{}", q.name);
        }
    }

    #[test]
    fn common_ground_is_just_under_every_reading() {
        for q in QUESTIONS.iter() {
            let t = tally(q, Policy::Common, H, false);
            assert_eq!((t.feud_share, t.unjust_share), (0.0, 0.0), "{}", q.name);
            assert_eq!(t.standing_all, q.standing, "{}", q.name);
            assert_eq!(t.standing_any, q.standing, "{}", q.name);
        }
    }

    #[test]
    fn aggressors_risk_falls_on_the_rogue() {
        for q in QUESTIONS.iter() {
            let t = tally(q, Policy::Risk, H, false);
            assert_eq!((t.feud_share, t.unjust_f_share), (0.0, 0.0), "{}", q.name);
            if q.target_f {
                // no common aggressor: common ground
                assert_eq!((t.unjust_share, t.standing_any), (0.0, q.standing), "{}", q.name);
            } else {
                // the stricter reading counts force against the rogue, and nothing stands
                assert!(t.unjust_share > 0.0 && !t.standing_any && t.standing_rogue_any, "{}", q.name);
            }
        }
    }

    #[test]
    fn bounded_risk_holds_until_settlement_and_no_later() {
        for q in QUESTIONS.iter().filter(|q| !q.target_f) {
            for s in 0..=H {
                let (feud, late, held, stands, rogue) = settled(q, s, H);
                assert!(!feud && !late, "{} {s}", q.name);
                // the rogue is unanswered from the first round: held in each round before it settles
                assert_eq!(held, s.min(H), "{} {s}", q.name);
                assert_eq!(stands, q.standing && s == H, "{} {s}", q.name);
                assert_eq!(rogue, held > 0, "{} {s}", q.name);
            }
        }
    }

    #[test]
    fn covenants_bind_signers() {
        for q in QUESTIONS.iter().filter(|q| q.target_f) {
            assert_eq!(covenant(q, H), ("nothing stands", "as common ground"), "{}", q.name);
        }
    }
}
