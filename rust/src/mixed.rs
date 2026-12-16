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
//!   choose. Only between parties; a stranger, an unchosen gift or a hazard has no prior deal.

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

pub const QUESTIONS: [Question; 15] = [
    Question { name: "late force after the act", conv: "R7 / R7′", target_f: false, standing: false, parties: false },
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
    let mut aggr = [0u8, target];
    let mut run = Run::default();
    for r in 0..h {
        let a0 = aggr;
        let common = (0..2).filter(|&k| present[k]).fold(D | fs, |m, k| m & a0[k]);
        let (mut answered, mut new) = ([0u8; 2], [0u8; 2]);
        let mut ff = false;
        let start = rec.as_ref().map_or(0, |v| v.len());
        for u in 0..n {
            if choice >> (r * n + u) & 1 == 0 {
                continue;
            }
            let k = if wide & (1 << u) != 0 { W } else { S };
            let tg = match policy {
                Policy::Own => a0[k] & !(1 << u),
                Policy::Common => common & !(1 << u),
            };
            if tg == 0 {
                continue;
            }
            let mut against = 0u8;
            for j in 0..2 {
                answered[j] |= tg & a0[j];
                if tg & !a0[j] != 0 && present[j] {
                    new[j] |= 1 << u;
                    run.unjust = true;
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
    run.standing = (0..2).any(|j| present[j] && wrong(j) != 0);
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
}

pub fn tally(q: &Question, policy: Policy, h: usize, uniform: bool) -> Tally {
    let (mut n_runs, mut feud, mut unjust) = (0u64, 0u64, 0u64);
    let (mut feud_all, mut standing_all, mut standing_any) = (0, true, false);
    for n in [2usize, 3] {
        let fs: u8 = (1 << n) - 1;
        let worlds: Vec<u8> = if uniform { vec![0, fs] } else { (1..fs).collect() };
        for wide in worlds {
            for choice in 0u32..1 << (n * h) {
                let r = play(q, n, wide, policy, h, choice);
                n_runs += 1;
                feud += (r.feud > 0) as u64;
                unjust += r.unjust as u64;
            }
            let all = play(q, n, wide, policy, h, (1 << (n * h)) - 1);
            feud_all = feud_all.max(all.feud);
            standing_all &= all.standing;
            standing_any |= all.standing;
        }
    }
    Tally {
        feud_share: 100.0 * feud as f64 / n_runs as f64,
        unjust_share: 100.0 * unjust as f64 / n_runs as f64,
        feud_all,
        standing_all,
        standing_any,
    }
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
    let kinds: [(&str, bool, bool); 3] = [
        ("W permits more against the rogue", false, false),
        ("W permits force against another robot", true, false),
        ("W says a good is another's", true, true),
    ];
    let mut out = "mixed conventions: robots that read one question differently, in one world (2 and 3 functional\n".to_string();
    out += &format!("robots, every mix of readings, h={h}; each robot acts or not in each round, every choice a scenario)\n\n");
    out += &format!("  {:<40} | {:>22} | {:>22}\n", "", "own reading", "common ground");
    out += &format!("  {:<40} | {:>7} {:>7} {:>6} | {:>7} {:>7} {:>6}\n", "kind", "feud", "unjust", "all", "feud", "unjust", "stands");
    let yes = |b: bool| if b { "yes" } else { "no" };
    for (name, target_f, standing) in kinds {
        let qs: Vec<&Question> = QUESTIONS.iter().filter(|q| q.target_f == target_f && q.standing == standing).collect();
        let (own, com) = (tally(qs[0], Policy::Own, h, false), tally(qs[0], Policy::Common, h, false));
        out += &format!(
            "  {name:<40} | {:>6.2}% {:>6.2}% {:>2}/{h:<3} | {:>6.2}% {:>6.2}% {:>6}\n",
            own.feud_share, own.unjust_share, own.feud_all, com.feud_share, com.unjust_share, yes(com.standing_all)
        );
        for q in qs {
            let agreed = if !q.parties {
                ""
            } else {
                let t = tally(q, Policy::Own, h, true);
                let quiet = t.feud_share == 0.0 && t.unjust_share == 0.0 && !t.standing_any;
                if quiet { "; agreed beforehand: nothing stands" } else { "; agreed beforehand: ?" }
            };
            out += &format!("    {} ({}){agreed}\n", q.name, q.conv);
        }
    }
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
    out += "world of that reading (only between parties).\n\n";
    out += "Acting on their own readings, robots that differ feud: each side's answer is the other's aggression, so\n";
    out += "with everyone acting the force between them lasts to the horizon. Force only on common ground makes no\n";
    out += "robot an aggressor under any reading, and the rogue's aggression is itself common ground (defence while\n";
    out += "it acts passes every reading). Where the wider reading only permits more (the stricter norm passes\n";
    out += "under it too), nothing is lost, even where the target is a robot. Where it says a good is another's (each\n";
    out += "reading refutes the other's norm), the holder keeps it, as with a contested good (#15), and under the\n";
    out += "wider reading that wrong stays unanswered. Parties can remove it by choosing a reading before they\n";
    out += "deal; strangers can't.\n";
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const H: usize = 4;

    #[test]
    fn uniform_worlds_are_quiet() {
        for q in QUESTIONS.iter() {
            for p in [Policy::Own, Policy::Common] {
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
}
