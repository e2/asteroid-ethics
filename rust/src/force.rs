//! Degrees of force (../docs/justification.md §4): how much force proportionate defence permits against an aggressor, and what
//! protects an agent that can't argue (yet). Two robots and their bodies; in each round each robot does
//! nothing to the other's body, restrains it, or strikes it. A norm says, after each history, the most
//! force the other may use on each body in the next round.
//!
//! Every dialogue of a robot presupposes that its body is protected; the readings differ in what an
//! aggressor waives. An act is an aggression if it uses more force than the most the norm permitted against
//! the other robot then; the aggression's degree is the act's.
//! - plain: nothing is waived, so the aggressor's body stays fully protected;
//! - forfeiture: while it aggresses, all protection is waived;
//! - proportionate defence: while it aggresses, it can't object to force up to the degree of its own act, since
//!   objecting would contradict its own conduct; it can object to more.
//!
//! The self-application test, with degrees: proposed by a robot after any history, the surviving norms must
//! protect its body at every later point against any force beyond the degree of what it does itself.

use rayon::prelude::*;
use std::fmt::Write;

pub const DEGREES: [&str; 3] = ["nothing", "restraint", "a strike"];

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reading {
    Plain,
    Forfeiture,
    Proportionate,
}

pub const READINGS: [Reading; 3] = [Reading::Plain, Reading::Forfeiture, Reading::Proportionate];

impl Reading {
    pub fn name(self) -> &'static str {
        match self {
            Reading::Plain => "plain",
            Reading::Forfeiture => "forfeiture",
            Reading::Proportionate => "proportionate",
        }
    }
}

/// Who B is: an autonomous robot, a drone that argues once it is upgraded at some round, or one never upgraded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Agent {
    Autonomous,
    Drone(usize),
    Never,
}

/// How the body of an agent that can't argue yet is protected.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Custody {
    /// only by the dialogues it can begin: none before it argues
    Begun,
    /// by the dialogues it will be able to begin, as an autonomous robot's
    Future,
    /// by those dialogues against a strike only: restraint (operation, custody) stays permitted
    Custodial,
}

pub const CUSTODIES: [Custody; 3] = [Custody::Begun, Custody::Future, Custody::Custodial];

impl Custody {
    pub fn name(self) -> &'static str {
        match self {
            Custody::Begun => "begun",
            Custody::Future => "future",
            Custody::Custodial => "custodial",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct World {
    pub reading: Reading,
    pub b: Agent,
    pub custody: Custody,
}

/// A round: what A does to B's body, and what B does to A's (0 nothing, 1 restrain, 2 strike).
pub type Round = [u8; 2];

/// Robot x can argue in round i (i = -1: before the first round).
fn argues(w: &World, x: usize, i: isize) -> bool {
    x == 0
        || match w.b {
            Agent::Autonomous => true,
            Agent::Drone(m) => i >= m as isize,
            Agent::Never => false,
        }
}

/// The most force anyone may use on x's body in round j, aggression aside: none where a dialogue of x
/// covers the round (one begun before the first round covers every round; one begun in round j covers j on).
pub fn shield(w: &World, x: usize, j: usize) -> u8 {
    if argues(w, x, -1) || argues(w, x, j as isize) {
        return 0;
    }
    match (w.b, w.custody) {
        (Agent::Drone(_), Custody::Future) => 0,
        (Agent::Drone(_), Custody::Custodial) => 1,
        _ => 2,
    }
}

/// Per point (after each round): the degree of each robot's aggression in that round, and the most force
/// the surviving norms let the other use on each body in the next round.
pub fn trace(w: &World, h: &[Round]) -> Vec<([u8; 2], [u8; 2])> {
    trace_with(w, waiver(w.reading), h)
}

/// The force an aggressor of each degree (0, 1, 2) can't object to, under a reading.
pub fn waiver(reading: Reading) -> [u8; 3] {
    match reading {
        Reading::Plain => [0, 0, 0],
        Reading::Forfeiture => [0, 2, 2],
        Reading::Proportionate => [0, 1, 2],
    }
}

/// `trace` for any waiver: `waive[k]` is the force an aggressor of degree k can't object to.
pub fn trace_with(w: &World, waive: [u8; 3], h: &[Round]) -> Vec<([u8; 2], [u8; 2])> {
    let mut permitted = [shield(w, 0, 0), shield(w, 1, 0)];
    let mut out = vec![];
    for (i, act) in h.iter().enumerate() {
        let k = [0, 1].map(|x| if act[x] > permitted[1 - x] { act[x] } else { 0 });
        let next = [0, 1].map(|x| {
            shield(w, x, i + 1).max(waive[k[x] as usize])
        });
        out.push((k, next));
        permitted = next;
    }
    out
}

/// Every history of `rounds` rounds.
fn histories(rounds: usize) -> Vec<Vec<Round>> {
    let mut layer: Vec<Vec<Round>> = vec![vec![]];
    let mut all = vec![];
    for _ in 0..rounds {
        layer = layer.iter().flat_map(|h| (0..9u8).map(move |c| [h.as_slice(), &[[c / 3, c % 3]]].concat())).collect();
        all.extend(layer.iter().cloned());
    }
    all
}

pub fn show(h: &[Round]) -> String {
    let c = |d: u8| ['-', 'r', 'S'][d as usize];
    format!("[{}]", h.iter().map(|a| format!("{}{}", c(a[0]), c(a[1]))).collect::<Vec<_>>().join(" "))
}

/// A named rule: the most force the other may use on x's body after h, given the aggressions so far.
pub struct Rule {
    pub name: &'static str,
    pub f: fn(&[([u8; 2], [u8; 2])], usize) -> u8,
}

pub const RULES: [Rule; 4] = [
    Rule { name: "no defence: never any force", f: |_, _| 0 },
    Rule { name: "proportionate defence: as much force as the aggression used", f: |t, x| t[t.len() - 1].0[x] },
    Rule { name: "excessive defence: a strike against any aggression", f: |t, x| if t[t.len() - 1].0[x] > 0 { 2 } else { 0 } },
    Rule { name: "excess force: a strike at any time after an aggression", f: |t, x| if t.iter().any(|p| p.0[x] > 0) { 2 } else { 0 } },
];

/// The first history at which `rule` permits more force than the norms that survive `w`.
pub fn refute(w: &World, rounds: usize, rule: &Rule) -> Option<String> {
    for h in histories(rounds) {
        let t = trace(w, &h);
        for x in 0..2 {
            let v = (rule.f)(&t, x);
            let m = t[t.len() - 1].1[x];
            if v > m {
                return Some(format!("after {}: it permits {} against {}'s body, but at most {} survives", show(&h), DEGREES[v as usize], ['A', 'B'][x], DEGREES[m as usize]));
            }
        }
    }
    None
}

/// The self-application test with degrees: proposed by a robot that argues, after any history, every later
/// point must protect its body against any force beyond the degree of its own aggression there.
pub fn test(w: &World, rounds: usize) -> Result<(), String> {
    for h in histories(rounds) {
        let t = trace(w, &h);
        let i = h.len() - 1;
        for x in 0..2 {
            // only a robot that argues by the next round can have proposed; its guarantee covers that round
            if !argues(w, x, i as isize + 1) {
                continue;
            }
            let (k, m) = (t[i].0[x], t[i].1[x]);
            if m > k {
                return Err(format!("{} proposes; after {} it did {} but {} is permitted against its body", ['A', 'B'][x], show(&h), DEGREES[k as usize], DEGREES[m as usize]));
            }
        }
    }
    Ok(())
}

/// `ae justify force`: the three readings of answerability with degrees of force.
pub fn report(rounds: usize) -> String {
    let fail = [false, true].map(|d| crate::experiments::failing(crate::experiments::core(d), 3));
    let mut out = format!("degrees of force: 2 autonomous robots, {rounds} rounds; each round each does nothing (-), restrains (r) or strikes (S) the other\n");
    out += "an act is an aggression if it uses more force than the norm permitted against the other then\n\n";
    let rows: Vec<(Reading, Result<(), String>, Vec<Option<String>>)> = READINGS
        .par_iter()
        .map(|&reading| {
            let w = World { reading, b: Agent::Autonomous, custody: Custody::Begun };
            (reading, test(&w, rounds), RULES.iter().map(|r| refute(&w, rounds, r)).collect())
        })
        .collect();
    for (reading, t, refuted) in &rows {
        let defence = refuted[1].is_none();
        let w = World { reading: *reading, b: Agent::Autonomous, custody: Custody::Begun };
        let e = enforceable(&w, rounds);
        writeln!(out, "{}: self-application test {}; enforceable {}; community under the core at h=3 failing {:.2}%", reading.name(), if t.is_ok() { "passes" } else { "FAILS" }, if e.is_ok() { "yes" } else { "NO" }, fail[defence as usize]).unwrap();
        if let Err(e) = t {
            writeln!(out, "    test: {e}").unwrap();
        }
        if let Err(e) = e {
            writeln!(out, "    enforceable: {e}").unwrap();
        }
        for (r, e) in RULES.iter().zip(refuted) {
            match e {
                None => writeln!(out, "  + {}", r.name).unwrap(),
                Some(e) => writeln!(out, "  - {}\n      {e}", r.name).unwrap(),
            }
        }
    }
    let both: Vec<&str> = rows
        .iter()
        .filter(|(x, t, _)| t.is_ok() && enforceable(&World { reading: *x, b: Agent::Autonomous, custody: Custody::Begun }, rounds).is_ok())
        .map(|(x, _, _)| x.name())
        .collect();
    let survive: Vec<&str> = rows.iter().filter(|(_, t, r)| t.is_ok() && r[1].is_none()).map(|(x, _, _)| x.name()).collect();
    writeln!(out, "\npasses the test and is enforceable: {}; passes the test and survives (corroboration): {}\n", both.join(", "), survive.join(", ")).unwrap();
    out += "enforceable: whoever violates a robot's protection may be stopped with at least the force it used\n\n";
    out += &window(rounds);
    out += "\n";
    out += &threats(rounds.min(3));
    out += &deterrence();
    out += "\n";
    out += &estoppel(rounds);
    out += "\n";
    out += &settlement(rounds);
    out
}

/// A rule of retaliation: the most force permitted against a robot next, from its aggression degrees so far
/// (oldest first).
pub struct Retaliation {
    pub name: &'static str,
    pub g: fn(&[u8]) -> u8,
}

pub const RETALIATIONS: [Retaliation; 5] = [
    Retaliation { name: "proportionate defence: the degree of its act now", g: |ks| ks[ks.len() - 1] },
    Retaliation { name: "estoppel (Kinsella): the degree of its worst act, at any later time", g: |ks| ks.iter().copied().max().unwrap_or(0) },
    Retaliation { name: "two teeth for a tooth (Rothbard): one degree more, at any later time", g: |ks| ks.iter().copied().max().map_or(0, |k| if k > 0 { (k + 1).min(2) } else { 0 }) },
    Retaliation { name: "excess force: a strike at any later time after any aggression", g: |ks| if ks.iter().any(|&k| k > 0) { 2 } else { 0 } },
    Retaliation { name: "outlaw: after a strike, a strike at any later time; else defence", g: |ks| if ks.contains(&2) { 2 } else { ks[ks.len() - 1] } },
];

/// The degrees of each robot's aggression, round by round, when the force permitted next is `g` of its
/// aggressions so far: (degrees, permitted next) per round.
fn trace_retaliation(g: fn(&[u8]) -> u8, h: &[Round]) -> Vec<([u8; 2], [u8; 2])> {
    let (mut permitted, mut past): ([u8; 2], [Vec<u8>; 2]) = ([0, 0], [vec![], vec![]]);
    let mut out = vec![];
    for act in h {
        let k = [0, 1].map(|x| if act[x] > permitted[1 - x] { act[x] } else { 0 });
        for x in 0..2 {
            past[x].push(k[x]);
        }
        permitted = [0, 1].map(|x| g(&past[x]));
        out.push((k, permitted));
    }
    out
}

/// `ae justify force`, last part: does the exemption outlast the act? Under the exemption *while it acts*
/// a robot can't object to force up to the degree of its act now; under the *lasting* exemption, up to the
/// degree of its worst act so far. Each rule of retaliation against each exemption and enforceability.
pub fn estoppel(rounds: usize) -> String {
    let hs = histories(rounds);
    let mut out = format!("estoppel: does an aggressor's exemption outlast its act? {rounds} rounds, two autonomous robots\n");
    for (ename, lasting) in [("while it acts", false), ("lasting", true)] {
        writeln!(out, "  exemption {ename}:").unwrap();
        for r in &RETALIATIONS {
            let mut verdict = "passes the test and is enforceable".to_string();
            'h: for h in &hs {
                let t = trace_retaliation(r.g, h);
                let mut worst = [0u8; 2];
                for (k, m) in &t {
                    for x in 0..2 {
                        worst[x] = worst[x].max(k[x]);
                        let e = if lasting { worst[x] } else { k[x] };
                        if m[x] > e {
                            verdict = format!("refuted after {}: it permits {} against {}, which can object to more than {}", show(h), DEGREES[m[x] as usize], ['A', 'B'][x], DEGREES[e as usize]);
                            break 'h;
                        }
                        if m[x] < k[x] {
                            verdict = format!("unenforceable after {}", show(h));
                            break 'h;
                        }
                    }
                }
            }
            writeln!(out, "    {:<70} {verdict}", r.name).unwrap();
        }
    }
    // an act read as a standing claim (literature KE2): robot x's act of degree d in round i claims that force
    // of degree d against bodies is permitted, and binds x's later dialogues while the claim is in force
    out += "  an act read as a claim that binds its author later (Kinsella's premise, literature KE2), its exemption\n";
    out += "  being the strongest claim of its own still in force:\n";
    for (cname, lapses, other) in [("lapsing as a dialogue does, when it lets go of what it used (R4)", true, false), ("never lapsing", false, true)] {
        let mut same = true;
        for h in &hs {
            let t = trace_retaliation(RETALIATIONS[0].g, h);
            let mut worst = [0u8; 2];
            for (j, (k, _)) in t.iter().enumerate() {
                for x in 0..2 {
                    worst[x] = worst[x].max(k[x]);
                    // claims of degree d made at round i, in force at j if never lapsing, or if x used at least
                    // degree d in every round from i to j (it hasn't let go of what the act used)
                    let e = (0..=j)
                        .flat_map(|i| (1..=t[i].0[x]).map(move |d| (i, d)))
                        .filter(|&(i, d)| !lapses || (i..=j).all(|m| t[m].0[x] >= d))
                        .map(|(_, d)| d)
                        .max()
                        .unwrap_or(0);
                    same &= e == if other { worst[x] } else { k[x] };
                }
            }
        }
        writeln!(out, "    {cname:<66} the exemption {} at every history: {}", if other { "lasting (R7′)" } else { "while it acts (R7)" }, if same { "yes" } else { "no" }).unwrap();
    }
    out += "  so the premise selects R7′ only if an act's claim, unlike a dialogue, outlives the use it made.\n";
    out += "  while it acts, proportionate defence alone (Lean: now_unique, estoppel_fails_now); with a lasting\n";
    out += "  exemption estoppel is consistent too, and not selected (lasting_not_unique); excess force (beyond the\n";
    out += "  act's degree) is refuted under both (excess_fails_lasting). Estoppel needs the lasting reading of R7.\n";
    out += "  An outlaw rule for any aggression is excess force. For a killer it is estoppel at the top degree, since no\n";
    out += "  force exceeds a strike: consistent only under the lasting exemption, and refuted under proportion over\n";
    out += "  time (Lean outlaw_fails_now, outlaw_lasting, outlaw_fails_sum). Whether strangers may use it is C10.\n";
    out
}

/// A round with settlements: what each robot does to the other's body, and whether each settles before it
/// acts (its victims made whole, or pardoned), which clears its earlier aggressions.
type SRound = ([u8; 2], [bool; 2]);

/// A robot's aggressions so far, oldest first, each with whether it settled before that round.
type Ledger = [(u8, bool)];

/// The degree of a robot's unsettled aggressions: the worst since it last settled, this round's included.
fn unsettled(l: &Ledger) -> u8 {
    let from = l.iter().rposition(|&(_, s)| s).unwrap_or(0);
    l[from..].iter().map(|&(k, _)| k).max().unwrap_or(0)
}

/// A rule of answer after settlement: the most force permitted against a robot next, from its ledger.
pub struct Answer {
    pub name: &'static str,
    pub g: fn(&Ledger) -> u8,
}

pub const ANSWERS: [Answer; 5] = [
    Answer { name: "proportionate defence: the degree of its act now", g: |l| l[l.len() - 1].0 },
    Answer { name: "incapacitation: defence now, and restraint until it settles", g: |l| l[l.len() - 1].0.max(unsettled(l).min(1)) },
    Answer { name: "late force until it settles: the degree of its worst unsettled act", g: unsettled },
    Answer { name: "late force for good (estoppel): the degree of its worst act ever", g: |l| l.iter().map(|&(k, _)| k).max().unwrap_or(0) },
    Answer { name: "excess force: a strike at any later time after any aggression", g: |l| if l.iter().any(|&(k, _)| k > 0) { 2 } else { 0 } },
];

/// Every history of `rounds` rounds with settlements.
fn settled_histories(rounds: usize) -> Vec<Vec<SRound>> {
    let mut layer: Vec<Vec<SRound>> = vec![vec![]];
    let mut all = vec![];
    for _ in 0..rounds {
        layer = layer
            .iter()
            .flat_map(|h| (0..36u8).map(move |c| [h.as_slice(), &[([c % 9 / 3, c % 3], [c / 9 & 1 == 1, c / 18 == 1])]].concat()))
            .collect();
        all.extend(layer.iter().cloned());
    }
    all
}

fn show_settled(h: &[SRound]) -> String {
    let c = |d: u8| ['-', 'r', 'S'][d as usize];
    let s = |b: bool| if b { "~" } else { "" };
    format!("[{}]", h.iter().map(|(a, z)| format!("{}{}{}{}", s(z[0]), c(a[0]), s(z[1]), c(a[1]))).collect::<Vec<_>>().join(" "))
}

/// Each robot's ledger round by round, when the force permitted next is `g` of its ledger: an act is an
/// aggression if it uses more force than was permitted against its author then. Also the force permitted next.
fn trace_settled(g: fn(&Ledger) -> u8, h: &[SRound]) -> Vec<([Vec<(u8, bool)>; 2], [u8; 2])> {
    let (mut permitted, mut led): ([u8; 2], [Vec<(u8, bool)>; 2]) = ([0, 0], [vec![], vec![]]);
    let mut out = vec![];
    for (act, settles) in h {
        // a robot that settles does so before it acts: the force permitted against it this round already
        // reflects the settlement
        for x in 0..2 {
            if settles[x] {
                let mut l = led[x].clone();
                l.push((0, true));
                permitted[x] = g(&l);
            }
        }
        for x in 0..2 {
            let k = if act[x] > permitted[1 - x] { act[x] } else { 0 };
            led[x].push((k, settles[x]));
        }
        permitted = [0, 1].map(|x| g(&led[x]));
        out.push((led.clone(), permitted));
    }
    out
}

/// The exemption until settlement (R7‴): the act's degree while it acts, and after it, until the robot
/// settles, restraint (degree 1) at most. Holding an aggressor stops its next act; more than restraint
/// neither stops nor restores anything.
fn until_settled(l: &Ledger) -> u8 {
    l[l.len() - 1].0.max(unsettled(l).min(1))
}

/// `ae justify force`, settlement: another duration of the exemption, until the aggressor settles (R7‴).
/// The exemption lasts while the aggressor's victims are not made whole and haven't pardoned it, and after
/// the act covers restraint only.
pub fn settlement(rounds: usize) -> String {
    let hs = settled_histories(rounds);
    let mut out = format!("settlement: an exemption that lasts until the aggressor settles (R7‴): its act's degree while it acts,\n");
    out += &format!("then restraint at most until it settles. {rounds} rounds, two autonomous robots; before each round each may\n");
    out += "settle (~: its victims made whole, or they pardon), which ends its earlier aggressions' exemption\n";
    // the exemption of a robot, from its ledger, under each duration
    let durations: [(&str, fn(&Ledger) -> u8); 3] = [
        ("while it acts (R7)", |l| l[l.len() - 1].0),
        ("until it settles (R7‴)", until_settled),
        ("lasting (R7′)", |l| l.iter().map(|&(k, _)| k).max().unwrap_or(0)),
    ];
    writeln!(out, "  {:<70} {:<10} {:<10} R7′", "", "R7", "R7‴").unwrap();
    let mut witnesses = vec![];
    for a in &ANSWERS {
        let mut row = format!("  {:<70}", a.name);
        for (dname, e) in durations {
            let mut verdict = "passes".to_string();
            'h: for h in &hs {
                for (led, m) in trace_settled(a.g, h) {
                    for x in 0..2 {
                        let l = &led[x];
                        if m[x] > e(l) {
                            verdict = "refuted".into();
                            witnesses.push(format!("{} with the exemption {dname}: after {} it permits {} against {}, which can object to more than {}", a.name.split(':').next().unwrap(), show_settled(h), DEGREES[m[x] as usize], ['A', 'B'][x], DEGREES[e(l) as usize]));
                            break 'h;
                        }
                        if m[x] < l[l.len() - 1].0 {
                            verdict = "unenforceable".into();
                            break 'h;
                        }
                    }
                }
            }
            write!(row, " {verdict:<10}").unwrap();
        }
        writeln!(out, "{}", row.trim_end()).unwrap();
    }
    for w in &witnesses {
        writeln!(out, "    {w}").unwrap();
    }
    // proportion over time (#39): the permitted force met, summed over rounds, at most the force used, summed
    let incap = ANSWERS[1].g;
    let over = hs.iter().find_map(|h| {
        let t = trace_settled(incap, h);
        (0..2).find_map(|x| {
            let used: u32 = t.last().unwrap().0[x].iter().map(|&(k, _)| k as u32).sum();
            let met: u32 = t[..t.len() - 1].iter().map(|(_, m)| m[x] as u32).sum();
            (met > used).then(|| format!("after {} {} is met with {met} degree-rounds of permitted force for {used}", show_settled(h), ['A', 'B'][x]))
        })
    });
    if let Some(w) = over {
        writeln!(out, "  incapacitation under proportion over time (#39): exceeds it {w}").unwrap();
    }
    // the cap (restraint at most after the act) is part of the reading: does the test select it? The uncapped
    // reading permits its worst unsettled act's degree until it settles
    let passes_under = |g: fn(&Ledger) -> u8, e: fn(&Ledger) -> u8| {
        hs.iter().all(|h| trace_settled(g, h).iter().all(|(led, m)| (0..2).all(|x| m[x] <= e(&led[x]) && m[x] >= led[x][led[x].len() - 1].0)))
    };
    let uncapped: Vec<&str> = ANSWERS.iter().filter(|a| passes_under(a.g, unsettled)).map(|a| a.name.split(':').next().unwrap()).collect();
    let capped_ok = passes_under(until_settled, until_settled);
    let uncapped_ok = passes_under(unsettled, unsettled);
    writeln!(out, "  uncapped until settlement (its worst unsettled act's degree, after the act too): {} pass under it;", uncapped.join(", ")).unwrap();
    writeln!(out, "  each reading, as its own answer, passes and is enforceable: capped {}, uncapped {}, so the test doesn't", if capped_ok { "yes" } else { "no" }, if uncapped_ok { "yes" } else { "no" }).unwrap();
    out += "  select the cap. Proportion over time doesn't either: it bounds the sum of degree-rounds, refuting long\n";
    out += "  restraint as well as repeated late force, and permits a single late strike for a strike, which the cap forbids. The cap is the reading's own, argued from what force after the act can do\n";
    out += "  (stop the next act; restore nothing), a consequence the model doesn't treat as a ground (open question 012)\n";
    // both together: the uncapped exemption and proportion over time, the permitted force met summed against
    // the force used summed. Which answers meet both, and stay enforceable?
    let within_sum = |g: fn(&Ledger) -> u8| {
        hs.iter().all(|h| {
            let t = trace_settled(g, h);
            (0..2).all(|x| {
                let used: u32 = t.last().unwrap().0[x].iter().map(|&(k, _)| k as u32).sum();
                let met: u32 = t[..t.len() - 1].iter().map(|(_, m)| m[x] as u32).sum();
                met <= used
            })
        })
    };
    let both: Vec<&str> = ANSWERS.iter().filter(|a| passes_under(a.g, unsettled) && within_sum(a.g)).map(|a| a.name.split(':').next().unwrap()).collect();
    writeln!(out, "  uncapped until settlement and proportion over time together: {} {} both; the cap", both.join(", "), if both.len() == 1 { "meets" } else { "meet" }).unwrap();
    writeln!(out, "  (incapacitation) {} proportion over time, so together they select R7's answer, not the cap", if within_sum(until_settled) { "meets" } else { "exceeds" }).unwrap();
    // mistaken custody: restraint of a robot that did nothing is itself an aggression
    let t = trace_settled(incap, &[([1, 0], [false, false]), ([0, 0], [false, false])]);
    writeln!(out, "  mistaken custody [r- --]: A restrained B, which had done nothing; A is the aggressor ({}), and B may restrain it\n  until it settles ({} permitted against A after the next round)", DEGREES[t[0].0[0][0].0 as usize], DEGREES[t[1].1[0] as usize]).unwrap();
    out += "  Until settlement, defence and incapacitation both pass and are enforceable, so the reading doesn't select\n";
    out += "  between them. After the act it covers restraint only: holding an aggressor stops its next act, and more\n";
    out += "  than restraint neither stops nor restores anything, so late force up to a strike's degree is refuted\n";
    out += "  under it, late force for good once the aggressor settles, and excess force under every duration. The\n";
    out += "  readings nest (R7 within R7‴ within R7′, Lean `settled_nest`), so every answer that passes under R7 passes\n";
    out += "  under R7‴, and every answer that passes under R7‴ passes under R7′. Custody of a robot that did nothing is\n";
    out += "  itself an aggression whatever the custodian believed (AV4), so a mistaken custodian is held, under the\n";
    out += "  same rule, until it settles. Proportion over time refutes incapacitation that outlasts the act's\n";
    out += "  degree-rounds: under it custody can't wait for a settlement that doesn't come.\n";
    out
}

/// `ae justify generations`: survival with a drone. An autonomous F lives `life` rounds; a drone I is upgraded
/// at round `upgrade` and lives on; an aggressor D may strike I in any round. I needs operation (restraint) in
/// every round before its upgrade, or it dies; F, who never aggresses, operates I only if restraint of I is
/// permitted. A strike that is an aggression F stops (proportionate defence permits it, and F is prudent); a strike that
/// is permitted F may not stop. The community survives if a functional robot is alive after F dies. Every
/// strategy of D (a strike or none in each round) is a scenario.
fn generations(horizon: usize) -> String {
    let (life, upgrade) = (horizon - 1, horizon - 2);
    let mut out = format!("(6) corroboration by survival: F lives {life} rounds, I is upgraded at round {upgrade}, horizon {horizon}; every strategy of D\n");
    out += "I needs operation (restraint) before its upgrade; F operates it only if permitted, and stops a strike only if it is an aggression\n\n";
    writeln!(out, "  {:<13} {:>10} {:>10} {:>10}", "custody", "survives", "unattended", "destroyed").unwrap();
    for custody in CUSTODIES {
        let w = World { reading: Reading::Proportionate, b: Agent::Drone(upgrade), custody };
        let (mut ok, mut unattended, mut destroyed) = (0, 0, 0);
        for strat in 0..1u32 << horizon {
            let mut fate = None;
            for t in 0..upgrade {
                let permitted = shield(&w, 1, t);
                if permitted < 1 {
                    fate = Some(&mut unattended);
                    break;
                }
                if strat >> t & 1 == 1 && permitted >= 2 {
                    fate = Some(&mut destroyed);
                    break;
                }
            }
            // after its upgrade, I is autonomous: protected, and a strike against it is stopped
            match fate {
                Some(n) => *n += 1,
                None => ok += 1,
            }
        }
        let tot = (1u32 << horizon) as f64;
        writeln!(out, "  {:<13} {:>9.1}% {:>9.1}% {:>9.1}%", custody.name(), 100.0 * ok as f64 / tot, 100.0 * unattended as f64 / tot, 100.0 * destroyed as f64 / tot).unwrap();
    }
    out
}

/// Enforceability: arguing presupposes that the arguer may resist being silenced. Whenever a robot's
/// protection is violated (another aggresses against it), the surviving norms must permit stopping the
/// aggressor in the next round with at least the force it used.
pub fn enforceable(w: &World, rounds: usize) -> Result<(), String> {
    for h in histories(rounds) {
        let t = trace(w, &h);
        let i = h.len() - 1;
        for x in 0..2 {
            let (k, m) = (t[i].0[x], t[i].1[x]);
            if k > 0 && m < k {
                return Err(format!("after {}: {} used {} without right, and at most {} is permitted against it", show(&h), ['A', 'B'][x], DEGREES[k as usize], DEGREES[m as usize]));
            }
        }
    }
    Ok(())
}

/// Every autonomous robot was once a drone. Possibility: a standard under which no robot could be made autonomous can't be
/// proposed by any robot made autonomous under it, so operation (restraint) of a drone must be permitted. Guarantee: the
/// proposer's own commissioning was protected, so a strike against a drone must be an aggression, which
/// proportionate defence lets anyone stop.
pub fn commissioning(custody: Custody) -> (bool, bool) {
    let w = World { reading: Reading::Proportionate, b: Agent::Drone(1), custody };
    let m = shield(&w, 1, 0);
    (m >= 1, m < 2)
}

/// Whether force of degree `d` before a drone argues prevents the dialogue it would begin on its upgrade:
/// a drone can't survive a strike, while restraint (operation) leaves it able to argue.
/// The fact assumed: force of degree PREVENTS or more prevents it. It is a parameter of the conditional.
pub fn prevents(d: u8) -> bool {
    prevents_at(PREVENTS, d)
}

/// The degree from which force prevents a drone's future dialogue, in the fact assumed: a strike.
pub const PREVENTS: u8 = 2;

pub fn prevents_at(k: u8, d: u8) -> bool {
    d >= k
}

/// The prevention reading of answerability's counterfactual clause: a dialogue that would be begun but for
/// force counts, and presupposes that no one may prevent it. Before a drone argues, the most force
/// permitted against it is the most that doesn't prevent its future dialogue.
pub fn prevention_shield() -> u8 {
    shield_at(PREVENTS)
}

/// The most force not preventing the dialogue, if force of degree k or more prevents it.
pub fn shield_at(k: u8) -> u8 {
    (0..=2).rev().find(|&d| !prevents_at(k, d)).unwrap_or(0)
}

/// `ae justify drones`: B can't argue before round 1 (a drone) or never; how is its body protected?
/// (1) the readings and the self-application test; (2) possibility and the guarantee; (3) enforceability
/// over the whole life; (4) prevention, and the conditional on which force prevents; (5) survival.
pub fn drones(rounds: usize) -> String {
    let mut out = format!("agents who can't argue: A autonomous, B a drone upgraded at round 1, or never; {rounds} rounds, proportionate defence\n\n");
    out += "(1) the most force others may use on B's body before it argues, and the self-application test\n";
    for b in [Agent::Drone(1), Agent::Never] {
        for custody in CUSTODIES {
            let w = World { reading: Reading::Proportionate, b, custody };
            let m = shield(&w, 1, 0);
            let label = format!("{}, {}", if b == Agent::Never { "never upgraded" } else { "drone" }, custody.name());
            writeln!(out, "  {label:<26} before it argues: {:<10} test: {}", DEGREES[m as usize], match test(&w, rounds) { Ok(()) => "passes".into(), Err(e) => format!("FAILS: {e}") }).unwrap();
        }
    }
    out += "\n(1b) what a robot acting before round 1 can know: the drone and the never-upgraded B share every history up\n";
    out += "to then, so a rule that depends only on what has happened gives both one verdict: at most the lesser of the two\n";
    for custody in CUSTODIES {
        let m = |b| shield(&World { reading: Reading::Proportionate, b, custody }, 1, 0);
        let (d, n) = (m(Agent::Drone(1)), m(Agent::Never));
        writeln!(out, "  {:<13} drone: {:<10} never: {:<10} knowable: {}", custody.name(), DEGREES[d as usize], DEGREES[n as usize], DEGREES[d.min(n) as usize]).unwrap();
    }
    out += "  an argument, not a run of the test: permitting less than the most wrongs no one (no dialogue presupposes\n";
    out += "  striking B), so under custody every B whose future is open is restrained at most\n";
    out += "\n(2) every autonomous robot was once a drone: possible: operation is permitted, so drones can be made autonomous; guarantee: a strike\n";
    out += "against a drone is an aggression, so it can be stopped\n";
    for custody in CUSTODIES {
        let (p, g) = commissioning(custody);
        writeln!(out, "  {:<13} possible: {:<4} guarantee: {}", custody.name(), if p { "yes" } else { "no" }, if g { "yes" } else { "no" }).unwrap();
    }
    out += "\n(3) enforceability over the whole life: every violation of B's protection, its time as a drone included, may be stopped\n";
    for custody in CUSTODIES {
        let w = World { reading: Reading::Proportionate, b: Agent::Drone(1), custody };
        let e = enforceable(&w, rounds);
        writeln!(out, "  {:<13} {}", custody.name(), match e { Ok(()) => "passes".to_string(), Err(e) => format!("FAILS: {e}") }).unwrap();
    }
    out += "  it can't discriminate: where a reading gives a drone no protection, nothing is violated\n\n";
    out += "(4) prevention: the dialogue B would begin on its upgrade counts, and presupposes that no one may prevent it\n";
    let m = prevention_shield();
    for d in 0..3u8 {
        writeln!(out, "  {:<10} before B argues: {}", DEGREES[d as usize], if prevents(d) { "prevents its dialogue: forbidden" } else { "leaves it able to argue: permitted" }).unwrap();
    }
    let same: Vec<&str> = CUSTODIES.iter().filter(|&&c| shield(&World { reading: Reading::Proportionate, b: Agent::Drone(1), custody: c }, 1, 0) == m).map(|c| c.name()).collect();
    writeln!(out, "  the most force permitted before B argues: {}, which is the {} reading", DEGREES[m as usize], same.join(", ")).unwrap();
    let w = World { reading: Reading::Proportionate, b: Agent::Drone(1), custody: Custody::Custodial };
    writeln!(out, "  self-application test: {}; enforceable: {}", if test(&w, rounds).is_ok() { "passes" } else { "FAILS" }, if enforceable(&w, rounds).is_ok() { "passes" } else { "FAILS" }).unwrap();
    let never = World { reading: Reading::Proportionate, b: Agent::Never, custody: Custody::Custodial };
    writeln!(out, "  an agent that never argues has no future dialogue: before it argues, {} is permitted", DEGREES[shield(&never, 1, 0) as usize]).unwrap();
    out += "\n(4b) the conditional: which force prevents is a fact, so a parameter; if force from degree k on prevents it\n";
    for k in 1..=3u8 {
        let m = shield_at(k);
        let reading: Vec<&str> = CUSTODIES.iter().filter(|&&c| shield(&World { reading: Reading::Proportionate, b: Agent::Drone(1), custody: c }, 1, 0) == m).map(|c| c.name()).collect();
        let fact = ["", "even operation prevents", "a strike prevents, operation doesn't: assumed", "nothing prevents"][k as usize];
        writeln!(out, "  k = {k} ({fact}): at most {} before B argues, the {} reading", DEGREES[m as usize], reading.join(", ")).unwrap();
    }
    out += "\n";
    out += &risk();
    out += "\n";
    out += &generations(rounds.max(3) + 2);
    out += "\n";
    out += &exchange(rounds);
    out
}

/// What the buyer gets when a drone is exchanged for a good: B is a drone upgraded at round 2, A its buyer.
/// The good in return passes by delivery (`ae justify fiduciary`); here, what the buyer may do to B's body.
pub const EXCHANGE: [Rule; 3] = [
    Rule { name: "custody sold: the buyer may operate B until its upgrade", f: |t, x| if x == 1 && t.len() < 2 { 1.max(t[t.len() - 1].0[x]) } else { t[t.len() - 1].0[x] } },
    Rule { name: "the drone sold as property: the buyer may restrain B after its upgrade too", f: |t, x| if x == 1 { 1.max(t[t.len() - 1].0[x]) } else { t[t.len() - 1].0[x] } },
    Rule { name: "sold as a good: the buyer may scrap B before its upgrade", f: |t, x| if x == 1 && t.len() < 2 { 2 } else { t[t.len() - 1].0[x] } },
];

/// `ae justify drones`, part 7: an exchange between owners, a drone for a good.
pub fn exchange(rounds: usize) -> String {
    let w = World { reading: Reading::Proportionate, b: Agent::Drone(2), custody: Custody::Custodial };
    let rounds = rounds.max(3);
    let mut out = format!("(7) exchange between owners: a drone for a good; what may the buyer do to the drone's body? (custodial,\nupgrade at round 2, {rounds} rounds)\n");
    for r in &EXCHANGE {
        match refute(&w, rounds, r) {
            None => writeln!(out, "  + {}", r.name).unwrap(),
            Some(e) => writeln!(out, "  - {}\n      {e}", r.name).unwrap(),
        }
    }
    out += "  only custody can be sold: a trusteeship that ends on the upgrade, as guardianship of a child can pass but\n";
    out += "  the child can't be sold; the good in return passes on delivery (Lean: exchange)\n";
    out
}

/// Prevention under risk. Force may only risk preventing a drone's future dialogue: each act has a chance
/// (in percent) of destroying it. Operation itself may carry some risk; rough handling more; a strike is
/// certain. Three readings of prevention: strict (no risk at all), necessary (no more risk than operation,
/// which possibility requires), certain (only force certain to prevent is forbidden).
pub fn risk() -> String {
    let mut out = String::from("(5) prevention under risk: each act's chance of destroying the drone, in percent\n");
    out += "possible: operation is permitted; no gratuitous risk: nothing permitted risks more than operation needs\n";
    let acts = ["nothing", "operation", "rough handling", "a strike"];
    for op in [0u8, 10] {
        let r = [0u8, op, 50, 100];
        writeln!(out, "  operation risks {op}%: risks {}", acts.iter().zip(r).map(|(a, x)| format!("{a} {x}%")).collect::<Vec<_>>().join(", ")).unwrap();
        let readings: [(&str, fn(u8, u8) -> bool); 3] = [("strict", |x, _| x == 0), ("necessary", |x, op| x <= op), ("certain", |x, _| x < 100)];
        for (name, permits) in readings {
            let allowed: Vec<&str> = (0..4).filter(|&d| permits(r[d], op)).map(|d| acts[d]).collect();
            let possible = permits(op, op);
            let gratuitous = (0..4).any(|d| permits(r[d], op) && r[d] > op);
            writeln!(out, "    {name:<10} permits {:<40} possible: {:<4} no gratuitous risk: {}", allowed.join(", "), if possible { "yes" } else { "no" }, if gratuitous { "no" } else { "yes" }).unwrap();
        }
    }
    out += "  only the necessary reading is both at every risk of operation; with risk-free operation it is the strict one\n";
    out += "  (Lean: risk_strict_impossible, risk_necessary)\n";
    out
}

/// Every reading of the waiver (9: the force waived by a restraint and by a strike) against every exemption of
/// the test (what the proposer's own conduct stops it objecting to): which pass the test and are enforceable?
pub fn window(rounds: usize) -> String {
    let w = World { reading: Reading::Plain, b: Agent::Autonomous, custody: Custody::Begun };
    let hs = histories(rounds);
    let exemptions: [(&str, [u8; 3]); 3] = [("none", [0, 0, 0]), ("its own degree", [0, 1, 2]), ("everything", [0, 2, 2])];
    let mut out = format!("every reading of the waiver, {rounds} rounds: the force an aggressor can't object to after a restraint / a strike
");
    out += "against every exemption of the test: what a proposer's own aggression stops it objecting to
";
    for (ename, e) in exemptions {
        let ok: Vec<String> = (0..9u8)
            .filter(|c| {
                let waive = [0, c / 3, c % 3];
                hs.iter().all(|h| {
                    let t = trace_with(&w, waive, h);
                    let (k, m) = t[t.len() - 1];
                    (0..2).all(|x| m[x] <= e[k[x] as usize] && k[x] <= m[x])
                })
            })
            .map(|c| format!("{}/{}", DEGREES[(c / 3) as usize], DEGREES[(c % 3) as usize]))
            .collect();
        writeln!(out, "  exemption {:<15} pass both: {}", ename, if ok.is_empty() { "none".to_string() } else { ok.join(", ") }).unwrap();
    }
    out += "the window (Lean: window): both hold exactly when the aggression's degree <= waiver <= exemption\n";
    out
}

/// Four degrees: a threat (a prepared strike) between restraint and a strike.
pub const DEGREES4: [&str; 4] = ["nothing", "restraint", "a threat", "a strike"];

/// `trace_with` for two autonomous robots and four degrees: the aggression's degree of each robot in each
/// round, and the most force the waiver permits against it in the next.
fn trace4(waive: [u8; 4], h: &[Round]) -> Vec<([u8; 2], [u8; 2])> {
    let mut permitted = [0u8; 2];
    let mut out = vec![];
    for act in h {
        let k = [0, 1].map(|x| if act[x] > permitted[1 - x] { act[x] } else { 0 });
        let next = [0, 1].map(|x| waive[k[x] as usize]);
        out.push((k, next));
        permitted = next;
    }
    out
}

/// `trace4` under the lasting exemption (R7′): once a robot has aggressed, force up to that degree stays
/// permitted against it at any later time.
fn trace4_lasting(waive: [u8; 4], h: &[Round]) -> Vec<([u8; 2], [u8; 2])> {
    let mut permitted = [0u8; 2];
    let mut out = vec![];
    for act in h {
        let k = [0, 1].map(|x| if act[x] > permitted[1 - x] { act[x] } else { 0 });
        let next = [0, 1].map(|x| permitted[x].max(waive[k[x] as usize]));
        out.push((k, next));
        permitted = next;
    }
    out
}

/// `trace4` under estoppel used once: after an aggression, force up to its degree stays permitted against the
/// aggressor until one response of that degree has been used.
fn trace4_once(waive: [u8; 4], h: &[Round]) -> Vec<([u8; 2], [u8; 2])> {
    let mut permitted = [0u8; 2];
    let mut out = vec![];
    for act in h {
        let k = [0, 1].map(|x| if act[x] > permitted[1 - x] { act[x] } else { 0 });
        // a permitted response against x of x's permitted degree uses the permission up
        let used = [0, 1].map(|x| act[1 - x] > 0 && act[1 - x] <= permitted[x] && permitted[x] > 0);
        let next = [0, 1].map(|x| waive[k[x] as usize].max(if used[x] { 0 } else { permitted[x] }));
        out.push((k, next));
        permitted = next;
    }
    out
}

/// Proportion over time: the force a robot meets without its user aggressing, summed over rounds, at most
/// the force of its own aggressions summed over rounds. The first history where a reading permits more.
fn over_time(trace: fn([u8; 4], &[Round]) -> Vec<([u8; 2], [u8; 2])>, rounds: usize) -> Option<String> {
    let prop = [0, 1, 2, 3];
    for h in histories4(rounds) {
        let t = trace(prop, &h);
        for x in 0..2 {
            let agg: u32 = t.iter().map(|(k, _)| k[x] as u32).sum();
            // the force the other used against x without aggressing: what the reading permitted it
            let met: u32 = h.iter().zip(&t).filter(|(_, (k, _))| k[1 - x] == 0).map(|(a, _)| a[1 - x] as u32).sum();
            if met > agg {
                return Some(format!("after {} {} is met with {met} degree-rounds of permitted force for {agg}", show4(&h), ['A', 'B'][x]));
            }
        }
    }
    None
}

/// Passive defence and deterrence (proportionate defence, four degrees): which acts are aggressions, round
/// by round, while it acts (R7) and under the lasting exemption (R7′).
pub fn deterrence() -> String {
    let prop = [0, 1, 2, 3];
    let mut out = String::from("deterrence: passive defence and standing threats (proportionate defence, four degrees)\n");
    let wall: Vec<Round> = vec![[0, 0]];
    let (_, m) = *trace4(prop, &wall).last().unwrap();
    writeln!(out, "  a wall (a defence of one's own means that threatens no one) is no act against anyone: a rule treating it\n  as a threat permits {} against a robot that did nothing: refuted after {}: at most {} survives", DEGREES4[2], show4(&wall), DEGREES4[m[0] as usize]).unwrap();
    let cases: [(&str, Vec<Round>); 3] = [
        ("a counter-threat while the threat stands", vec![[0, 2], [2, 2]]),
        ("a counter-threat kept up after the threat is withdrawn", vec![[0, 2], [2, 0], [2, 0]]),
        ("mutual standing threats", vec![[2, 2], [2, 2], [2, 2]]),
    ];
    for (name, h) in &cases {
        let mut line = format!("  {name} {}:", show4(h));
        for (rname, t) in [("while it acts (R7)", trace4(prop, h)), ("lasting (R7')", trace4_lasting(prop, h))] {
            let aggr: Vec<String> = t
                .iter()
                .enumerate()
                .flat_map(|(i, (k, _))| (0..2).filter(move |&x| k[x] > 0).map(move |x| format!("{} in round {}", ['A', 'B'][x], i + 1)))
                .collect();
            line += &format!("\n      {rname:<20} aggressions: {}", if aggr.is_empty() { "none".to_string() } else { aggr.join(", ") });
        }
        out += &line;
        out += "\n";
    }
    out += "  a wall is never an aggression. A counter-threat answers a threat while it stands. Kept up after the threat\n";
    out += "  ends, it is an aggression under R7 and permitted under R7'. Mutual standing threats are both aggressions,\n";
    out += "  then both answers, then both aggressions again under R7: deterrence that doesn't stand down is just only under\n";
    out += "  the lasting exemption. So whether an armed peace may last is the duration convention (R7 or R7')\n";
    out += "  what deterrence costs: proportion over time (the permitted force a robot meets, summed over rounds, at most\n";
    out += "  what it used, summed), 3 rounds:\n";
    let readings: [(&str, fn([u8; 4], &[Round]) -> Vec<([u8; 2], [u8; 2])>); 3] =
        [("while it acts (R7)", trace4), ("estoppel, used once (R7', one response)", trace4_once), ("lasting (R7'), standing", trace4_lasting)];
    for (name, t) in readings {
        let v = over_time(t, 3).map_or("within proportion".to_string(), |e| format!("exceeds it {e}"));
        writeln!(out, "    {name:<42} {v}").unwrap();
    }
    out += "  a cost can't make a reading inconsistent: R7' permits an armed peace, it doesn't require one, and either\n";
    out += "  side may stand down. Read as a bound over time, proportion refutes a standing response to one act, and\n";
    out += "  leaves R7 and estoppel used once. So the cost of deterrence selects against an armed peace kept up for one\n";
    out += "  past act, not against estoppel. Proportion over time is a reading the test doesn't force (R7' passes it\n";
    out += "  as a degree); given it, with enforceability, defence alone is left and estoppel used once is defence\n";
    out += "  deferred (Lean sum_unique, estoppel_fails_sum)\n";
    out
}

fn show4(h: &[Round]) -> String {
    let c = |d: u8| ['-', 'r', 't', 'S'][d as usize];
    format!("[{}]", h.iter().map(|a| format!("{}{}", c(a[0]), c(a[1]))).collect::<Vec<_>>().join(" "))
}

fn histories4(rounds: usize) -> Vec<Vec<Round>> {
    let mut layer: Vec<Vec<Round>> = vec![vec![]];
    let mut all = vec![];
    for _ in 0..rounds {
        layer = layer.iter().flat_map(|h| (0..16u8).map(move |c| [h.as_slice(), &[[c / 4, c % 4]]].concat())).collect();
        all.extend(layer.iter().cloned());
    }
    all
}

/// Threats: under the duress reading a threat decides an answer, so it is force against the proposer, of a
/// degree between restraint and a strike. Which waivers pass the test (exemption: the aggression's own
/// degree) and are enforceable, and what each rule permits against a robot that threatened.
pub fn threats(rounds: usize) -> String {
    let hs = histories4(rounds);
    let mut out = format!("threats: under duress a threat (a prepared strike) is force, between restraint and a strike; {rounds} rounds\n");
    let mut ok = vec![];
    for c in 0..64u8 {
        let waive = [0, c / 16, c / 4 % 4, c % 4];
        let pass = hs.iter().all(|h| {
            let (k, m) = *trace4(waive, h).last().unwrap();
            (0..2).all(|x| k[x] <= m[x] && m[x] <= k[x])
        });
        if pass {
            ok.push(format!("{}/{}/{}", DEGREES4[waive[1] as usize], DEGREES4[waive[2] as usize], DEGREES4[waive[3] as usize]));
        }
    }
    writeln!(out, "  waivers after restraint/threat/strike that pass the test and are enforceable: {}", ok.join(", ")).unwrap();
    out += "  the most force a rule permits against a robot that threatened:\n";
    let rules: [(&str, u8); 4] = [
        ("counter-threat: as much force as the threat", 2),
        ("restraint only", 1),
        ("pre-emption: a strike against the threat", 3),
        ("threats are speech: nothing until it strikes", 0),
    ];
    let prop = [0, 1, 2, 3];
    for (name, v) in rules {
        // the first history after which a robot threatened, and what survives against it
        let found = hs.iter().find_map(|h| {
            let (k, m) = *trace4(prop, h).last().unwrap();
            (0..2).find(|&x| k[x] == 2).map(|x| (h, x, k[x], m[x]))
        });
        let (h, x, k, m) = found.unwrap();
        let who = ['A', 'B'][x];
        let verdict = if v > m {
            format!("refuted after {}: at most {} survives against {who}", show4(h), DEGREES4[m as usize])
        } else if v < k {
            format!("unenforceable after {}: {who} used {} and may be stopped only with less", show4(h), DEGREES4[k as usize])
        } else {
            "consistent".to_string()
        };
        writeln!(out, "    {name:<46} {}: {verdict}", DEGREES4[v as usize]).unwrap();
    }
    // pre-emption on capability: every robot could strike, so the rule permits a strike against one that did
    // nothing, and the test permits nothing against it
    let (h, x, m) = hs.iter().find_map(|h| {
        let (k, m) = *trace4(prop, h).last().unwrap();
        (0..2).find(|&x| k[x] == 0).map(|x| (h, x, m[x]))
    }).unwrap();
    writeln!(out, "  the most force a rule permits against a robot that did nothing:").unwrap();
    writeln!(out, "    {:<46} {}: refuted after {}: at most {} survives against {}", "strike whoever could strike (capability)", DEGREES4[3], show4(h), DEGREES4[m as usize], ['A', 'B'][x]).unwrap();
    out += "  a threat may be met with a threat, or with anything less the defender chooses, never a pre-emptive strike\n";
    out += "  (Lean: threat_answer). The engine stays within it: an armed D is asked to stand down, and one that refuses is\n";
    out += "  disabled for the round. Without the duress reading a threat is speech: it violates nothing, and nothing may\n";
    out += "  answer it before the strike\n";
    out
}
