//! Restitution across goods (`ae justify restitution`, ../docs/justification.md §4): two robots, their bodies and two
//! goods, under answerability with reliance and defence. Which of an aggressor's goods answer to its victim?
//!
//! A history records, each round, who controls each body and who holds each good (nobody, A, B). There are
//! no gifts: a holder lets a good go only by dropping it, so a change of holder is a taking. Dialogues count
//! as in `justify` under answerability: one begun earlier binds those begun later, actual or counterfactual;
//! robot x arguing from round s presupposes that no one else may use its body, nor a good it held at s and
//! argues from until it lets go of it; it may argue from any of the goods it holds, so every subset counts. Defence: where a robot uses means that the counted dialogues reserve to the other (it
//! aggresses), its own requirements are waived meanwhile, under one of two readings of what an aggressor
//! can't object to:
//! - **body:** force against its body (the `--defence` of `justify`);
//! - **means:** the use of any of its means, its goods included: an aggressor that uses the victim's good
//!   can't object to the victim's use of its own (the force window's exemption, with goods for force).

use std::fmt::Write;

const NOBODY: u8 = 0;
const FREE: u8 = 2;
const RES: usize = 4;
const RES_NAMES: [&str; RES] = ["A's body", "B's body", "good 1", "good 2"];

/// One round: who controls each body (0 A, 1 B) and who holds each good (0 nobody, 1 A, 2 B).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Round {
    body: [u8; 2],
    good: [u8; 2],
}

const START: Round = Round { body: [0, 1], good: [NOBODY, NOBODY] };

fn show(h: &[Round]) -> String {
    let n = |p: u8| ['A', 'B'][p as usize];
    let g = |p: u8| ['_', 'A', 'B'][p as usize];
    format!("[{}]", h.iter().map(|x| format!("{}{}{}{}", n(x.body[0]), n(x.body[1]), g(x.good[0]), g(x.good[1]))).collect::<Vec<_>>().join(" "))
}

/// Who is entitled to good k after each round (0 nobody, 1 A, 2 B): a holder keeps it until it drops it;
/// a good nobody is entitled to passes to whoever takes it up.
fn rightful(h: &[Round], k: usize) -> Vec<u8> {
    let (mut r, mut prev, mut out) = (NOBODY, START, vec![]);
    for &x in h {
        let held = prev.good[k] == r && r != NOBODY;
        let next = if x.good[k] == r || r == NOBODY || (held && x.good[k] == NOBODY) { x.good[k] } else { r };
        out.push(next);
        (r, prev) = (next, x);
    }
    out
}

/// AE's verdict: who may use resource `res` after h (0 A, 1 B, FREE anyone).
fn ae(h: &[Round], res: usize) -> u8 {
    if res < 2 {
        return res as u8;
    }
    match rightful(h, res - 2)[h.len() - 1] {
        NOBODY => FREE,
        g => g - 1,
    }
}

/// Robot x holds a good the other is entitled to at the end of h.
fn holds_others(h: &[Round], x: u8) -> bool {
    (0..2).any(|k| h[h.len() - 1].good[k] == x + 1 && rightful(h, k)[h.len() - 1] == 2 - x)
}

struct Rule {
    name: &'static str,
    ae: bool,
    f: fn(&[Round], usize) -> u8,
}

const RULES: [Rule; 3] = [
    Rule { name: "restitution in kind: the victim may take back what was taken, nothing else of the aggressor's", ae: true, f: ae },
    Rule {
        name: "substitute restitution: while the aggressor holds the victim's good, the victim may use the aggressor's own",
        ae: false,
        f: |h, res| {
            let v = ae(h, res);
            if res >= 2 && v < 2 && holds_others(h, v) { 1 - v } else { v }
        },
    },
    Rule {
        name: "punitive seizure: once it has taken the victim's good, the aggressor's own goods are the victim's for good",
        ae: false,
        f: |h, res| {
            let v = ae(h, res);
            if res >= 2 && v < 2 && (1..=h.len()).any(|k| holds_others(&h[..k], v)) { 1 - v } else { v }
        },
    },
];

struct Dialogue {
    start: isize,
    robot: u8,
    prefix: Vec<Round>,
    /// (point, resource)
    vars: Vec<(usize, usize)>,
}

struct World {
    points: Vec<Vec<Round>>,
    /// (point, resource, robot whose dialogue requires it, dialogue)
    reqs: Vec<(usize, usize, u8, usize)>,
    ds: Vec<Dialogue>,
}

/// Robot x lets go of good k between rounds i - 1 and i of q (q[-1] = START): it held it, and nobody does.
fn drops(q: &[Round], i: usize, x: u8, k: usize) -> bool {
    let p = if i == 0 { START } else { q[i - 1] };
    p.good[k] == x + 1 && q[i].good[k] == NOBODY
}

fn build(rounds: usize, means: bool) -> World {
    let rs: Vec<Round> = (0..2u8)
        .flat_map(|a| (0..2u8).flat_map(move |b| (0..3u8).flat_map(move |g1| (0..3u8).map(move |g2| Round { body: [a, b], good: [g1, g2] }))))
        .collect();
    let (mut points, mut layer): (Vec<Vec<Round>>, Vec<Vec<Round>>) = (vec![], vec![vec![]]);
    for _ in 0..rounds {
        layer = layer.iter().flat_map(|h| rs.iter().map(move |&x| [h.as_slice(), &[x]].concat())).collect();
        points.extend(layer.iter().cloned());
    }
    // per history, the histories that continue it, itself included
    let index: std::collections::HashMap<&[Round], usize> = points.iter().enumerate().map(|(i, h)| (h.as_slice(), i)).collect();
    let mut below = vec![vec![]; points.len()];
    for (qi, q) in points.iter().enumerate() {
        for k in 1..=q.len() {
            below[index[&q[..k]]].push(qi);
        }
    }
    let all: Vec<usize> = (0..points.len()).collect();
    let mut ds = vec![];
    for s in -1..rounds as isize {
        let prefixes: Vec<(&[Round], &Vec<usize>)> =
            if s < 0 { vec![(&[], &all)] } else { points.iter().enumerate().filter(|(_, h)| h.len() as isize == s + 1).map(|(i, h)| (h.as_slice(), &below[i])).collect() };
        for (prefix, cont) in prefixes {
            for x in 0..2u8 {
                let at = if s < 0 { START } else { prefix[s as usize] };
                // a robot may argue from any of the goods it holds: one dialogue per subset of them
                for stands in 0..4u8 {
                    if (0..2).any(|k| stands & 1 << k != 0 && at.good[k] != x + 1) {
                        continue;
                    }
                    let mut vars = vec![];
                    for (qi, q) in cont.iter().map(|&qi| (qi, &points[qi])) {
                        vars.push((qi, x as usize));
                        for k in 0..2 {
                            let from = (s + 1).max(0) as usize;
                            if stands & 1 << k != 0 && !(from..q.len()).any(|i| drops(q, i, x, k)) {
                                vars.push((qi, 2 + k));
                            }
                        }
                    }
                    ds.push(Dialogue { start: s, robot: x, prefix: prefix.to_vec(), vars });
                }
            }
        }
    }
    // answerability: groups by start, earlier first; a dialogue counts if every value it keeps is still
    // allowed by those counted before it
    let nvars = points.len() * RES;
    let mut acc = vec![0b111u8; nvars];
    let mut counted = vec![false; ds.len()];
    let mut i = 0;
    while i < ds.len() {
        let j = i + ds[i..].iter().take_while(|d| d.start == ds[i].start).count();
        let ok: Vec<usize> = (i..j).filter(|&k| ds[k].vars.iter().all(|&(q, r)| acc[q * RES + r] & 1 << ds[k].robot != 0)).collect();
        for &k in &ok {
            counted[k] = true;
            for &(q, r) in &ds[k].vars {
                acc[q * RES + r] &= 1 << ds[k].robot;
            }
        }
        i = j;
    }
    // defence: where x uses means the counted dialogues reserve to the other, x's own requirements there
    // are waived (its body only, or all its means)
    let aggresses = |q: usize, x: u8| {
        let last = points[q][points[q].len() - 1];
        let y = 1 - x;
        (last.body[y as usize] == x && acc[q * RES + y as usize] & 1 << x == 0) || (0..2).any(|k| last.good[k] == x + 1 && acc[q * RES + 2 + k] & 1 << x == 0)
    };
    let mut reqs = vec![];
    for (di, d) in ds.iter().enumerate().filter(|(di, _)| counted[*di]) {
        for &(q, r) in &d.vars {
            if (r < 2 || means) && aggresses(q, d.robot) {
                continue;
            }
            reqs.push((q, r, d.robot, di));
        }
    }
    World { points, reqs, ds }
}

fn check(w: &World, rule: &Rule) -> Result<(), String> {
    let bad = w.reqs.iter().filter(|&&(q, r, x, _)| (rule.f)(&w.points[q], r) != x).min_by_key(|&&(q, r, _, _)| (w.points[q].len(), q, r));
    match bad {
        None => Ok(()),
        Some(&(q, r, x, di)) => {
            let d = &w.ds[di];
            let from = if d.start < 0 { "before the first round".to_string() } else { format!("from round {} after {}", d.start, show(&d.prefix)) };
            let says = match (rule.f)(&w.points[q], r) {
                FREE => "anyone".to_string(),
                v => ['A', 'B'][v as usize].to_string(),
            };
            Err(format!(
                "{} in round {} after {}: it says {says}; but {} argues {from}, which presupposes that no one else may use {} while the dialogue goes on",
                RES_NAMES[r],
                w.points[q].len() - 1,
                show(&w.points[q]),
                ['A', 'B'][x as usize],
                RES_NAMES[r]
            ))
        }
    }
}

/// `ae justify restitution`
pub fn report(rounds: usize) -> String {
    let rounds = rounds.min(3);
    let mut out = format!("restitution: 2 robots, 2 goods, {rounds} rounds; answerability with reliance and defence; no gifts, so a change of holder is a taking\n");
    out += "which of an aggressor's goods answer to its victim, under each reading of what an aggressor can't object to?\n";
    for (label, means) in [("body (an aggressor can't object to force against its body)", false), ("means (nor to the use of its own goods while it uses the victim's)", true)] {
        let w = build(rounds, means);
        writeln!(out, "\nreading: {label}; {} histories, {} requirements", w.points.len(), w.reqs.len()).unwrap();
        for r in &RULES {
            let tag = if r.ae { " (AE)" } else { "" };
            match check(&w, r) {
                Ok(()) => writeln!(out, "  + {}{tag}", r.name).unwrap(),
                Err(e) => writeln!(out, "  - {}{tag}\n      {e}", r.name).unwrap(),
            }
        }
    }
    out += "\nrestitution in kind passes under both readings, and punishment in goods under neither; substitute restitution,\n";
    out += "the engine's seizure of an aggressor's property while it withholds what it took, is permitted exactly when an\n";
    out += "aggressor's exemption covers its goods, as the force window's does its body\n";
    out
}
