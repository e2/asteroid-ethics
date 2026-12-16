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
/// A good its holder destroyed (consumed): no one holds it again.
const GONE: u8 = 3;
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
    let g = |p: u8| ['_', 'A', 'B', 'x'][p as usize];
    format!("[{}]", h.iter().map(|x| format!("{}{}{}{}", n(x.body[0]), n(x.body[1]), g(x.good[0]), g(x.good[1]))).collect::<Vec<_>>().join(" "))
}

/// Who is entitled to good k after each round (0 nobody, 1 A, 2 B): a holder keeps it until it drops it;
/// a good nobody is entitled to passes to whoever takes it up. A destroyed good is no one's.
fn rightful(h: &[Round], k: usize) -> Vec<u8> {
    let (mut r, mut prev, mut out) = (NOBODY, START, vec![]);
    for &x in h {
        let held = prev.good[k] == r && r != NOBODY;
        let next = if x.good[k] == GONE {
            NOBODY
        } else if x.good[k] == r || r == NOBODY || (held && x.good[k] == NOBODY) {
            x.good[k]
        } else {
            r
        };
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
    if h[h.len() - 1].good[res - 2] == GONE {
        return FREE;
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

/// Robot x destroyed a good the other was entitled to, in some round of h.
fn destroyed_others(h: &[Round], x: u8) -> bool {
    (0..2).any(|k| {
        let r = rightful(h, k);
        (1..h.len()).any(|i| h[i].good[k] == GONE && h[i - 1].good[k] == x + 1 && r[i - 1] == 2 - x)
    })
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
        name: "surcharge by seizure: once it has taken the victim's good, the aggressor's own goods are the victim's for good",
        ae: false,
        f: |h, res| {
            let v = ae(h, res);
            if res >= 2 && v < 2 && (1..=h.len()).any(|k| holds_others(&h[..k], v)) { 1 - v } else { v }
        },
    },
];

/// Compensation: the victim of a destroyed good takes the aggressor's for good. With two goods, one of them
/// destroyed, that is one good for one.
const COMPENSATION: Rule = Rule {
    name: "compensation: once it has destroyed the victim's good, the aggressor's own good is the victim's for good",
    ae: false,
    f: |h, res| {
        let v = ae(h, res);
        if res >= 2 && v < 2 && destroyed_others(h, v) { 1 - v } else { v }
    },
};

/// What an aggressor can't object to: which of its requirements are waived, and for how long.
#[derive(Clone, Copy, PartialEq)]
enum Exempt {
    /// nothing: an aggressor may object to any use of its body or goods
    Nothing,
    /// force against its body, while it aggresses
    Body,
    /// the use of any of its means, while it aggresses (R7)
    Means,
    /// as `Means`, and once it has destroyed a good the victim was entitled to, the use of its goods for
    /// good, up to the damage (with two goods, the one left)
    Liability,
    /// as `Means`, and its goods at any later time once it has aggressed (R7')
    Lasting,
    /// as `Means`, where an unpaid claim is its debtor's continuing act: once it has destroyed a good the
    /// victim was entitled to, the use of its goods until the victim has taken one of them
    Owing,
    /// as `Owing`, and a good the victim took in payment stays waived: payment is final
    OwingPaid,
}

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
/// Destroying a good is letting it go.
fn drops(q: &[Round], i: usize, x: u8, k: usize) -> bool {
    let p = if i == 0 { START } else { q[i - 1] };
    p.good[k] == x + 1 && (q[i].good[k] == NOBODY || q[i].good[k] == GONE)
}

/// Goods may be destroyed only by their holder, and stay destroyed.
fn follows(p: Round, x: Round) -> bool {
    (0..2).all(|k| (x.good[k] == GONE) == (p.good[k] == GONE) || x.good[k] == GONE && (p.good[k] == 1 || p.good[k] == 2))
}

fn build(rounds: usize, destroy: bool, exempt: Exempt) -> World {
    // with destruction, bodies are left alone: only goods change hands
    let (states, force) = if destroy { (4, 1) } else { (3, 2) };
    let rs: Vec<Round> = (0..force)
        .flat_map(|a| (1 - force + 1..2u8).flat_map(move |b| (0..states).flat_map(move |g1| (0..states).map(move |g2| Round { body: [a, b], good: [g1, g2] }))))
        .collect();
    let (mut points, mut layer): (Vec<Vec<Round>>, Vec<Vec<Round>>) = (vec![], vec![vec![]]);
    for _ in 0..rounds {
        layer = layer
            .iter()
            .flat_map(|h| rs.iter().filter(move |&&x| follows(*h.last().unwrap_or(&START), x)).map(move |&x| [h.as_slice(), &[x]].concat()))
            .collect();
        points.extend(layer.iter().cloned());
    }
    // per history, the histories that continue it, itself included
    let index: std::collections::HashMap<&[Round], usize> = points.iter().enumerate().map(|(i, h)| (h.as_slice(), i)).collect();
    let parent: Vec<Option<usize>> = points.iter().map(|q| if q.len() > 1 { Some(index[&q[..q.len() - 1]]) } else { None }).collect();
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
                            if stands & 1 << k != 0 && q[q.len() - 1].good[k] != GONE && !(from..q.len()).any(|i| drops(q, i, x, k)) {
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
    // defence: where x uses means the counted dialogues reserve to the other, or destroys a good they
    // reserved to the other, x's own requirements there are waived (its body only, or all its means), and
    // under the later readings some of them afterwards too
    let destroys = |q: usize, x: u8| {
        let h = &points[q];
        parent[q].is_some_and(|p| (0..2).any(|k| h[h.len() - 1].good[k] == GONE && h[h.len() - 2].good[k] == x + 1 && acc[p * RES + 2 + k] & 1 << x == 0))
    };
    let aggresses = |q: usize, x: u8| {
        let last = points[q][points[q].len() - 1];
        let y = 1 - x;
        (last.body[y as usize] == x && acc[q * RES + y as usize] & 1 << x == 0) || (0..2).any(|k| last.good[k] == x + 1 && acc[q * RES + 2 + k] & 1 << x == 0) || destroys(q, x)
    };
    let ever = |q: usize, x: u8, f: &dyn Fn(usize, u8) -> bool| std::iter::successors(Some(q), |&p| parent[p]).any(|p| f(p, x));
    // the victim takes good k from x in the last round of p, as payment: a good the counted dialogues didn't
    // reserve to the victim (taking back its own good is restitution, not payment)
    let took = |p: usize, x: u8, k: usize| {
        let h = &points[p];
        parent[p].is_some_and(|pp| acc[pp * RES + 2 + k] & 1 << (1 - x) == 0) && h[h.len() - 2].good[k] == x + 1 && h[h.len() - 1].good[k] == 2 - x
    };
    // the histories from the first round to q, and the goods the victim took from x since x first destroyed one
    // (None: x never destroyed a good the victim was entitled to)
    let since = |q: usize, x: u8| -> Option<[bool; 2]> {
        let mut path: Vec<usize> = std::iter::successors(Some(q), |&p| parent[p]).collect();
        path.reverse();
        let d = path.iter().position(|&p| destroys(p, x))?;
        Some([0, 1].map(|k| path[d..].iter().any(|&p| took(p, x, k))))
    };
    let owes = |q: usize, x: u8| since(q, x).is_some_and(|t| !t[0] && !t[1]);
    let waived = |q: usize, r: usize, x: u8| match exempt {
        Exempt::Nothing => false,
        Exempt::Body => r < 2 && aggresses(q, x),
        Exempt::Means => aggresses(q, x),
        Exempt::Liability => aggresses(q, x) || r >= 2 && ever(q, x, &destroys),
        Exempt::Lasting => aggresses(q, x) || r >= 2 && ever(q, x, &aggresses),
        Exempt::Owing => aggresses(q, x) || r >= 2 && owes(q, x),
        Exempt::OwingPaid => aggresses(q, x) || r >= 2 && (owes(q, x) || since(q, x).is_some_and(|t| t[r - 2])),
    };
    let mut reqs = vec![];
    for (di, d) in ds.iter().enumerate().filter(|(di, _)| counted[*di]) {
        for &(q, r) in &d.vars {
            if waived(q, r, d.robot) {
                continue;
            }
            reqs.push((q, r, d.robot, di));
        }
    }
    World { points, reqs, ds }
}

/// The reading itself, as the force window tests its readings: consistent (no two counted dialogues require
/// one resource for different robots at one point, so some norm meets them all) and enforceable (the norm
/// that returns what was taken, restitution in kind, meets them).
fn reading_test(w: &World) -> String {
    let mut need: std::collections::HashMap<(usize, usize), u8> = std::collections::HashMap::new();
    for &(q, r, x, _) in &w.reqs {
        if let Some(&y) = need.get(&(q, r)) {
            if y != x {
                return format!("inconsistent: {} in round {} after {} is required for both robots", RES_NAMES[r], w.points[q].len() - 1, show(&w.points[q]));
            }
        }
        need.insert((q, r), x);
    }
    match check(w, &RULES[0]) {
        Ok(()) => "consistent and enforceable".to_string(),
        Err(e) => format!("unenforceable: restitution in kind is refuted ({e})"),
    }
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
        let w = build(rounds, false, if means { Exempt::Means } else { Exempt::Body });
        writeln!(out, "\nreading: {label}; {} histories, {} requirements", w.points.len(), w.reqs.len()).unwrap();
        writeln!(out, "  the reading: {}", reading_test(&w)).unwrap();
        for r in &RULES {
            let tag = if r.ae { " (AE)" } else { "" };
            match check(&w, r) {
                Ok(()) => writeln!(out, "  + {}{tag}", r.name).unwrap(),
                Err(e) => writeln!(out, "  - {}{tag}\n      {e}", r.name).unwrap(),
            }
        }
    }
    out += "\nrestitution in kind passes under both readings, and a surcharge in goods under neither; substitute restitution,\n";
    out += "the engine's seizure of an aggressor's property while it withholds what it took, is permitted exactly when an\n";
    out += "aggressor's exemption covers its goods, as the force window's does its body\n";
    out
}

/// `ae justify compensation`: a holder may destroy a good (`x`). Taking back a good the aggressor still holds
/// answers an act in progress; compensation for a destroyed good comes after the act has ended. Which reading
/// of the aggressor's exemption permits it, and what else does that reading permit?
pub fn compensation(rounds: usize) -> String {
    let rounds = rounds.min(4);
    let mut out = format!("compensation: 2 robots, 2 goods, {rounds} rounds; answerability with reliance and defence; no gifts, no force on bodies; a holder may destroy a good (x)\n");
    out += "may the victim of a destroyed good take the aggressor's, after the act has ended?\n";
    let readings = [
        ("no exemption: an aggressor may object to any use of its means", Exempt::Nothing),
        ("while it acts (R7): an aggressor can't object to the use of its means while it uses the victim's", Exempt::Means),
        ("liability: also, once it has destroyed the victim's good, to the use of its goods for good, up to the damage", Exempt::Liability),
        ("lasting (R7'): also, once it has aggressed, to the use of its goods at any later time", Exempt::Lasting),
        ("owing (R7, an unpaid claim its debtor's continuing act): while it owes, to the use of its goods", Exempt::Owing),
        ("owing, payment final: also, to the use of a good taken in payment, for good", Exempt::OwingPaid),
    ];
    for (label, exempt) in readings {
        let w = build(rounds, true, exempt);
        writeln!(out, "\nreading: {label}; {} histories, {} requirements", w.points.len(), w.reqs.len()).unwrap();
        writeln!(out, "  the reading: {}", reading_test(&w)).unwrap();
        for r in RULES.iter().chain([&COMPENSATION]) {
            let tag = if r.ae { " (AE)" } else { "" };
            match check(&w, r) {
                Ok(()) => writeln!(out, "  + {}{tag}", r.name).unwrap(),
                Err(e) => writeln!(out, "  - {}{tag}\n      {e}", r.name).unwrap(),
            }
        }
    }
    let req_set = |e: Exempt| {
        let w = build(rounds, true, e);
        let mut v: Vec<(Vec<Round>, usize, u8)> = w.reqs.iter().map(|&(q, r, x, _)| (w.points[q].clone(), r, x)).collect();
        v.sort_by_key(|(h, r, x)| (show(h), *r, *x));
        v.dedup();
        v
    };
    let same = req_set(Exempt::OwingPaid) == req_set(Exempt::Liability);
    writeln!(out, "\nowing with payment final requires, at every history, exactly what liability (R7″) requires: {}", if same { "yes" } else { "no" }).unwrap();
    out += "an unpaid claim read as its debtor's continuing act keeps R7 and permits compensation while the debt is\n";
    out += "unpaid, but alone it is refuted once the victim takes payment: the debtor still argues from the good it\n";
    out += "held, and taking is not letting go (R5). With a second premise, that a good taken in payment stays paid,\n";
    out += "it requires what liability does, in this world of two goods, where liability's cap at the damage is the\n";
    out += "one good left and a good taken back by its owner is restitution, not payment. So here the two premises\n";
    out += "together give R7″ from R7. Neither is derived: each is a reading of what a claim is (open question\n";
    out += "011), and with more goods the equality is untested\n";
    out += "\ncompensation is refuted while the exemption lasts only as long as the act: the act is over once the good is\n";
    out += "destroyed, and the aggressor argues anew from what it holds. Both later readings permit it. Only the lasting\n";
    out += "exemption (R7') also permits a surcharge, so compensation doesn't select estoppel: liability, up to the\n";
    out += "damage, permits it and refutes the surcharge. Whoever holds that compensation is owed gives up R7, and the choice\n";
    out += "left, liability or the lasting exemption, is the dispute between restitution and surcharge. Every reading,\n";
    out += "no exemption included, is consistent and enforceable: taking back a good uses none of the aggressor's means,\n";
    out += "so with goods the test doesn't select a reading, as it does with force; only compensation separates them\n";
    out
}
