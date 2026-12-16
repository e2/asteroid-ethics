//! Priority among victims (`ae justify priority`, ../docs/premises.md #56): three robots, an aggressor A and
//! two victims, V1 (the older claim) and V2, and one or two goods of A's. Before the first round A destroyed
//! goods of each victim's worth at least all of A's goods, so under liability (R7″) A can't object to either
//! victim's use of any of them. Which order among the victims passes the test?
//!
//! A history records, each round, who holds each of A's goods (nobody, A, V1, V2); there are no gifts, so a
//! change of holder is a taking. Dialogues count as in `restitution`, under answerability: robot x arguing
//! from round s presupposes that no one else may use a good it held at s and argues from, until it lets go
//! of it (dropping it; being taken from is not letting go). A's presuppositions about its goods are waived
//! (liability). Two readings of when the waiver applies:
//! - **after counting** (as `compensation` does): A's dialogues still bind those begun later, and the waiver
//!   only removes A's requirements from what a rule must meet;
//! - **before counting**: a presupposition A can't hold binds no one, so a victim's dialogue from a good it
//!   took from A counts.

use std::fmt::Write;

const ROBOTS: usize = 3;
const NAMES: [&str; ROBOTS] = ["A", "V1", "V2"];
const NOBODY: u8 = 0;
const FREE: u8 = 9;

type Round = [u8; 2];

fn show(h: &[Round], ng: usize) -> String {
    let c = |p: u8| ['_', 'A', '1', '2'][p as usize];
    format!("[{}]", h.iter().map(|x| x[..ng].iter().map(|&p| c(p)).collect::<String>()).collect::<Vec<_>>().join(" "))
}

/// A good its holder let go of: it held it before round i, and nobody holds it after (q[-1] = start).
fn drops(q: &[Round], i: usize, x: u8, k: usize, start: Round) -> bool {
    let p = if i == 0 { start } else { q[i - 1] };
    p[k] == x + 1 && q[i][k] == NOBODY
}

/// First to collect: the first victim to take up good k is entitled to it until it lets go; until then, and
/// after, the good is free to the victims (A can't object). Returns the robot, or FREE.
fn first(h: &[Round], k: usize, start: Round) -> (u8, usize) {
    let (mut r, mut since, mut prev) = (FREE, 0, start);
    for (i, x) in h.iter().enumerate() {
        if r != FREE && prev[k] == r + 1 && x[k] == NOBODY {
            r = FREE;
        }
        if r == FREE && (x[k] == 2 || x[k] == 3) {
            (r, since) = (x[k] - 1, i);
        }
        prev = *x;
    }
    (r, since)
}

/// First to take up what A let go: a good is A's (and so, A's objection waived, free to the victims) until A
/// lets go of it; then the first victim to take it up is entitled to it until it lets go. A victim taking it
/// from A gains nothing against the other. Returns the robot, or FREE.
fn after_release(h: &[Round], k: usize, start: Round) -> u8 {
    let (mut r, mut prev) = (0u8, start);
    for x in h {
        let held = r != FREE && prev[k] == r + 1;
        if r == FREE {
            if x[k] == 2 || x[k] == 3 {
                r = x[k] - 1;
            }
        } else if held && x[k] == NOBODY {
            r = FREE;
        }
        prev = *x;
    }
    if r == 0 { FREE } else { r }
}

struct Rule {
    name: &'static str,
    /// goods in the world it applies to (0: any)
    ng: usize,
    f: fn(&[Round], usize, Round) -> u8,
}

const RULES: [Rule; 4] = [
    Rule { name: "first to collect: a victim that takes one of A's goods, from A or after A let go, keeps it", ng: 0, f: |h, k, s| first(h, k, s).0 },
    Rule { name: "first after release: a victim that takes up a good A let go keeps it; taken from A, it is no one's against the other", ng: 0, f: after_release },
    Rule { name: "by the claim's age: A's goods are V1's, the older claim, while V1 is owed (here, all of them)", ng: 0, f: |_, _, _| 1 },
    Rule {
        name: "shares: each victim keeps one of A's two goods; a second good a victim took is the other's",
        ng: 2,
        f: |h, k, s| {
            let (a, b) = (first(h, 0, s), first(h, 1, s));
            if a.0 != FREE && a.0 == b.0 {
                // the one taken later (good 2 if both at once) is the other victim's
                let later = if (b.1, 1) > (a.1, 0) { 1 } else { 0 };
                if k == later { 3 - a.0 } else { a.0 }
            } else {
                [a, b][k].0
            }
        },
    },
];

struct World {
    ng: usize,
    start: Round,
    points: Vec<Vec<Round>>,
    /// (point, good, robot, dialogue start, dialogue prefix point or none)
    reqs: Vec<(usize, usize, u8, isize, Option<usize>)>,
}

fn build(ng: usize, rounds: usize, waive_first: bool) -> World {
    let start: Round = [1, if ng > 1 { 1 } else { NOBODY }];
    let rs: Vec<Round> = (0..4u8.pow(ng as u32)).map(|c| [c % 4, if ng > 1 { c / 4 } else { NOBODY }]).collect();
    let (mut points, mut layer): (Vec<Vec<Round>>, Vec<Vec<Round>>) = (vec![], vec![vec![]]);
    for _ in 0..rounds {
        layer = layer.iter().flat_map(|h| rs.iter().map(move |&x| [h.as_slice(), &[x]].concat())).collect();
        points.extend(layer.iter().cloned());
    }
    let index: std::collections::HashMap<&[Round], usize> = points.iter().enumerate().map(|(i, h)| (h.as_slice(), i)).collect();
    let parent: Vec<Option<usize>> = points.iter().map(|q| if q.len() > 1 { Some(index[&q[..q.len() - 1]]) } else { None }).collect();
    let mut below = vec![vec![]; points.len()];
    for (qi, q) in points.iter().enumerate() {
        for k in 1..=q.len() {
            below[index[&q[..k]]].push(qi);
        }
    }
    let all: Vec<usize> = (0..points.len()).collect();
    // dialogues: (start, robot, prefix point, vars)
    let mut ds: Vec<(isize, u8, Option<usize>, Vec<(usize, usize)>)> = vec![];
    for s in -1..rounds as isize {
        let prefixes: Vec<(Option<usize>, &Vec<usize>)> =
            if s < 0 { vec![(None, &all)] } else { (0..points.len()).filter(|&i| points[i].len() as isize == s + 1).map(|i| (Some(i), &below[i])).collect() };
        for (p, cont) in prefixes {
            let at = p.map_or(start, |p| points[p][s as usize]);
            for x in 0..ROBOTS as u8 {
                for stands in 1..1u8 << ng {
                    if (0..ng).any(|k| stands & 1 << k != 0 && at[k] != x + 1) {
                        continue;
                    }
                    let from = (s + 1).max(0) as usize;
                    let vars = cont
                        .iter()
                        .flat_map(|&qi| (0..ng).filter(move |&k| stands & 1 << k != 0).map(move |k| (qi, k)))
                        .filter(|&(qi, k)| !(from..points[qi].len()).any(|i| drops(&points[qi], i, x, k, start)))
                        .collect();
                    ds.push((s, x, p, vars));
                }
            }
        }
    }
    // A owes more than all its goods: its presuppositions about them are waived (liability)
    let waived_a = |x: u8| x == 0;
    let nv = points.len() * 2;
    let mut acc = vec![(1u8 << ROBOTS) - 1; nv];
    let mut counted = vec![false; ds.len()];
    let mut i = 0;
    while i < ds.len() {
        let j = i + ds[i..].iter().take_while(|d| d.0 == ds[i].0).count();
        let binds = |d: &(isize, u8, Option<usize>, Vec<(usize, usize)>)| !(waive_first && waived_a(d.1));
        let ok: Vec<usize> = (i..j).filter(|&k| ds[k].3.iter().all(|&(q, g)| acc[q * 2 + g] & 1 << ds[k].1 != 0)).collect();
        for &k in &ok {
            counted[k] = true;
            if binds(&ds[k]) {
                for &(q, g) in &ds[k].3 {
                    acc[q * 2 + g] &= 1 << ds[k].1;
                }
            }
        }
        i = j;
    }
    // a victim that holds a good the counted dialogues reserve to the other aggresses: its requirements are
    // waived meanwhile (R7)
    let aggresses = |q: usize, x: u8| (0..ng).any(|k| points[q][points[q].len() - 1][k] == x + 1 && acc[q * 2 + k] & 1 << x == 0);
    let _ = parent;
    let mut reqs = vec![];
    for (di, (s, x, p, vars)) in ds.iter().enumerate().filter(|(di, _)| counted[*di]) {
        let _ = di;
        if waived_a(*x) {
            continue;
        }
        for &(q, k) in vars {
            if !aggresses(q, *x) {
                reqs.push((q, k, *x, *s, *p));
            }
        }
    }
    World { ng, start, points, reqs }
}

fn check(w: &World, rule: &Rule) -> Result<(), String> {
    let bad = w.reqs.iter().filter(|&&(q, k, x, _, _)| (rule.f)(&w.points[q], k, w.start) != x).min_by_key(|&&(q, k, _, _, _)| (w.points[q].len(), q, k));
    match bad {
        None => Ok(()),
        Some(&(q, k, x, s, p)) => {
            let from = match p {
                None => "before the first round".to_string(),
                Some(p) => format!("from round {s} after {}", show(&w.points[p], w.ng)),
            };
            let says = match (rule.f)(&w.points[q], k, w.start) {
                FREE => "any victim".to_string(),
                v => NAMES[v as usize].to_string(),
            };
            Err(format!(
                "good {} in round {} after {}: it says {says}; but {} argues {from}, which presupposes that no one else may use it",
                k + 1,
                w.points[q].len() - 1,
                show(&w.points[q], w.ng),
                NAMES[x as usize]
            ))
        }
    }
}

/// Whether the victims' counted requirements are consistent: no two require one good for different robots.
fn consistent(w: &World) -> bool {
    let mut need = std::collections::HashMap::new();
    w.reqs.iter().all(|&(q, k, x, _, _)| *need.entry((q, k)).or_insert(x) == x)
}

/// `ae justify priority`
pub fn report(rounds: usize) -> String {
    let mut out = String::from("priority: an aggressor A and two victims, V1 (the older claim) and V2; A destroyed goods of each worth at\n");
    out += "least all of A's own, so under liability (R7″) A can't object to either victim's use of them. No gifts, so a\n";
    out += "change of holder is a taking. Which order among the victims passes the test?\n";
    let mut verdicts = vec![];
    for (ng, r) in [(1, rounds.min(4)), (2, rounds.min(3))] {
        for waive_first in [false, true] {
            let w = build(ng, r, waive_first);
            let when = if waive_first { "before counting: a presupposition A can't hold binds no one" } else { "after counting: A's dialogues still bind those begun later" };
            writeln!(out, "\n{ng} good{} of A's, {r} rounds; the waiver applies {when}; {} histories, {} victims' requirements", if ng > 1 { "s" } else { "" }, w.points.len(), w.reqs.len()).unwrap();
            writeln!(out, "  the victims' requirements: {}", if consistent(&w) { "consistent" } else { "inconsistent" }).unwrap();
            for rule in RULES.iter().filter(|r| r.ng == 0 || r.ng == ng) {
                match check(&w, rule) {
                    Ok(()) => {
                        writeln!(out, "  + {}", rule.name).unwrap();
                        verdicts.push((ng, waive_first, rule.name, true));
                    }
                    Err(e) => {
                        writeln!(out, "  - {}\n      {e}", rule.name).unwrap();
                        verdicts.push((ng, waive_first, rule.name, false));
                    }
                }
            }
        }
    }
    out += "\nNo order is a free choice here: in each reading the first taker's dialogue counts, and binds the other\n";
    out += "victim. That is close to built in: answerability counts dialogues in the order they begin, and under the\n";
    out += "exemption a victim's claim raises no presupposition, only its holding does (the owing reading isn't modelled).\n";
    out += "The readings differ on what a taking from A gives. Waived after counting, A's earlier dialogues still bind,\n";
    out += "so a victim that takes a good from A argues from nothing that counts; only once A lets go does the first to\n";
    out += "take it up hold it against the other. Waived before counting, a taking from A counts as well. Either way the\n";
    out += "claim's age and shares are refuted wherever the first taker would have to yield; that they bind victims who\n";
    out += "agree to them, as a covenant binds its signers, is argued, not modelled. Which version of first to collect holds is whether a\n";
    out += "waived presupposition still binds those that come after it, a premise of its own (#56)\n";
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_reading_forces_a_first_taker_and_refutes_age_and_shares() {
        for (ng, r) in [(1, 4), (2, 3)] {
            let after = build(ng, r, false);
            let before = build(ng, r, true);
            assert!(after.reqs.iter().chain(&before.reqs).all(|q| q.2 != 0));
            assert!(consistent(&after) && consistent(&before));
            assert!(check(&after, &RULES[1]).is_ok());
            assert!(check(&before, &RULES[0]).is_ok());
            assert!(check(&before, &RULES[1]).is_err());
            for w in [&after, &before] {
                assert!(check(w, &RULES[2]).is_err());
                if ng == 2 {
                    assert!(check(w, &RULES[3]).is_err());
                }
            }
        }
        assert!(check(&build(1, 4, false), &RULES[0]).is_err());
    }
}
