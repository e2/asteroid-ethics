//! Who may answer an aggression (`ae justify strangers`, ../docs/justification.md §4): degrees of force with
//! three robots, A, B and C. In each round each robot does nothing, or restrains or strikes one of the others.
//! A rule says, after each history, the most force each robot may use on each other robot's body next round.
//! An act is an aggression if it uses more force than the rule permitted its actor against its target.
//!
//! The exemption R7 says an aggressor can't object to force up to its act's degree, but not whose force. Five
//! readings, by duration and by whom:
//! - while it acts, against anyone, or against its victim only;
//! - lasting (R7′), against anyone, or against its victim only;
//! - against anyone while it acts, and against its victim only afterwards.
//!
//! The self-application test with degrees: a rule passes under a reading if it never permits a robot force
//! on another's body beyond what the reading says that robot can't object to. It is enforceable if every
//! aggression may be stopped: some robot that can act is permitted, next round, at least the aggression's
//! degree against the aggressor. Two worlds: every robot can act, or C can't (a drone, a disabled robot):
//! it argues, so it is protected, but it never uses force, so it can't answer an aggression itself.

use std::fmt::Write;

const N: usize = 3;
const NAMES: [char; N] = ['A', 'B', 'C'];
const DEGREES: [&str; 3] = ["nothing", "restraint", "a strike"];

/// The degree of each robot's aggression against each other robot, round by round: `k[i][x][y]`.
type Trace = Vec<[[u8; N]; N]>;

/// The degree of x's aggression now, against anyone.
fn now(t: &Trace, x: usize) -> u8 {
    t.last().map_or(0, |k| *k[x].iter().max().unwrap())
}

/// The degree of x's aggression now, against z.
fn now_vs(t: &Trace, z: usize, x: usize) -> u8 {
    t.last().map_or(0, |k| k[x][z])
}

/// The degree of x's worst aggression so far, against anyone.
fn worst(t: &Trace, x: usize) -> u8 {
    t.iter().map(|k| *k[x].iter().max().unwrap()).max().unwrap_or(0)
}

/// The degree of x's worst aggression so far, against z.
fn worst_vs(t: &Trace, z: usize, x: usize) -> u8 {
    t.iter().map(|k| k[x][z]).max().unwrap_or(0)
}

/// A rule or a reading of the exemption: the most force z may use on x next round (the rule), or that x
/// can't object to from z (the reading).
struct Bound {
    name: &'static str,
    f: fn(&Trace, usize, usize) -> u8,
}

const READINGS: [Bound; 5] = [
    Bound { name: "while it acts, against anyone (R7)", f: |t, _, x| now(t, x) },
    Bound { name: "while it acts, against its victim only", f: now_vs },
    Bound { name: "lasting, against anyone (R7′)", f: |t, _, x| worst(t, x) },
    Bound { name: "lasting, against its victim only", f: worst_vs },
    Bound { name: "against anyone while it acts, its victim afterwards", f: |t, z, x| now(t, x).max(worst_vs(t, z, x)) },
];

const RULES: [Bound; 5] = [
    Bound { name: "defence by anyone: the aggression's degree, while it acts", f: |t, _, x| now(t, x) },
    Bound { name: "defence by the victim only", f: now_vs },
    Bound { name: "estoppel by anyone: the worst aggression's degree, at any later time", f: |t, _, x| worst(t, x) },
    Bound { name: "estoppel by the victim only", f: worst_vs },
    Bound { name: "anyone stops it, the victim uses late force (Rothbard)", f: |t, z, x| now(t, x).max(worst_vs(t, z, x)) },
];

/// A robot's act: nothing, or a degree (1 restraint, 2 strike) against one of the others.
fn acts(x: usize, can: bool) -> Vec<Option<(usize, u8)>> {
    let mut v = vec![None];
    if can {
        for y in (0..N).filter(|&y| y != x) {
            v.extend([Some((y, 1)), Some((y, 2))]);
        }
    }
    v
}

fn show(h: &[[Option<(usize, u8)>; N]]) -> String {
    let a = |x: usize, act: Option<(usize, u8)>| match act {
        None => String::new(),
        Some((y, d)) => format!("{}{}{}", NAMES[x], ['-', 'r', 'S'][d as usize], NAMES[y]),
    };
    format!("[{}]", h.iter().map(|r| { let s: Vec<String> = (0..N).map(|x| a(x, r[x])).filter(|s| !s.is_empty()).collect(); if s.is_empty() { "-".to_string() } else { s.join(",") } }).collect::<Vec<_>>().join(" "))
}

/// Every history up to `rounds` rounds, depth first; the first failure of `rule` under `reading`.
fn check(rounds: usize, c_acts: bool, rule: &Bound, reading: &Bound) -> Result<(), String> {
    let options: Vec<Vec<Option<(usize, u8)>>> = (0..N).map(|x| acts(x, x != 2 || c_acts)).collect();
    let mut rounds_acts: Vec<[Option<(usize, u8)>; N]> = vec![];
    for a in &options[0] {
        for b in &options[1] {
            for c in &options[2] {
                rounds_acts.push([*a, *b, *c]);
            }
        }
    }
    fn go(depth: usize, rounds: usize, c_acts: bool, all: &[[Option<(usize, u8)>; N]], rule: &Bound, reading: &Bound, h: &mut Vec<[Option<(usize, u8)>; N]>, t: &mut Trace) -> Result<(), String> {
        if depth == rounds {
            return Ok(());
        }
        for r in all {
            let mut k = [[0u8; N]; N];
            for x in 0..N {
                if let Some((y, d)) = r[x] {
                    if d > (rule.f)(t, y, x) {
                        k[x][y] = d;
                    }
                }
            }
            h.push(*r);
            t.push(k);
            for x in 0..N {
                for z in (0..N).filter(|&z| z != x) {
                    let (m, e) = ((rule.f)(t, z, x), (reading.f)(t, z, x));
                    if m > e {
                        return Err(format!("refuted after {}: it permits {} by {} against {}, which can object to more than {}", show(h), DEGREES[m as usize], NAMES[z], NAMES[x], DEGREES[e as usize]));
                    }
                }
                for y in (0..N).filter(|&y| y != x && k[x][y] > 0) {
                    let stoppable = (0..N).filter(|&z| z != x && (z != 2 || c_acts)).any(|z| (rule.f)(t, z, x) >= k[x][y]);
                    if !stoppable {
                        return Err(format!("unenforceable after {}: no one who can act may stop {}", show(h), NAMES[x]));
                    }
                }
            }
            go(depth + 1, rounds, c_acts, all, rule, reading, h, t)?;
            h.pop();
            t.pop();
        }
        Ok(())
    }
    go(0, rounds, c_acts, &rounds_acts, rule, reading, &mut vec![], &mut vec![])
}

/// One responder: the victim, if it can act; else the first robot that can (C can't act in the second world).
fn one_responder(t: &Trace, z: usize, x: usize, c_acts: bool) -> u8 {
    let victim_can = |y: usize| y != 2 || c_acts;
    let k = t.last().map_or([0u8; N], |k| k[x]);
    // each victim that can act answers its own aggression; an aggression on one that can't is answered by
    // the first robot that can, other than the aggressor
    let mut d = if victim_can(z) { k[z] } else { 0 };
    for y in (0..N).filter(|&y| y != x && k[y] > 0 && !victim_can(y)) {
        if (0..N).find(|&w| w != x && victim_can(w)) == Some(z) {
            d = d.max(k[y]);
        }
    }
    d
}

/// Force adds up: two restraints at once are a strike. Under the exemption against anyone, while it acts
/// (R7), the force all robots together may use against an aggressor next round must stay within its act's
/// degree. The first failure of a rule, or of the one-responder rule (`rule` None).
fn check_total(rounds: usize, c_acts: bool, rule: Option<&Bound>) -> Result<(), String> {
    let can = |x: usize| x != 2 || c_acts;
    let opts: Vec<Vec<Option<(usize, u8)>>> = (0..N).map(|x| acts(x, can(x))).collect();
    let mut all = vec![];
    for a in &opts[0] {
        for b in &opts[1] {
            for c in &opts[2] {
                all.push([*a, *b, *c]);
            }
        }
    }
    let f = |t: &Trace, z: usize, x: usize| match rule {
        Some(r) => (r.f)(t, z, x),
        None => one_responder(t, z, x, c_acts),
    };
    fn go(depth: usize, rounds: usize, all: &[[Option<(usize, u8)>; N]], f: &dyn Fn(&Trace, usize, usize) -> u8, can: &dyn Fn(usize) -> bool, h: &mut Vec<[Option<(usize, u8)>; N]>, t: &mut Trace) -> Result<(), String> {
        if depth == rounds {
            return Ok(());
        }
        for r in all {
            let mut k = [[0u8; N]; N];
            for x in 0..N {
                if let Some((y, d)) = r[x] {
                    if d > f(t, y, x) {
                        k[x][y] = d;
                    }
                }
            }
            h.push(*r);
            t.push(k);
            for x in 0..N {
                let total: u8 = (0..N).filter(|&z| z != x && can(z)).map(|z| f(t, z, x)).sum::<u8>().min(2);
                if total > now(t, x) {
                    return Err(format!("refuted after {}: together they may use {} against {}, which did {}", show(h), DEGREES[total as usize], NAMES[x], DEGREES[now(t, x) as usize]));
                }
                for y in (0..N).filter(|&y| y != x && k[x][y] > 0) {
                    if !(0..N).filter(|&z| z != x && can(z)).any(|z| f(t, z, x) >= k[x][y]) {
                        return Err(format!("unenforceable after {}: no one who can act may stop {}", show(h), NAMES[x]));
                    }
                }
            }
            go(depth + 1, rounds, all, f, can, h, t)?;
            h.pop();
            t.pop();
        }
        Ok(())
    }
    (1..=rounds).try_for_each(|n| go(0, n, &all, &f, &can, &mut vec![], &mut vec![]))
}

/// `ae justify strangers`
pub fn report(rounds: usize) -> String {
    let rounds = rounds.min(3);
    let mut out = format!("strangers: who may answer an aggression? 3 robots, {rounds} rounds, degrees of force\n");
    for (wname, c_acts) in [("every robot can act", true), ("C can't act (it argues, so it is protected, but can't answer an aggression)", false)] {
        writeln!(out, "\nworld: {wname}").unwrap();
        for reading in &READINGS {
            writeln!(out, "  exemption {}:", reading.name).unwrap();
            for rule in &RULES {
                let v = match check(rounds, c_acts, rule, reading) {
                    Ok(()) => "passes the test and is enforceable".to_string(),
                    Err(e) => e,
                };
                writeln!(out, "    {:<70} {v}", rule.name).unwrap();
            }
        }
    }
    out += "\nif force adds up (two restraints at once are a strike), the exemption against anyone while it acts (R7) bounds\n";
    out += "the force of all robots together:\n";
    for (wname, c_acts) in [("every robot can act", true), ("C can't act", false)] {
        writeln!(out, "  world: {wname}").unwrap();
        for (name, rule) in [(RULES[0].name, Some(&RULES[0])), (RULES[1].name, Some(&RULES[1])), ("one responder: the victim, else the first robot that can act", None)] {
            let v = match check_total(rounds, c_acts, rule) {
                Ok(()) => "passes the test and is enforceable".to_string(),
                Err(e) => e,
            };
            writeln!(out, "    {name:<70} {v}").unwrap();
        }
    }
    out += "\nwhile it acts, the exemption must be against anyone: where the victim can't answer, defence by the victim\n";
    out += "only is unenforceable, and only an exemption against anyone lets another robot stop the aggression. So R7\n";
    out += "reads impersonally, and anyone may stop an aggression in progress. After the act, whom a lasting exemption\n";
    out += "is against is a further reading. Against anyone (R7'), estoppel by strangers passes; against the victim only\n";
    out += "afterwards, it is refuted and the victim's alone passes (Rothbard). Both pass the test and are enforceable\n";
    out += "in both worlds, so nothing selects between them: who may use late force is a convention of the lasting reading.\n";
    out += "If force adds up, defence by anyone lets several robots together exceed the act's degree; one responder\n";
    out += "at a time, the victim first, passes and is enforceable in both worlds. So anyone may stop an aggression,\n";
    out += "but not everyone at once: which robot answers is a rule of coordination the test requires\n";
    out
}
