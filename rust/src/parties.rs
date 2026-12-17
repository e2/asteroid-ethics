//! Three parties (`ae justify parties`, ../docs/justification.md §4): robots A, B and C and one good, under answerability
//! with reliance. Two worlds:
//!
//! - **goods** (3 rounds): the holder may give the good (`>`); C, as arbiter, may rule that A or B owns it
//!   (`=A`, `=B`); a majority may vote that a robot owns it (`vA`, `vB`, `vC`). Bodies are each robot's own
//!   throughout, so only the good is at issue: the good-faith buyer, the arbiter, majority rule.
//! - **orders** (2 rounds, with bodies and defence): the round's changes may be made on a robot's order
//!   (`A:`, `B:`, `C:`); B is C's robot. Who answers for a taking: the robot that took, the one that ordered
//!   it, the owner of the one that took?
//! - **threats** (2 rounds, with bodies and defence): the round's changes may be made under a robot's threat
//!   (`A!`, `B!`, `C!`). Does the robot threatened into a taking answer, or its threatener?
//!
//! - **deceptions** (2 rounds, with bodies and defence): the round's changes may be made on a robot's lie to
//!   the robot making them (`A?`, `B?`, `C?`). Does the robot deceived into a taking answer, or its deceiver?
//!
//! - **projects** (2 rounds, with bodies and defence): the round's changes may be made in a common project of
//!   two robots (`AB+`, `AC+`, `BC+`). Does a partner answer for a taking by the other that it didn't order
//!   (group crime, joint and several liability; Graf 2011, literature GR8)?
//!
//! Dialogues count as in `justify`: robot x arguing from round s presupposes that no one else may use its
//! body, nor the good it held at s until it lets it go (drops it, or gives it); one begun earlier binds those
//! begun later, actual or counterfactual. Defence, in the orders world: where a robot uses means the counted
//! dialogues reserve to another, its body requirements are waived meanwhile, under one of two readings:
//! - **the hand:** only the robot that uses the means;
//! - **the author too:** also the robot on whose order it does, since an order carried out is its author's act.

use std::collections::HashMap;
use std::fmt::Write;

const NONE: u8 = 0;
const FREE: u8 = 3;
const GOOD: usize = 3;
const RES: usize = 4;
const RES_NAMES: [&str; RES] = ["A's body", "B's body", "C's body", "the good"];

const EV_NONE: u8 = 0;
const EV_GIFT: u8 = 1;
/// C, the arbiter, rules that A (or B) owns the good.
const EV_RULE_A: u8 = 2;
const EV_RULE_B: u8 = 3;
/// A majority of the three votes that A (B, C) owns the good.
const EV_VOTE_A: u8 = 4;
const EV_VOTE_C: u8 = 6;
/// The round's changes were made on A's (B's, C's) order.
const EV_ORDER_A: u8 = 7;
const EV_ORDER_C: u8 = 9;
/// The round's changes were made under A's (B's, C's) threat to the robot making them.
const EV_THREAT_A: u8 = 10;
const EV_THREAT_C: u8 = 12;
/// The round's changes were made in a common project of A and B (A and C, B and C).
const EV_PROJ_AB: u8 = 13;
const EV_PROJ_BC: u8 = 15;
/// The round's changes were made on A's (B's, C's) lie to the robot making them.
const EV_LIE_A: u8 = 16;
const EV_LIE_C: u8 = 18;
const EV_TEXT: [&str; 19] = ["", ">", "=A", "=B", "vA", "vB", "vC", "A:", "B:", "C:", "A!", "B!", "C!", "AB+", "AC+", "BC+", "A?", "B?", "C?"];

/// The two partners of the round's project, if any.
fn partners(x: Round) -> Option<[u8; 2]> {
    match x.ev {
        EV_PROJ_AB => Some([0, 1]),
        14 => Some([0, 2]),
        EV_PROJ_BC => Some([1, 2]),
        _ => None,
    }
}

/// x and y are partners in the project of round x.
fn partner_of(r: Round, x: u8, y: u8) -> bool {
    x != y && partners(r).is_some_and(|p| p.contains(&x) && p.contains(&y))
}

/// One round: who controls each body (0 A, 1 B, 2 C), who holds the good (0 nobody, 1 A, 2 B, 3 C), and what
/// happened besides.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct Round {
    body: [u8; 3],
    g: u8,
    ev: u8,
}

const START: Round = Round { body: [0, 1, 2], g: NONE, ev: EV_NONE };

fn show(h: &[Round]) -> String {
    let n = |p: u8| ['A', 'B', 'C'][p as usize];
    let g = |p: u8| ['_', 'A', 'B', 'C'][p as usize];
    format!("[{}]", h.iter().map(|x| format!("{}{}{}{}{}", EV_TEXT[x.ev as usize], n(x.body[0]), n(x.body[1]), n(x.body[2]), g(x.g))).collect::<Vec<_>>().join(" "))
}

/// Who is entitled to the good after each round (0 nobody, else robot + 1): a holder keeps it until it drops
/// or gives it; a good nobody is entitled to passes to whoever takes it up. `any_gift`: a gift passes title
/// whoever makes it (good faith), not only the entitled holder's.
fn rightful(h: &[Round], any_gift: bool) -> Vec<u8> {
    let (mut r, mut prev, mut out) = (NONE, START, vec![]);
    for &x in h {
        let held = prev.g == r && r != NONE;
        let gift = x.ev == EV_GIFT && x.g != NONE && x.g != prev.g && prev.g != NONE && (held || any_gift);
        let next = if x.g == r || r == NONE || (held && x.g == NONE) || gift { x.g } else { r };
        out.push(next);
        (r, prev) = (next, x);
    }
    out
}

fn holder(r: u8) -> u8 {
    if r == NONE { FREE } else { r - 1 }
}

/// AE's verdict: each body its robot's; the good by first use and delivery.
fn ae(h: &[Round], res: usize) -> u8 {
    if res < GOOD { res as u8 } else { holder(rightful(h, false)[h.len() - 1]) }
}

/// The robot that holds the good another is entitled to at the end of h, and that other: (taker, victim).
fn taking(h: &[Round]) -> Option<(u8, u8)> {
    let (g, r) = (h[h.len() - 1].g, rightful(h, false)[h.len() - 1]);
    (g != NONE && r != NONE && g != r).then(|| (g - 1, r - 1))
}

struct Rule {
    name: &'static str,
    ae: bool,
    f: fn(&[Round], usize) -> u8,
}

const GOODS_RULES: [Rule; 8] = [
    Rule { name: "nemo dat: a good taken and passed on stays its owner's, whoever receives it", ae: true, f: ae },
    Rule {
        name: "good-faith purchase: whoever receives the good by gift owns it, whatever the giver's title",
        ae: false,
        f: |h, r| if r == GOOD { holder(rightful(h, true)[h.len() - 1]) } else { ae(h, r) },
    },
    Rule { name: "arbitration by escrow: the arbiter rules by delivering a good handed to it; title passes by the gifts", ae: true, f: ae },
    Rule {
        name: "the arbiter's ruling makes title: the robot last ruled owner owns the good",
        ae: false,
        f: |h, r| match h.iter().rev().find(|x| x.ev == EV_RULE_A || x.ev == EV_RULE_B) {
            Some(x) if r == GOOD => x.ev - EV_RULE_A,
            _ => ae(h, r),
        },
    },
    Rule {
        name: "majority makes title: the robot a majority last voted owner owns the good",
        ae: false,
        f: |h, r| match h.iter().rev().find(|x| (EV_VOTE_A..=EV_VOTE_C).contains(&x.ev)) {
            Some(x) if r == GOOD => x.ev - EV_VOTE_A,
            _ => ae(h, r),
        },
    },
    Rule {
        name: "majority over the unowned: a vote on a good no one owns or holds gives it to the robot voted",
        ae: false,
        f: |h, r| {
            if r != GOOD {
                return ae(h, r);
            }
            let rr = rightful(h, false);
            match (0..h.len()).find(|&i| (EV_VOTE_A..=EV_VOTE_C).contains(&h[i].ev) && h[i].g == NONE && (i == 0 || rr[i - 1] == NONE)) {
                Some(i) => h[i].ev - EV_VOTE_A,
                None => ae(h, r),
            }
        },
    },
    Rule {
        name: "a levy: C, the collector, owns a good it takes from the robot entitled to it",
        ae: false,
        f: |h, r| {
            if r != GOOD {
                return ae(h, r);
            }
            let rr = rightful(h, false);
            match (1..h.len()).rev().find(|&i| h[i].g == 3 && rr[i - 1] != NONE && rr[i - 1] != 3) {
                Some(i) if h[i..].iter().all(|x| x.g == 3) => 2,
                _ => ae(h, r),
            }
        },
    },
    Rule {
        name: "a levy by vote: a majority's vote for the collector (`vC`) makes the good C's, whoever is entitled",
        ae: false,
        f: |h, r| match h.iter().rev().find(|x| (EV_VOTE_A..=EV_VOTE_C).contains(&x.ev)) {
            Some(x) if r == GOOD && x.ev == EV_VOTE_C => 2,
            _ => ae(h, r),
        },
    },
];

/// B is C's robot.
const OWNER_OF_B: u8 = 2;

/// The victim may use the body of robot o (else AE): `hand` if o took, `author` if o ordered the round's
/// taking, `owner` if o owns the robot that took.
fn answers(h: &[Round], res: usize, hand: bool, author: bool, owner: bool) -> u8 {
    if res == GOOD {
        return ae(h, res);
    }
    let o = res as u8;
    let last = h[h.len() - 1];
    match taking(h) {
        Some((t, v)) if v != o && ((hand && t == o) || (author && last.ev == EV_ORDER_A + o && t != o) || (owner && t == 1 && o == OWNER_OF_B)) => v,
        _ => o,
    }
}

/// The robot whose threat made the round's changes, if any.
fn threatener(x: Round) -> Option<u8> {
    (EV_THREAT_A..=EV_THREAT_C).contains(&x.ev).then(|| x.ev - EV_THREAT_A)
}

/// The robot whose lie made the round's changes, if any.
fn deceiver(x: Round) -> Option<u8> {
    (EV_LIE_A..=EV_LIE_C).contains(&x.ev).then(|| x.ev - EV_LIE_A)
}

/// The victim may use the body of robot o (else AE): `hand` if o took (`excused`: not if another threatened
/// it into the taking), `threat` if o threatened the robot that took.
fn answers_threat(h: &[Round], res: usize, excused: bool, threat: bool) -> u8 {
    answers_by(h, res, excused, threat, threatener)
}

/// As `answers_threat`, for the robot whose act made the round's changes, found by `by`.
fn answers_by(h: &[Round], res: usize, excused: bool, threat: bool, by: fn(Round) -> Option<u8>) -> u8 {
    if res == GOOD {
        return ae(h, res);
    }
    let o = res as u8;
    let last = h[h.len() - 1];
    let by = by(last).filter(|&y| taking(h).is_some_and(|(t, _)| t != y));
    match taking(h) {
        Some((t, v)) if v != o && ((t == o && !(excused && by.is_some())) || (threat && by == Some(o))) => v,
        _ => o,
    }
}

/// The victim may use the body of robot o (else AE): if o took, or if o is the taker's partner in the project
/// of the round of the taking (`standing`: in the project of any round so far).
fn answers_joint(h: &[Round], res: usize, standing: bool) -> u8 {
    if res == GOOD {
        return ae(h, res);
    }
    let o = res as u8;
    let last = h[h.len() - 1];
    match taking(h) {
        Some((t, v)) if v != o && (t == o || partner_of(last, o, t) || (standing && h.iter().any(|&x| partner_of(x, o, t)))) => v,
        _ => o,
    }
}

const PROJECT_RULES: [Rule; 3] = [
    Rule { name: "the hand answers: a partner doesn't answer for a taking it didn't make", ae: true, f: |h, r| answers(h, r, true, false, false) },
    Rule {
        name: "joint and several: the victim may also use the body of the taker's partner in the project of that round",
        ae: false,
        f: |h, r| answers_joint(h, r, false),
    },
    Rule { name: "standing partnership: and of a robot that was ever the taker's partner, in any round's project", ae: false, f: |h, r| answers_joint(h, r, true) },
];

const THREAT_RULES: [Rule; 3] = [
    Rule { name: "the hand answers, threatened or not", ae: false, f: |h, r| answers_threat(h, r, false, false) },
    Rule { name: "the threatener answers instead: a robot threatened into a taking is excused", ae: false, f: |h, r| answers_threat(h, r, true, true) },
    Rule { name: "both answer: the hand and its threatener", ae: false, f: |h, r| answers_threat(h, r, false, true) },
];

const LIE_RULES: [Rule; 3] = [
    Rule { name: "the hand answers, deceived or not", ae: true, f: |h, r| answers_by(h, r, false, false, deceiver) },
    Rule { name: "the deceiver answers instead: a robot deceived into a taking is excused", ae: false, f: |h, r| answers_by(h, r, true, true, deceiver) },
    Rule { name: "both answer: the hand and its deceiver", ae: false, f: |h, r| answers_by(h, r, false, true, deceiver) },
];

const ORDER_RULES: [Rule; 3] = [
    Rule { name: "the hand answers: the victim may use the body of the robot holding its good, and no other's", ae: true, f: |h, r| answers(h, r, true, false, false) },
    Rule { name: "the author answers too: and the body of the robot on whose order it was taken", ae: false, f: |h, r| answers(h, r, true, true, false) },
    Rule { name: "the owner answers: and the body of the owner of the robot that took it (C, for B), order or not", ae: false, f: |h, r| answers(h, r, true, false, true) },
];

struct World {
    points: Vec<Vec<Round>>,
    /// (point, resource, robot whose dialogue requires it, dialogue start, prefix point or none)
    reqs: Vec<(usize, usize, u8, isize, Option<usize>)>,
}

/// How defence waives body requirements: the robot that uses another's means (always, unless `duress` and
/// another threatened it into it); with `author`, also the robot on whose order it does; with `duress`, also
/// the robot whose threat made it.
#[derive(Clone, Copy)]
struct Waiver {
    author: bool,
    duress: bool,
    /// also the taker's partner in the round's project, since a common project's acts are each partner's
    project: bool,
    /// also the robot whose lie made it, since an act done on a lie is its author's too (never instead: the
    /// deceived robot used another's means, and a lie uses none of its own)
    deceit: bool,
}

fn build(rounds: usize, evs: &[u8], bodies: bool, wv: Waiver) -> World {
    let bodies_of: Vec<[u8; 3]> = if bodies { (0..27u8).map(|i| [i % 3, i / 3 % 3, i / 9]).collect() } else { vec![[0, 1, 2]] };
    let rs: Vec<Round> = bodies_of.iter().flat_map(|&body| (0..4u8).flat_map(move |g| evs.iter().map(move |&ev| Round { body, g, ev }))).collect();
    let (mut points, mut layer): (Vec<Vec<Round>>, Vec<Vec<Round>>) = (vec![], vec![vec![]]);
    for _ in 0..rounds {
        layer = layer.iter().flat_map(|h| rs.iter().map(move |&x| [h.as_slice(), &[x]].concat())).collect();
        points.extend(layer.iter().cloned());
    }
    let index: HashMap<&[Round], usize> = points.iter().enumerate().map(|(i, h)| (h.as_slice(), i)).collect();
    let mut below = vec![vec![]; points.len()];
    for (qi, q) in points.iter().enumerate() {
        for k in 1..=q.len() {
            below[index[&q[..k]]].push(qi);
        }
    }
    let all: Vec<usize> = (0..points.len()).collect();
    // dialogues: (start, robot, prefix point, vars), in order of start
    let mut ds: Vec<(isize, u8, Option<usize>, Vec<(usize, usize)>)> = vec![];
    for s in -1..rounds as isize {
        let prefixes: Vec<(Option<usize>, &Vec<usize>)> =
            if s < 0 { vec![(None, &all)] } else { points.iter().enumerate().filter(|(_, h)| h.len() as isize == s + 1).map(|(i, _)| (Some(i), &below[i])).collect() };
        for (pi, cont) in prefixes {
            for x in 0..3u8 {
                let at = pi.map_or(START, |i| points[i][s as usize]);
                let stands = at.g == x + 1;
                if !bodies && !stands {
                    continue;
                }
                let mut vars = vec![];
                for &qi in cont {
                    let q = &points[qi];
                    if bodies {
                        vars.push((qi, x as usize));
                    }
                    let from = (s + 1).max(0) as usize;
                    // x lets the good go between rounds i - 1 and i: it held it, and drops or gives it
                    let lets_go = |i: usize| {
                        let p = if i == 0 { START } else { q[i - 1] };
                        p.g == x + 1 && q[i].g != x + 1 && (q[i].g == NONE || q[i].ev == EV_GIFT)
                    };
                    if stands && !(from..q.len()).any(lets_go) {
                        vars.push((qi, GOOD));
                    }
                }
                ds.push((s, x, pi, vars));
            }
        }
    }
    let mut acc = vec![0b1111u8; points.len() * RES];
    let mut counted = vec![false; ds.len()];
    let mut i = 0;
    while i < ds.len() {
        let j = i + ds[i..].iter().take_while(|d| d.0 == ds[i].0).count();
        let ok: Vec<usize> = (i..j).filter(|&k| ds[k].3.iter().all(|&(q, r)| acc[q * RES + r] & 1 << ds[k].1 != 0)).collect();
        for &k in &ok {
            counted[k] = true;
            for &(q, r) in &ds[k].3 {
                acc[q * RES + r] &= 1 << ds[k].1;
            }
        }
        i = j;
    }
    // x uses means the counted dialogues reserve to another at q
    let uses = |q: usize, x: u8| {
        let last = points[q][points[q].len() - 1];
        (0..3).any(|y| y != x as usize && last.body[y] == x && acc[q * RES + y] & 1 << x == 0) || (last.g == x + 1 && acc[q * RES + GOOD] & 1 << x == 0)
    };
    let waived = |q: usize, x: u8| {
        let last = points[q][points[q].len() - 1];
        let forced = wv.duress && threatener(last).is_some_and(|y| y != x);
        (uses(q, x) && !forced)
            || (wv.author && last.ev == EV_ORDER_A + x && (0..3u8).any(|y| y != x && uses(q, y)))
            || (wv.duress && threatener(last) == Some(x) && (0..3u8).any(|y| y != x && uses(q, y)))
            || (wv.project && (0..3u8).any(|y| partner_of(last, x, y) && uses(q, y)))
            || (wv.deceit && deceiver(last) == Some(x) && (0..3u8).any(|y| y != x && uses(q, y)))
    };
    let mut reqs = vec![];
    for (k, d) in ds.iter().enumerate().filter(|(k, _)| counted[*k]) {
        for &(q, r) in &d.3 {
            if bodies && r < GOOD && waived(q, d.1) {
                continue;
            }
            reqs.push((q, r, d.1, d.0, d.2));
        }
        let _ = k;
    }
    World { points, reqs }
}

fn check(w: &World, rule: &Rule) -> Result<(), String> {
    let bad = w.reqs.iter().filter(|&&(q, r, x, _, _)| (rule.f)(&w.points[q], r) != x).min_by_key(|&&(q, r, _, _, _)| {
        // the shortest witness, and among those the one with the fewest bodies held by another
        let h = &w.points[q];
        let held: usize = h.iter().map(|x| (0..3).filter(|&y| x.body[y] != y as u8).count()).sum();
        (h.len(), held, q, r)
    });
    match bad {
        None => Ok(()),
        Some(&(q, r, x, s, pi)) => {
            let from = match pi {
                None => "before the first round".to_string(),
                Some(p) => format!("from round {s} after {}", show(&w.points[p])),
            };
            let says = match (rule.f)(&w.points[q], r) {
                FREE => "anyone".to_string(),
                v => ['A', 'B', 'C'][v as usize].to_string(),
            };
            Err(format!(
                "{} in round {} after {}: it says {says}; but {} argues {from}, which presupposes that no one else may use {} while the dialogue goes on",
                RES_NAMES[r],
                w.points[q].len() - 1,
                show(&w.points[q]),
                ['A', 'B', 'C'][x as usize],
                RES_NAMES[r]
            ))
        }
    }
}

fn verdicts(out: &mut String, w: &World, rules: &[Rule], indent: &str) {
    for r in rules {
        let tag = if r.ae { " (AE)" } else { "" };
        match check(w, r) {
            Ok(()) => writeln!(out, "{indent}+ {}{tag}", r.name).unwrap(),
            Err(e) => writeln!(out, "{indent}- {}{tag}\n{indent}    {e}", r.name).unwrap(),
        }
    }
}

/// `ae justify parties`
pub fn report() -> String {
    let mut out = String::from("three parties: robots A, B and C, one good; answerability with reliance\n");
    out += "a history records, each round, who controls A's, B's and C's body and who holds the good, e.g. [ABCA]\n";
    let evs = [EV_NONE, EV_GIFT, EV_RULE_A, EV_RULE_B, EV_VOTE_A, EV_VOTE_A + 1, EV_VOTE_C];
    let w = build(3, &evs, false, Waiver { author: false, duress: false, project: false, deceit: false });
    writeln!(out, "\ngoods, 3 rounds ({} histories): a gift (`>`), C's ruling as arbiter (`=A`, `=B`), a majority's vote (`vA`, `vB`, `vC`):", w.points.len()).unwrap();
    verdicts(&mut out, &w, &GOODS_RULES, "  ");
    out += "\norders, 2 rounds, with bodies and defence; a round's changes may be made on a robot's order (`A:`, `B:`, `C:`);\n";
    out += "B is C's robot:\n";
    let evs = [EV_NONE, EV_ORDER_A, EV_ORDER_A + 1, EV_ORDER_C];
    for (label, author) in [("the hand (an aggressor can't object to force while it uses another's means)", false), ("the author too (nor can a robot whose order it carries out)", true)] {
        let w = build(2, &evs, true, Waiver { author, duress: false, project: false, deceit: false });
        writeln!(out, "  reading: {label}; {} histories", w.points.len()).unwrap();
        verdicts(&mut out, &w, &ORDER_RULES, "    ");
    }
    out += "\nthreats, 2 rounds, with bodies and defence; a round's changes may be made under a robot's threat to the\n";
    out += "robot making them (`A!`, `B!`, `C!`): the soldier who takes at gunpoint:\n";
    let evs = [EV_NONE, EV_THREAT_A, EV_THREAT_A + 1, EV_THREAT_C];
    for (label, duress) in [("the hand (a threat changes nothing about whose act it is)", false), ("duress (a threatened act is its threatener's: R10)", true)] {
        let w = build(2, &evs, true, Waiver { author: false, duress, project: false, deceit: false });
        writeln!(out, "  reading: {label}; {} histories", w.points.len()).unwrap();
        verdicts(&mut out, &w, &THREAT_RULES, "    ");
    }
    out += "\ndeceptions, 2 rounds, with bodies and defence; a round's changes may be made on a robot's lie to the robot\n";
    out += "making them (`A?`, `B?`, `C?`): the robot told the good is its own, or that its owner gave it away:\n";
    let evs = [EV_NONE, EV_LIE_A, EV_LIE_A + 1, EV_LIE_C];
    for (label, deceit) in [("the hand (a lie uses none of the deceived robot's means)", false), ("the deceiver too (an act done on a lie is its author's too)", true)] {
        let w = build(2, &evs, true, Waiver { author: false, duress: false, project: false, deceit });
        writeln!(out, "  reading: {label}; {} histories", w.points.len()).unwrap();
        verdicts(&mut out, &w, &LIE_RULES, "    ");
    }
    out += "\nprojects, 2 rounds, with bodies and defence; a round's changes may be made in a common project of two robots\n";
    out += "(`AB+`, `AC+`, `BC+`): the bank robbery, where one partner takes and the other didn't order it:\n";
    let evs = [EV_NONE, EV_PROJ_AB, EV_PROJ_AB + 1, EV_PROJ_BC];
    for (label, project) in [("the hand (only the robot that uses another's means)", false), ("the project (a common project's acts are each partner's)", true)] {
        let w = build(2, &evs, true, Waiver { author: false, duress: false, project, deceit: false });
        writeln!(out, "  reading: {label}; {} histories", w.points.len()).unwrap();
        verdicts(&mut out, &w, &PROJECT_RULES, "    ");
    }
    out += "\na third party can't make title: not a buyer in good faith, not an arbiter's ruling, not a majority's vote.\n";
    out += "Nor can a tax: a collector's taking passes nothing, by its own word or by a majority's vote for it; what\n";
    out += "the collector gives back doesn't change that (ae justify sale).\n";
    out += "Arbitration binds by delivery (the good handed to the arbiter and passed on by it), and its rulings find\n";
    out += "facts. Who answers for a taking: the robot that took; the one that ordered it if an order carried out is\n";
    out += "its author's act, which is a reading, like the exemption; never an owner for an act it didn't order.\n";
    out += "Under threat, the hand answers unless duress holds; under duress the threatener answers and the hand is\n";
    out += "excused. The victim may take its good back from the hand either way: the good stays the victim's. The\n";
    out += "threat itself is force against the hand, which the hand may answer in kind (ae justify force: threats).\n";
    out += "Deceived, the hand answers: it used another's means, and a lie uses none of its own (premises #50), so\n";
    out += "no reading forbids answering it (a rule excusing it permits less defence, which violates nothing). The\n";
    out += "deceiver answers too only if an act done on a lie is its author's, a reading like authorship (C5): a lie\n";
    out += "uses none of the deceived robot's means, so unlike duress (R10) nothing in the test moves the act to it.\n";
    out += "A partner answers for a taking it didn't make only if a common project's acts are each partner's, a\n";
    out += "reading like authorship (C5); and only for the round of the project: a standing partnership never makes\n";
    out += "one robot answer for another's later act.\n";
    out
}
