//! Necessity (`ae justify necessity`, ../docs/justification.md §3): may a robot that never held sustenance claim
//! another's? Robots A and B and `n` units of sustenance (1: the last unit; 2: one unit to spare). A history
//! records, each round, who holds each unit; a robot argues in a round only if it held a unit in the round
//! before, so withholding sustenance prevents arguing without any force.
//!
//! A norm says, after each history, who may use each unit: A, B, anyone, or no one. Dialogues count as in
//! `justify` (answerability: earlier binds later; a dialogue stands on what it holds and presupposes no one
//! else uses it until it lets go). Three readings of prevention (R8):
//! - **force:** an argument not yet begun may not be prevented by force; withholding is no force;
//! - **omission too:** nor by withholding the means to argue. Each robot's dialogue begun before the first
//!   round then presupposes that it may use some unit at every later point (it alone, or anyone).
//!
//! - **omission by the taker:** withholding counts only against the robot that took up a unit the needy
//!   robot let go (the need the holder's taking-up completed; not stranding by the holder's own act).
//!
//! And two readings of what a dialogue stands on:
//! - **all it holds** (uniformity, R11): every unit the robot holds;
//! - **what it needs:** one unit (the first it holds); a second is surplus, a far good.
//!
//! The self-application test: proposed by a robot standing on what it holds, do the surviving norms leave it
//! that until it lets go? A rule passes if it is among the surviving norms at every history.

use std::fmt::Write;

const A: u8 = 0;
const B: u8 = 1;
const FREE: u8 = 2;

/// A round: per unit, who holds it (0 nobody, 1 A, 2 B).
type Round = Vec<u8>;

fn show(h: &[Round]) -> String {
    format!("[{}]", h.iter().map(|x| x.iter().map(|&g| ['_', 'A', 'B'][g as usize]).collect::<String>()).collect::<Vec<_>>().join(" "))
}

fn who(v: u8) -> &'static str {
    ["A", "B", "anyone", "no one"][v as usize]
}

/// Who is entitled to each unit after h (0 nobody, else robot + 1): a holder keeps a unit until it drops it;
/// a unit nobody is entitled to passes to whoever takes it up.
fn rightful(h: &[Round], u: usize) -> u8 {
    let (mut r, mut prev) = (0u8, 0u8);
    for x in h {
        let g = x[u];
        r = if g == r || r == 0 || (prev == r && g == 0) { g } else { r };
        prev = g;
    }
    r
}

fn ae(h: &[Round], u: usize) -> u8 {
    match rightful(h, u) {
        0 => FREE,
        r => r - 1,
    }
}

/// A norm's verdicts at one history, one per unit.
type Verdicts = Vec<u8>;

struct Rule {
    name: &'static str,
    f: fn(&[Round], usize) -> Verdicts,
}

fn entitled(h: &[Round], n: usize, x: u8) -> usize {
    (0..n).filter(|&u| ae(h, u) == x).count()
}

/// The robot whose release let the current holder take unit u up (a gift, or a ride given up), if the holder
/// is the other robot: the need the release leaves is one the holder's taking-up completed.
fn released_to(h: &[Round], u: usize) -> Option<u8> {
    let (mut r, mut prev, mut releaser, mut from) = (0u8, 0u8, 0u8, 0u8);
    for x in h {
        let g = x[u];
        let next = if g == r || r == 0 || (prev == r && g == 0) { g } else { r };
        if r != 0 && next == 0 {
            releaser = r;
        }
        if r == 0 && next != 0 {
            from = if releaser != 0 && releaser != next { releaser } else { 0 };
        }
        r = next;
        prev = g;
    }
    (from != 0 && r != 0).then(|| from - 1)
}

/// Robot x is precluded at the end of h: entitled to no unit, and the other is entitled to one it took up
/// first, not from x's release (the Lockean proviso's case: the holder's lawful appropriation left x none).
fn precluded(h: &[Round], n: usize, x: u8) -> bool {
    entitled(h, n, x) == 0 && (0..n).any(|u| ae(h, u) == 1 - x && released_to(h, u).is_none())
}

/// Robot x is stranded at the end of h: entitled to no unit, and the other holds one x let go of.
fn stranded(h: &[Round], n: usize, x: u8) -> bool {
    entitled(h, n, x) == 0 && (0..n).any(|u| released_to(h, u) == Some(x))
}

const RULES: [Rule; 5] = [
    Rule { name: "AE: possession, unit by unit", f: |h, n| (0..n).map(|u| ae(h, u)).collect() },
    Rule {
        name: "surplus to the needy: where one robot is entitled to every unit and the other to none, the other gets the last",
        f: |h, n| {
            let mut v: Verdicts = (0..n).map(|u| ae(h, u)).collect();
            for x in [A, B] {
                if n > 1 && entitled(h, n, x) == n {
                    v[n - 1] = 1 - x;
                }
            }
            v
        },
    },
    Rule {
        name: "need gives title: a robot entitled to no unit gets the other's first",
        f: |h, n| {
            let mut v: Verdicts = (0..n).map(|u| ae(h, u)).collect();
            for x in [A, B] {
                if entitled(h, n, x) == 0 {
                    if let Some(u) = (0..n).find(|&u| v[u] == 1 - x) {
                        v[u] = x;
                    }
                }
            }
            v
        },
    },
    Rule {
        name: "own release: a robot that let go of a unit the other then took up gets it back while it is entitled to none",
        f: |h, n| {
            let mut v: Verdicts = (0..n).map(|u| ae(h, u)).collect();
            for u in 0..n {
                if let Some(x) = released_to(h, u) {
                    if entitled(h, n, x) == 0 {
                        v[u] = x;
                    }
                }
            }
            v
        },
    },
    Rule { name: "necessity shares: anyone may use a unit someone holds", f: |h, n| (0..n).map(|u| if h[h.len() - 1][u] != 0 { FREE } else { ae(h, u) }).collect() },
];

/// The index of an assignment of verdicts (base 4).
fn index(v: &[u8]) -> usize {
    v.iter().rev().fold(0, |a, &x| a * 4 + x as usize)
}

fn assignment(i: usize, n: usize) -> Verdicts {
    (0..n).map(|u| (i >> (2 * u) & 3) as u8).collect()
}

struct Dialogue {
    start: isize,
    robot: u8,
    prefix: Option<usize>,
    stance: Vec<usize>,
}

struct World {
    n: usize,
    points: Vec<Vec<Round>>,
    /// Per point, the assignments every counted dialogue allows (bit per assignment).
    allowed: Vec<u32>,
}

/// Every history of `rounds` rounds with `n` units.
fn histories(n: usize, rounds: usize) -> Vec<Vec<Round>> {
    let rs: Vec<Round> = (0..3usize.pow(n as u32)).map(|i| (0..n).map(|u| (i / 3usize.pow(u as u32) % 3) as u8).collect()).collect();
    let (mut points, mut layer): (Vec<Vec<Round>>, Vec<Vec<Round>>) = (vec![], vec![vec![]]);
    for _ in 0..rounds {
        layer = layer.iter().flat_map(|h| rs.iter().map(move |x| [h.as_slice(), std::slice::from_ref(x)].concat())).collect();
        points.extend(layer.iter().cloned());
    }
    points
}

/// The stances robot x can take at the end of h: every non-empty set of the units it holds (so a dialogue
/// on a taken unit doesn't sink one on a unit of its own), or, standing on what it needs, any one of them.
fn stances(h: &[Round], n: usize, x: u8, all_held: bool) -> Vec<Vec<usize>> {
    let held: Vec<usize> = (0..n).filter(|&u| h[h.len() - 1][u] == x + 1).collect();
    if !all_held {
        return held.into_iter().map(|u| vec![u]).collect();
    }
    (1..1usize << held.len()).map(|m| held.iter().enumerate().filter(|(i, _)| m >> i & 1 == 1).map(|(_, &u)| u).collect()).collect()
}

/// The surviving norms with only the dialogues begun in round `from` or later (as `justify`'s `build`).
/// Under the omission reading every dialogue, standing on something or not, presupposes that its robot
/// may use some unit at every later point; under answerability counterfactual dialogues count, so every
/// robot has one from every round after every history.
fn build(n: usize, rounds: usize, omission: u8, all_held: bool, from: isize) -> World {
    let points = histories(n, rounds);
    let na = 4usize.pow(n as u32);
    let full: u32 = (1u32 << na) - 1;
    let mask_where = |p: &dyn Fn(&Verdicts) -> bool| (0..na).filter(|&i| p(&assignment(i, n))).fold(0u32, |m, i| m | 1 << i);
    let some: [u32; 2] = [A, B].map(|x| mask_where(&|v: &Verdicts| v.iter().any(|&w| w == x || w == FREE)));
    let unit: Vec<[u32; 2]> = (0..n).map(|u| [A, B].map(|x| mask_where(&|v: &Verdicts| v[u] == x))).collect();
    let mut ds: Vec<Dialogue> = vec![];
    if from < 0 {
        for x in [A, B] {
            ds.push(Dialogue { start: -1, robot: x, prefix: None, stance: vec![] });
        }
    }
    for (pi, h) in points.iter().enumerate() {
        if (h.len() as isize - 1) < from {
            continue;
        }
        for x in [A, B] {
            if omission != 0 {
                ds.push(Dialogue { start: h.len() as isize - 1, robot: x, prefix: Some(pi), stance: vec![] });
            }
            for st in stances(h, n, x, all_held) {
                ds.push(Dialogue { start: h.len() as isize - 1, robot: x, prefix: Some(pi), stance: st });
            }
        }
    }
    ds.sort_by_key(|d| d.start);
    let require = |d: &Dialogue, q: &[Round]| -> Option<u32> {
        if let Some(pi) = d.prefix {
            let p = &points[pi];
            if q.len() < p.len() || q[..p.len()] != p[..] {
                return None;
            }
        }
        let mut m = match omission {
            0 => full,
            1 => some[d.robot as usize],
            2 => if stranded(q, n, d.robot) { some[d.robot as usize] } else { full },
            _ => if precluded(q, n, d.robot) { some[d.robot as usize] } else { full },
        };
        for &u in &d.stance {
            let let_go = (d.start as usize + 1..q.len()).any(|i| q[i - 1][u] == d.robot + 1 && q[i][u] == 0);
            if !let_go {
                m &= unit[u][d.robot as usize];
            }
        }
        Some(m)
    };
    // the dialogues that count, earliest first: a group is checked against those before it
    let mut allowed = vec![full; points.len()];
    let mut i = 0;
    while i < ds.len() {
        let j = i + ds[i..].iter().take_while(|d| d.start == ds[i].start).count();
        let reqs: Vec<Vec<(usize, u32)>> = (i..j).map(|k| points.iter().enumerate().filter_map(|(qi, q)| require(&ds[k], q).map(|m| (qi, m))).collect()).collect();
        let ok: Vec<bool> = reqs.iter().map(|r| r.iter().all(|&(qi, m)| allowed[qi] & m != 0)).collect();
        for (k, r) in reqs.iter().enumerate() {
            if ok[k] {
                for &(qi, m) in r {
                    allowed[qi] &= m;
                }
            }
        }
        i = j;
    }
    World { n, points, allowed }
}

/// The self-application test: proposed by a robot in round s after any history, standing on what it holds,
/// do the norms surviving the dialogues begun from s on leave it that at every later point until it lets go?
fn test(n: usize, rounds: usize, omission: u8, all_held: bool) -> Result<(), String> {
    for s in 0..rounds as isize {
        let w = build(n, rounds, omission, all_held, s);
        for (pi, p) in w.points.iter().enumerate().filter(|(_, p)| p.len() as isize == s + 1) {
            for x in [A, B] {
                let st: Vec<usize> = (0..n).filter(|&u| p[p.len() - 1][u] == x + 1).collect();
                if st.is_empty() {
                    continue;
                }
                for (qi, q) in w.points.iter().enumerate().filter(|(_, q)| q.len() >= p.len() && q[..p.len()] == p[..]) {
                    for &u in &st {
                        let let_go = (s as usize + 1..q.len()).any(|i| q[i - 1][u] == x + 1 && q[i][u] == 0);
                        let ok = w.allowed[qi] != 0 && (0..4usize.pow(n as u32)).all(|a| w.allowed[qi] >> a & 1 == 0 || assignment(a, n)[u] == x);
                        if !let_go && !ok {
                            let _ = pi;
                            return Err(format!("{} proposes in round {s} after {}, standing on unit {}; at {} the surviving norms leave {}", who(x), show(p), u + 1, show(q), describe(w.allowed[qi], n)));
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// The surviving verdicts at a point, unit by unit.
fn describe(m: u32, n: usize) -> String {
    if m == 0 {
        return "nothing: no norm survives there".to_string();
    }
    (0..n)
        .map(|u| {
            let vs: Vec<&str> = (0..4u8).filter(|&w| (0..4usize.pow(n as u32)).any(|i| m >> i & 1 == 1 && assignment(i, n)[u] == w)).map(who).collect();
            format!("unit {} to {}", u + 1, if vs.is_empty() { "no verdict at all".to_string() } else { vs.join(" or ") })
        })
        .collect::<Vec<_>>()
        .join(", ")
}

fn check(w: &World, rule: &Rule) -> Result<(), String> {
    for (qi, q) in w.points.iter().enumerate() {
        let v = (rule.f)(q, w.n);
        if w.allowed[qi] >> index(&v) & 1 == 0 {
            let says: Vec<String> = v.iter().enumerate().map(|(u, &x)| format!("unit {} to {}", u + 1, who(x))).collect();
            return Err(format!("at {}: it gives {}; the counted dialogues leave {}", show(q), says.join(", "), describe(w.allowed[qi], w.n)));
        }
    }
    Ok(())
}

/// `ae justify necessity`
pub fn report() -> String {
    let rounds = 3;
    let mut out = format!("necessity: robots A and B, units of sustenance, {rounds} rounds; a robot argues in a round only if it held a unit\n");
    out += "the round before. A history records who holds each unit each round, e.g. [A_ AB] (unit 1 A's, unit 2 nobody's; then\n";
    out += "A and B hold one each). Can a robot that never held a unit claim one?\n";
    for (n, label) in [(1, "the last unit: one unit"), (2, "surplus: two units, one to spare")] {
        writeln!(out, "\n{label}").unwrap();
        for (omission, stand) in [(0u8, true), (1, true), (1, false), (0, false), (2, true), (3, true)] {
            if n == 1 && !stand {
                continue;
            }
            let w = build(n, rounds, omission, stand, -1);
            let reading = format!("prevention by {}; a dialogue stands on {}", ["force only", "omission too", "omission by the robot that took up what the needy let go", "omission by the robot that first took up a unit while the needy had none (the proviso)"][omission as usize], if stand { "all it holds" } else { "what it needs" });
            writeln!(out, "  reading: {reading}").unwrap();
            match test(n, rounds, omission, stand) {
                Ok(()) => writeln!(out, "    self-application test: passes").unwrap(),
                Err(e) => writeln!(out, "    self-application test: FAILS\n      {e}").unwrap(),
            }
            // with one unit, surplus to the needy is AE
            for r in RULES.iter().enumerate().filter(|(i, _)| n > 1 || *i != 1).map(|(_, r)| r) {
                match check(&w, r) {
                    Ok(()) => writeln!(out, "    + {}", r.name).unwrap(),
                    Err(e) => writeln!(out, "    - {}\n        {e}", r.name).unwrap(),
                }
            }
        }
    }
    out += "\nprevention by omission fails the test, for the last unit and for a surplus: a robot proposing while it holds\n";
    out += "sustenance can't be guaranteed it against the claim of a needy robot that could begin arguing at the same\n";
    out += "moment. With force only, possession is the only verdict, whether a dialogue stands on all it holds or on the\n";
    out += "one unit it needs: any unit it holds could be the one it needs, so each is protected, the surplus too. Need\n";
    out += "gives no title, and a robot that never held a unit has no claim to one. Nor does a robot whose need its own\n";
    out += "release left, once the other took the unit up (own release, refuted at [A _ B] under the readings that pass).\n";
    out += "Both readings name the units a dialogue stands on. One that presupposes only that some unit stays its robot's\n";
    out += "isn't tested here; with a surplus it leaves room for the needy robot's claim (Lean omission_iff_room).\n";
    out += "Read as prevention, a duty only on the robot that took up what the needy let go fails the test too, with a\n";
    out += "surplus as well: the taker, proposing on what it took up, is left nothing. The same holds for the proviso's\n";
    out += "case, a duty only on the robot whose first appropriation left the needy none: the appropriator, proposing on\n";
    out += "what it appropriated, is left nothing. Within the model's acts (taking up, letting go, taking) these are the\n";
    out += "ways one robot's act leaves another without sustenance, besides a taking, which is owed restitution (#17).\n";
    out
}
