//! Openness (`ae justify openness`): can R4, "a dialogue goes on until its robot lets go", be derived instead
//! of assumed?
//!
//! The model is the good of `characterise` (Lean's executable model), with pauses: each round records, besides
//! who holds the good, which robots argue. A robot begins a dialogue in a round where it holds the good and
//! argues. Dialogues count under answerability (of two that conflict, the earlier), counted from the proposal
//! on. What varies is the **lapse rule**: when a dialogue stops being in force. A rule here is *local*: whether a
//! dialogue lapses in a round depends only on what happens to its robot in that round:
//! - it lets the good go (held it, and nobody holds it now: R5's release);
//! - it holds the good;
//! - another robot holds it (it was taken, or passed on);
//! - nobody holds it, without a release by this robot;
//!
//! and whether it argues in that round. That is 8 situations, so 2^8 = 256 rules, among them:
//! - R4: lapse only on release;
//! - on pause: lapse on release, or in any round the robot doesn't argue (Murphy and Callahan's "only while
//!   arguing", for goods);
//! - only while it holds: lapse on release, or when another holds the good (possession as title);
//! - never: not even on release.
//!
//! Two tests, for a proposer that holds the good and argues at the point of its proposal:
//! - **(a) the self-application test as it stands:** it keeps the good, alone, while its dialogue is in force,
//!   under the rule being tested;
//! - **(b) openness:** a claim stays open to criticism until its proposer withdraws it, and a proposer answers
//!   criticism with the means it argued from. With R5, letting go is the withdrawal. So it keeps the good,
//!   alone, at every later point until it lets go, whatever the rule says about its dialogue.
//!
//! Both also require every point to keep a value. (b) states the horizon by openness and R5. What is computed is
//! which lapse rules survive that demand. Lean proves the general case (`openness`, `r4_unique` in
//! ../lean/Justify.lean): for *any* lapse rule, not only local ones, and any standard that starts afresh, the
//! verdict under openness and R5 is R4's.

use rayon::prelude::*;
use std::fmt::Write;

#[derive(Clone, Copy, PartialEq)]
struct Round {
    holder: Option<u8>,
    argues: u8,
}

type Track = Vec<Round>;

const SITUATIONS: [&str; 8] = [
    "lets go, arguing", "lets go, paused",
    "holds, arguing", "holds, paused",
    "another holds, arguing", "another holds, paused",
    "nobody holds, arguing", "nobody holds, paused",
];

fn tracks(k: u8, n: usize) -> Vec<Track> {
    let mut out = vec![vec![Round { holder: None, argues: 0 }]];
    for _ in 0..n {
        out = out.into_iter().flat_map(|t| {
            (0..=k).flat_map(move |v| (0..1u8 << k).map(move |a| (v, a))).map(move |(v, a)| {
                let mut t = t.clone();
                t.push(Round { holder: if v == 0 { None } else { Some(v - 1) }, argues: a });
                t
            })
        }).collect();
    }
    out
}

fn released(h: &Track, x: u8, i: usize) -> bool {
    h[i - 1].holder == Some(x) && h[i].holder.is_none()
}

/// The situation of `x` in round `i`.
fn situation(h: &Track, x: u8, i: usize) -> usize {
    let kind = if released(h, x, i) {
        0
    } else if h[i].holder == Some(x) {
        1
    } else if h[i].holder.is_some() {
        2
    } else {
        3
    };
    kind * 2 + usize::from(h[i].argues >> x & 1 == 0)
}

/// The first round after `s` in which the dialogue `(x, s)` lapses under `rule`, or past the end.
fn end(h: &Track, rule: u8, x: u8, s: usize) -> usize {
    (s + 1..h.len()).find(|&i| rule >> situation(h, x, i) & 1 == 1).unwrap_or(h.len())
}

/// The first round after `s` in which `x` lets the good go, or past the end.
fn release(h: &Track, x: u8, s: usize) -> usize {
    (s + 1..h.len()).find(|&i| released(h, x, i)).unwrap_or(h.len())
}

/// The dialogues begun at `s0` or later, counted under answerability: each in time order counts unless a
/// counted dialogue of another robot is in force at some point where it is. Each as (robot, start, end).
fn counted(h: &Track, rule: u8, s0: usize) -> Vec<(u8, usize, usize)> {
    let mut c: Vec<(u8, usize, usize)> = Vec::new();
    for s in s0.max(1)..h.len() {
        if let Some(x) = h[s].holder {
            if h[s].argues >> x & 1 == 1 {
                let e = end(h, rule, x, s);
                if !c.iter().any(|&(y, s2, e2)| y != x && s < e2 && s2 < e) {
                    c.push((x, s, e));
                }
            }
        }
    }
    c
}

/// Fails the test (`open`: (b), else (a)) on track `h`: the first proposal point where the proposer isn't
/// guaranteed the good, with the point where it loses it.
fn fails(h: &Track, rule: u8, open: bool) -> Option<(usize, usize)> {
    for s0 in 1..h.len() {
        let Some(x) = h[s0].holder else { continue };
        if h[s0].argues >> x & 1 == 0 {
            continue;
        }
        let c = counted(h, rule, s0);
        let horizon = if open { release(h, x, s0) } else { end(h, rule, x, s0) };
        for m in s0..h.len() {
            let covering: Vec<u8> = c.iter().filter(|&&(_, s, e)| s <= m && m < e).map(|&(y, _, _)| y).collect();
            let conflict = covering.iter().any(|&y| y != covering[0]);
            if conflict || m < horizon && (covering.is_empty() || covering[0] != x) {
                return Some((s0, m));
            }
        }
    }
    None
}

/// The verdict at every point: the robots whose counted dialogues (all of them, from the first round) cover it.
fn verdict(h: &Track, rule: u8) -> Vec<Vec<u8>> {
    let c = counted(h, rule, 1);
    (1..h.len()).map(|m| c.iter().filter(|&&(_, s, e)| s <= m && m < e).map(|&(y, _, _)| y).collect::<Vec<_>>()).map(|mut v| { v.sort(); v.dedup(); v }).collect()
}

fn witness(k: u8, n: usize, rule: u8, open: bool) -> Option<(Track, usize, usize)> {
    (1..=n).find_map(|len| tracks(k, len).into_iter().find_map(|h| fails(&h, rule, open).map(|(s0, m)| (h, s0, m))))
}

fn show(h: &Track) -> String {
    let name = |x: u8| (b'A' + x) as char;
    format!("[{}]", h[1..].iter().map(|r| {
        let g = r.holder.map_or('_', name);
        let a: String = (0..3).filter(|&x| r.argues >> x & 1 == 1).map(name).collect();
        if a.is_empty() { format!("{g}") } else { format!("{g}{}", a.to_lowercase()) }
    }).collect::<Vec<_>>().join(" "))
}

fn describe(rule: u8) -> String {
    if rule == 0 {
        return "never".into();
    }
    (0..8).filter(|&i| rule >> i & 1 == 1).map(|i| SITUATIONS[i]).collect::<Vec<_>>().join("; ")
}

const R4: u8 = 0b0000_0011;
const ON_PAUSE: u8 = 0b1010_1011;
const WHILE_HOLDS: u8 = 0b0011_0011;
const NEVER: u8 = 0;
/// A justification stands until its conditions change (notes on origins): lapse in every situation but
/// holding the good while arguing.
const ANY_CHANGE: u8 = 0b1111_1011;
/// Until a change the robot didn't make: lapse on release, and wherever another holds the good or nobody
/// does without a release.
const OTHERS_CHANGE: u8 = 0b1111_0011;

pub fn report(n: usize) -> String {
    let mut out = String::new();
    writeln!(out, "Openness: which lapse rules survive, with pauses (`Ab`: A holds the good, B argues; `_`: nobody holds it)").unwrap();
    writeln!(out, "a lapse rule ends a dialogue in the rounds whose situation for its robot it lists ({} situations, 256 rules)", SITUATIONS.len()).unwrap();
    writeln!(out, "(a) the self-application test: the proposer keeps the good while its dialogue is in force under the rule").unwrap();
    writeln!(out, "(b) openness: the proposer keeps the good until it lets go (a claim stays open until withdrawn, R5)").unwrap();
    for (k, rounds) in [(2u8, n.min(4)), (3, n.min(3))] {
        writeln!(out, "\n{k} robots, 1 to {rounds} rounds:").unwrap();
        writeln!(out, "  named rules:").unwrap();
        for (name, rule) in [("R4", R4), ("on pause", ON_PAUSE), ("only while it holds", WHILE_HOLDS), ("never", NEVER), ("any change", ANY_CHANGE), ("change by others", OTHERS_CHANGE)] {
            let verdict = |open: bool| match witness(k, rounds, rule, open) {
                None => "passes".to_string(),
                Some((h, s0, m)) => format!("fails at {} (proposed in round {s0}, lost in round {m})", show(&h)),
            };
            writeln!(out, "    {name:<20} (a) {}", verdict(false)).unwrap();
            writeln!(out, "    {:<20} (b) {}", "", verdict(true)).unwrap();
        }
        let all: Vec<Track> = (1..=rounds).flat_map(|len| tracks(k, len)).collect();
        let results: Vec<(u8, bool, bool)> = (0..=255u8).collect::<Vec<_>>().into_par_iter().map(|rule| {
            let a = all.iter().all(|h| fails(h, rule, false).is_none());
            let b = all.iter().all(|h| fails(h, rule, true).is_none());
            (rule, a, b)
        }).collect();
        let pa = results.iter().filter(|r| r.1).count();
        let pb: Vec<u8> = results.iter().filter(|r| r.2).map(|r| r.0).collect();
        writeln!(out, "  every rule: {} tracks; {pa} of 256 pass (a), {} pass (b)", all.len(), pb.len()).unwrap();
        for &rule in &pb {
            let note = if rule == R4 {
                "  <- R4".to_string()
            } else if rule & R4 != R4 {
                "  (in force past letting go: R5 excludes it)".to_string()
            } else {
                let same = all.par_iter().all(|h| verdict(h, rule) == verdict(h, R4));
                format!("  (its robot begins a new dialogue in the same round; verdict {} R4's on every track)", if same { "equal to" } else { "differs from" })
            };
            writeln!(out, "    passes (b): {}{note}", describe(rule)).unwrap();
        }
        let r5 = results.iter().filter(|r| r.0 & R4 == R4).count();
        let r5a = results.iter().filter(|r| r.1 && r.0 & R4 == R4).count();
        let r5b = results.iter().filter(|r| r.2 && r.0 & R4 == R4).count();
        writeln!(out, "  of the {r5} rules that end a dialogue when its robot lets go (R5): {r5a} pass (a), {r5b} pass (b)").unwrap();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn r4_passes_and_lapse_on_pause_fails_openness() {
        assert!(witness(2, 3, R4, true).is_none());
        assert!(witness(2, 3, ON_PAUSE, false).is_none());
        assert!(witness(2, 3, ON_PAUSE, true).is_some());
    }

    /// "A justification stands until its conditions change" passes the test as it stands and fails
    /// openness, read either as any change or as a change made by others: only the robot's own withdrawal,
    /// letting go (R4), keeps the proposer the good.
    #[test]
    fn until_conditions_change_fails_openness() {
        for rule in [ANY_CHANGE, OTHERS_CHANGE] {
            assert!(witness(2, 3, rule, false).is_none());
            assert!(witness(2, 3, rule, true).is_some());
        }
    }
}
