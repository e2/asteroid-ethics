//! Joint holding (`ae justify cotenancy`): a good two robots with separate bodies hold at once, such as
//! partners who take up a good together. A body shared by two arguers (Wollen's twins, literature WO1) is
//! not this case: it breaks F1 (open question 015).
//!
//! Two robots, one good. Each round records who holds it: nobody, A, B, or both. A robot that holds the good
//! in a round argues from it there, so it begins a dialogue standing on it; the dialogue is in force until
//! the robot lets its hold go (it held, it doesn't now, and nobody new took it up). Dialogues count under
//! answerability, from the proposal on: of two that conflict, the earlier. Two begun in the same round have
//! no earlier one, so a **tie rule** decides: A's counts, B's counts, both count, or neither.
//!
//! Two readings of what a dialogue standing on a jointly held good presupposes:
//! - **exclusive:** its robot alone may use the good while the dialogue is in force (R2, as for any good);
//!   two such dialogues of different robots in force at once conflict;
//! - **use:** its robot may use the good, as with copies (#7): no two conflict.
//!
//! The self-application test: a proposer that holds the good, alone or jointly, keeps what its dialogue
//! presupposes at every point until it lets go. Under the exclusive reading every tie rule fails where two
//! hold at once, and answerability passes on every history where no two ever do. Under the use reading every
//! tie rule passes, with the verdict "both may use" wherever both hold. So the model admits joint holding
//! only as joint use; exclusive control of a jointly held good has no rule that passes, and any division is a
//! convention. The test doesn't choose between the two readings.
//!
//! Letting go is the core's: a robot releases when it held and nobody new holds, so a change from one holder
//! to another is a taking, and a gift is a release then a take-up, as in Lean (`lets`, `gift`).

use std::fmt::Write;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tie {
    AFirst,
    BFirst,
    Both,
    Neither,
}

const TIES: [(Tie, &str); 4] = [(Tie::AFirst, "A's counts"), (Tie::BFirst, "B's counts"), (Tie::Both, "both count"), (Tie::Neither, "neither counts")];

/// Who holds the good in a round, as a bitmask: 1 is A, 2 is B, 3 both.
type Track = Vec<u8>;

fn tracks(n: usize) -> Vec<Track> {
    let mut out = vec![vec![0u8]];
    for _ in 0..n {
        out = out.into_iter().flat_map(|t| (0..4u8).map(move |g| {
            let mut t = t.clone();
            t.push(g);
            t
        })).collect();
    }
    out
}

fn holds(h: &Track, x: u8, i: usize) -> bool {
    h[i] >> x & 1 == 1
}

/// `x` lets its hold go in round `i`: it held, it doesn't now, and nobody who didn't hold before holds now.
fn released(h: &Track, x: u8, i: usize) -> bool {
    holds(h, x, i - 1) && !holds(h, x, i) && h[i] & !h[i - 1] == 0
}

fn release(h: &Track, x: u8, s: usize) -> usize {
    (s + 1..h.len()).find(|&i| released(h, x, i)).unwrap_or(h.len())
}

/// The dialogues begun at `s0` or later that count, as (robot, start, end).
fn counted(h: &Track, s0: usize, exclusive: bool, tie: Tie) -> Vec<(u8, usize, usize)> {
    let mut c: Vec<(u8, usize, usize)> = Vec::new();
    for s in s0..h.len() {
        let begun: Vec<(u8, usize, usize)> = (0..2).filter(|&x| holds(h, x, s)).map(|x| (x, s, release(h, x, s))).collect();
        let free = |d: &(u8, usize, usize), c: &[(u8, usize, usize)]| {
            !exclusive || !c.iter().any(|&(y, s2, e2)| y != d.0 && s2 <= d.1 && d.1 < e2)
        };
        let survivors: Vec<_> = begun.iter().copied().filter(|d| free(d, &c)).collect();
        if exclusive && survivors.len() == 2 {
            match tie {
                Tie::AFirst => c.push(survivors[0]),
                Tie::BFirst => c.push(survivors[1]),
                Tie::Both => c.extend(survivors),
                Tie::Neither => {}
            }
        } else {
            c.extend(survivors);
        }
    }
    c
}

/// The first proposal on `h` whose proposer doesn't keep what its dialogue presupposes, as (proposer, round
/// of the proposal, round where it loses it).
fn fails(h: &Track, exclusive: bool, tie: Tie) -> Option<(u8, usize, usize)> {
    for s0 in 1..h.len() {
        for x in 0..2u8 {
            if !holds(h, x, s0) {
                continue;
            }
            let c = counted(h, s0, exclusive, tie);
            for m in s0..release(h, x, s0) {
                let covering: Vec<u8> = c.iter().filter(|&&(_, s, e)| s <= m && m < e).map(|&(y, _, _)| y).collect();
                let kept = if exclusive { !covering.is_empty() && covering.iter().all(|&y| y == x) } else { covering.contains(&x) };
                if !kept {
                    return Some((x, s0, m));
                }
            }
        }
    }
    None
}

fn show(h: &Track) -> String {
    format!("[{}]", h[1..].iter().map(|&g| ["_", "A", "B", "AB"][g as usize]).collect::<Vec<_>>().join(" "))
}

fn witness(all: &[Track], exclusive: bool, tie: Tie) -> Option<String> {
    all.iter().find_map(|h| fails(h, exclusive, tie).map(|(x, s, m)| {
        format!("fails at {} ({} proposes in round {s}, loses it in round {m})", show(h), ["A", "B"][x as usize])
    }))
}

pub fn report(n: usize) -> String {
    let n = n.min(4);
    let all: Vec<Track> = (1..=n).flat_map(tracks).collect();
    let single: Vec<Track> = all.iter().filter(|h| !h.contains(&3)).cloned().collect();
    let mut out = String::new();
    writeln!(out, "Joint holding: a good two robots hold at once (`AB`: both hold it; `_`: nobody), 1 to {n} rounds").unwrap();
    writeln!(out, "a dialogue stands on the good wherever its robot holds it; two begun in the same round are settled by a tie rule").unwrap();
    writeln!(out, "{} histories, {} with no round where both hold", all.len(), single.len()).unwrap();
    for (exclusive, name) in [(true, "exclusive: its robot alone may use the good"), (false, "use: its robot may use the good")] {
        writeln!(out, "\n{name}").unwrap();
        for (tie, tname) in TIES {
            let v = |set: &[Track]| witness(set, exclusive, tie).unwrap_or_else(|| "passes".into());
            writeln!(out, "  {tname:<15} every history: {}", v(&all)).unwrap();
            if exclusive {
                writeln!(out, "  {:<15} no joint holding: {}", "", v(&single)).unwrap();
            }
        }
    }
    writeln!(out, "\nSo joint holding passes only as joint use: wherever both hold, both may use the good. Exclusive control of").unwrap();
    writeln!(out, "a jointly held good has no rule that passes; dividing it is a convention.").unwrap();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn joint_holding_passes_only_as_joint_use() {
        let all: Vec<Track> = (1..=3).flat_map(tracks).collect();
        let single: Vec<Track> = all.iter().filter(|h| !h.contains(&3)).cloned().collect();
        for (tie, _) in TIES {
            assert!(witness(&all, true, tie).is_some());
            assert!(witness(&all, false, tie).is_none());
        }
        assert!(witness(&single, true, Tie::AFirst).is_none());
    }
}
