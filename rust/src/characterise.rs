//! The characterisation of answerability (`ae justify characterise`): is it the only standard that passes the
//! self-application test, among *every* standard, not just the seven of `justify`?
//!
//! The model is Lean's executable one (`AE.Exec` in ../lean/Justify.lean), for the good: a track lists who
//! holds the good, round by round, and entry 0 is before the first round (nobody holds it). A robot that holds
//! the good at `s` has a dialogue `(x, s)` standing on it, in force until it releases the good (drops it). A
//! counted dialogue allows only its robot at the points it covers; a point may take the values every counted
//! dialogue covering it allows.
//!
//! A **standard** here is any function from a track to the set of its dialogues that count. Nothing else is
//! assumed: no order, no pairwise rule, no neutrality between robots. Every such function is enumerated, track
//! by track, and these axioms are imposed:
//! - **N (decision):** every point keeps some value (counted dialogues never contradict each other).
//! - **T (the test):** proposed by the robot that holds the good in round 1, the standard leaves it the good,
//!   alone, while its dialogue is in force. Applied from a proposal on, a standard is the same standard on the
//!   track from the proposal on: the proposer can't be bound by its proposal to what came before (Lean:
//!   `countsFrom`, `rebase`). So the test at every point of every track is T on the shifted track.
//! - **M (fresh start):** once no dialogue counted before round `s` is in force, what counts from `s` on is
//!   what the standard counts on the track from `s` on. Claims that have lapsed leave no trace.
//!
//! The question is which of them pin answerability down. Lean proves the answer for any number of robots at
//! every length (`characterise`, `answerability_unique` in ../lean/Justify.lean): T and M do. N follows.
//! Lean states M on the robots that cover each point rather than on the values they allow; given N the two
//! are the same.

use std::collections::HashMap;
use std::fmt::Write;

type Track = Vec<Option<u8>>;
type Dialogue = (u8, usize);

const FREE: u8 = 1 << 3;
const NOONE: u8 = 1 << 4;
const TOP: u8 = 0b1_1111;

fn only(x: u8) -> u8 {
    1 << x
}

fn tracks(k: u8, n: usize) -> Vec<Track> {
    let mut out = vec![vec![None]];
    for _ in 0..n {
        out = out.into_iter().flat_map(|t| (0..=k).map(move |v| { let mut t = t.clone(); t.push(if v == 0 { None } else { Some(v - 1) }); t })).collect();
    }
    out
}

fn last(h: &Track) -> usize {
    h.len() - 1
}

fn released(h: &Track, x: u8, i: usize) -> bool {
    h[i - 1] == Some(x) && h[i].is_none()
}

/// The dialogue is in force at `m`: begun by then, and its robot hasn't released the good since.
fn covers(h: &Track, d: Dialogue, m: usize) -> bool {
    d.1 <= m && (d.1 + 1..=m).all(|i| !released(h, d.0, i))
}

/// Every dialogue of the track, in time order.
fn dialogues(h: &Track) -> Vec<Dialogue> {
    (1..=last(h)).filter_map(|s| h[s].map(|x| (x, s))).collect()
}

fn allowed(h: &Track, c: &[Dialogue], m: usize) -> u8 {
    c.iter().filter(|&&d| covers(h, d, m)).fold(TOP, |v, &(x, _)| v & only(x))
}

fn verdict(h: &Track, c: &[Dialogue]) -> Vec<u8> {
    (1..=last(h)).map(|m| allowed(h, c, m)).collect()
}

fn decides(h: &Track, c: &[Dialogue]) -> bool {
    verdict(h, c).iter().all(|&v| v != 0)
}

/// T on one track: the holder in round 1 keeps the good alone while its dialogue is in force.
fn test_ok(h: &Track, c: &[Dialogue]) -> bool {
    match h.get(1).copied().flatten() {
        None => true,
        Some(x) => (1..=last(h)).all(|m| !covers(h, (x, 1), m) || allowed(h, c, m) == only(x)),
    }
}

/// The track from round `s` on, with nobody holding the good before it.
fn from(h: &Track, s: usize) -> Track {
    std::iter::once(None).chain(h[s..].iter().copied()).collect()
}

/// M on one track, given the standard's verdicts on the shorter tracks: once every dialogue counted before
/// round `s` has lapsed, the values the dialogues begun from `s` on allow are the verdict on the track from `s`.
fn fresh_ok(h: &Track, c: &[Dialogue], shorter: &dyn Fn(&Track) -> Vec<u8>) -> bool {
    (2..=last(h)).all(|s| {
        let lapsed = c.iter().filter(|d| d.1 < s).all(|&d| (s..=last(h)).all(|m| !covers(h, d, m)));
        if !lapsed {
            return true;
        }
        let later: Vec<Dialogue> = c.iter().copied().filter(|d| d.1 >= s).collect();
        (s..=last(h)).map(|m| allowed(h, &later, m)).collect::<Vec<u8>>() == shorter(&from(h, s))
    })
}

/// The standards of `justify`, and one that keeps the test but not M, as functions of a track.
fn greedy(h: &Track, order: &[Dialogue]) -> Vec<Dialogue> {
    let mut c: Vec<Dialogue> = Vec::new();
    for &d in order {
        if (1..=last(h)).all(|m| !covers(h, d, m) || allowed(h, &c, m) & only(d.0) != 0) {
            c.push(d);
        }
    }
    c.sort_by_key(|d| d.1);
    c
}

fn answerability(h: &Track) -> Vec<Dialogue> {
    greedy(h, &dialogues(h))
}

fn later(h: &Track) -> Vec<Dialogue> {
    greedy(h, &dialogues(h).into_iter().rev().collect::<Vec<_>>())
}

fn authority(h: &Track) -> Vec<Dialogue> {
    let ds = dialogues(h);
    greedy(h, &ds.iter().copied().filter(|d| d.0 == 0).chain(ds.iter().copied().filter(|d| d.0 != 0)).collect::<Vec<_>>())
}

fn clash(h: &Track, d: Dialogue, e: Dialogue) -> bool {
    d.0 != e.0 && (1..=last(h)).any(|m| covers(h, d, m) && covers(h, e, m))
}

fn all(h: &Track) -> Vec<Dialogue> {
    dialogues(h)
}

fn neither(h: &Track) -> Vec<Dialogue> {
    let ds = dialogues(h);
    ds.iter().copied().filter(|&d| !ds.iter().any(|&e| clash(h, d, e))).collect()
}

/// The first dialogue binds every later one; after it lapses, of two conflicting dialogues the later counts.
fn first_then_later(h: &Track) -> Vec<Dialogue> {
    let ds = dialogues(h);
    match ds.first() {
        None => vec![],
        Some(&d0) => {
            let rest: Vec<Dialogue> = ds[1..].iter().rev().copied().collect();
            greedy(h, &std::iter::once(d0).chain(rest).collect::<Vec<_>>())
        }
    }
}

fn show_track(h: &Track) -> String {
    format!("[{}]", h[1..].iter().map(|v| v.map_or('_', |x| (b'A' + x) as char)).collect::<String>())
}

fn show_set(c: &[Dialogue]) -> String {
    if c.is_empty() {
        return "none".into();
    }
    c.iter().map(|&(x, s)| format!("{}@{}", (b'A' + x) as char, s)).collect::<Vec<_>>().join(" ")
}

fn show_verdict(v: &[u8]) -> String {
    v.iter().map(|&x| match x {
        TOP => '*',
        0 => '!',
        x if x == only(0) => 'A',
        x if x == only(1) => 'B',
        x if x == only(2) => 'C',
        x if x & (FREE | NOONE) == FREE | NOONE => '*',
        _ => '?',
    }).collect()
}

/// Which axioms a named standard violates, on every track of up to `n` rounds over `k` robots, with a witness.
fn axioms_of(sel: &dyn Fn(&Track) -> Vec<Dialogue>, k: u8, n: usize) -> [Option<Track>; 3] {
    let mut bad: [Option<Track>; 3] = [None, None, None];
    for len in 1..=n {
        for h in tracks(k, len) {
            let c = sel(&h);
            let oks = [decides(&h, &c), test_ok(&h, &c), fresh_ok(&h, &c, &|t: &Track| verdict(t, &sel(t)))];
            for i in 0..3 {
                if !oks[i] && bad[i].is_none() {
                    bad[i] = Some(h.clone());
                }
            }
        }
    }
    bad
}

/// Every standard satisfying the axioms chosen, track by track: the admissible counted sets of each track.
/// With M, a track's admissible sets depend on the verdicts on the shorter tracks. If every shorter track has
/// one admissible verdict, M is checked exactly (`exact`); otherwise it is checked against answerability's.
fn solve(k: u8, n: usize, use_t: bool, use_m: bool) -> (HashMap<Track, Vec<Vec<Dialogue>>>, bool) {
    let mut adm: HashMap<Track, Vec<Vec<Dialogue>>> = HashMap::new();
    let mut exact = true;
    for len in 1..=n {
        let mut next: Vec<(Track, Vec<Vec<Dialogue>>)> = Vec::new();
        for h in tracks(k, len) {
            let ds = dialogues(&h);
            let mut ok_sets = Vec::new();
            for bits in 0u32..(1 << ds.len()) {
                let c: Vec<Dialogue> = ds.iter().enumerate().filter(|(i, _)| bits >> i & 1 == 1).map(|(_, &d)| d).collect();
                if !decides(&h, &c) || use_t && !test_ok(&h, &c) {
                    continue;
                }
                if use_m {
                    let shorter = |t: &Track| -> Vec<u8> {
                        let vs = verdicts(t, &adm[t]);
                        if vs.len() == 1 { vs[0].clone() } else { verdict(t, &answerability(t)) }
                    };
                    if !fresh_ok(&h, &c, &shorter) {
                        continue;
                    }
                }
                ok_sets.push(c);
            }
            next.push((h, ok_sets));
        }
        for (h, sets) in next {
            if use_m && verdicts(&h, &sets).len() != 1 {
                exact = false;
            }
            adm.insert(h, sets);
        }
    }
    (adm, exact)
}

/// The distinct verdicts of some counted sets.
fn verdicts(h: &Track, sets: &[Vec<Dialogue>]) -> Vec<Vec<u8>> {
    let mut vs: Vec<Vec<u8>> = sets.iter().map(|c| verdict(h, c)).collect();
    vs.sort();
    vs.dedup();
    vs
}

pub fn report(n: usize) -> String {
    let mut out = String::new();
    writeln!(out, "Characterisation of answerability: every standard, as any function from a track to the dialogues that count").unwrap();
    writeln!(out, "(the good; tracks of 1 to {n} rounds; `[_AB]`: nobody holds it in round 1, A in round 2, B in round 3;").unwrap();
    writeln!(out, " a verdict gives each round's value: A, B, C, `*` anyone, `!` no value).").unwrap();
    writeln!(out, "axioms: N every point keeps a value; T the self-application test (from every proposal on);").unwrap();
    writeln!(out, "        M fresh start: once every counted dialogue has lapsed, what counts next is what counts on the track from there").unwrap();
    for k in [2u8, 3] {
        writeln!(out, "\n{k} robots:").unwrap();
        writeln!(out, "  the named standards, and the axioms each violates (first witness):").unwrap();
        let named: [(&str, &dyn Fn(&Track) -> Vec<Dialogue>); 6] = [
            ("answerability", &answerability),
            ("later", &later),
            ("all", &all),
            ("neither", &neither),
            ("authority", &authority),
            ("first then later", &first_then_later),
        ];
        for (name, sel) in named {
            let bad = axioms_of(sel, k, n);
            let parts: Vec<String> = ["N", "T", "M"].iter().zip(bad.iter()).filter_map(|(a, w)| w.as_ref().map(|h| format!("{a} at {}", show_track(h)))).collect();
            writeln!(out, "    {name:<17} {}", if parts.is_empty() { "satisfies N, T, M".to_string() } else { format!("violates {}", parts.join(", ")) }).unwrap();
        }
        for (label, use_t, use_m) in [("N, T, M", true, true), ("N, T", true, false), ("N, M", false, true)] {
            let (adm, exact) = solve(k, n, use_t, use_m);
            let mut keys: Vec<&Track> = adm.keys().collect();
            keys.sort_by_key(|h| (h.len(), (*h).clone()));
            let total = keys.len();
            let empty = keys.iter().filter(|h| adm[**h].is_empty()).count();
            let unique_sets = keys.iter().filter(|h| adm[**h].len() == 1).count();
            let ae_ok = keys.iter().filter(|h| adm[**h].contains(&answerability(h))).count();
            let multi_verdict: Vec<&&Track> = keys.iter().filter(|h| verdicts(h, &adm[**h]).len() > 1).collect();
            writeln!(out, "  every standard satisfying {label}: {total} tracks; answerability admissible on {ae_ok}; one counted set on {unique_sets}; one verdict on {}; none admissible on {empty}{}",
                total - multi_verdict.len(), if use_m && !exact { " (M checked against answerability's verdict where a shorter track has several)" } else { "" }).unwrap();
            if let Some(h) = multi_verdict.first() {
                let ae_v = verdict(h, &answerability(h));
                let other = adm[**h].iter().find(|c| verdict(h, c) != ae_v).unwrap();
                writeln!(out, "    first track with another verdict: {} answerability counts {} ({}); also admissible: {} ({})",
                    show_track(h), show_set(&answerability(h)), show_verdict(&ae_v), show_set(other), show_verdict(&verdict(h, other))).unwrap();
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn named_standards_match_lean_on_short_tracks() {
        // A takes the good in round 1 and B takes it in round 2: answerability counts A's dialogue only.
        let h: Track = vec![None, Some(0), Some(1)];
        assert_eq!(answerability(&h), vec![(0, 1)]);
        assert_eq!(later(&h), vec![(1, 2)]);
    }
}
