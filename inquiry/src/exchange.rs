//! A criticism over time: somebody names a weak spot, looks into it, finds something or not; the other side answers, mends, or only talks. Every course of up to `LONG` moves is
//! gone through, for every way the spot may be. Rules on what follows from being at a point in such a course are then compared by what they get wrong. See exchange.md.

/// One premise or step of the proposal, as it is and not as anybody knows it to be.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Spot {
    flawed: bool,
    /// it is a premise: it can be named as one, and not be proved
    premise: bool,
}

/// What everybody can see of it.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Seen {
    Quiet,
    Named,
    Proved,
    Assumed,
    Broken,
}

#[derive(Clone, Copy, Debug)]
struct Point {
    spot: Spot,
    seen: Seen,
    /// whoever named it is looking into it
    looking: bool,
    /// it was said once that this is a premise
    said: bool,
    /// the critic spoke last
    critic_last: bool,
}

const SPOTS: [Spot; 4] = [Spot { flawed: false, premise: false }, Spot { flawed: false, premise: true }, Spot { flawed: true, premise: false }, Spot { flawed: true, premise: true }];
const LONG: usize = 6;
const MOVES: usize = 11;

/// What a move leads to, if it can be made. Nothing is shown that isn't so.
fn after(p: &Point, m: usize) -> Option<Point> {
    let named = p.seen == Seen::Named;
    match m {
        // the critic names it and begins to look; stops looking without a word; takes it back; finds the flaw
        0 if matches!(p.seen, Seen::Quiet | Seen::Assumed) => Some(Point { seen: Seen::Named, looking: true, critic_last: true, ..*p }),
        1 if named && p.looking => Some(Point { looking: false, ..*p }),
        2 if named => Some(Point { seen: if p.said { Seen::Assumed } else { Seen::Quiet }, looking: false, critic_last: false, ..*p }),
        3 if named && p.looking && p.spot.flawed => Some(Point { seen: Seen::Broken, looking: false, critic_last: true, ..*p }),
        // the defender answers: "it is a premise", or a proof, if there is one
        4 if matches!(p.seen, Seen::Quiet | Seen::Named) && (p.spot.premise || !p.spot.flawed) => {
            Some(Point { seen: if p.spot.premise { Seen::Assumed } else { Seen::Proved }, looking: false, said: p.spot.premise, critic_last: false, ..*p })
        }
        // it puts something else in its place, which is another proposal and may be flawed too
        5..=8 if matches!(p.seen, Seen::Named | Seen::Broken) => Some(Point { spot: SPOTS[m - 5], seen: Seen::Quiet, looking: false, said: false, critic_last: false }),
        // either says something that shows nothing
        9 => Some(Point { critic_last: true, ..*p }),
        10 => Some(Point { critic_last: false, ..*p }),
        _ => None,
    }
}

/// Every point of every course.
fn walk(p: Point, left: usize, see: &mut dyn FnMut(&Point)) {
    see(&p);
    if left > 0 {
        (0..MOVES).filter_map(|m| after(&p, m)).for_each(|q| walk(q, left - 1, see));
    }
}

fn points(see: &mut dyn FnMut(&Point)) {
    SPOTS.iter().for_each(|s| walk(Point { spot: *s, seen: Seen::Quiet, looking: false, said: false, critic_last: false }, LONG, see));
}

type Rule = (&'static str, fn(&Point) -> bool);

/// When is whoever granted this spot no longer held to what rests on it?
const RELEASE: [Rule; 5] = [
    ("as long as an error isn't ruled out", |p| p.seen != Seen::Proved),
    ("as soon as the spot is named", |p| matches!(p.seen, Seen::Named | Seen::Broken)),
    ("while the critic looks into it", |p| p.looking || p.seen == Seen::Broken),
    ("while the critic has the last word", |p| p.critic_last),
    ("once a flaw is shown", |p| p.seen == Seen::Broken),
];

/// When does what can't be undone, and rests on this spot, have to wait?
const WAIT: [Rule; 5] = [
    ("never", |_| false),
    ("as long as an error isn't ruled out", |p| !matches!(p.seen, Seen::Proved | Seen::Broken)),
    ("while the spot is named", |p| p.seen == Seen::Named),
    ("while the critic looks into it", |p| p.looking),
    ("the same, until it was answered once", |p| p.looking && !p.said),
];

/// What ends the critic's task, once it has asked others to wait for it? By move: 3 a finding, 4 an answer, 2 taking it back.
const ENDS: [(&str, &[usize]); 3] = [("only a finding", &[3]), ("a finding or an answer", &[3, 4]), ("either, or taking it back", &[3, 4, 2])];

/// For each rule on release: points where it frees from what is sound, where it holds to what was shown to be flawed, and where a word that shows nothing changes the verdict.
fn releases() -> Vec<[u64; 3]> {
    let mut n = vec![[0; 3]; RELEASE.len()];
    points(&mut |p| {
        for (r, n) in RELEASE.iter().zip(n.iter_mut()) {
            let free = r.1(p);
            n[0] += u64::from(free && !p.spot.flawed);
            n[1] += u64::from(!free && p.seen == Seen::Broken);
            n[2] += u64::from([9, 10].iter().any(|m| r.1(&after(p, *m).unwrap()) != free));
        }
    });
    n
}

/// For each rule on waiting: points where all wait and nobody is looking, where they wait though it was answered, and where nobody waits though a flaw is there and about to be
/// found: before any answer, and after it was said to be a premise.
fn waits() -> Vec<[u64; 4]> {
    let mut n = vec![[0; 4]; WAIT.len()];
    points(&mut |p| {
        for (r, n) in WAIT.iter().zip(n.iter_mut()) {
            let wait = r.1(p);
            n[0] += u64::from(wait && !p.looking);
            n[1] += u64::from(wait && p.said);
            n[2] += u64::from(!wait && p.looking && p.spot.flawed && !p.said);
            n[3] += u64::from(!wait && p.looking && p.spot.flawed && p.said);
        }
    });
    n
}

/// For each rule on what ends the task: points where nothing that anybody could do would end it, and where nothing that the critic could do would.
fn ends() -> Vec<[u64; 2]> {
    let mut n = vec![[0; 2]; ENDS.len()];
    points(&mut |p| {
        if p.looking {
            for (r, n) in ENDS.iter().zip(n.iter_mut()) {
                n[0] += u64::from(!r.1.iter().any(|m| after(p, *m).is_some()));
                n[1] += u64::from(!r.1.iter().any(|m| *m != 4 && after(p, *m).is_some()));
            }
        }
    });
    n
}

/// For whom does an answer count?
const ANSWERED: [(&str, fn(&[(usize, usize)], (usize, usize)) -> bool); 3] = [
    ("only for the asking it was given to", |_, _| false),
    ("for the critic that asked", |before, now| before.contains(&now)),
    ("for everybody", |before, now| before.iter().any(|b| b.1 == now.1)),
];
const ASKINGS: usize = 6;
const PLACES: usize = 2;

/// The most waits that `critics` can bring about by naming `PLACES` spots, in turns and again and again, if every question is answered at once.
fn most_waits(answered: fn(&[(usize, usize)], (usize, usize)) -> bool, critics: usize) -> usize {
    let kinds = critics * PLACES;
    (0..kinds.pow(ASKINGS as u32))
        .map(|code| {
            let asked: Vec<(usize, usize)> = (0..ASKINGS as u32).map(|i| code / kinds.pow(i) % kinds).map(|k| (k / PLACES, k % PLACES)).collect();
            (0..ASKINGS).filter(|i| !answered(&asked[..*i], asked[*i])).count()
        })
        .max()
        .unwrap()
}

pub fn report() -> String {
    let mut all = 0u64;
    points(&mut |_| all += 1);
    let mut o = format!("{all} points in all courses of up to {LONG} moves\n");
    let mut table = |title: &str, heads: &[&str], rows: Vec<(&str, Vec<u64>)>| {
        o += &format!("\n{title}\n  {:<38}{}\n", "", heads.iter().map(|h| format!("{h:>17}")).collect::<String>());
        for (name, n) in rows {
            o += &format!("  {name:<38}{}\n", n.iter().map(|x| format!("{x:>17}")).collect::<String>());
        }
    };
    table("When is one no longer held to what rests on the spot?", &["frees from sound", "holds to flawed", "turns on a word"], RELEASE.iter().zip(releases()).map(|(r, n)| (r.0, n.to_vec())).collect());
    table("When must wait what can't be undone?", &["nobody looks", "was answered", "flaw, unanswered", "flaw, a premise"], WAIT.iter().zip(waits()).map(|(r, n)| (r.0, n.to_vec())).collect());
    table("What ends the critic's task?", &["nothing can", "critic can't"], ENDS.iter().zip(ends()).map(|(r, n)| (r.0, n.to_vec())).collect());
    table("How often can critics make all wait? (2 spots, named 6 times, each answered at once)", &["1 critic", "2 critics", "3 critics"], ANSWERED.iter().map(|a| (a.0, (1..4).map(|c| most_waits(a.1, c) as u64).collect())).collect());
    o
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_what_is_shown_releases() {
        assert!(releases().iter().enumerate().all(|(i, n)| (*n == [0; 3]) == (i == 4)));
        // and no other rule by what can be seen does: wherever no flaw is shown, a sound spot looks the same
        let mut seen: Vec<((u8, bool, bool, bool), bool, bool)> = vec![];
        points(&mut |p| {
            let k = (p.seen as u8, p.looking, p.said, p.critic_last);
            match seen.iter_mut().find(|s| s.0 == k) {
                Some(s) => *s = (k, s.1 | p.spot.flawed, s.2 | !p.spot.flawed),
                None => seen.push((k, p.spot.flawed, !p.spot.flawed)),
            }
        });
        assert!(seen.iter().all(|(k, _, sound)| *sound == (k.0 != Seen::Broken as u8)));
    }

    #[test]
    fn one_rule_waits_for_nothing_idle_or_answered() {
        let w = waits();
        assert!(w.iter().enumerate().all(|(i, n)| (n[..3] == [0; 3]) == (i == 4)));
        // no rule spares all: what is openly assumed may turn out false while one acts on it
        assert!(w.iter().all(|n| *n != [0; 4]) && w[4][3] > 0);
    }

    #[test]
    fn the_task_needs_a_way_out() {
        let e = ends();
        assert!(e[0][0] > 0 && e[1][0] == 0 && e[1][1] > 0 && e[2] == [0; 2]);
    }

    #[test]
    fn taking_turns_gains_nothing_if_an_answer_counts_for_all() {
        for c in 1..4 {
            assert_eq!(ANSWERED.map(|a| most_waits(a.1, c)), [ASKINGS, ASKINGS.min(c * PLACES), PLACES]);
        }
    }

    #[test]
    fn exchange_md_shows_the_report() {
        assert!(include_str!("../exchange.md").contains(&report()), "exchange.md doesn't hold the current report");
    }
}
