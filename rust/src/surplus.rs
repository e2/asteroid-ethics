//! A surplus, when any unit will do (`ae justify surplus`, ../docs/justification.md §8). In `necessity` a
//! dialogue names the units it stands on. Here it stands on *some* unit: where units of sustenance are
//! substitutes, a robot's dialogue begun while it holds a set of units presupposes that some one of them stays
//! its own. Does a duty to give from a surplus then pass the self-application
//! test over whole histories, and which rule can say who gives what?
//!
//! `m` robots and `n` units. A history records, each round, who holds each unit. A norm says after each history
//! who may use each unit: a robot, anyone (`*`), or no one (`-`). Dialogues count as in `justify`: earlier
//! binds later. Prevention (R8) is read as by force only, or as by omission too: every robot's dialogue, from
//! the start, then presupposes that its robot may use some unit.
//!
//! Dialogues begun in the same round can each agree with the earlier ones and still not all be met together
//! (two robots each take one of a holder's two units). Two tie rules:
//! - **all count:** each that agrees with the earlier ones counts;
//! - **no clash counts:** one that some set of the others leaves no room for doesn't count.
//!
//! And two readings of when such a dialogue ends (R5 says of one unit that letting it go ends the claim to it):
//! - **all let go:** it stands on the units not yet let go, until none is left;
//! - **one let go:** letting go of any unit it stood on ends it.
//!
//! In Lean: `some_unit_iff`, `grow_survives`, `taker_has_surplus`, `two_takers`.

use std::fmt::Write;

/// A round: per unit, who holds it (0 nobody, else robot + 1).
type Round = Vec<u8>;
/// A set of norms' assignments at a point (bit per assignment), or of units (bit per unit).
type Set = u128;

struct World {
    m: usize,
    n: usize,
    rounds: usize,
    /// Does letting go of one unit end a dialogue that stood on it and others?
    one_ends: bool,
    /// Every possible round.
    all: Vec<Round>,
    /// Where the histories of each length start; a history is its rounds read as digits, the first leading.
    offset: Vec<usize>,
    /// Every assignment: per unit, a robot, `m` (anyone) or `m + 1` (no one).
    assignments: Vec<Vec<usize>>,
}

impl World {
    fn new(m: usize, n: usize, rounds: usize, one_ends: bool) -> World {
        let digits = |base: usize| -> Vec<Vec<usize>> { (0..base.pow(n as u32)).map(|i| (0..n).map(|u| i / base.pow(u as u32) % base).collect()).collect() };
        let all: Vec<Round> = digits(m + 1).into_iter().map(|r| r.into_iter().map(|g| g as u8).collect()).collect();
        let assignments = digits(m + 2);
        assert!(assignments.len() < 128);
        let mut offset = vec![0];
        for d in 1..=rounds {
            offset.push(offset[d - 1] + all.len().pow(d as u32));
        }
        World { m, n, rounds, one_ends, all, offset, assignments }
    }

    fn history(&self, len: usize, mut i: usize) -> Vec<Round> {
        let mut h: Vec<Round> = (0..len)
            .map(|_| {
                let r = self.all[i % self.all.len()].clone();
                i /= self.all.len();
                r
            })
            .collect();
        h.reverse();
        h
    }

    fn point(&self, h: &[Round]) -> usize {
        self.offset[h.len() - 1] + h.iter().fold(0, |i, x| i * self.all.len() + self.all.iter().position(|r| r == x).unwrap())
    }

    fn name(&self, w: usize) -> char {
        if w == self.m { '*' } else if w > self.m { '-' } else { (b'A' + w as u8) as char }
    }

    fn show(&self, h: &[Round]) -> String {
        format!("[{}]", h.iter().map(|x| x.iter().map(|&g| if g == 0 { '_' } else { self.name(g as usize - 1) }).collect::<String>()).collect::<Vec<_>>().join(" "))
    }

    fn describe(&self, s: Set) -> String {
        if s == 0 {
            return "nothing: no norm survives there".into();
        }
        let v: Vec<String> = self.assignments.iter().enumerate().filter(|(i, _)| s >> i & 1 == 1).map(|(_, a)| a.iter().map(|&w| self.name(w)).collect()).collect();
        v.join(", ")
    }

    fn where_(&self, p: impl Fn(&[usize]) -> bool) -> Set {
        self.assignments.iter().enumerate().filter(|(_, a)| p(a)).fold(0, |s, (i, _)| s | 1 << i)
    }

    fn full(&self) -> Set {
        self.where_(|_| true)
    }

    /// The units robot x holds in a round, as a set of units.
    fn held(&self, r: &Round, x: usize) -> usize {
        (0..self.n).filter(|&u| r[u] as usize == x + 1).fold(0, |s, u| s | 1 << u)
    }

    /// Every later point at which robot x's dialogue, begun at the end of history (len, i), still stands on
    /// something, with the units it still stands on.
    fn follow(&self, len: usize, i: usize, x: usize) -> Vec<(usize, usize)> {
        let (k, mut out, mut todo) = (self.all.len(), vec![], vec![(len, i, self.held(&self.all[i % self.all.len()], x))]);
        while let Some((d, j, s)) = todo.pop() {
            if s == 0 {
                continue;
            }
            out.push((self.offset[d - 1] + j, s));
            if d < self.rounds {
                for (c, next) in self.all.iter().enumerate() {
                    let gone = (0..self.n).filter(|&u| next[u] == 0).fold(0, |g, u| g | 1 << u) & self.held(&self.all[j % k], x);
                    todo.push((d + 1, j * k + c, if self.one_ends && s & gone != 0 { 0 } else { s & !gone }));
                }
            }
        }
        out
    }

    /// Per point, the assignments that the counted dialogues begun in round `from` or later allow.
    fn survivors(&self, omission: bool, all_count: bool, from: usize) -> Vec<Set> {
        let keeps: Vec<Vec<Set>> = (0..self.m).map(|x| (0..1usize << self.n).map(|s| self.where_(|a| (0..self.n).any(|u| s >> u & 1 == 1 && a[u] == x))).collect()).collect();
        let may_use = |x: usize| self.where_(|a| a.iter().any(|&w| w == x || w == self.m));
        let start = if omission { (0..self.m).fold(self.full(), |s, x| s & may_use(x)) } else { self.full() };
        let mut allowed = vec![start; self.offset[self.rounds]];
        for len in from + 1..=self.rounds {
            for i in 0..self.all.len().pow(len as u32) {
                // the dialogues begun at the end of this history, each with what it allows at every later point
                let begun: Vec<Vec<(usize, Set)>> = (0..self.m).map(|x| self.follow(len, i, x).into_iter().map(|(q, s)| (q, keeps[x][s])).collect()).collect();
                let mut counts: Vec<bool> = begun.iter().map(|d| d.iter().all(|&(q, s)| allowed[q] & s != 0)).collect();
                if !all_count {
                    let agree: Vec<usize> = (0..self.m).filter(|&x| counts[x]).collect();
                    let met = |group: usize| {
                        let mut left = std::collections::HashMap::new();
                        agree.iter().enumerate().filter(|(b, _)| group >> b & 1 == 1).all(|(_, &x)| begun[x].iter().all(|&(q, s)| {
                            let l = left.entry(q).or_insert(allowed[q]);
                            *l &= s;
                            *l != 0
                        }))
                    };
                    let met: Vec<bool> = (0..1usize << agree.len()).map(met).collect();
                    for (b, &x) in agree.iter().enumerate() {
                        counts[x] = !(0..met.len()).any(|g| g >> b & 1 == 0 && met[g] && !met[g | 1 << b]);
                    }
                }
                for (d, _) in begun.iter().zip(&counts).filter(|(_, &c)| c) {
                    for &(q, s) in d {
                        allowed[q] &= s;
                    }
                }
            }
        }
        allowed
    }

    /// The self-application test: proposed by a robot in round s after any history, while it holds some units,
    /// do the norms surviving the dialogues begun from s on leave it some one of them at every later point,
    /// until it has let go of them all?
    fn test(&self, omission: bool, all_count: bool) -> Result<(), String> {
        for s in 0..self.rounds {
            let allowed = self.survivors(omission, all_count, s);
            for i in 0..self.all.len().pow(s as u32 + 1) {
                for x in 0..self.m {
                    for (q, units) in self.follow(s + 1, i, x) {
                        let keeps = self.where_(|a| (0..self.n).any(|u| units >> u & 1 == 1 && a[u] == x));
                        if allowed[q] == 0 || allowed[q] & !keeps != 0 {
                            let len = self.offset.iter().position(|&o| q < o).unwrap();
                            let (p, at) = (self.history(s + 1, i), self.history(len, q - self.offset[len - 1]));
                            return Err(format!("{} proposes in round {s} after {}; at {} the surviving norms leave {}", self.name(x), self.show(&p), self.show(&at), self.describe(allowed[q])));
                        }
                    }
                }
            }
        }
        Ok(())
    }
}

/// How a rule treats a unit that a robot in need (entitled to none) could take from one entitled to more.
#[derive(Clone, Copy, PartialEq)]
enum Surplus {
    /// It stays its holder's: possession alone.
    Kept,
    /// The unit the largest holder took up last is the other's to use; title stays.
    Lent,
    /// The same, and the robot in need owns it once it takes it up.
    Given,
    /// The robot in need owns whichever unit it takes up.
    Taken,
}

struct Rule {
    name: &'static str,
    surplus: Surplus,
}

const RULES: [Rule; 4] = [
    Rule { name: "possession, unit by unit", surplus: Surplus::Kept },
    Rule { name: "lent: while a robot has none and no unit is free, it may use the unit the largest holder took up last; title stays", surplus: Surplus::Lent },
    Rule { name: "given: the same, and it owns that unit once it takes it up", surplus: Surplus::Given },
    Rule { name: "taken in need: a robot with none owns any unit it takes up from a robot that had another", surplus: Surplus::Taken },
];

fn count(title: &[u8], r: u8) -> usize {
    title.iter().filter(|&&t| t == r).count()
}

/// The unit a rule names while no unit is free and some robot is entitled to none: the one taken up last by the
/// robot entitled to most, if that robot
/// has another.
fn named(title: &[u8], since: &[usize], m: usize) -> Option<usize> {
    if title.contains(&0) || (1..=m as u8).all(|r| title.contains(&r)) {
        return None;
    }
    let most = (1..=m as u8).max_by_key(|&r| (count(title, r), std::cmp::Reverse(r)))?;
    (0..title.len()).filter(|&u| title[u] == most && count(title, most) > 1).max_by_key(|&u| (since[u], u))
}

/// The rule's verdicts after h. `omission`: does a robot in need have a claim to some unit before it takes one up?
fn verdicts(h: &[Round], m: usize, rule: &Rule, omission: bool) -> Vec<usize> {
    let n = h[0].len();
    let (mut title, mut since, mut prev) = (vec![0u8; n], vec![0usize; n], vec![0u8; n]);
    for (i, x) in h.iter().enumerate() {
        let before = title.clone();
        let name = named(&before, &since, m);
        for u in 0..n {
            let (g, r) = (x[u], before[u]);
            let in_need = g != 0 && g != r && count(&before, g) == 0 && count(&title, g) == 0 && count(&before, r) > 1;
            let passes = match rule.surplus {
                Surplus::Kept | Surplus::Lent => false,
                Surplus::Given => in_need && name == Some(u),
                Surplus::Taken => in_need,
            };
            if r == 0 || passes || (prev[u] == r && g == 0) {
                title[u] = g;
            }
            if title[u] != r {
                since[u] = i + 1;
            }
        }
        prev = x.clone();
    }
    let mut v: Vec<usize> = title.iter().map(|&r| if r == 0 { m } else { r as usize - 1 }).collect();
    if let (true, Some(u)) = (omission && rule.surplus != Surplus::Kept, named(&title, &since, m)) {
        let needy: Vec<usize> = (0..m).filter(|&x| !title.contains(&(x as u8 + 1))).collect();
        v[u] = if needy.len() == 1 { needy[0] } else { m };
    }
    v
}

fn check(w: &World, allowed: &[Set], rule: &Rule, omission: bool) -> Result<(), String> {
    for len in 1..=w.rounds {
        for i in 0..w.all.len().pow(len as u32) {
            let h = w.history(len, i);
            let v = verdicts(&h, w.m, rule, omission);
            let s = allowed[w.offset[len - 1] + i];
            if s & w.where_(|a| a == v) == 0 {
                return Err(format!("at {} it gives {}; the counted dialogues leave {}", w.show(&h), v.iter().map(|&x| w.name(x)).collect::<String>(), w.describe(s)));
            }
        }
    }
    Ok(())
}

const PREVENTION: [(bool, &str); 2] = [(false, "force only"), (true, "omission too")];

const ENDS: [(bool, &str); 2] = [(false, "all let go"), (true, "one let go")];

/// `ae justify surplus`
pub fn report() -> String {
    let mut out = String::from("surplus: units of sustenance are substitutes, so a dialogue begun while its robot holds some units presupposes that\n");
    out += "some one of them stays its own. It ends when all of them are let go, or when one is (two readings). A history records\n";
    out += "who holds each unit each round, e.g. [AA AB] (A holds both units, then one each); verdicts are written the same way,\n";
    out += "with * for anyone and - for no one.\n";
    out += "\nself-application test: does a proposer keep some unit it stands on, whatever follows? (the same under both readings of\n";
    out += "when a dialogue ends; the witnesses are from the first)\n";
    for (m, n, rounds) in [(2, 1, 4), (2, 2, 4), (2, 3, 3), (3, 2, 3), (3, 3, 2)] {
        writeln!(out, "  {m} robots, {n} unit{}, {rounds} rounds", if n == 1 { "" } else { "s" }).unwrap();
        let [w, other] = ENDS.map(|(e, _)| World::new(m, n, rounds, e));
        for (omission, prevention) in PREVENTION {
            for (all_count, tie) in [(true, "all begun at once count"), (false, "no clash counts")] {
                let verdict = w.test(omission, all_count);
                assert_eq!(verdict.is_ok(), other.test(omission, all_count).is_ok());
                match verdict {
                    Ok(()) => writeln!(out, "    prevention by {prevention}, {tie}: passes").unwrap(),
                    Err(e) => writeln!(out, "    prevention by {prevention}, {tie}: FAILS\n      {e}").unwrap(),
                }
            }
        }
    }
    let h = |s: &str| -> Vec<Round> { s.split(' ').map(|r| r.chars().map(|c| if c == '_' { 0 } else { c as u8 - b'A' + 1 }).collect()).collect() };
    for (e, ends) in ENDS {
        writeln!(out, "\ntwo robots, two units, 4 rounds; a dialogue ends when {ends} (the tie rules agree)").unwrap();
        let w = World::new(2, 2, 4, e);
        let left: Vec<Vec<Set>> = PREVENTION.iter().map(|&(o, _)| w.survivors(o, true, 0)).collect();
        for (&(o, _), l) in PREVENTION.iter().zip(&left) {
            assert!(*l == w.survivors(o, false, 0));
            assert!(l.iter().all(|&s| s != 0));
        }
        out += "  some norm survives after every history; what is left after some of them:\n";
        for s in ["AA", "AA AB", "AA BA", "AA BB", "AA AB _B"] {
            let q = w.point(&h(s));
            writeln!(out, "    [{s}]: {}", PREVENTION.iter().zip(&left).map(|((_, p), l)| format!("{p}: {}", w.describe(l[q]))).collect::<Vec<_>>().join("; ")).unwrap();
        }
        for rule in &RULES {
            writeln!(out, "  {}", rule.name).unwrap();
            for ((o, p), l) in PREVENTION.iter().zip(&left) {
                match check(&w, l, rule, *o) {
                    Ok(()) => writeln!(out, "    + {p}").unwrap(),
                    Err(e) => writeln!(out, "    - {p}: {e}").unwrap(),
                }
            }
        }
    }
    out += "\nwith at least as many units as robots the omission reading passes, and after [AA] every surviving norm gives the robot\n";
    out += "in need the use of a unit: read so, a duty to give from a surplus stands (Lean some_unit_iff). It fails with fewer units,\n";
    out += "and with three robots even force alone fails if all dialogues begun at once count (Lean two_takers). No rule here that\n";
    out += "fixes the unit survives: the robot in need may take the other one. Nor does possession, even with force only: once B\n";
    out += "has taken both of A's units, one of them is B's (after [AA BB]; Lean taker_has_surplus). Whether a robot that took one\n";
    out += "unit out of need owns it or has it on loan depends on when the giver's dialogue ends: after [AA AB _B], unit 2 is\n";
    out += "back to A under the first reading, and still B's under the second.\n";
    out
}
