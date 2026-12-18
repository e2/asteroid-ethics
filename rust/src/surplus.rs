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
//! Two readings of when such a dialogue ends (R5 says of one unit that letting it go ends the claim to it):
//! - **all let go:** it stands on the units not yet let go, until none is left;
//! - **one let go:** letting go of any unit it stood on ends it.
//!
//! A dialogue counts if it can be met beside the earlier ones for as long as they all last, whatever follows. That
//! makes **the rule of claims** (`World::claims`): holding units gives a robot a claim to some one of them, if every
//! claim can still be met beside it, now and after any releases. It looks at no future round, so it has no horizon.
//! `World::enumerate` follows every dialogue through every later point instead, up to a last round, and the two are
//! compared (Lean `claims_count`: they agree at every length): a dialogue begun within three rounds of the last one can count there only because the conflict it leads
//! to is cut off. (An earlier version of this report took such points at face value.)
//!
//! Dialogues begun in the same round can each agree with the earlier ones and still not all be met together. Two
//! tie rules:
//! - **all count:** each that agrees with the earlier ones counts;
//! - **no clash counts:** one that some set of the others leaves no room for doesn't count.
//!
//! In Lean: `some_unit_iff`, `grow_survives`, `taker_has_surplus`, `two_takers`, `release_proof_iff`, `clean_title`,
//! `no_lasting_title`.

use rayon::prelude::*;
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
    /// Per robot and set of units: the assignments that give it some one of them.
    keeps: Vec<Vec<Set>>,
    /// Per robot: the assignments under which it may use some unit.
    may_use: Vec<Set>,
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
        let mut w = World { m, n, rounds, one_ends, all, offset, assignments, keeps: vec![], may_use: vec![] };
        w.keeps = (0..m).map(|x| (0..1usize << n).map(|s| w.where_(|a| (0..n).any(|u| s >> u & 1 == 1 && a[u] == x))).collect()).collect();
        w.may_use = (0..m).map(|x| w.where_(|a| a.iter().any(|&v| v == x || v == m))).collect();
        w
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

    /// What every assignment must leave open before any dialogue on units: by omission, some unit to every robot.
    fn start(&self, omission: bool) -> Set {
        let full = self.where_(|_| true);
        if omission { self.may_use.iter().fold(full, |s, m| s & m) } else { full }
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

    /// Per point, what the counted dialogues allow, each followed through every later point up to the last round.
    fn enumerate(&self, omission: bool) -> Vec<Set> {
        let mut allowed = vec![self.start(omission); self.offset[self.rounds]];
        for len in 1..=self.rounds {
            for i in 0..self.all.len().pow(len as u32) {
                let begun: Vec<Vec<(usize, Set)>> = (0..self.m).map(|x| self.follow(len, i, x).into_iter().map(|(q, s)| (q, self.keeps[x][s])).collect()).collect();
                let agree: Vec<usize> = (0..self.m).filter(|&x| begun[x].iter().all(|&(q, s)| allowed[q] & s != 0)).collect();
                let counted = no_clash(agree.len(), |group| {
                    let mut left = std::collections::HashMap::new();
                    agree.iter().enumerate().filter(|(b, _)| group >> b & 1 == 1).all(|(_, &x)| begun[x].iter().all(|&(q, s)| {
                        let l = left.entry(q).or_insert(allowed[q]);
                        *l &= s;
                        *l != 0
                    }))
                });
                for b in counted {
                    for &(q, s) in &begun[agree[b]] {
                        allowed[q] &= s;
                    }
                }
            }
        }
        allowed
    }
}

/// Of `k` dialogues, those that no set of the others, met together, leaves no room for.
fn no_clash(k: usize, met: impl Fn(usize) -> bool) -> Vec<usize> {
    let met: Vec<bool> = (0..1usize << k).map(met).collect();
    (0..k).filter(|b| !(0..met.len()).any(|g| g >> b & 1 == 0 && met[g] && !met[g | 1 << b])).collect()
}

impl World {
    /// What a round's releases leave of a claim to some unit of `s` (0: the claim has ended).
    fn lapse(&self, s: usize, gone: usize) -> usize {
        if self.one_ends && s & gone != 0 { 0 } else { s & !gone }
    }

    /// Can these claims (robot, units) all be met, now and whatever their robots let go of later?
    fn meetable(&self, start: Set, claims: &[(usize, usize)]) -> bool {
        let subsets = 1usize << self.n;
        (0..subsets.pow(self.m as u32)).all(|d| {
            claims.iter().fold(start, |s, &(x, units)| match self.lapse(units, d / subsets.pow(x as u32) % subsets) {
                0 => s,
                left => s & self.keeps[x][left],
            }) != 0
        })
    }

    /// The units a round's releases free: those robot x held in the round before and nobody holds now.
    fn gone(&self, before: &Round, now: &Round, x: usize) -> usize {
        (0..self.n).filter(|&u| now[u] == 0).fold(0, |g, u| g | 1 << u) & self.held(before, x)
    }

    /// The rule of claims: holding units gives a robot a claim to some one of them, if every claim can still be met
    /// beside it, whatever is let go later; a claim ends as its robot lets go. Returns every way of meeting them.
    fn claims(&self, h: &[Round], omission: bool, all_count: bool) -> Set {
        let start = self.start(omission);
        let mut claims: Vec<(usize, usize)> = vec![];
        for (i, r) in h.iter().enumerate() {
            if i > 0 {
                claims = claims.into_iter().map(|(x, s)| (x, self.lapse(s, self.gone(&h[i - 1], r, x)))).filter(|c| c.1 != 0).collect();
            }
            let with = |group: &[(usize, usize)]| self.meetable(start, &[&claims[..], group].concat());
            let agree: Vec<(usize, usize)> = (0..self.m).map(|x| (x, self.held(r, x))).filter(|&c| c.1 != 0 && with(&[c])).collect();
            let new: Vec<(usize, usize)> = if all_count {
                agree
            } else {
                no_clash(agree.len(), |g| with(&(0..agree.len()).filter(|b| g >> b & 1 == 1).map(|b| agree[b]).collect::<Vec<_>>())).into_iter().map(|b| agree[b]).collect()
            };
            claims.extend(new);
            claims.sort();
            claims.dedup();
        }
        claims.iter().fold(start, |s, &(x, units)| s & self.keeps[x][units])
    }

    /// The rule of claims at every point, in the order of `point`.
    fn all_claims(&self, omission: bool) -> Vec<Set> {
        (0..self.offset[self.rounds]).map(|q| self.claims(&self.at(q), omission, false)).collect()
    }

    fn at(&self, q: usize) -> Vec<Round> {
        let len = self.offset.iter().position(|&o| q < o).unwrap();
        self.history(len, q - self.offset[len - 1])
    }

    /// The self-application test: proposed by a robot that holds some units, do the norms surviving the dialogues
    /// begun from then on leave it some one of them at every later point, until its dialogue ends? What came before
    /// the proposal doesn't matter, so it is enough to propose in the first round.
    fn test(&self, omission: bool, all_count: bool) -> Result<(), String> {
        for q in 0..self.offset[self.rounds] {
            let h = self.at(q);
            let left = self.claims(&h, omission, all_count);
            for x in 0..self.m {
                let units = h.windows(2).fold(self.held(&h[0], x), |s, w| self.lapse(s, self.gone(&w[0], &w[1], x)));
                if units != 0 && (left == 0 || left & !self.keeps[x][units] != 0) {
                    return Err(format!("{} proposes after {}; at {} the surviving norms leave {}", self.name(x), self.show(&h[..1]), self.show(&h), self.describe(left)));
                }
            }
        }
        Ok(())
    }

    /// Is there a rule, any function from histories to assignments, that agrees with the counted dialogues and under
    /// which title persists until release (P2): a unit given to a robot stays given to it until it held it and let
    /// it go? Per history, the assignments from which such a rule can go on for every continuation.
    fn lasting(&self, allowed: &[Set]) -> Vec<Set> {
        let k = self.all.len();
        let mut good = allowed.to_vec();
        for len in (1..self.rounds).rev() {
            for i in 0..k.pow(len as u32) {
                let here = &self.all[i % k];
                let at = self.offset[len - 1] + i;
                good[at] = self.assignments.iter().enumerate().filter(|(b, _)| good[at] >> b & 1 == 1).filter(|(_, a)| {
                    self.all.iter().enumerate().all(|(c, next)| {
                        let kept: Vec<usize> = (0..self.n).filter(|&u| a[u] < self.m && !(here[u] as usize == a[u] + 1 && next[u] == 0)).collect();
                        good[self.offset[len] + i * k + c] & self.where_(|b| kept.iter().all(|&u| b[u] == a[u])) != 0
                    })
                }).fold(0, |s, (b, _)| s | 1 << b);
            }
        }
        good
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
    /// It stays its holder's, but a holding with another's unit in it gives title to nothing.
    Clean,
}

struct Rule {
    name: &'static str,
    surplus: Surplus,
}

const RULES: [Rule; 5] = [
    Rule { name: "possession, unit by unit", surplus: Surplus::Kept },
    Rule { name: "lent: while a robot has none and no unit is free, it may use the unit the largest holder took up last; title stays", surplus: Surplus::Lent },
    Rule { name: "given: the same, and it owns that unit once it takes it up", surplus: Surplus::Given },
    Rule { name: "taken in need: a robot with none owns any unit it takes up from a robot that had another", surplus: Surplus::Taken },
    Rule { name: "clean holding: possession, but holding a unit that is another's gives no title to the others held with it", surplus: Surplus::Clean },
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
                Surplus::Kept | Surplus::Lent | Surplus::Clean => false,
                Surplus::Given => in_need && name == Some(u),
                Surplus::Taken => in_need,
            };
            // what the robot's other units are after this round's releases
            let tainted = rule.surplus == Surplus::Clean && g != 0 && (0..n).any(|v| x[v] == g && before[v] != 0 && before[v] != g);
            if r == 0 && !tainted || passes || (prev[u] == r && g == 0) {
                title[u] = g;
            }
            if title[u] != r {
                since[u] = i + 1;
            }
        }
        prev = x.clone();
    }
    let mut v: Vec<usize> = title.iter().map(|&r| if r == 0 { m } else { r as usize - 1 }).collect();
    if let (true, Some(u)) = (omission && !matches!(rule.surplus, Surplus::Kept | Surplus::Clean), named(&title, &since, m)) {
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
    out += "\nthe rule of claims: holding units gives a robot a claim to some one of them, if every claim can still be met beside\n";
    out += "it, now and whatever is let go later; a claim ends as its robot lets go; a norm must meet every claim. Against the\n";
    out += "counted dialogues, each followed through every later point (histories with 3 more rounds to come):\n";
    let cases: Vec<_> = [(2, 2, 3), (2, 3, 2), (3, 2, 2)].into_iter().flat_map(|c| ENDS.into_iter().flat_map(move |e| PREVENTION.map(|p| (c, e, p)))).collect();
    let rows: Vec<String> = cases
        .par_iter()
        .map(|&((m, n, upto), (e, ends), (o, p))| {
            let (w, small) = (World::new(m, n, upto + 3, e), World::new(m, n, upto, e));
            let (counted, claims) = (w.enumerate(o), small.all_claims(o));
            let differ = (0..claims.len()).filter(|&q| claims[q] != counted[q]).count();
            format!("  {m} robots, {n} units, {upto} rounds, {ends}, {p}: {differ} of {} histories differ\n", claims.len())
        })
        .collect();
    out += &rows.concat();
    out += "\nself-application test: does a proposer keep some unit it stands on, whatever follows?\n";
    for (m, n, rounds) in [(2, 1, 4), (2, 2, 4), (2, 3, 3), (3, 2, 3), (3, 3, 2)] {
        writeln!(out, "  {m} robots, {n} unit{}, {rounds} rounds", if n == 1 { "" } else { "s" }).unwrap();
        for (e, ends) in ENDS {
            let w = World::new(m, n, rounds, e);
            for (omission, prevention) in PREVENTION {
                for (all_count, tie) in [(true, "all begun at once count"), (false, "no clash counts")] {
                    match w.test(omission, all_count) {
                        Ok(()) => writeln!(out, "    {ends}, {prevention}, {tie}: passes").unwrap(),
                        Err(e) => writeln!(out, "    {ends}, {prevention}, {tie}: FAILS\n      {e}").unwrap(),
                    }
                }
            }
        }
    }
    out += "\na rule with lasting title: is there any function from histories to verdicts that meets every claim, and under which\n";
    out += "a unit that is a robot's stays its own until it lets it go? (every such function)\n";
    for (m, n, rounds) in [(2, 2, 4), (2, 3, 3), (3, 2, 3)] {
        for (e, ends) in ENDS {
            let w = World::new(m, n, rounds, e);
            for (o, p) in PREVENTION {
                let claims = w.all_claims(o);
                // only where the reading leaves some norm at all is the question about title
                if claims.contains(&0) || w.test(o, false).is_err() {
                    writeln!(out, "  {m} robots, {n} units, {rounds} rounds, {ends}, {p}: the test fails already").unwrap();
                    continue;
                }
                let lasting = w.lasting(&claims);
                // the failure a history leads to shows first where it holds most units
                let bad = (0..w.all.len()).filter(|&q| lasting[q] == 0).max_by_key(|&q| (w.held(&w.all[q], 0).count_ones(), std::cmp::Reverse(q)));
                writeln!(out, "  {m} robots, {n} units, {rounds} rounds, {ends}, {p}: {}", bad.map_or("yes".to_string(), |q| format!("no, e.g. from {}", w.show(&w.at(q))))).unwrap();
            }
        }
    }
    let h = |s: &str| -> Vec<Round> { s.split(' ').map(|r| r.chars().map(|c| if c == '_' { 0 } else { c as u8 - b'A' + 1 }).collect()).collect() };
    for (e, ends) in ENDS {
        writeln!(out, "\ntwo robots, two units, 4 rounds; a dialogue ends when {ends}; what is left after some histories:").unwrap();
        let w = World::new(2, 2, 4, e);
        let left: Vec<Vec<Set>> = PREVENTION.iter().map(|&(o, _)| w.all_claims(o)).collect();
        assert!(left.iter().flatten().all(|&s| s != 0));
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
    out += "in need the use of a unit: read so, a duty to give from a surplus stands (Lean some_unit_iff). But no rule then keeps a\n";
    out += "unit its owner's until it is let go: the robot in need may take whichever unit the rule names (Lean no_lasting_title).\n";
    out += "With force only, title can't last if letting go of one unit ends a dialogue, since a taker gets what it stands on alone\n";
    out += "(Lean taker_has_surplus). If only letting go of all does, claims that share a unit can't both count (Lean\n";
    out += "release_proof_iff), no taker gets title, and possession by clean holding passes (Lean clean_title).\n";
    out
}
