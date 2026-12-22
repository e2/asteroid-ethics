//! The conventions checked together (`ae justify together`; ../docs/premises.md #153). Each passes by itself in its own report.
//! Here ten of them share one history, in all 1024 combinations: three robots, two goods, up to five events.
//!
//! A owns and holds one good, B the other; A and B are partners. A price is one unit, and so is a good, so that a claim is for one unit.

use rustc_hash::FxHashSet;
use std::fmt::Write;

const NOBODY: u8 = 3;
const EVENTS: usize = 5;

/// The second reading of each convention; the first is in force where the bit isn't set.
const NAMES: [(&str, &str); 10] = [
    ("C1", "title passes on payment"),
    ("C2", "a promise passes title when due"),
    ("C4", "a debtor's other goods may be taken"),
    ("C5", "an order is its author's act too"),
    ("C7", "dropping lets nothing go"),
    ("C8", "a lie lets nothing go"),
    ("C9", "a gift must be accepted"),
    ("C10", "only the victim may collect"),
    ("C13", "partners answer for each other"),
    ("C14", "an unnamed taking is set off"),
];
const C1: u32 = 1;
const C2: u32 = 2;
const C4: u32 = 4;
const C5: u32 = 8;
const C7: u32 = 16;
const C8: u32 = 32;
const C9: u32 = 64;
const C10: u32 = 128;
const C13: u32 = 256;
const C14: u32 = 512;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
struct Good {
    holder: u8,
    /// `NOBODY`: open to all, unless `gone`
    owner: u8,
    gone: bool,
    /// sold and delivered, not yet paid: seller and buyer
    sale: Option<(u8, u8)>,
    promise: Option<(u8, u8)>,
}

/// A claim for one unit: its holder, and the set of those that answer.
type Claim = Option<(u8, u8)>;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct State {
    goods: [Good; 2],
    claims: [Claim; 2],
}

/// What goes wrong between conventions that each pass alone.
const FAULTS: [&str; 3] = [
    "a buyer pays, gets no title, and nobody answers for it",
    "a victim is made to answer for the wrong done to it",
    "a third robot's plain theft counts as collecting for another",
];

struct Law {
    conv: u32,
    /// payment for what doesn't pass goes back; no one answers to itself; only one's own claim is set off
    repaired: bool,
}

impl Law {
    fn on(&self, c: u32) -> bool {
        self.conv & c != 0
    }

    fn partner(&self, x: u8) -> u8 {
        if self.on(C13) && x < 2 { 1 << (1 - x) } else { 0 }
    }

    /// Calls `out` with each state one event later, and with the fault if that event shows one.
    fn step(&self, s: &State, mut out: impl FnMut(State, Option<usize>)) {
        for g in 0..2 {
            let good = s.goods[g];
            if good.gone {
                continue;
            }
            let put = |n: Good| {
                let mut t = *s;
                t.goods[g] = n;
                t
            };
            let h = good.holder;
            if h != NOBODY {
                // hand over: plain, on credit, obtained by a lie, unasked
                for y in (0..3).filter(|&y| y != h) {
                    for kind in 0..4 {
                        let keeps = match kind {
                            0 => false,
                            1 => self.on(C1),
                            2 => self.on(C8),
                            _ => self.on(C9),
                        };
                        let own = good.owner == h;
                        let mut n = Good { holder: y, ..good };
                        if own && !keeps {
                            n.owner = y;
                        }
                        if own && kind == 1 && keeps {
                            n.sale = Some((h, y));
                        }
                        let mut t = put(n);
                        if own && kind == 1 && !keeps {
                            let Some(free) = t.claims.iter().position(Option::is_none) else { continue };
                            t.claims[free] = Some((h, 1 << y));
                        }
                        out(t, None);
                    }
                    if good.owner == h && good.promise.is_none() {
                        out(put(Good { promise: Some((h, y)), ..good }), None);
                    }
                }
                // drop
                let lets_go = good.owner == h && !self.on(C7);
                out(put(Good { holder: NOBODY, owner: if lets_go { NOBODY } else { good.owner }, ..good }), None);
                // use up, alone or on another's order
                for order in 0..3 {
                    let author = if order == h { None } else { Some(order) };
                    let mut t = put(Good { holder: NOBODY, owner: NOBODY, gone: true, sale: None, promise: None });
                    let o = good.owner;
                    let mut fault = None;
                    if o != h && o != NOBODY && author != Some(o) {
                        let Some(free) = t.claims.iter().position(Option::is_none) else { continue };
                        let mut by = 1 << h | self.partner(h);
                        if let Some(a) = author.filter(|_| self.on(C5)) {
                            by |= 1 << a | self.partner(a);
                        }
                        if self.repaired {
                            by &= !(1 << o);
                        }
                        if by >> o & 1 == 1 {
                            fault = Some(1);
                        }
                        t.claims[free] = Some((o, by));
                    }
                    out(t, fault);
                }
            }
            // a promise falls due
            if let Some((x, y)) = good.promise {
                let passes = self.on(C2) && good.owner == x;
                out(put(Good { promise: None, owner: if passes { y } else { good.owner }, ..good }), None);
            }
            // the buyer pays
            if let Some((x, y)) = good.sale {
                let passes = good.owner == x;
                let back = self.on(C8) || self.repaired;
                let n = Good { sale: None, owner: if passes { y } else { good.owner }, ..good };
                out(put(n), (!passes && !back).then_some(0));
            }
            // take, naming a claim or not
            for y in (0..3).filter(|&y| y != h) {
                if good.owner == NOBODY {
                    out(put(Good { holder: y, owner: y, ..good }), None);
                    continue;
                }
                for named in [true, false] {
                    let o = good.owner;
                    let mut t = put(Good { holder: y, ..good });
                    let mut fault = None;
                    if y != o && self.on(C4) && (named || self.on(C14)) {
                        let own_only = self.on(C10) || self.repaired && !named;
                        let hit = s.claims.iter().position(|c| c.is_some_and(|(v, by)| by >> o & 1 == 1 && (v == y || !own_only)));
                        if let Some(i) = hit {
                            let v = s.claims[i].unwrap().0;
                            t.goods[g].owner = v;
                            t.claims[i] = None;
                            if !named && v != y {
                                fault = Some(2);
                            }
                        }
                    }
                    out(t, fault);
                }
            }
        }
    }
}

/// The faults some history of up to `EVENTS` events shows, as a set, and the number of histories' ends looked at.
fn faults(law: &Law) -> (u32, usize) {
    let own = |x| Good { holder: x, owner: x, ..Good::default() };
    let start = State { goods: [own(0), own(1)], claims: [None; 2] };
    let mut seen = FxHashSet::default();
    seen.insert(start);
    let (mut now, mut found) = (vec![start], 0);
    for i in 0..EVENTS {
        let mut next = Vec::new();
        for s in &now {
            law.step(s, |t, fault| {
                if let Some(f) = fault {
                    found |= 1 << f;
                }
                if i + 1 < EVENTS && seen.insert(t) {
                    next.push(t);
                }
            });
        }
        now = next;
    }
    (found, seen.len())
}

fn all(repaired: bool) -> Vec<(u32, usize)> {
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get()).min(8) as u32;
    let mut out = vec![(0, 0); 1024];
    std::thread::scope(|sc| {
        let hs: Vec<_> = (0..threads)
            .map(|k| sc.spawn(move || (k..1024).step_by(threads as usize).map(|conv| (conv, faults(&Law { conv, repaired }))).collect::<Vec<_>>()))
            .collect();
        for h in hs {
            for (conv, r) in h.join().unwrap() {
                out[conv as usize] = r;
            }
        }
    });
    out
}

/// The conventions a fault turns on, and the readings of those under which it shows.
fn turns_on(has: &dyn Fn(u32) -> bool) -> (Vec<usize>, Vec<u32>) {
    let on: Vec<usize> = (0..10).filter(|i| (0..1024).any(|c| has(c) != has(c ^ 1 << i))).collect();
    let mask = on.iter().fold(0, |m, i| m | 1 << i);
    (on, (0..1024).filter(|&c| c & !mask == 0 && has(c)).collect())
}

pub fn report() -> String {
    let mut out = format!("the conventions together: 3 robots, 2 goods, up to {EVENTS} events, all 1024 combinations of ten conventions\n\nsecond readings:\n");
    for (c, what) in NAMES {
        writeln!(out, "  {c:<4} {what}").unwrap();
    }
    for repaired in [false, true] {
        let r = all(repaired);
        let states: usize = r.iter().map(|x| x.1).sum();
        let bad = r.iter().filter(|x| x.0 != 0).count();
        let title = if repaired { "with the three repairs" } else { "as each convention stands by itself" };
        writeln!(out, "\n{title}: {bad} of 1024 combinations show a fault ({states} states)").unwrap();
        for (f, what) in FAULTS.iter().enumerate() {
            let has = |c: u32| r[c as usize].0 >> f & 1 == 1;
            let n = (0..1024).filter(|&c| has(c)).count();
            writeln!(out, "  {what}: {n}").unwrap();
            let (on, when) = turns_on(&has);
            for w in when {
                let side: Vec<_> = on.iter().map(|&i| format!("{}{}", if w >> i & 1 == 1 { "" } else { "not " }, NAMES[i].0)).collect();
                writeln!(out, "    when {}", side.join(", ")).unwrap();
            }
        }
    }
    out += "\nthe repairs: what is paid for something that doesn't pass goes back; no one answers to itself; only one's own claim is set off\n";
    out += "not here: C3, which acts on title as C9 does; C6, C11, C12 and C15, on status, degree, averted losses and who may argue\n";
    out
}

#[cfg(test)]
mod tests {
    #[test]
    fn repaired() {
        for conv in (0..1024).step_by(31).chain([1023]) {
            assert_eq!(super::faults(&super::Law { conv, repaired: true }).0, 0, "{conv}");
        }
    }
}
