//! The law of wrongs, checked apart from Lean (../docs/premises.md #113–#121): how much force, uses between acts, what
//! is owed for a loss or an injury, answers, arbitration, and the combined model. Each is written here from its
//! description, not from the Lean text, and tested by brute force over small cases (`ae justify wrongs`). A proof
//! shows that a statement follows from its definitions; this shows that definitions written twice agree.

/// Subsets of three interests, as bits.
type Set = u8;

fn sub(a: Set, b: Set) -> bool {
    a & !b == 0
}

/// The least sets in `v`: nothing in `v` takes strictly less.
fn least(v: &[Set]) -> Vec<Set> {
    v.iter().copied().filter(|&s| !v.iter().any(|&t| t != s && sub(t, s))).collect()
}

/// What a defender may do (R28 and R29, #118): up to a least force sure to stop the act, or, if none is sure, up to a
/// least one that might. `stops[w]`: the forces (bit f) that stop it in situation w; `known`: situations not ruled out.
fn permitted(avail: &[Set], stops: [u8; 2], known: u8, hit: Set) -> bool {
    let works = |f: Set, w: usize| stops[w] >> f & 1 == 1;
    let open = |w: &usize| known >> w & 1 == 1;
    let sure: Vec<Set> = avail.iter().copied().filter(|&f| (0..2).filter(open).all(|w| works(f, w))).collect();
    let might: Vec<Set> = avail.iter().copied().filter(|&f| (0..2).filter(open).any(|w| works(f, w))).collect();
    least(if sure.is_empty() { &might } else { &sure }).iter().any(|&n| sub(hit, n))
}

/// Force: every family of available forces, every way for them to stop the act in one situation and a fifth of the ways in another.
fn force() -> Result<u64, String> {
    let mut cases = 0;
    for family in 0..=255u8 {
        let avail: Vec<Set> = (0..8).filter(|f| family >> f & 1 == 1).collect();
        for a in 0..=255u8 {
            for b in (0..=255u8).step_by(5) {
                for known in 1..4u8 {
                    let ok = |h: Set| permitted(&avail, [a, b], known, h);
                    let sure = |f: Set| (known & 1 == 0 || a >> f & 1 == 1) && (known & 2 == 0 || b >> f & 1 == 1);
                    let might = |f: Set| (known & 1 != 0 && a >> f & 1 == 1) || (known & 2 != 0 && b >> f & 1 == 1);
                    cases += 1;
                    if avail.iter().any(|&f| might(f)) && !ok(0) {
                        return Err(format!("a victim left helpless: {avail:?} {a:#b} {b:#b}"));
                    }
                    for h in 0..8 {
                        if ok(h) && (0..8).any(|l| sub(l, h) && !ok(l)) {
                            return Err(format!("less refused: {avail:?} {h:#b}"));
                        }
                        if ok(h) && avail.iter().any(|&f| sure(f) && f != h && sub(f, h)) {
                            return Err(format!("more than something sure permitted: {avail:?} {h:#b}"));
                        }
                        if ok(h) && h != 0 && avail.contains(&0) && sure(0) {
                            return Err(format!("force after the act permitted: {avail:?} {h:#b}"));
                        }
                    }
                }
            }
        }
    }
    Ok(cases)
}

/// Uses between acts (#113): of all rules for two uses and three situations, exactly one lets nothing stop the owner and
/// refuses only what might.
fn gap() -> Result<u64, String> {
    let mut cases = 0;
    for fit in 0..64u8 {
        for known in 0..8u8 {
            let fits = |v: usize, w: usize| fit >> (3 * v + w) & 1 == 1;
            let good: Vec<u8> = (0..4u8)
                .filter(|rule| (0..2).all(|v| (rule >> v & 1 == 1) == (0..3).filter(|w| known >> w & 1 == 1).all(|w| fits(v, w))))
                .collect();
            let by_conditions: Vec<u8> = (0..4u8)
                .filter(|rule| {
                    let permits = |v: usize| rule >> v & 1 == 1;
                    let stopped = (0..2).any(|v| permits(v) && (0..3).any(|w| known >> w & 1 == 1 && !fits(v, w)));
                    let idle = (0..2).any(|v| !permits(v) && !(0..3).any(|w| known >> w & 1 == 1 && !fits(v, w)));
                    !stopped && !idle
                })
                .collect();
            cases += 1;
            if by_conditions.len() != 1 || by_conditions != good {
                return Err(format!("fit {fit:#b}, known {known:#b}: {by_conditions:?}, not {good:?}"));
            }
        }
    }
    Ok(cases)
}

/// The certain loss (#115): over every loss up to 3 in four courses and every set of courses not ruled out, the
/// amounts that are never a surcharge are those up to the least, and one is also always enough only if all agree.
fn loss() -> Result<u64, String> {
    let mut cases = 0;
    for code in 0..256u32 {
        let lost: Vec<u32> = (0..4).map(|i| code >> (2 * i) & 3).collect();
        for known in 1..16u32 {
            let open: Vec<u32> = (0..4).filter(|w| known >> w & 1 == 1).map(|w| lost[w as usize]).collect();
            let least = *open.iter().min().unwrap();
            cases += 1;
            for x in 0..5 {
                let fair = open.iter().all(|&l| x <= l);
                if fair != (x <= least) {
                    return Err(format!("{lost:?} {known:#b}: {x}"));
                }
                if fair && open.iter().all(|&l| l <= x) && open.iter().any(|&l| l != least) {
                    return Err(format!("{lost:?} {known:#b}: {x} is exact though the courses differ"));
                }
            }
        }
    }
    Ok(cases)
}

/// What is owed for an injury (#119): the cheapest remedy that gives back all that some remedy can.
fn owed(lost: Set, remedies: &[(u32, Set)]) -> Option<u32> {
    let can = remedies.iter().fold(0, |m, r| m | r.1);
    remedies.iter().filter(|r| sub(lost & can, r.1)).map(|r| r.0).min()
}

fn injury() -> Result<u64, String> {
    let mut cases = 0;
    let r = |c: u32| (c / 8, (c % 8) as Set);
    for a in 0..32 {
        for b in 0..32 {
            for c in 0..32 {
                let remedies = [r(a), r(b), r(c)];
                let can = remedies.iter().fold(0, |m, r| m | r.1);
                for lost in 0..8 {
                    cases += 1;
                    for more in (0..8).filter(|&m| sub(lost, m)) {
                        let (x, y) = (owed(lost, &remedies), owed(more, &remedies));
                        if y.is_some() && x.is_none_or(|x| x > y.unwrap()) {
                            return Err(format!("a worse harm owed less: {remedies:?} {lost:#b} {more:#b}"));
                        }
                        if sub(more & !lost, !can) && x != y {
                            return Err(format!("what nothing gives back changed the amount: {remedies:?}"));
                        }
                    }
                }
            }
        }
    }
    Ok(cases)
}

/// An act between robots, for `answers` (#114).
#[derive(Clone, Copy, Debug)]
struct Act {
    doer: u8,
    target: u8,
    size: u8,
    victim: u8,
    leave: bool,
    names: Option<usize>,
}

/// Which acts of a history are right, reading forwards: an act is right if it answers an earlier wrong done by its target to
/// the one it is done for, with that one's leave, and with the answers so far comes to no more than the wrong.
fn judge(h: &[Act]) -> Vec<bool> {
    let mut left: Vec<u8> = Vec::new();
    let mut right: Vec<bool> = Vec::new();
    for a in h {
        let ok = a.names.is_some_and(|j| {
            j < right.len() && !right[j] && h[j].doer == a.target && h[j].target == a.victim && (a.doer == a.victim || a.leave) && a.size <= left[j]
        });
        if ok {
            left[a.names.unwrap()] -= a.size;
        }
        right.push(ok);
        left.push(a.size);
    }
    right
}

/// Every history of three acts by three robots: the first is wrong, right answers never exceed the wrong, and what was
/// right is never answered.
fn answers() -> Result<u64, String> {
    let mut acts = Vec::new();
    for doer in 0..3u8 {
        for target in (0..3u8).filter(|&t| t != doer) {
            for size in 1..3 {
                for (victim, leave) in [(doer, false), (3 - doer - target, false), (3 - doer - target, true)] {
                    for names in [None, Some(0), Some(1)] {
                        acts.push(Act { doer, target, size, victim, leave, names });
                    }
                }
            }
        }
    }
    let mut cases = 0;
    for &a in &acts {
        for &b in &acts {
            for &c in &acts {
                let h = [a, b, c];
                let right = judge(&h);
                cases += 1;
                if right[0] {
                    return Err(format!("the first act is right: {h:?}"));
                }
                for (j, w) in h.iter().enumerate() {
                    let sum: u8 = h.iter().zip(&right).filter(|(x, r)| **r && x.names == Some(j)).map(|(x, _)| x.size).sum();
                    if sum > 0 && (right[j] || sum > w.size) {
                        return Err(format!("over-answered, or a right act answered: {h:?}"));
                    }
                }
            }
        }
    }
    Ok(cases)
}

/// Arbitration (#120): a deposit the wrongdoer agrees to, whatever the verdict, that makes the victim whole in every course exists
/// exactly when closing the matter is worth at least the doubt.
fn arbitration() -> Result<u64, String> {
    let mut cases = 0;
    for least in 0..5u32 {
        for doubt in 0..5u32 {
            for worth in 0..5u32 {
                let agrees = |d: u32| (0..12).all(|verdict: u32| verdict.min(d) <= worth);
                let whole = |d: u32| (least..=least + doubt).all(|lost| least + (lost - least).min(d) == lost);
                cases += 1;
                if (0..12).any(|d| agrees(d) && whole(d)) != (doubt <= worth) {
                    return Err(format!("least {least}, doubt {doubt}, worth {worth}"));
                }
            }
        }
    }
    Ok(cases)
}

/// An event of the combined model (#117), for robots 0 (A) and 1 (B) and two places.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ev {
    Use(usize, usize),
    /// a use while the owner is away: harmless (true) or not
    Meantime(usize, usize, bool),
    Answer(usize, usize),
    Leave(usize, usize),
    Stop(usize, usize),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug, Default)]
struct World {
    owner: [Option<usize>; 2],
    /// the creditor using the place on account
    guest: [Option<usize>; 2],
    /// `owes[x][v]`: rounds x owes v
    owes: [[u8; 2]; 2],
    /// did wrong last, and hasn't been stopped
    loose: [bool; 2],
}

impl World {
    /// Whom x wrongs by using p for itself.
    fn harmed(&self, x: usize, p: usize) -> Option<usize> {
        self.guest[p].filter(|&g| g != x).or(self.owner[p].filter(|&o| o != x))
    }
    /// Do `e`: whom it wronged.
    fn act(&mut self, e: Ev) -> Option<usize> {
        let (doer, wronged) = match e {
            Ev::Stop(x, y) => {
                let wronged = if self.loose[y] { None } else { Some(y) };
                self.loose[y] = false;
                (x, wronged)
            }
            Ev::Leave(x, p) => {
                if self.guest[p] == Some(x) {
                    self.guest[p] = None;
                } else if self.owner[p] == Some(x) {
                    (self.owner[p], self.guest[p]) = (None, None);
                }
                (x, None)
            }
            Ev::Meantime(x, _, true) => (x, None),
            Ev::Meantime(x, p, false) => (x, self.harmed(x, p)),
            Ev::Answer(x, p) if self.owner[p].is_some_and(|o| o != x && self.owes[o][x] > 0) && self.guest[p].is_none_or(|g| g == x) => {
                let o = self.owner[p].unwrap();
                self.owes[o][x] -= 1;
                self.guest[p] = Some(x);
                if self.owes[o][x] == 0 {
                    // the claim is used up: the debtor has all its places back
                    for q in 0..2 {
                        if self.owner[q] == Some(o) && self.guest[q] == Some(x) {
                            self.guest[q] = None;
                        }
                    }
                }
                (x, None)
            }
            Ev::Use(x, p) | Ev::Answer(x, p) => {
                let wronged = self.harmed(x, p);
                if wronged.is_none() && self.owner[p].is_none() {
                    self.owner[p] = Some(x);
                }
                (x, wronged)
            }
        };
        if let (Some(v), false) = (wronged, matches!(e, Ev::Stop(..))) {
            self.owes[doer][v] += 1;
        }
        self.loose[doer] = wronged.is_some();
        wronged
    }
}

fn events() -> Vec<(String, Ev)> {
    let mut v = Vec::new();
    for x in 0..2 {
        for p in 0..2 {
            let name = |c: char| format!("{c}{}{p}", ["A", "B"][x]);
            v.extend([(name('u'), Ev::Use(x, p)), (name('m'), Ev::Meantime(x, p, true)), (name('n'), Ev::Meantime(x, p, false)), (name('a'), Ev::Answer(x, p)), (name('l'), Ev::Leave(x, p))]);
        }
    }
    v.extend([("sAB".to_string(), Ev::Stop(0, 1)), ("sBA".to_string(), Ev::Stop(1, 0))]);
    v
}

/// Whom each event wrongs after every short history, in the form of ../lean/union_table.sh, whose output
/// ../lean/union_table.txt the test rust_and_lean_agree_on_the_combined_model compares with this.
pub fn union_table() -> String {
    let evs = events();
    let find = |n: &str| evs.iter().find(|e| e.0 == n).unwrap().clone();
    let mut out = String::new();
    for opening in [vec![], vec![find("uA0"), find("uB0"), find("uB0")]] {
        let mut layer = vec![opening];
        for n in 0..3 {
            for h in &layer {
                let mut w = World::default();
                for (_, e) in h {
                    w.act(*e);
                }
                let names: Vec<&str> = h.iter().map(|e| e.0.as_str()).collect();
                let verdicts: String = evs.iter().map(|(_, e)| w.clone().act(*e).map_or("_", |v| ["A", "B"][v])).collect();
                out += &format!("{}: {verdicts}\n", names.join(" "));
            }
            if n < 2 {
                layer = layer.iter().flat_map(|h| evs.iter().map(move |e| h.iter().cloned().chain([e.clone()]).collect())).collect();
            }
        }
    }
    out
}

/// The combined model over every state reachable in six events: title moves only by leaving and by the first use of an open place, a
/// wrongdoer may be stopped at once, whoever acted rightly may not, a place nobody owns has no guest.
fn combined() -> Result<u64, String> {
    let evs = events();
    let mut seen = rustc_hash::FxHashSet::default();
    let mut layer = vec![World::default()];
    let mut cases = 0;
    for _ in 0..6 {
        let mut next = Vec::new();
        for w in &layer {
            for (name, e) in &evs {
                let mut t = w.clone();
                let wronged = t.act(*e);
                cases += 1;
                let doer = match *e {
                    Ev::Use(x, _) | Ev::Meantime(x, _, _) | Ev::Answer(x, _) | Ev::Leave(x, _) | Ev::Stop(x, _) => x,
                };
                for p in 0..2 {
                    let left = matches!(*e, Ev::Leave(x, q) if q == p && w.owner[p] == Some(x));
                    let first = w.owner[p].is_none() && wronged.is_none() && t.owner[p] == Some(doer);
                    if t.owner[p] != w.owner[p] && !left && !first {
                        return Err(format!("title moved by {name} from {w:?}"));
                    }
                    if t.owner[p].is_none() && t.guest[p].is_some() {
                        return Err(format!("a guest where nobody owns, after {name} from {w:?}"));
                    }
                }
                if t.clone().act(Ev::Stop(1 - doer, doer)).is_none() != wronged.is_some() {
                    return Err(format!("stopping is wrong for a wrongdoer or right for another: {name} from {w:?}"));
                }
                let paid = |w: &World| w.owes.iter().flatten().map(|&n| n as i32).sum::<i32>();
                let change = paid(&t) - paid(w);
                let expected = if matches!(e, Ev::Stop(..)) { change == 0 } else if wronged.is_some() { change == 1 } else { change == 0 || change == -1 && matches!(e, Ev::Answer(..)) };
                if !expected {
                    return Err(format!("what is owed changed by {change}: {name} from {w:?}"));
                }
                if seen.insert(t.clone()) {
                    next.push(t);
                }
            }
        }
        layer = next;
    }
    Ok(cases)
}

pub fn report() -> String {
    let mut out = String::from("the law of wrongs, written a second time and tested over small cases\n\n");
    let checks: [(&str, &str, fn() -> Result<u64, String>); 7] = [
        ("force up to the necessary, with doubt", "#118, #121", force),
        ("uses between acts: one rule", "#113", gap),
        ("the certain loss", "#115", loss),
        ("what is owed for an injury", "#119", injury),
        ("answers never exceed the wrong", "#114", answers),
        ("arbitration: when the victim can count on being whole", "#120", arbitration),
        ("title, uses, claims, answers and force together", "#117", combined),
    ];
    for (what, result, check) in checks {
        out += &match check() {
            Ok(n) => format!("  {what:<56} {result:<11} holds in all {n} cases\n"),
            Err(e) => format!("  {what:<56} {result:<11} FAILS: {e}\n"),
        };
    }
    out += "\nthe combined model's verdicts agree with Lean's after every short history (../lean/union_table.txt)\n";
    out
}

#[cfg(test)]
mod tests {
    #[test]
    fn holds() {
        assert!(!super::report().contains("FAILS"));
    }
}
