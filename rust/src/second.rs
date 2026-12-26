//! Results that were proved in Lean only, written a second time from their descriptions and tested by brute force over
//! small cases (`ae justify second`; ../docs/premises.md #107–#112, #122–#164 and #166–#267). As in wrongs.rs, agreement shows that two
//! ways of writing a definition match, not that the definition is the right one.

use rustc_hash::FxHashSet;

type Check = Result<u64, String>;

fn sub(a: u32, b: u32) -> bool {
    a & !b == 0
}

fn bits(m: u32, n: u32) -> impl Iterator<Item = u32> {
    (0..n).filter(move |i| m >> i & 1 == 1)
}

fn fail<T: std::fmt::Debug>(what: &str, case: T) -> Check {
    Err(format!("{what}: {case:?}"))
}

/// Force on interests, by the strict reading (nothing the dialogue uses) and by R29's (of that, only what the act engages).
fn interests() -> Check {
    let mut cases = 0;
    for act in 0..16 {
        for own in 0..16 {
            let strict = |hit: u32| hit & own == 0;
            let except = |hit: u32| sub(hit & own, act);
            for hit in 0..16 {
                cases += 1;
                if act & own == 0 && strict(hit) != except(hit) {
                    return fail("the readings differ though nothing overlaps", (act, own, hit));
                }
                if own == 15 && except(hit) != sub(hit, act) {
                    return fail("whole body", (act, hit));
                }
            }
            if act & own != 0 && (0..16).any(|hit| sub(act, hit) && strict(hit)) {
                return fail("a force stops an overlapping act and passes", (act, own));
            }
        }
    }
    Ok(cases)
}

/// Approvals: an owner agrees to a partner or takes it back, an owner leaves. The partner is in at the approval that completes the set.
fn consent() -> Check {
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum E {
        Agree(u32, u32),
        Retract(u32, u32),
        Leave(u32),
    }
    let mut evs = Vec::new();
    for x in 0..3 {
        evs.push(E::Leave(x));
        for y in (0..3).filter(|&y| y != x) {
            evs.extend([E::Agree(x, y), E::Retract(x, y)]);
        }
    }
    let mut cases = 0;
    // (owners, approvals standing as pairs, the history)
    let mut layer: Vec<(u32, u32, Vec<E>)> = vec![(1, 0, vec![])];
    for _ in 0..5 {
        let mut next = Vec::new();
        for (owners, said, h) in &layer {
            for &e in &evs {
                let (mut o, mut s, mut h2) = (*owners, *said, h.clone());
                let pair = |x: u32, y: u32| 1 << (3 * x + y);
                match e {
                    E::Agree(x, y) if o >> x & 1 == 1 && o >> y & 1 == 0 => {
                        s |= pair(x, y);
                        if bits(o, 3).all(|z| s & pair(z, y) != 0) {
                            o |= 1 << y;
                            (0..3).for_each(|z| s &= !pair(z, y));
                        }
                    }
                    E::Retract(x, y) => s &= !pair(x, y),
                    E::Leave(x) => {
                        o &= !(1 << x);
                        (0..3).for_each(|z| s &= !pair(x, z));
                    }
                    _ => {}
                }
                h2.push(e);
                cases += 1;
                // the approvals that let someone in are used up
                if bits(o & !owners, 3).any(|y| (0..3).any(|z| s & pair(z, y) != 0)) {
                    return fail("an approval outlives the admission", h2);
                }
                // whoever came in has the word of every owner there was, given and not taken back since
                for y in bits(o & !owners, 3) {
                    for x in bits(*owners, 3) {
                        let last = h2.iter().rev().find(|k| matches!(**k, E::Agree(a, b) | E::Retract(a, b) if (a, b) == (x, y)));
                        if !matches!(last, Some(E::Agree(..))) {
                            return fail("in without an owner's word", h2);
                        }
                    }
                }
                if !(0..3).all(|x| (0..3).all(|y| s & pair(x, y) == 0 || o >> x & 1 == 1)) {
                    return fail("an approval of one that is no owner stands", h2);
                }
                next.push((o, s, h2));
            }
        }
        // the history is needed only to look back: keep one for each state and each set of last words
        let mut seen = FxHashSet::default();
        next.retain(|(o, s, h)| {
            let words: Vec<bool> = (0..9).map(|k| h.iter().rev().find_map(|e| match *e { E::Agree(a, b) if 3 * a + b == k => Some(true), E::Retract(a, b) if 3 * a + b == k => Some(false), _ => None }).unwrap_or(false)).collect();
            seen.insert((*o, *s, words))
        });
        layer = next;
    }
    Ok(cases)
}

/// A thing that holds `k` users: come in while there is room, stay until you leave. With one place it is title.
fn crowd() -> Check {
    let mut cases = 0;
    for k in 1..4u32 {
        let mut layer = vec![0u32];
        for _ in 0..5 {
            let mut next = Vec::new();
            for &inside in &layer {
                for x in 0..4 {
                    let may = inside >> x & 1 == 1 || inside.count_ones() < k;
                    let after = if may { inside | 1 << x } else { inside };
                    cases += 1;
                    if after.count_ones() > k || !sub(inside, after) {
                        return fail("too many in, or one put out", (k, inside, x));
                    }
                    if !may && inside.count_ones() != k {
                        return fail("refused though there is room", (k, inside, x));
                    }
                    if k == 1 && may != (inside == 0 || inside == 1 << x) {
                        return fail("one place isn't title", (inside, x));
                    }
                    next.extend([after, inside & !(1 << x)]);
                }
            }
            next.sort();
            next.dedup();
            layer = next;
        }
    }
    Ok(cases)
}

/// The needy first, for a thing nobody uses: where nobody is in need it is shut to all, and one it refuses gets in by wasting
/// what it has.
fn need() -> Check {
    let mut cases = 0;
    let first = |has: [u32; 3], y: usize| has[y] == 0;
    let repaired = |has: [u32; 3], y: usize| has[y] == 0 || has.iter().all(|&n| n > 0);
    for code in 0..27u32 {
        let has = [code % 3, code / 3 % 3, code / 9];
        cases += 1;
        if has.iter().all(|&n| n > 0) && ((0..3).any(|y| first(has, y)) || !(0..3).all(|y| repaired(has, y))) {
            return fail("nobody in need", has);
        }
        for y in 0..3 {
            let mut wasted = has;
            wasted[y] = 0;
            if !repaired(wasted, y) {
                return fail("wasting didn't pay", (has, y));
            }
        }
    }
    Ok(cases)
}

/// Evidence: who may only look keeps the thing as it was until the claim closes; a defence is sure if the thing or a copy is
/// there, whatever the witness does.
fn evidence() -> Check {
    let mut cases = 0;
    for (intact, copy, witness) in (0..8).map(|m| (m & 1 != 0, m & 2 != 0, m & 4 != 0)) {
        let sure = [false, true].iter().all(|&speaks| intact || copy || witness && speaks);
        cases += 1;
        if sure != (intact || copy) {
            return fail("a sure defence", (intact, copy, witness));
        }
    }
    // events: 0 look, 1 alter, 2 close
    for h in 0..729u32 {
        let evs: Vec<u32> = (0..6).map(|i| h / 3u32.pow(i) % 3).collect();
        let mut open = true;
        let mut lawful = true;
        let mut altered_open = false;
        for e in evs {
            lawful &= !(open && e == 1);
            altered_open |= open && e == 1;
            open &= e != 2;
        }
        cases += 1;
        if lawful && altered_open {
            return fail("altered while the claim was open", h);
        }
    }
    Ok(cases)
}

/// Three uses of a thing: of all relations of barring, only "would stop it" refuses all that stops a standing use and nothing
/// else; and a sole user keeps everyone out exactly when each use would stop one of its own.
fn whole() -> Check {
    let mut cases = 0;
    for stops in 0..512u32 {
        let stop = |u: u32, v: u32| stops >> (3 * u + v) & 1 == 1;
        for bars in 0..512u32 {
            let refused = |u: u32, v: u32| bars >> (3 * u + v) & 1 == 1;
            cases += 1;
            let meets = (0..3).all(|u| (0..3).all(|v| (!stop(u, v) || refused(u, v)) && (!refused(u, v) || stop(u, v))));
            if meets != (bars == stops) {
                return fail("another barring passes", (stops, bars));
            }
        }
        for own in 0..8u32 {
            cases += 1;
            let shut = (0..3).all(|v| bits(own, 3).any(|u| stop(u, v)));
            let gets_in = (0..3).any(|v| !bits(own, 3).any(|u| stop(u, v)));
            if shut == gets_in {
                return fail("the whole", (stops, own));
            }
        }
    }
    Ok(cases)
}

/// Shares: every table of what claims get when one, two and three have come, against taking turns. With goods enough for all
/// it is each wrong answering for what it added (#123).
fn turns() -> Check {
    let mut cases = 0;
    for a in 0..6u32 {
        for code in 0..27u32 {
            let d = [code % 3, code / 3 % 3, code / 9];
            let turn = |i: usize| d[i].min(a.saturating_sub(d[..i].iter().sum()));
            let mut found = 0;
            for t in 0..729u32 {
                let v = |k: u32| t / 3u32.pow(k) % 3;
                let (one, two, three) = ([v(0)], [v(1), v(2)], [v(3), v(4), v(5)]);
                cases += 1;
                let all = one[0] == a.min(d[0]) && two.iter().sum::<u32>() == a.min(d[0] + d[1]) && three.iter().sum::<u32>() == a.min(d.iter().sum());
                if all && two[0] == one[0] && three[..2] == two {
                    found += 1;
                    if (0..3).any(|i| three[i] != turn(i)) {
                        return fail("another division passes", (a, d, three));
                    }
                }
            }
            if found != 1 {
                return fail("not exactly one division", (a, d, found));
            }
        }
    }
    Ok(cases)
}

/// Averting under the cap: a victim that picks what costs it least loses nothing and leaves the least lost.
fn averting() -> Check {
    let mut cases = 0;
    for loss in 0..12u32 {
        for cost in 0..12u32 {
            let owed = loss.min(cost);
            let bears = |averts: bool| (if averts { cost } else { loss }) - owed;
            cases += 1;
            for averts in [false, true] {
                let lost = if averts { cost } else { loss };
                if (bears(averts) == 0) != (lost == loss.min(cost)) {
                    return fail("the cap", (loss, cost, averts));
                }
            }
            if bears(false).min(bears(true)) != 0 {
                return fail("no way to bear nothing", (loss, cost));
            }
        }
    }
    Ok(cases)
}

/// What three robots are entitled to before and after a good is gone: if only the first's changes it bears all; if it bears less
/// another loses, if more another gains.
fn bearer() -> Check {
    let mut cases = 0;
    for f in 0..64u32 {
        for g in 0..64u32 {
            let v = |c: u32| [c % 4, c / 4 % 4, c / 16];
            let (f, g) = (v(f), v(g));
            let (sf, sg) = (f.iter().sum::<u32>(), g.iter().sum::<u32>());
            if sg > sf {
                continue;
            }
            let n = sf - sg;
            cases += 1;
            let bears = f[0] as i32 - g[0] as i32;
            if f[1..] == g[1..] && bears != n as i32 {
                return fail("others the same", (f, g));
            }
            if bears < n as i32 && !(1..3).any(|y| g[y] < f[y]) || bears > n as i32 && !(1..3).any(|y| g[y] > f[y]) {
                return fail("nobody else changed", (f, g));
            }
        }
    }
    Ok(cases)
}

/// Uses of six rounds by one that could be at it only in some: shut at `t` exactly if a use fitting what was seen has rounds to
/// come, exactly if it could still come back.
fn pauses() -> Check {
    let mut cases = 0;
    for can in 0..64u32 {
        for seen in (0..64u32).filter(|&u| sub(u, can)) {
            for t in 0..6 {
                let past = (1 << t) - 1;
                let more = (0..64u32).any(|v| sub(v, can) && v & past == seen & past && v & !past != 0);
                cases += 1;
                if more != (can & !past != 0) {
                    return fail("shut or open", (can, seen, t));
                }
            }
        }
    }
    Ok(cases)
}

/// Fit: a state meets every condition that held whenever the use was seen to go on exactly if it is one of those seen; and
/// whatever goes from seen states to seen states keeps it so.
fn fitness() -> Check {
    let mut cases = 0;
    for seen in 0..16u32 {
        for s in 0..4 {
            let fit = (0..16u32).filter(|&n| sub(seen, n)).all(|n| n >> s & 1 == 1);
            cases += 1;
            if fit != (seen >> s & 1 == 1) {
                return fail("fit", (seen, s));
            }
        }
        for visit in 0..256u32 {
            let to = |s: u32| visit >> (2 * s) & 3;
            let keeps = bits(seen, 4).all(|s| seen >> to(s) & 1 == 1);
            cases += 1;
            if keeps && bits(seen, 4).any(|s| seen >> to(to(to(s))) & 1 == 0) {
                return fail("visits together", (seen, visit));
            }
        }
    }
    Ok(cases)
}

/// Who is held: a debtor let go that earns pays in the end, held it never does; "until it settles" and "while a life is at
/// stake" part from "killers only" exactly at those who can't pay and at blows that failed.
fn holding() -> Check {
    let mut cases = 0;
    for debt in 0..8u32 {
        for earns in 0..4u32 {
            let (mut free, held) = (debt, debt);
            (0..debt).for_each(|_| free = free.saturating_sub(earns));
            cases += 1;
            if earns > 0 && free != 0 || debt > 0 && held == 0 || earns == 0 && free != debt {
                return fail("a debt", (debt, earns));
            }
        }
    }
    for code in 0..16u32 {
        let (died, lethal, pays, pardoned) = (code & 1 != 0, code & 3 != 0, code & 4 != 0, code & 8 != 0);
        let killers = died && !pardoned;
        cases += 1;
        if ((died || !pays) && !pardoned) != killers && !(!died && !pays && !pardoned) {
            return fail("until it settles", code);
        }
        if (lethal && !pardoned) != killers && !(!died && lethal && !pardoned) {
            return fail("a life at stake", code);
        }
    }
    Ok(cases)
}

/// Goods passed on: every two deals among three robots, with every claim on them. What the creditor reaches never falls, and only
/// the giver's own shrinks; less of the claim passed on would cost the creditor.
fn deals() -> Check {
    let mut cases = 0;
    let reach = |s: &[(u32, u32); 3]| s.iter().map(|&(has, claim)| has.min(claim)).sum::<u32>();
    let own = |(has, claim): (u32, u32)| has.saturating_sub(claim);
    let mut seen = FxHashSet::default();
    let mut layer: Vec<[(u32, u32); 3]> = (0..4096u32).map(|c| [(c & 3, c >> 2 & 3), (c >> 4 & 3, c >> 6 & 3), (c >> 8 & 3, c >> 10 & 3)]).collect();
    for _ in 0..2 {
        let mut next = Vec::new();
        for s in &layer {
            for (x, z) in [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)] {
                for n in 1..=s[x].0 {
                    let goes = s[x].0.min(s[x].1).saturating_sub(s[x].0 - n);
                    let with = |p: u32| {
                        let mut t = *s;
                        t[x] = (s[x].0 - n, s[x].1.saturating_sub(p));
                        t[z] = (s[z].0 + n, s[z].1 + p);
                        t
                    };
                    let t = with(goes);
                    cases += 1;
                    if reach(&t) < reach(s) {
                        return fail("out of reach", (s, x, z, n));
                    }
                    if (0..3).any(|y| y != x && own(t[y]) < own(s[y])) {
                        return fail("someone else lost by it", (s, x, z, n));
                    }
                    // what the giver still answers for and the part that went: one unit less wouldn't do
                    if goes > 0 && (s[x].0 - n).min(s[x].1) + goes - 1 >= s[x].0.min(s[x].1) {
                        return fail("less would have done", (s, x, z, n));
                    }
                    // using it up costs the creditor as much
                    if s[x].0.min(s[x].1) - (s[x].0 - n).min(s[x].1) != goes {
                        return fail("used up", (s, x, n));
                    }
                    if seen.insert(t) {
                        next.push(t);
                    }
                }
            }
        }
        layer = next;
    }
    Ok(cases)
}

/// The places of a debtor (robot 0) that owes two rounds to a creditor (1), and another (2): lending, taking in, walking away,
/// taking up, collecting and further wrongs, seven events deep. While anything is owed that was once in reach, some place answers for it.
fn places() -> Check {
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    struct P {
        owners: u32,
        lent: bool,
        /// rounds of the debt it answers for, whoever has it
        lien: u32,
    }
    #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
    struct S {
        p: [P; 2],
        owes: u32,
        /// rounds that were in reach and haven't been collected
        due: u32,
    }
    let free = |p: &P| p.owners == 1 && !p.lent;
    let mut cases = 0;
    let none = P { owners: 0, lent: false, lien: 0 };
    let mut seen = FxHashSet::default();
    let mut layer = vec![S { p: [P { owners: 1, ..none }, none], owes: 2, due: 2 }];
    for _ in 0..7 {
        let mut next = Vec::new();
        for s in &layer {
            for q in 0..2 {
                let mut outs: Vec<S> = Vec::new();
                let mut set = |f: &dyn Fn(&mut S)| {
                    let mut t = *s;
                    f(&mut t);
                    outs.push(t);
                };
                if free(&s.p[q]) {
                    set(&|t| t.p[q].lent = true);
                    set(&|t| t.p[q].owners |= 4);
                }
                if s.p[q].lent {
                    set(&|t| t.p[q].lent = false);
                }
                for x in bits(s.p[q].owners, 3) {
                    set(&|t| {
                        t.p[q].owners &= !(1 << x);
                        t.p[q].lent &= t.p[q].owners != 0;
                    });
                }
                if s.p[q].owners == 0 {
                    set(&|t| t.p[q].owners = 1);
                    set(&|t| t.p[q].owners = 4);
                }
                if s.owes > 0 && (free(&s.p[q]) || s.p[q].lien > 0) {
                    set(&|t| {
                        t.owes -= 1;
                        t.due = t.due.saturating_sub(1);
                        if !free(&t.p[q]) {
                            t.p[q].lien -= 1;
                        }
                    });
                }
                if s.owes < 3 {
                    set(&|t| t.owes += 1); // another wrong
                }
                for mut t in outs {
                    if !t.p.iter().any(free) {
                        for r in 0..2 {
                            if free(&s.p[r]) {
                                t.p[r].lien = t.p[r].lien.max(t.owes);
                            }
                        }
                    }
                    cases += 1;
                    if t.p.iter().any(free) {
                        t.due = t.owes;
                    } else if t.due > t.owes || t.due > 0 && !t.p.iter().any(|p| p.lien >= t.due) {
                        return fail("shut out", (s, t));
                    }
                    for r in 0..2 {
                        if t.p[r].lien > s.p[r].lien && !free(&s.p[r]) {
                            return fail("a place that wasn't the debtor's answers", (s, t));
                        }
                    }
                    if seen.insert(t) {
                        next.push(t);
                    }
                }
            }
        }
        layer = next;
    }
    Ok(cases)
}

/// Letting an attacker go: of the 256 rules that look at which of three robots agree, one meets the conditions, whoever is in
/// danger and whoever is warned. Robot 0 is the victim.
fn release() -> Check {
    let mut cases = 0;
    for danger in 0..8u32 {
        for warned in 0..8u32 {
            let exposed = danger & !warned & !1;
            let meets = |rule: u32| {
                (0..8u32).all(|agrees| {
                    let goes = rule >> agrees & 1 == 1;
                    let fine = agrees & 1 == 1 && exposed & !agrees == 0;
                    (!goes || agrees & 1 == 1) && (!goes || exposed & !agrees == 0) && (goes || !fine)
                })
            };
            let found: Vec<u32> = (0..256).filter(|&r| meets(r)).collect();
            cases += 256;
            if found.len() != 1 {
                return fail("not one rule", (danger, warned, found));
            }
            if exposed == 0 && (0..8u32).any(|a| (found[0] >> a & 1 == 1) != (a & 1 == 1)) {
                return fail("the victim's word isn't enough", (danger, warned));
            }
        }
    }
    Ok(cases)
}

/// Every rule for three robots that says who may use a thing whose owner is gone, given whom its will names (none, or one of them):
/// if names make no difference and nothing is shut to all, a thing with no will is open to all. A rule that looks at the next of kin escapes.
fn estates() -> Check {
    let perms = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    let moved = |set: u32, p: &[u32; 3]| bits(set, 3).fold(0, |m, x| m | 1 << p[x as usize]);
    // who: 0 nobody, k + 1 robot k; the rule gives a set of users for each
    let alike = |rule: u32| {
        let set = |who: u32| rule >> (3 * who) & 7;
        perms.iter().all(|p| (0..4).all(|who| set(if who == 0 { 0 } else { p[who as usize - 1] + 1 }) == moved(set(who), p)))
    };
    let used = |rule: u32| (0..4).all(|who| rule >> (3 * who) & 7 != 0);
    let mut cases = 0;
    let mut kin = 0;
    for rule in 0..4096u32 {
        cases += 1;
        if alike(rule) && used(rule) {
            if rule & 7 != 7 {
                return fail("not open without a will", rule);
            }
            for h in 0..3 {
                let others = (rule >> (3 * (h + 1)) & 7) & !(1 << h);
                if others != 0 && others != 7 & !(1 << h) {
                    return fail("a will tells others apart", (rule, h));
                }
            }
            // read with the next of kin in the will's place: does it give the thing to the kin alone?
            kin += (0..3).all(|k| rule >> (3 * (k + 1)) & 7 == 1 << k) as u32;
        }
    }
    if kin == 0 {
        return fail("no rule for the next of kin", kin);
    }
    Ok(cases)
}

/// Arrivals: the reserve stays one short of the robots at worst while every maker adds a unit.
fn arrivals() -> Check {
    let mut cases = 0;
    for start in 1..5u32 {
        for h in 0..256u32 {
            let (mut robots, mut kept) = (start, start - 1);
            for i in 0..8 {
                robots += 1;
                kept += h >> i & 1;
                cases += 1;
                let all = (1u32 << (i + 1)) - 1;
                if (kept + 1 >= robots) != (h & all == all) {
                    return fail("the reserve", (start, h, i));
                }
            }
        }
    }
    Ok(cases)
}

/// Whom a rule protects: of all choices among three robots, the one that covers whoever may turn out to argue and nobody idly.
fn protection() -> Check {
    let mut cases = 0;
    for argues in 0..512u32 {
        for known in 0..8u32 {
            let may = (0..3).filter(|y| bits(known, 3).any(|w| argues >> (3 * w + y) & 1 == 1)).fold(0u32, |m, y| m | 1 << y);
            let safe: Vec<u32> = (0..8u32).filter(|&p| sub(may, p)).collect();
            cases += 1;
            if safe.iter().filter(|&&p| sub(p, may)).collect::<Vec<_>>() != [&may] {
                return fail("not one rule", (argues, known));
            }
            if may != 7 && safe.len() < 2 {
                return fail("one rule without R30", (argues, known));
            }
            if bits(known, 3).any(|w| {
                let less = known & !(1 << w);
                (0..3).any(|y| bits(less, 3).any(|w| argues >> (3 * w + y) & 1 == 1) && may >> y & 1 == 0)
            }) {
                return fail("more known, more covered", (argues, known));
            }
        }
    }
    Ok(cases)
}

/// Two robots, one thing, and rounds that record who holds it, who is in need and who agrees. For four accounts of when a claim
/// begins and ends, every set of dialogues a standard could count, history by history up to three rounds: the sets that meet
/// the test and start afresh all give one verdict, and there is one. The accounts are title, title that passes by agreement, title that yields to need, and the needy first.
fn accounts() -> Check {
    type U = (u32, u32, u32); // holder (0 none, 1, 2), need, agreement (a bit for each robot)
    let rounds: Vec<U> = (0..48).map(|c| (c % 3, c / 3 % 4, c / 12)).collect();
    let bit = |m: u32, x: u32| m >> (x - 1) & 1 == 1;
    let begins = |acc: u32, u: U| if acc == 3 && u.0 > 0 && !bit(u.1, u.0) && u.1 > 0 { 0 } else { u.0 };
    let ends = |acc: u32, x: u32, before: U, u: U| {
        before.0 == x && u.0 == 0 || acc == 1 && bit(u.2, x) || acc == 2 && u.0 > 0 && u.0 != x && bit(u.1, u.0) && !bit(u.1, x)
    };
    let mut cases = 0;
    for acc in 0..4 {
        // the verdicts of every history so far, oldest round first; filled in as they are found to be the only ones
        let mut found: rustc_hash::FxHashMap<Vec<U>, u32> = Default::default();
        let mut layer: Vec<Vec<U>> = vec![vec![]];
        for len in 1..4usize {
            let small = |u: &U| len < 3 || matches!(acc, 0 | 1) && u.1 < 2 || acc >= 2 && u.2 == 0;
            layer = layer.iter().flat_map(|h| rounds.iter().filter(|u| small(u)).map(move |&u| [&h[..], &[u]].concat())).collect();
            for h in &layer {
                // a claim of x begun in round i stands at round j
                let stands = |x: u32, i: usize, j: usize| begins(acc, h[i]) == x && (i + 1..=j).all(|m| !ends(acc, x, h[m - 1], h[m]));
                let cover = |set: u32, j: usize, x: u32| (0..=j).any(|i| set >> i & 1 == 1 && stands(x, i, j));
                let mut verdicts = FxHashSet::default();
                for set in 0..1u32 << len {
                    cases += 1;
                    let first = begins(acc, h[0]);
                    let test = first == 0 || (0..len).all(|j| !stands(first, 0, j) || cover(set, j, first) && !cover(set, j, 3 - first));
                    // a fresh start at round c: no counted claim from before it stands there
                    let fresh = (1..len).all(|c| {
                        (0..c).any(|i| set >> i & 1 == 1 && begins(acc, h[i]) > 0 && stands(begins(acc, h[i]), i, c))
                            || (c..len).all(|j| {
                                let v = found[&h[c..=j]];
                                (1..3).all(|x| cover(set, j, x) == (v == x))
                            })
                    });
                    if test && fresh {
                        let v: Vec<u32> = (0..len).map(|j| cover(set, j, 1) as u32 + 2 * cover(set, j, 2) as u32).collect();
                        verdicts.insert(v);
                    }
                }
                let v: Vec<_> = verdicts.into_iter().collect();
                if v.len() != 1 || v[0].contains(&3) {
                    return fail("not one verdict", (acc, h, v));
                }
                if (0..len - 1).any(|j| found[&h[..=j]] != v[0][j]) {
                    return fail("a later round changed an earlier verdict", (acc, h));
                }
                found.insert(h.clone(), v[0][len - 1]);
            }
        }
        // against title: need or agreement alone must make the difference
        let title = |h: &[U]| h.iter().enumerate().fold(0, |t, (i, u)| if t == 0 || u.0 == 0 && h[i - 1].0 == t { u.0 } else { t });
        let differs = found.iter().filter(|(h, &v)| title(h) != v).count();
        if (acc == 0) != (differs == 0) {
            return fail("against title", (acc, differs));
        }
    }
    Ok(cases)
}

/// Up to three free units and up to three robots in need of one: of all 65536 rules on when a robot not in need may take a unit, those
/// that always leave enough, and among them the ones that forbid nothing idly. One is left, "as long as enough is left"; "the
/// needy first" leaves enough and forbids idly.
fn spare() -> Check {
    let at = |n: u32, k: u32| 1u32 << (4 * n + k);
    // enough is left if every robot in need can then be handed a unit of its own
    let served = |n: u32, k: u32| (0..k).all(|i| i < n);
    let leaves = |rule: u32| (0..4).all(|n| (0..4).all(|k| rule & at(n, k) == 0 || n > 0 && served(n - 1, k)));
    let good: Vec<u32> = (0..1 << 16).filter(|&r| leaves(r)).collect();
    let tight: Vec<u32> = good.iter().copied().filter(|&r| !good.iter().any(|&m| m != r && sub(r, m))).collect();
    let first = (1..4).fold(0, |m, n| m | at(n, 0));
    if tight.len() != 1 || !good.contains(&first) || tight.contains(&first) || !sub(first, tight[0]) {
        return fail("not one rule, or the needy first is it", (tight, first));
    }
    Ok(1 << 16)
}

/// Two strangers in range, each armed or not, and each of a kind that stands down when asked or doesn't. All 65536 rules on when one may
/// strike, by what it can tell: armed, asked, stood down, whether less than a strike would do. Every course of up to two moves (ask,
/// or strike if the rule allows) is played out. The rules under which one that stands down is never struck, nor an unarmed one, nor where less would
/// do, and under which an armed one that doesn't stand down can be stopped, all agree wherever the game can get to.
fn asking() -> Check {
    let bit = |armed: u32, asked: u32, stood: u32, lesser: u32| 1u32 << (8 * armed + 4 * asked + 2 * stood + lesser);
    let mut cases = 0;
    let mut kept: Option<u32> = None;
    let mut reached = 0;
    for rule in 0..1u32 << 16 {
        let (mut fine, mut plays) = (true, 0);
        for (armed, complies, lesser) in (0..8).map(|m| (m & 1, m >> 1 & 1, m >> 2 & 1)) {
            // moves: at once, or after asking
            let mut struck = false;
            for asked in 0..2 {
                cases += 1;
                let seen = bit(armed, asked, asked & complies, lesser);
                plays |= seen;
                struck |= rule & seen != 0;
            }
            let deserves = armed == 1 && complies == 0 && lesser == 0;
            // before asking, one that wouldn't comply looks like one that would
            fine &= struck == deserves;
        }
        if fine {
            reached = plays;
            if *kept.get_or_insert(rule & plays) != rule & plays {
                return fail("two rules", rule);
            }
        }
    }
    let standoff = (0..8).fold(0, |m, i| m | bit(1, i >> 2 & 1, i >> 1 & 1, i & 1));
    match kept {
        Some(k) if k == bit(1, 1, 0, 0) && standoff & reached != k => Ok(cases),
        k => fail("not the rule of asking first", k),
    }
}

/// Ground and doubt over three ways things may be: of the two answers, may one act or not, just one meets the three conditions of #156, whatever
/// is known, and it is the one stated there. Then the draw: whatever share below all is asked for, each of `m` may be struck and one is innocent.
fn proof() -> Check {
    let mut cases = 0;
    for could in 1..8u32 {
        for ground in 0..8 {
            for made in 0..8 {
                cases += 1;
                let shield = could & !ground & !made != 0;
                let over = could & ground == 0;
                let fits: Vec<bool> = [false, true].into_iter().filter(|&p| !(p && (shield || over)) && (p || shield || over)).collect();
                let stated = bits(could, 3).all(|w| (ground | made) >> w & 1 == 1) && bits(could, 3).any(|w| ground >> w & 1 == 1);
                if fits != [stated] {
                    return fail("not one standard", (could, ground, made));
                }
            }
        }
    }
    for m in 1..40u32 {
        for k in 0..m {
            cases += 1;
            let struck: Vec<u32> = (0..m).filter(|&x| (0..m).filter(|&w| w != x).count() as u32 >= k).collect();
            if !(0..m).all(|innocent| struck.contains(&innocent)) {
                return fail("a share spares the innocent", (k, m));
            }
        }
    }
    Ok(cases)
}

/// All 256 rules on when an owner may put someone out of its ship, by leave, whether it can live there, and danger: one meets the conditions.
fn aboard() -> Check {
    let mut kept = Vec::new();
    for rule in 0..256u32 {
        let may = |leave: u32, livable: u32, danger: u32| rule >> (4 * leave + 2 * livable + danger) & 1 == 1;
        let agreed = (0..2).all(|l| !may(1, l, 0));
        let no_strike = (0..2).all(|a| !may(a, 0, 0));
        let defend = (0..4).all(|m| may(m & 1, m >> 1, 1));
        if agreed && no_strike && defend && may(0, 1, 0) {
            kept.push((0..8).all(|m| may(m >> 2, m >> 1 & 1, m & 1) == (m & 1 == 1 || m >> 2 == 0 && m >> 1 & 1 == 1)));
        }
    }
    if kept == [true] { Ok(256) } else { fail("not one rule", kept) }
}

/// A ledger of signed entries. Every history of up to 6 steps by three robots with one thing: use it, let it go, hand it over. Its owner is
/// followed directly, and read off a ledger that misses any of the uses that found it owned. If who let go or handed over isn't entered, and the
/// owner is taken to have done it, the ledger is wrong somewhere.
fn ledger() -> Check {
    #[derive(Clone, Copy)]
    enum E {
        Took(u8),
        Lets(u8),
        Hands(u8, u8),
    }
    struct At {
        hand: Option<u8>,
        owner: Option<u8>,
    }
    fn read(log: &[E]) -> Option<u8> {
        let mut owner = None;
        for e in log {
            owner = match *e {
                E::Took(x) => owner.or(Some(x)),
                E::Lets(x) => owner.filter(|&o| o != x),
                E::Hands(x, z) => if owner.is_none_or(|o| o == x) { Some(z) } else { owner },
            };
        }
        owner
    }
    fn go(at: &At, logs: &[Vec<E>], unsigned: Option<u8>, left: u32, cases: &mut u64, misled: &mut bool) -> bool {
        *cases += logs.len() as u64;
        *misled |= unsigned != at.owner;
        if logs.iter().any(|l| read(l) != at.owner) {
            return false;
        }
        if left == 0 {
            return true;
        }
        let with = |e: E| -> Vec<Vec<E>> { logs.iter().map(|l| [&l[..], &[e]].concat()).collect() };
        let mut ok = true;
        for x in 0..3 {
            let mut next = with(E::Took(x));
            if at.owner.is_some() {
                next.extend_from_slice(logs);
            }
            ok &= go(&At { hand: Some(x), owner: at.owner.or(Some(x)) }, &next, unsigned.or(Some(x)), left - 1, cases, misled);
        }
        if let Some(h) = at.hand {
            let his = at.owner.is_none_or(|o| o == h);
            ok &= go(&At { hand: None, owner: if his { None } else { at.owner } }, &with(E::Lets(h)), None, left - 1, cases, misled);
            for z in 0..3 {
                ok &= go(&At { hand: Some(z), owner: if his { Some(z) } else { at.owner } }, &with(E::Hands(h, z)), Some(z), left - 1, cases, misled);
            }
        }
        ok
    }
    let (mut cases, mut misled) = (0, false);
    let ok = go(&At { hand: None, owner: None }, &[vec![]], None, 6, &mut cases, &mut misled);
    if ok && misled { Ok(cases) } else { fail("the ledger, or its unsigned rival", (ok, misled)) }
}

/// Liars and the ledger: robot 0 owns a thing on the books, the other two sign up to 6 entries, true or not, and it stays 0's; with 0 signing too it can
/// end otherwise. Then testimony: `n` say so and at most `k` lie; each choice of who lies is a way things may be.
fn liars() -> Check {
    // an entry: who signed it, and what: took, let go, or handed to a robot
    fn after(owner: Option<u8>, by: u8, what: u8) -> Option<u8> {
        match what {
            0 => owner.or(Some(by)),
            1 if owner == Some(by) => None,
            1 => owner,
            to if owner.is_none() || owner == Some(by) => Some(to - 2),
            _ => owner,
        }
    }
    let mut cases = 0;
    for len in 0..=6u32 {
        for code in 0..10u32.pow(len) {
            cases += 1;
            let (mut c, mut owner) = (code, Some(0));
            for _ in 0..len {
                owner = after(owner, 1 + (c % 2) as u8, (c / 2 % 5) as u8);
                c /= 10;
            }
            if owner != Some(0) {
                return fail("others' entries moved it", (len, code));
            }
        }
    }
    if (0..5).all(|what| after(Some(0), 0, what) == Some(0)) {
        return fail("the owner can't part with it", 0);
    }
    for n in 0..=10u32 {
        for k in 0..=10 {
            // it may be false if everyone that says so may be lying
            let may_be_false = (0..1u32 << n).any(|liars| {
                cases += 1;
                liars.count_ones() <= k && (0..n).all(|w| liars >> w & 1 == 1)
            });
            if may_be_false == (k < n) {
                return fail("testimony", (n, k));
            }
        }
    }
    Ok(cases)
}

/// The defender's own risk (#171): two ways things may be, up to three options, each with where it works, what it takes from the attacker and what it
/// leaves the defender to lose. Something is permitted wherever anything might work; what is sure and no worse rules out all that is stronger; and
/// where a failed try costs nothing, the stronger one isn't used first.
fn risk() -> Check {
    type Opt = ([bool; 2], [u8; 2], [u8; 2]);
    let mut all: Vec<Opt> = Vec::new();
    for code in 0..144u32 {
        let bit = |n: u32| code / 36 >> n & 1 == 1;
        let (t, l) = (code % 9, code / 9 % 4);
        all.push(([bit(0), bit(1)], [(t % 3) as u8, (t / 3) as u8], [(l % 2) as u8, (l / 2) as u8]));
    }
    let milder = |m: &Opt, o: &Opt| m.1[0] <= o.1[0] && m.1[1] <= o.1[1] && m.1 != o.1;
    let as_good = |m: &Opt, o: &Opt| (0..2).all(|w| (m.0[w] || !o.0[w]) && m.2[w] <= o.2[w]);
    let permitted = |have: &[&Opt], o: &Opt| o.0 != [false; 2] && !have.iter().any(|m| milder(m, o) && as_good(m, o));
    let mut cases = 0;
    for a in &all {
        for b in &all {
            for c in &all {
                cases += 1;
                let have = [a, b, c];
                if have.iter().any(|o| o.0 != [false; 2]) && !have.iter().any(|o| permitted(&have, o)) {
                    return fail("a victim left undefended", have);
                }
            }
            if a.0 == [true; 2] && a.2[0] <= b.2[0] && a.2[1] <= b.2[1] && milder(a, b) && permitted(&[a, b], b) {
                return fail("stronger than what is sure", (a, b));
            }
            // first `a`, then `b` if `a` fails
            let less = a.1[0] < b.1[0] && a.1[1] < b.1[1] && (0..2).all(|w| !a.0[w] || a.2[w] <= b.2[w]);
            if a.0 != [false; 2] && less {
                for wait in 0..2 {
                    let pick = |x: [u8; 2], y: [u8; 2], more: u8| [0, 1].map(|w| if a.0[w] { x[w] } else { y[w] + more });
                    let turn = ([a.0[0] || b.0[0], a.0[1] || b.0[1]], pick(a.1, b.1, 0), pick(a.2, b.2, wait));
                    let at_once = permitted(&[a, b, &turn], b);
                    if wait == 0 && at_once {
                        return fail("the stronger first, though there was time", (a, b));
                    }
                    if wait == 1 && a.0 != [true; 2] && as_good(&turn, b) {
                        return fail("a costly failed try counted as no worse", (a, b));
                    }
                }
            }
        }
    }
    Ok(cases)
}

/// Witnesses that share a source (#172): four things a word may rest on, up to four witnesses, every choice of what each rests on, up to four failures.
/// As many that share nothing as may fail, and one more, are enough; one thing under all of them is too little; and counting only those that share
/// nothing may count too few, as with three of which each two share something.
fn sources() -> Check {
    let (mut cases, mut undercount) = (0, false);
    for n in 0..=4u32 {
        for code in 0..15u32.pow(n) {
            let rests: Vec<u32> = (0..n).map(|i| code / 15u32.pow(i) % 15 + 1).collect();
            let apart = (0..1u32 << n)
                .filter(|s| {
                    let of: Vec<u32> = (0..n).filter(|i| s >> i & 1 == 1).map(|i| rests[i as usize]).collect();
                    of.iter().map(|r| r.count_ones()).sum::<u32>() == of.iter().fold(0, |a, r| a | r).count_ones()
                })
                .map(|s| s.count_ones())
                .max()
                .unwrap();
            for k in 0..=4 {
                cases += 1;
                // it may be false if so few failures reach every witness
                let known = !(0..16u32).any(|bad| bad.count_ones() <= k && rests.iter().all(|r| r & bad != 0));
                if apart > k && !known {
                    return fail("enough that share nothing", (&rests, k));
                }
                if k > 0 && rests.iter().fold(15, |a, r| a & r) != 0 && known {
                    return fail("all by one source", (&rests, k));
                }
                if rests.iter().all(|r| r.count_ones() == 1) && known != (apart > k) {
                    return fail("each on one thing", (&rests, k));
                }
                undercount |= known && apart <= k;
            }
        }
    }
    if !undercount {
        return fail("counting those that share nothing is exact", 0);
    }
    Ok(cases)
}

/// Someone left tied up (#173): what is bound after up to eight steps, whoever comes and goes; the one rule for going away among all 256 on three facts;
/// and bonds set to a time against every course.
fn bound() -> Check {
    let mut cases = 0;
    for n in 0..=8u32 {
        for code in 0..4u32.pow(n) {
            // oldest first: 0 tie, 1 untie, 2 go, 3 come
            let steps: Vec<u32> = (0..n).map(|i| code / 4u32.pow(i) % 4).collect();
            let kept: Vec<&u32> = steps.iter().filter(|&&s| s < 2).collect();
            let state = steps.iter().fold(false, |b, &s| if s < 2 { s == 0 } else { b });
            cases += 1;
            if state != (kept.last() == Some(&&0)) {
                return fail("going away changed it", (code, n));
            }
        }
    }
    let mut found = 0;
    for rule in 0..256u32 {
        cases += 1;
        let asked = (0..8u32).all(|f| {
            let (life, cared, other, go) = (f & 1 == 1, f & 2 == 2, f & 4 == 4, rule >> f & 1 == 1);
            (!cared || go) && (!go || cared || life) && (!(go && other) || cared) && (!life || other || go)
        });
        if asked {
            found += 1;
            if (0..8u32).any(|f| (rule >> f & 1 == 1) != (f & 2 == 2 || f & 5 == 1)) {
                return fail("another rule for going away", (rule, 0));
            }
        }
    }
    if found != 1 {
        return fail("not one rule for going away", (found, 0));
    }
    for (over, off) in (0..7u32).flat_map(|a| (0..7).map(move |b| (a, b))) {
        cases += 1;
        if (0..7).all(|t| t >= off || t < over) != (off <= over) {
            return fail("held too long", (over, off));
        }
    }
    Ok(cases)
}

/// Harm to bystanders (#174): two ways things may be, up to three options, each with where it works, what it takes from the attacker and what a bystander
/// loses by it; and every loss the attack itself may bring the bystander. A victim has something it may use just where something that leaves the
/// bystander no worse off might work, and nothing it may use leaves it worse off.
fn aside() -> Check {
    type Opt = ([bool; 2], [u8; 2], [u8; 2]);
    let all: Vec<Opt> = (0..144u8)
        .map(|c| ([c / 36 & 1 == 1, c / 72 == 1], [c % 3, c / 3 % 3], [c / 9 % 2, c / 18 % 2]))
        .collect();
    let mut cases = 0;
    for base in 0..4u8 {
        let clear = |o: &Opt| o.2[0] <= base & 1 && o.2[1] <= base >> 1;
        let rules_out = |m: &Opt, o: &Opt| m.1 != o.1 && (0..2).all(|w| m.1[w] <= o.1[w] && (m.0[w] || !o.0[w]));
        for a in &all {
            for b in &all {
                for c in &all {
                    cases += 1;
                    let have = [a, b, c];
                    let may = |o: &Opt| clear(o) && (o.0[0] || o.0[1]) && !have.iter().any(|m| clear(m) && rules_out(m, o));
                    if have.iter().any(|o| may(o)) != have.iter().any(|o| clear(o) && (o.0[0] || o.0[1])) {
                        return fail("who may defend itself", (have, base));
                    }
                }
            }
        }
    }
    Ok(cases)
}

/// Stolen keys (#175): how many keys to ask for, by counting; and every record of up to five lines by two robots, with notices. A notice moves nothing,
/// a stopped key moves nothing after it, and what it signed before stands.
fn keys() -> Check {
    let mut cases = 0;
    for (n, s, l) in (0..9u32).flat_map(|n| (0..=n).flat_map(move |s| (0..=n).map(move |l| (n, s, l)))) {
        cases += 1;
        // `m` keys are asked: the thief's `s` fall short, and the owner's rest suffices
        if (0..=n).any(|m| s < m && n - l >= m) != (s + l < n) {
            return fail("how many keys", (n, s, l));
        }
    }
    // a line: whose key, and 0 took, 1 let go, 2 handed to the first, 3 to the second, 4 a notice
    fn owner(lines: &[u32], heed: bool) -> Option<u32> {
        let (mut own, mut dead) = (None, [false; 2]);
        for &x in lines {
            let (who, what) = (x % 2, x / 2);
            match what {
                4 => dead[who as usize] = true,
                _ if heed && dead[who as usize] => {}
                0 => own = own.or(Some(who)),
                1 => own = own.filter(|&o| o != who),
                _ if own.is_none() || own == Some(who) => own = Some(what - 2),
                _ => {}
            }
        }
        own
    }
    for n in 0..=5u32 {
        for code in 0..10u32.pow(n) {
            let lines: Vec<u32> = (0..n).map(|i| code / 10u32.pow(i) % 10).collect();
            let now = owner(&lines, true);
            for who in 0..2 {
                cases += 1;
                let mut then = lines.clone();
                then.push(8 + who);
                if owner(&then, true) != now {
                    return fail("a notice moved it", (code, n, who));
                }
                if (0..4).any(|what| {
                    let mut last = then.clone();
                    last.push(2 * what + who);
                    owner(&last, true) != now
                }) {
                    return fail("a stopped key moved it", (code, n, who));
                }
            }
            if !lines.iter().any(|x| x / 2 == 4) && now != owner(&lines, false) {
                return fail("without a notice", (code, n, 0));
            }
        }
    }
    Ok(cases)
}

/// Threats without a weapon in sight (#176): every rule on which threats void a handing over; every delay against every length of threat; and whether a
/// ledger can tell a secret sign from none, for every pair of ways of looking at four entries, where the one who threatens sees as much as it does.
fn threats() -> Check {
    let mut cases = 0;
    for (may, void) in (0..16u32).flat_map(|m| (0..16u32).map(move |v| (m, v))) {
        cases += 1;
        if (0..4).all(|a| (may >> a & 1 == 1) != (void >> a & 1 == 1)) != (void == 15 - may) {
            return fail("which threats void it", (may, void));
        }
    }
    for (d, n) in (0..12u32).flat_map(|d| (0..12u32).map(move |n| (d, n))) {
        cases += 1;
        if (0..d).any(|t| t >= n) != (n < d) {
            return fail("a delay", (d, n));
        }
    }
    for (ledger, sees) in (0..81u32).flat_map(|l| (0..81u32).map(move |s| (l, s))) {
        let at = |look: u32, e: u32| look / 3u32.pow(e) % 3;
        let pairs = || (0..4).flat_map(|a| (0..4).map(move |b| (a, b)));
        cases += 1;
        // what the ledger sees can be worked out from what the one who threatens sees
        let all = (0..27u32).any(|f| (0..4).all(|e| at(ledger, e) == at(f, at(sees, e))));
        let sign = pairs().any(|(a, b)| at(sees, a) == at(sees, b) && at(ledger, a) != at(ledger, b));
        if all == sign {
            return fail("a secret sign", (ledger, sees));
        }
    }
    Ok(cases)
}

/// What each rule of force says of a situation: `Some(true)` permits, `Some(false)` forbids, `None` says nothing. The order: asking (#146, #150), one
/// standard (#156), some force (#160), killing (#162), blameless dangers (#163), kinds of loss (#167), holding (#169), what milder means rule out (#171),
/// bystanders (#174). `cause`: 0 its own doing, 1 surely not, 2 either; `is`: 0 a danger now, 1 perhaps paused, 2 perhaps never one, 3 seen to be over;
/// `stake`: 0 goods, 2 a part of the body, 3 the body; `force`: 0 a hold it can end, 1 one it can't, 2 a lasting harm, 3 death.
/// `mended`: with the three repairs of #177, otherwise as each was first written.
fn force_rules(cause: u8, is: u8, stake: u8, milder: bool, clear: bool, force: u8, mended: bool) -> [Option<bool>; 9] {
    let (kill, holds, takes) = (force == 3, force < 2, [0, 3, 2, 3][force as usize]);
    let (now, life) = (is == 0, stake == 3);
    // repair 1: what permits force does so only where nobody uninvolved is left worse off
    let yes = |permits: bool| if permits && (clear || !mended) { Some(true) } else { None };
    // repair 2: whether an attack is its own doing is asked only of what is surely not
    let doubted = cause == 1 || (cause == 2 && !mended);
    // repair 3: that nobody is held who did no wrong is said of a danger that may be over
    let harmless = cause == 1 && !(now && mended);
    [
        if !kill || (cause == 1 && mended) { None } else if now && life && !milder { yes(true) } else { Some(false) },
        if is == 2 || (kill && doubted) { Some(false) } else { None },
        yes(cause == 0 && now && !milder && takes <= stake && !kill),
        if !kill || cause != 0 { None } else if now && life && !milder { yes(true) } else { Some(false) },
        match cause {
            1 if kill => Some(false),
            1 if holds && life => if now && !milder { yes(true) } else { Some(false) },
            2 if kill => if now && life && !milder { yes(true) } else { Some(false) },
            _ => None,
        },
        if takes > stake { Some(false) } else { None },
        if holds && (harmless || milder || is == 3) { Some(false) } else { yes(holds && life && cause == 0 && is < 2) },
        if milder { Some(false) } else { None },
        if !clear { Some(false) } else { None },
    ]
}

/// The rules of force together (#177), in all 576 cases of a situation and a force. As they were written, nine pairs clash, in 17 cases, which is pinned here. With
/// three repairs none does, and the one rule of five questions is what they say together. In 28 cases none of them says anything: the one rule permits 16.
fn together_force() -> Check {
    const NAMES: [u32; 9] = [146, 156, 160, 162, 163, 167, 169, 171, 174];
    let mut clashes: std::collections::BTreeMap<(u32, u32), u32> = Default::default();
    let (mut cases, mut clashing) = (0, 0);
    let mut silent = [0u32; 2];
    for code in 0..3 * 4 * 3 * 4 * 2 * 2u32 {
        let (cause, is) = ((code % 3) as u8, (code / 3 % 4) as u8);
        let (stake, force) = ([0, 2, 3][(code / 12 % 3) as usize], (code / 36 % 4) as u8);
        let (milder, clear) = (code / 144 % 2 == 1, code / 288 == 1);
        cases += 1;
        let says = force_rules(cause, is, stake, milder, clear, force, false);
        for (a, x) in says.iter().enumerate() {
            for (b, y) in says.iter().enumerate() {
                if *x == Some(true) && *y == Some(false) {
                    *clashes.entry((NAMES[a], NAMES[b])).or_default() += 1;
                }
            }
        }
        clashing += (says.contains(&Some(true)) && says.contains(&Some(false))) as u32;
        // the five questions
        let something = is == 0 || (is == 1 && cause != 1 && force < 2);
        let one = clear && something && [0, 3, 2, 3][force as usize] <= stake && !milder && !(force == 3 && cause == 1);
        let says = force_rules(cause, is, stake, milder, clear, force, true);
        let (yes, no) = (says.contains(&Some(true)), says.contains(&Some(false)));
        if (yes && !one) || (no && one) {
            return fail("one rule against the rules it joins", (code, says, one));
        }
        if !yes && !no {
            silent[one as usize] += 1;
        }
    }
    let pairs: Vec<_> = clashes.keys().copied().collect();
    let known = [(146, 156), (146, 163), (146, 174), (160, 174), (162, 174), (163, 156), (163, 169), (163, 174), (169, 174)];
    if pairs != known || clashing != 17 || silent != [12, 16] {
        return fail("which rules clash, or say nothing", (pairs, clashing, silent));
    }
    Ok(cases)
}

/// Pain, and a death (#178): every pain over five rounds against every price of relief up to two; and every set of ways things may have been, for a harm
/// worth up to three, against every offer.
fn pain() -> Check {
    let mut cases = 0;
    for (hurts, prices) in (0..32u32).flat_map(|h| (0..243u32).map(move |c| (h, c))) {
        cases += 1;
        let cost = |t: u32| prices / 3u32.pow(t) % 3;
        let late = |h: u32, t: u32| if h >> t & 1 == 1 { cost(t) } else { 0 };
        let rounds = |h: u32, end: u32| (0..end).map(|t| late(h, t)).sum::<u32>();
        for t in 0..5 {
            // waiting never lowers what is owed, and the victim's word on when it hurt has a ceiling
            if rounds(hurts, t) > rounds(hurts, t + 1) || rounds(hurts, t + 1) > (0..=t).map(cost).sum() {
                return fail("round by round", (hurts, prices, t));
            }
            // a death at t costs less exactly if a round that relief had a price for would have hurt after it
            if (rounds(hurts, t) < rounds(hurts, 5)) != (t..5).any(|r| hurts >> r & 1 == 1 && cost(r) > 0) {
                return fail("a death", (hurts, prices, t));
            }
        }
    }
    for (ways, offer) in (1..16u32).flat_map(|w| (0..4u32).map(move |o| (w, o))) {
        cases += 1;
        // once the offer is turned down, only the ways in which the harm was worth at least that much are left
        let left: Vec<u32> = (0..4).filter(|w| ways >> w & 1 == 1 && *w >= offer).collect();
        if let Some(certain) = left.iter().min() {
            if *certain < offer || (left.contains(&offer) && *certain != offer) {
                return fail("an offer turned down", (ways, offer));
            }
        }
    }
    Ok(cases)
}

/// A ground for "whoever did wrong bears the doubt" (#179): over three ways things may be, every ground, doubt and permission; and every amount due up to
/// three in each way.
fn ground() -> Check {
    let mut cases = 0;
    let bits = || 0..8u32;
    for (could, g, made) in bits().flat_map(|c| bits().flat_map(move |g| bits().map(move |m| (c, g, m)))) {
        for p in [false, true] {
            cases += 1;
            let ways = || (0..3).filter(|w| could >> w & 1 == 1);
            let (holds, did) = (|w: u32| g >> w & 1 == 1, |w: u32| made >> w & 1 == 1);
            let shield = ways().all(|w| holds(w) || did(w) || !p);
            let kept = ways().all(|w| !holds(w) || p) && (!p || ways().any(holds));
            let wrong = ways().all(|w| holds(w) || did(w));
            let standard = shield && (ways().any(holds) || !p) && (!(wrong && ways().any(holds)) || p);
            if standard != (shield && (!wrong || kept)) || kept != (p == ways().any(holds)) {
                return fail("the standard", (could, g, made, p));
            }
        }
    }
    for (could, due) in (1..8u32).flat_map(|c| (0..64u32).map(move |d| (c, d))) {
        cases += 1;
        let ways: Vec<u32> = (0..3).filter(|w| could >> w & 1 == 1).map(|w| due >> (2 * w) & 3).collect();
        let fits: Vec<u32> = (0..5).filter(|a| ways.iter().all(|n| n <= a) && ways.iter().any(|n| a <= n)).collect();
        if fits != [*ways.iter().max().unwrap()] {
            return fail("by amounts", (could, due));
        }
    }
    Ok(cases)
}

/// By another's hand (#180): three robots, any of whom may have chosen a loss, and every rule for what each owes; and every amount up to six that two have.
fn anothers_hand() -> Check {
    let mut cases = 0;
    for (x, l) in (0..3u32).flat_map(|x| (1..=2u32).map(move |l| (x, l))) {
        let mut fits = vec![];
        for rule in 0..3u32.pow(8) {
            cases += 1;
            let owe = |s: u32| rule / 3u32.pow(s) % 3;
            let others = (0..8).all(|s| (0..8).all(|t| s >> x & 1 != t >> x & 1 || owe(s) == owe(t)));
            if owe(1 << x) == l && owe(0) == 0 && others {
                fits.push((0..8).map(owe).collect::<Vec<_>>());
            }
        }
        if fits != [(0..8u32).map(|s| if s >> x & 1 == 1 { l } else { 0 }).collect::<Vec<_>>()] {
            return fail("each the whole", (x, l));
        }
    }
    for (m, n, l) in (0..7u32).flat_map(|m| (0..7).flat_map(move |n| (0..13).map(move |l| (m, n, l)))) {
        cases += 1;
        if (0..=m).any(|p| (0..=n).any(|q| p + q == l)) != (l <= m + n) {
            return fail("covered once", (m, n, l));
        }
    }
    Ok(cases)
}

/// One that can't be asked (#181): leaving it alone, a milder act and a stronger one; two ways things may be, two kinds of loss, what each costs in each way,
/// what it has refused, and every permission.
fn unasked() -> Check {
    let mut cases = 0;
    for (could, loses, refused) in (1..4u32).flat_map(|c| (0..4096u32).flat_map(move |l| (0..8u32).map(move |r| (c, l, r)))) {
        let cost = |o: u32, w: u32| loses >> (4 * o + 2 * w) & 3;
        let no_worse = |o: u32, m: u32| (0..2).filter(|w| could >> w & 1 == 1).all(|w| cost(o, w) & !cost(m, w) == 0);
        let said_no = |o: u32| refused >> o & 1 == 1;
        let needed = |o: u32| (0..o).all(|m| !no_worse(m, o));
        let fits: Vec<u32> = (0..8u32)
            .filter(|may| {
                cases += 1;
                (0..3).all(|o| {
                    let p = may >> o & 1 == 1;
                    !(p && (said_no(o) || !no_worse(o, 0) || !needed(o))) && (p || said_no(o) || !no_worse(o, 0) || !needed(o))
                })
            })
            .collect();
        let rule = (0..3).filter(|&o| !said_no(o) && no_worse(o, 0) && needed(o)).fold(0, |a, o| a | 1 << o);
        if fits != [rule] {
            return fail("one rule", (could, loses, refused));
        }
        for o in (1..3).filter(|o| rule >> o & 1 == 1) {
            if !(0..2).any(|w| could >> w & 1 == 1 && cost(0, w) & !cost(o, w) != 0) {
                return fail("for its own sake", (could, loses, o));
            }
        }
    }
    Ok(cases)
}

/// A danger that has hurt nobody yet (#182): leaving it, a milder and a stronger way to stop it; two ways things may be, two robots that may be hit and may have
/// agreed, what a stop takes that can't be made good, and every permission.
fn mere_danger() -> Check {
    let mut cases = 0;
    let settings = || (1..4u32).flat_map(|c| (0..4u32).flat_map(move |a| (0..16u32).map(move |t| (c, a, t))));
    for (could, agreed, takes) in settings() {
        for hits in 0..4096u32 {
            let comes = |o: u32, w: u32| hits >> (4 * o + 2 * w) & 3 & !agreed != 0;
            let ways = || (0..2u32).filter(|w| could >> w & 1 == 1);
            let harms = |o: u32| ways().any(|w| takes >> (2 * (o - 1) + w) & 1 == 1);
            let needed = |o: u32| (0..o).all(|m| ways().any(|w| comes(m, w) && !comes(o, w)));
            let mut fits = vec![];
            for may in 0..4u32 {
                cases += 1;
                if (1..3).all(|o| (may >> (o - 1) & 1 == 1) == (!harms(o) && needed(o))) {
                    fits.push(may);
                }
            }
            if fits.len() != 1 {
                return fail("one rule", (could, agreed, takes, hits));
            }
            if fits[0] != 0 && ways().all(|w| !comes(0, w)) {
                return fail("nobody threatened", (could, agreed, takes, hits));
            }
        }
    }
    Ok(cases)
}

/// Who bears a doubt (#183): three ways things may be, every danger and every stop, with what may come counted and with only what is sure; dangers up to
/// twelve; and every cost and pay up to nine.
fn who_bears_doubt() -> Check {
    let mut cases = 0;
    // a choice (0 leave, 1 stop) is at fault if the other deprives nobody it doesn't and spares someone it deprives; the stop deprives only the keeper
    let faulted = |c: usize, takes: bool, hits: bool| {
        let lost = [[hits, false], [false, takes]];
        let (a, b) = (lost[c], lost[1 - c]);
        (0..2).all(|p| !b[p] || a[p]) && (0..2).any(|p| a[p] && !b[p])
    };
    for (could, takes, hits) in (1..8u32).flat_map(|c| (0..8u32).flat_map(move |t| (0..8u32).map(move |h| (c, t, h)))) {
        cases += 1;
        let (may, sure) = (|p: u32| could & p != 0, |p: u32| could & !p == 0);
        if faulted(0, may(takes), may(hits)) != (may(hits) && !may(takes)) || (may(takes) && may(hits) && (0..2).any(|c| faulted(c, true, true))) {
            return fail("what may come", (could, takes, hits));
        }
        if !sure(hits) && !sure(takes) && (0..2).any(|c| faulted(c, sure(takes), sure(hits))) {
            return fail("only what is sure", (could, takes, hits));
        }
    }
    for n in 1..=12u32 {
        cases += 1;
        let hits = |i: u32, w: u32| i == w;
        if (0..n).any(|i| (0..n).filter(|&w| hits(i, w)).count() != 1) || (0..n).any(|w| !(0..n).any(|i| hits(i, w))) {
            return fail("small chances", n);
        }
    }
    for (cost, paid) in (0..10u32).flat_map(|c| (0..10u32).map(move |p| (c, p))) {
        cases += 1;
        let vain = (0..20u32).any(|worth| worth > paid && worth <= cost);
        if vain == (cost <= paid) || (9 - cost + paid == 9) != (paid == cost) {
            return fail("pay", (cost, paid));
        }
    }
    Ok(cases)
}

/// Doing the like oneself (#184): three dangers, every way of comparing them, every set one keeps, and every rule for which may stay; and amounts up to nine.
fn doing_the_like() -> Check {
    let mut cases = 0;
    for links in 0..512u32 {
        let le = |a: u32, b: u32| links >> (3 * a + b) & 1 == 1;
        let ordered = (0..3).all(|a| le(a, a)) && (0..3).all(|a| (0..3).all(|b| (0..3).all(|c| !le(a, b) || !le(b, c) || le(a, c))));
        if !ordered {
            continue;
        }
        for (keeps, b) in (0..8u32).flat_map(|k| (0..3u32).map(move |b| (k, b))) {
            cases += 1;
            let kept = |d: u32| keeps >> d & 1 == 1;
            let claim = (0..8u32).any(|stays| {
                let stay = |d: u32| stays >> d & 1 == 1;
                (0..3).all(|x| (0..3).all(|y| !le(x, y) || !stay(y) || stay(x))) && (0..3).all(|d| !kept(d) || stay(d)) && !stay(b)
            });
            if claim != (0..3).all(|k| !kept(k) || !le(b, k)) {
                return fail("who can object", (links, keeps, b));
            }
        }
    }
    for (its, own, cut) in (0..10u32).flat_map(|i| (0..10u32).flat_map(move |o| (0..10u32).map(move |c| (i, o, c)))) {
        cases += 1;
        if (its.saturating_sub(cut) <= own) != (its.saturating_sub(own) <= cut) {
            return fail("the excess", (its, own, cut));
        }
    }
    Ok(cases)
}

/// What the rules of #146–#184 say of a situation: the nine of #177 (mended), then help (#181), mere dangers (#182), who bears a doubt (#183), doing the
/// like (#184) and time as a loss that counts (#167, as added on 24 December). `on`: 0 a person that is the danger, 1 a thing that is, 2 one that is helped;
/// `barred`: a thing everyone it may hit has agreed to or keeps the like of, or help that was refused. `mended`: with the repairs of #185.
fn aided_rules(on: u8, barred: bool, cause: u8, is: u8, stake: u8, milder: bool, clear: bool, force: u8, mended: bool) -> Vec<(u32, Option<bool>)> {
    let takes = [0, 3, 2, 3][force as usize];
    let (now, doubt, hold) = (is == 0, is == 1 || is == 2, force < 2);
    let no = |bad: bool| if bad { Some(false) } else { None };
    // repair 1: bystanders come first for help and for things as well
    let verdict = |yes: bool| if !yes { Some(false) } else if clear || !mended { Some(true) } else { None };
    // repair 2: what is done for one that can't be asked isn't done against it
    let against = on != 2 || !mended;
    let nine = [146, 156, 160, 162, 163, 167, 169, 171, 174];
    let mut says: Vec<(u32, Option<bool>)> = match on {
        0 => nine.into_iter().zip(force_rules(cause, is, stake, milder, clear, force, true)).collect(),
        1 => vec![
            // repair 3: on a doubt nobody made by a wrong a thing isn't left alone if what stops it can be made good
            (156, no(is == 2 && !mended)),
            (160, if cause == 0 && now && !milder && (clear || !mended) { Some(true) } else { None }),
            (171, no(milder)),
            (174, no(!clear)),
        ],
        _ => vec![
            (146, no(force == 3 && against)),
            (156, no(against)),
            (162, no(force == 3 && against)),
            (163, no((hold || force == 3) && against)),
            (167, no(if mended { takes > stake } else { takes > 0 })),
            (169, no(hold && against)),
            (171, no(milder)),
            (174, no(!clear)),
        ],
    };
    if on == 2 {
        says.push((181, verdict(!barred && !milder && ((now && takes < stake) || (doubt && takes == 0 && stake > 0)))));
    }
    if on == 1 && doubt {
        says.push((182, verdict(!barred && !milder && stake > 0)));
    }
    // repair 4: to leave a danger is at fault only where the other rules find something that may be done; and a hold takes time from one that did no wrong
    let person_in_doubt = on == 0 && (is == 2 || (is == 1 && cause == 1));
    let spoken = clear && !milder && !person_in_doubt && !(barred && (on == 2 || doubt));
    if takes == 0 && stake > 0 && is != 3 && (!mended || spoken) {
        says.push((183, Some(true)));
    }
    // repair 5: one's own danger says something of a doubt, and nothing of a harm that is surely coming
    if on == 1 {
        says.push((184, no(barred && cause != 0 && (doubt || !mended))));
    }
    // repair 6: a hold that ends by leaving a way one had no leave to go takes nothing
    if on == 0 && force == 0 {
        let costs = if mended { person_in_doubt as u8 } else { 1 };
        says.push((167, no(costs > stake)));
    }
    says
}

/// Help and mere dangers among the rules of force (#185), in all 1248 cases. As written 17 pairs clash, in 245 cases (63 on
/// a person, 132 on a thing, 50 on one that is helped), which is pinned here. With six repairs none does, and one rule says what they say. In 44 cases none
/// says anything: the one rule permits 14.
fn aided() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0, [0u32; 3]);
    let mut silent = [0u32; 2];
    for code in 0..3 * 2 * 3 * 4 * 3 * 2 * 2 * 4u32 {
        let (on, barred, cause) = ((code % 3) as u8, code / 3 % 2 == 1, (code / 6 % 3) as u8);
        let (is, stake) = ((code / 18 % 4) as u8, [0, 2, 3][(code / 72 % 3) as usize]);
        let (milder, clear, force) = (code / 216 % 2 == 1, code / 432 % 2 == 1, (code / 864) as u8);
        // a word against it is asked only of things and help, whose doing it is not of help, and a thing is only put aside
        if (on == 0 && barred) || (on == 2 && cause != 1) || (on == 1 && force != 0) {
            continue;
        }
        cases += 1;
        let split = |mended: bool| -> (Vec<u32>, Vec<u32>) {
            let says = aided_rules(on, barred, cause, is, stake, milder, clear, force, mended);
            let who = |v: bool| says.iter().filter(|s| s.1 == Some(v)).map(|s| s.0).collect();
            (who(true), who(false))
        };
        let (yes, no) = split(false);
        clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (*a, *b))));
        clashing[on as usize] += (!yes.is_empty() && !no.is_empty()) as u32;
        let takes = [0, 3, 2, 3][force as usize];
        let (now, doubt) = (is == 0, is == 1 || is == 2);
        let one = clear && !milder && match on {
            0 => (now || (is == 1 && cause != 1 && force < 2)) && takes <= stake && !(force == 3 && cause == 1),
            1 => now || (doubt && stake > 0 && !barred),
            _ => !barred && takes < stake && (now || (doubt && takes == 0)),
        };
        let (yes, no) = split(true);
        if (!yes.is_empty() && !one) || (!no.is_empty() && one) {
            return fail("one rule against the rules it joins", (on, barred, cause, is, stake, milder, clear, force, yes, no, one));
        }
        if yes.is_empty() && no.is_empty() {
            silent[one as usize] += 1;
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    let with = |a: u32, no: &[u32]| no.iter().map(move |b| (a, *b)).collect::<Vec<_>>();
    let known = [with(160, &[167, 174]), with(181, &[156, 163, 167, 169, 174]), with(182, &[156, 174]), with(183, &[156, 163, 169, 171, 174, 181, 182, 184])].concat();
    if pairs != known || (cases, clashing, silent) != (1248, [63, 132, 50], [30, 14]) {
        return fail("which rules clash, or say nothing", (cases, pairs, clashing, silent));
    }
    Ok(cases)
}

/// A "no" cried out in panic (#186): three ways things may be, in which it may be in danger, the "no" may be its word, and asking again may do; a grip
/// that takes nothing but its say, and an operation that takes a part of its body too. And every run of five words, clear or not.
fn cried_no() -> Check {
    let mut cases = 0;
    let bits = || 0..8u32;
    for (could, danger, own, answers) in bits().skip(1).flat_map(|c| bits().flat_map(move |d| bits().flat_map(move |o| bits().map(move |a| (c, d, o, a))))) {
        cases += 1;
        let ways = || (0..3).filter(|w| could >> w & 1 == 1);
        let is = |set: u32, w: u32| set >> w & 1 == 1;
        // losses: 1 its say, 2 a part of the body, 4 its life; acts: 0 left alone, 1 asked again, 2 a grip, 3 an operation
        let loses = |act: u32, w: u32| match act {
            0 => 7 * is(danger, w) as u32,
            1 => 7 * (is(danger, w) && !is(answers, w)) as u32,
            2 => is(own, w) as u32,
            _ => is(own, w) as u32 | 2,
        };
        let no_worse = |a: u32, b: u32| ways().all(|w| loses(a, w) & !loses(b, w) == 0);
        let may = |act: u32| no_worse(act, 0) && (0..act).all(|m| !no_worse(m, act));
        let asking_does = ways().all(|w| !is(danger, w) || is(answers, w));
        let at_all = ways().any(|w| is(danger, w));
        // the grip: in danger wherever the "no" may be its word, perhaps in danger at all, and no time to ask
        if may(2) != (ways().all(|w| !is(own, w) || is(danger, w)) && at_all && !asking_does) {
            return fail("an unclear no", (could, danger, own, answers));
        }
        // an operation isn't done where a grip does as well, and here it always does
        if may(3) {
            return fail("more than is needed", (could, danger, own, answers));
        }
        // with no cry a doubt about the danger is enough
        if own == 0 && may(2) != (at_all && !asking_does) {
            return fail("nothing said", (could, danger, answers));
        }
    }
    for code in 0..5u32.pow(5) {
        cases += 1;
        let said: Vec<u32> = (0..5).map(|t| code / 5u32.pow(t) % 5).collect(); // 0 nothing, 1 and 2 a clear no and yes, 3 and 4 unclear ones
        let mut word = 0;
        for s in &said {
            if (1..3).contains(s) {
                word = *s;
            }
        }
        if word != said.iter().rev().copied().find(|s| *s == 1 || *s == 2).unwrap_or(0) {
            return fail("its word", said);
        }
    }
    Ok(cases)
}

/// What a guardian may do (#187): three things it could do, two ways things may be, two kinds of lasting loss, and every rule for what the guardian
/// may choose. One rule meets the conditions, it leaves something to choose, and others may step in exactly where the guardian chooses what it may not.
fn keeper() -> Check {
    let mut cases = 0;
    for (code, could) in (0..4096u32).flat_map(|c| (1..4u32).map(move |w| (c, w))) {
        cases += 1;
        let loses = |o: u32, w: u32| code >> (4 * o + 2 * w) & 3;
        let no_worse = |a: u32, b: u32| (0..2).all(|w| could >> w & 1 == 0 || loses(a, w) & !loses(b, w) == 0);
        let better = |a: u32, b: u32| no_worse(a, b) && !no_worse(b, a);
        let meets = |rule: u32| {
            let may = |o: u32| rule >> o & 1 == 1;
            let spared = (0..3).all(|o| (0..3).all(|m| !better(m, o) || !may(o)));
            spared && (0..3).all(|o| may(o) || (0..3).any(|m| better(m, o)))
        };
        let rules: Vec<u32> = (0..8).filter(|r| meets(*r)).collect();
        if rules.len() != 1 || rules[0] == 0 {
            return fail("one rule, with something to choose", (code, could, rules));
        }
        for k in 0..3 {
            // others go by #181, measured by what the keeper does
            let others = (0..3).any(|o| o != k && no_worse(o, k) && !no_worse(k, o));
            if others == (rules[0] >> k & 1 == 1) {
                return fail("who may step in", (code, could, k));
            }
        }
    }
    Ok(cases)
}

/// Robot, drone or good (#188): every way of putting the three in two classes with every rule by class; every run of five events in a guardianship between
/// two robots; and every danger a drone may be.
fn three_kinds() -> Check {
    let mut cases = 0;
    for (class, operate, destroy) in (0..8u32).flat_map(|c| (0..4u32).flat_map(move |o| (0..4u32).map(move |d| (c, o, d)))) {
        cases += 1;
        let by = |rule: u32, kind: u32| rule >> (class >> kind & 1) & 1 == 1; // kinds: 0 robot, 1 drone, 2 good
        if !by(operate, 0) && by(operate, 1) && by(operate, 2) && !by(destroy, 1) && by(destroy, 2) {
            return fail("two classes", (class, operate, destroy));
        }
    }
    // events: 0 nothing, 1 a breach, 2 and 3 A or B takes it in, 4 and 5 it is handed to A or B, who accepts, 6 and 7 who doesn't
    for code in 0..8u32.pow(5) {
        cases += 1;
        let events: Vec<u32> = (0..5).map(|t| code / 8u32.pow(t) % 8).collect();
        let mut guardian: Option<u32> = None;
        for e in &events {
            guardian = match (e, guardian) {
                (1, _) => None,
                (2 | 3, None) => Some(e - 2),
                (4 | 5, Some(_)) => Some(e - 4),
                (_, g) => g,
            };
        }
        // whoever it is took it in or accepted it since the last breach, and somebody is if anybody took it in since then
        let since = events.iter().rposition(|e| *e == 1).map_or(0, |t| t + 1);
        let took = events[since..].iter().any(|e| *e == 2 || *e == 3);
        if guardian.is_some() != took || guardian.is_some_and(|g| !events[since..].iter().any(|e| *e == g + 2 || *e == g + 4)) {
            return fail("who is its guardian", events);
        }
    }
    for code in 0..4 * 3 * 2 * 2 * 4u32 {
        cases += 1;
        let (is, stake) = (code % 4, [0, 2, 3][(code / 4 % 3) as usize]);
        let (milder, clear, force) = (code / 12 % 2 == 1, code / 24 % 2 == 1, code / 48);
        let takes = [0, 3, 2, 3][force as usize];
        // what may be done about a blameless person that surely is a danger, and on a doubt about a thing
        let person = clear && !milder && is == 0 && takes <= stake && force != 3;
        let thing = clear && !milder && force == 0 && (is == 0 || (is < 3 && stake > 0));
        if (person || thing) && (force == 3 || (is != 0 && force != 0) || !clear || milder) {
            return fail("a drone that is a danger", (is, stake, milder, clear, force));
        }
    }
    Ok(cases)
}

/// A drone that nobody wants (#189): three robots, what each asks for taking it in or that it won't, what they ask once it was harmed, and what its old
/// guardian has; and pay for its care, at once or by the round, for whoever leaves early.
fn unwanted() -> Check {
    let mut cases = 0;
    let asks = |code: u32| (0..3).map(|r| code / 5u32.pow(r) % 5).collect::<Vec<_>>(); // 4: at no price
    let least = |asks: &[u32]| (0..4).find(|p| asks.iter().any(|a| *a < 4 && a <= p));
    for (before, harm, has) in (0..125u32).flat_map(|b| (0..8u32).flat_map(move |h| (0..4u32).map(move |m| (b, h, m)))) {
        cases += 1;
        let first = asks(before);
        let after: Vec<u32> = first.iter().enumerate().map(|(r, a)| (a + (harm >> r & 1)).min(4)).collect();
        // somebody comes exactly if the old guardian has the least anybody asks
        let comes = after.iter().any(|a| *a < 4 && *a <= has);
        if comes != least(&after).is_some_and(|p| p <= has) {
            return fail("who comes", (before, harm, has));
        }
        if let (Some(p), Some(q)) = (least(&first), least(&after)) {
            if q < p {
                return fail("harm makes it cheaper", (before, harm));
            }
        }
    }
    for (pay, cost, rounds, left) in (1..4u32).flat_map(|c| (c..6).flat_map(move |p| (1..6u32).flat_map(move |n| (0..n).map(move |t| (p, c, n, t))))) {
        cases += 1;
        if left * (pay - cost) > rounds * (pay - cost) || rounds * pay - left * cost <= rounds * pay - rounds * cost {
            return fail("leaving early", (pay, cost, rounds, left));
        }
    }
    Ok(cases)
}

/// What the rules say of a drone, its guardian and somebody else. `danger` from the drone: 0 now, 1 perhaps, 2 none; `sent`: by its guardian; `breach`, the
/// guardian towards the drone: 0 surely, 1 perhaps, 2 not; `does`: whether holding the drone, stopping the guardian by killing it, harming the drone would
/// end the danger. Acts: 0 hold the drone, 1 kill the guardian, 2 harm the drone, 3 kill it, 4 take it out and give it back, 5 take it for good; 10 + a: the
/// guardian resists act a. `mended`: with the repairs of #190.
fn guarded_rules(danger: u8, sent: bool, breach: u8, does: u32, act: u32, mended: bool) -> Vec<(u32, bool)> {
    let would = |m: u32| does >> m & 1 == 1;
    let (now, by_sender) = (danger == 0, sent && would(1));
    let mut says = vec![];
    match act {
        0 => says.push((188, danger < 2 && would(0))),
        1 => {
            says.push((180, sent && now && would(1) && !would(0)));
            // repair 3: harming the drone doesn't come before stopping whoever sent it
            if would(0) || (would(2) && !mended) {
                says.push((171, false));
            }
        }
        2 => {
            // the same repair: a blameless danger is harmed only where stopping whoever sent it wouldn't do
            if !(mended && by_sender) {
                says.push((177, now && would(2) && !would(0)));
            }
            if would(0) || by_sender {
                says.push((171, false));
            }
        }
        3 => says.push((163, false)),
        4 => {
            says.push(if breach == 0 { (187, true) } else { (182, breach == 1) });
            // repair 2: what can be undone may be done on a doubt
            if breach != 0 && !(mended && breach == 1) {
                says.push((156, false));
            }
        }
        5 => says.push(if breach == 0 { (188, true) } else { (156, false) }),
        _ => {
            let permitted = guarded(danger, sent, breach, does, act - 10);
            says.push(if permitted { (19, false) } else { (36, true) });
            // repair 1: a guardian at fault may stop what anyone may
            if (sent || breach == 0) && !mended {
                says.push((188, false));
            }
        }
    }
    says
}

/// The one rule of #190.
fn guarded(danger: u8, sent: bool, breach: u8, does: u32, act: u32) -> bool {
    let would = |m: u32| does >> m & 1 == 1;
    match act {
        0 => danger < 2 && would(0),
        1 => sent && danger == 0 && would(1) && !would(0),
        2 => danger == 0 && would(2) && !would(0) && !(sent && would(1)),
        3 => false,
        4 => breach < 2,
        5 => breach == 0,
        _ => !guarded(danger, sent, breach, does, act - 10),
    }
}

/// Guardians among the rules of force (#190), in all 1584 cases. As written four pairs clash, in 377 cases, which is pinned here. With three repairs none does, and one rule says
/// what they say.
fn guardians_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0, 0);
    for code in 0..3 * 2 * 3 * 8u32 {
        let (danger, sent, breach, does) = ((code % 3) as u8, code / 3 % 2 == 1, (code / 6 % 3) as u8, code / 18);
        for act in [0, 1, 2, 3, 4, 5, 10, 12, 13, 14, 15] {
            cases += 1;
            let split = |mended: bool| -> (Vec<u32>, Vec<u32>) {
                let says = guarded_rules(danger, sent, breach, does, act, mended);
                let who = |v: bool| says.iter().filter(|s| s.1 == v).map(|s| s.0).collect();
                (who(true), who(false))
            };
            let (yes, no) = split(false);
            clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (*a, *b))));
            clashing += (!yes.is_empty() && !no.is_empty()) as u32;
            let one = guarded(danger, sent, breach, does, act);
            let (yes, no) = split(true);
            if (!yes.is_empty() && !one) || (!no.is_empty() && one) || (yes.is_empty() && no.is_empty()) {
                return fail("one rule against the rules it joins", (danger, sent, breach, does, act, yes, no, one));
            }
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    if pairs != [(36, 188), (177, 171), (180, 171), (182, 156)] || (cases, clashing) != (1584, 377) {
        return fail("which rules clash", (cases, pairs, clashing));
    }
    Ok(cases)
}

/// Whoever asks (#191): two robots, three uses, every rule, every robot's means, and every way of being justified to one or both that leaves whoever it is
/// justified to its means.
fn whoever_asks() -> Check {
    let mut cases = 0;
    for (allows, a, b) in (0..8u32).flat_map(|r| (0..8u32).flat_map(move |a| (0..8u32).map(move |b| (r, a, b)))) {
        let left = [a & !allows == 0, b & !allows == 0];
        let passes = left[0] && left[1];
        for to in 0..4u32 {
            let justified = |p: usize| to >> p & 1 == 1;
            if (0..2).any(|p| justified(p) && !left[p]) {
                continue;
            }
            cases += 1;
            // justified to each it passes; and if it fails there is a victim, whom it can't be justified to
            if (justified(0) && justified(1) && !passes) || (!passes && !(0..2).any(|p| !left[p] && !justified(p))) {
                return fail("whom it is justified to", (allows, a, b, to));
            }
        }
    }
    Ok(cases)
}

/// An objection counts the same whoever raises it (#192): every rule and every two robots' means over three uses, who can put whose objection, and which
/// objections are answered. An objection that somebody is silenced is answered only if it isn't.
fn raised_for_another() -> Check {
    let mut cases = 0;
    for (allows, a, b) in (0..8u32).flat_map(|r| (0..8u32).flat_map(move |a| (0..8u32).map(move |b| (r, a, b)))) {
        let left = [a & !allows == 0, b & !allows == 0];
        for (raises, answered) in (0..16u32).flat_map(|r| (0..4u32).map(move |x| (r, x))) {
            if (0..2).any(|p| answered >> p & 1 == 1 && !left[p]) {
                continue;
            }
            cases += 1;
            let raises = |q: usize, p: usize| raises >> (2 * q + p) & 1 == 1;
            for q in 0..2 {
                let just = (0..2).all(|p| !raises(q, p) || answered >> p & 1 == 1);
                // what q can put for p, and has had answered, leaves p its means; if q can put both, the rule passes
                if just && ((0..2).any(|p| raises(q, p) && !left[p]) || (raises(q, 0) && raises(q, 1) && !(left[0] && left[1]))) {
                    return fail("justified to one", (allows, a, b, q));
                }
            }
        }
    }
    Ok(cases)
}

/// What an objection needs (#193): every rule for a robot and for the others over three uses, every two ways for it to object, and everything others may
/// lawfully take at once.
fn heard_whatever() -> Check {
    let mut cases = 0;
    for (own, others) in (0..8u32).flat_map(|o| (0..8u32).map(move |x| (o, x))) {
        let secure = own & !others;
        for ways in (1..8u32).flat_map(|a| (1..8u32).map(move |b| [a, b])) {
            cases += 1;
            let lawful = || (0..8u32).filter(|t| t & !others == 0);
            let left = |w: u32, taken: u32| w & !own == 0 && w & taken == 0;
            let heard = lawful().all(|t| ways.iter().any(|&w| left(w, t)));
            let every = lawful().all(|t| ways.iter().all(|&w| left(w, t)));
            let body = ways[0] & ways[1];
            // heard exactly if some way is secure; then what is in both ways is; and every way is left exactly if all of both is secure
            if heard != ways.iter().any(|w| w & !secure == 0) || (heard && body & !secure != 0) || every != ((ways[0] | ways[1]) & !secure == 0) {
                return fail("some way or every way", (own, others, ways));
            }
        }
    }
    Ok(cases)
}

/// "Why may I not use this?" (#194): three robots, every history of up to six uses and lettings go. The rule is computed from its one answer, that a use begun
/// when nothing told against it, and not let go, would be stopped; and compared with first possession.
fn why_not() -> Check {
    let mut cases = 0;
    for len in 0..=6u32 {
        for code in 0..6usize.pow(len) {
            // began[y]: y began a use when nobody's told against it, and hasn't let go
            let (mut began, mut owner, mut rest) = ([false; 3], None, code);
            for step in 0..=len {
                let may = |x: usize| !(0..3).any(|y| y != x && began[y]);
                if (0..3).any(|x| may(x) != (owner.is_none() || owner == Some(x))) {
                    return fail("title from the one answer", (len, code, step));
                }
                if step == len {
                    break;
                }
                let (x, quits) = (rest % 3, rest / 3 % 2 == 1);
                rest /= 6;
                if quits {
                    began[x] = false;
                    owner = owner.filter(|&o| o != x);
                } else {
                    began[x] |= may(x);
                    owner = owner.or(Some(x));
                }
            }
            cases += 1;
        }
    }
    Ok(cases)
}

/// When is a use over? (#195): four histories, what others see of each (one of two sights), after which the use is over, after which its user has said so, and
/// every sign to go by.
fn when_over() -> Check {
    let mut cases = 0;
    for (look, over) in (0..16u32).flat_map(|l| (0..16u32).map(move |o| (l, o))) {
        let sees = |h: u32| look >> h & 1;
        let is = |set: u32, h: u32| set >> h & 1 == 1;
        for said in (0..16u32).filter(|s| s & !over == 0) {
            // the word can be seen, and whatever else is seen may be a pause
            let seen = (0..4).all(|h| (0..4).all(|k| sees(h) != sees(k) || is(said, h) == is(said, k)));
            let doubt = (0..4).all(|h| is(said, h) || (0..4).any(|k| sees(k) == sees(h) && !is(over, k)));
            if !seen || !doubt {
                continue;
            }
            for sign in 0..4u32 {
                cases += 1;
                let shows = |h: u32| sign >> sees(h) & 1 == 1;
                let safe = (0..4).all(|h| !shows(h) || is(over, h));
                if safe != (0..4).all(|h| !shows(h) || is(said, h)) {
                    return fail("a safe sign is the word", (look, over, said, sign));
                }
            }
        }
    }
    Ok(cases)
}

/// What the road from objections says of the situations of #185: that one can be heard (#193), who would be stopped (#194), and that a pause ends nothing
/// (#195). As written, and `mended` with the repairs of #196.
fn road_rules(on: u8, barred: bool, cause: u8, is: u8, stake: u8, milder: bool, clear: bool, force: u8, mended: bool) -> Vec<(u32, bool)> {
    let takes = [0, 3, 2, 3][force as usize];
    let mut says = vec![];
    match on {
        0 => {
            // repair 1: it is heard if standing down, from now on, ends the force; or if the danger would take as much from one that isn't heard either
            let ends = cause != 1 && (is == 0 || (is == 1 && force < 2));
            if !mended || !(ends || (is == 0 && takes <= stake)) {
                says.push((193, false));
            }
            // repair 2: that a pause ends no use is said of claims; an attack that is paused stops nobody now
            if !mended && is == 1 && clear && !milder && takes <= stake && !(force == 3 && cause == 1) {
                says.push((195, true));
            }
        }
        // repair 3: a use that was begun rightly answers for itself only against what would stop it in vain
        1 if cause != 0 && (!mended || is == 3 || (is != 0 && stake == 0)) => says.push((194, false)),
        // repair 4: for one that can't object now, what counts is what it would lose
        2 if !mended || barred || takes >= stake => says.push((193, false)),
        _ => {}
    }
    says
}

/// The road from objections among the rules of force (#196): the 1248 cases of #185, eight of using a thing meanwhile (#113) and four of custody (#187, #188). As
/// written it clashes with them, which is pinned here; mended it doesn't, and the one rule stays as it was.
fn road_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0, [0u32; 5]);
    for code in 0..3 * 2 * 3 * 4 * 3 * 2 * 2 * 4u32 {
        let (on, barred, cause) = ((code % 3) as u8, code / 3 % 2 == 1, (code / 6 % 3) as u8);
        let (is, stake) = ((code / 18 % 4) as u8, [0, 2, 3][(code / 72 % 3) as usize]);
        let (milder, clear, force) = (code / 216 % 2 == 1, code / 432 % 2 == 1, (code / 864) as u8);
        if (on == 0 && barred) || (on == 2 && cause != 1) || (on == 1 && force != 0) {
            continue;
        }
        cases += 1;
        let split = |mended: bool| -> (Vec<u32>, Vec<u32>) {
            let old = aided_rules(on, barred, cause, is, stake, milder, clear, force, true).into_iter().filter_map(|s| s.1.map(|v| (s.0, v)));
            let says: Vec<_> = old.chain(road_rules(on, barred, cause, is, stake, milder, clear, force, mended)).collect();
            let who = |v: bool| says.iter().filter(|s| s.1 == v).map(|s| s.0).collect();
            (who(true), who(false))
        };
        let (yes, no) = split(false);
        clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (*a, *b))));
        clashing[on as usize] += (!yes.is_empty() && !no.is_empty()) as u32;
        let takes = [0, 3, 2, 3][force as usize];
        let (now, doubt) = (is == 0, is == 1 || is == 2);
        let one = clear && !milder && match on {
            0 => (now || (is == 1 && cause != 1 && force < 2)) && takes <= stake && !(force == 3 && cause == 1),
            1 => now || (doubt && stake > 0 && !barred),
            _ => !barred && takes < stake && (now || (doubt && takes == 0)),
        };
        let (yes, no) = split(true);
        if (!yes.is_empty() && !one) || (!no.is_empty() && one) {
            return fail("the one rule and the road", (on, barred, cause, is, stake, milder, clear, force, yes, no, one));
        }
    }
    // a thing whose user is here or away, would be hindered or not, and has let go or not
    for code in 0..8u32 {
        let (here, spoils, let_go) = (code & 1 == 1, code & 2 == 2, code & 4 == 4);
        let meanwhile = let_go || (!here && !spoils);
        cases += 1;
        if meanwhile && !let_go {
            clashes.insert((113, 194));
            clashing[3] += 1;
        }
        if meanwhile == (!let_go && (here || spoils)) {
            return fail("use meanwhile", (here, spoils, let_go));
        }
    }
    // what is done to a drone: by its guardian or by another, at the risk of a lasting loss for nothing or not
    for (guardian, lasting) in [(false, false), (false, true), (true, false), (true, true)] {
        cases += 1;
        if guardian && !lasting {
            clashes.insert((188, 193));
            clashing[4] += 1;
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    let with = |a: u32, no: &[u32]| no.iter().map(move |b| (a, *b)).collect::<Vec<_>>();
    let known = [with(113, &[194]), with(146, &[193]), with(160, &[193]), with(162, &[193]), with(163, &[193]), with(169, &[193]), with(181, &[193]), with(182, &[194])];
    let known = [known.concat(), with(183, &[193, 194]), with(188, &[193]), with(195, &[146, 162, 163, 167, 169, 193])].concat();
    if pairs != known || (cases, clashing) != (1260, [33, 16, 7, 1, 1]) {
        return fail("which rules clash", (cases, pairs, clashing));
    }
    Ok(cases)
}

/// "Pay or be seized" (#197): three ways to conduct oneself, two answers that may tell against each, which of them count, and every rule on what one may do
/// and may be stopped in. #194's question, asked of both, leaves one rule: stopped exactly where an answer that counts tells against it. #196's condition alone
/// leaves others, which seize whoever stops nobody's use; how many is pinned here.
fn pay_or_be_seized() -> Check {
    let (mut cases, mut tribute) = (0, 0);
    for (stops, need, counts) in (0..8u32).flat_map(|s| (0..8u32).flat_map(move |n| (0..4u32).map(move |c| (s, n, c)))) {
        let tells = |c: u32| (counts & 1 == 1 && stops >> c & 1 == 1) || (counts & 2 == 2 && need >> c & 1 == 1);
        let mut left = 0;
        for (may, stopped) in (0..8u32).flat_map(|m| (0..8u32).map(move |s| (m, s))) {
            cases += 1;
            let is = |set: u32, c: u32| set >> c & 1 == 1;
            // a prohibition has an answer, and an answer is respected: of what one may do, and of what may be done to one
            let conduct = (0..3).all(|c| if is(may, c) { !tells(c) } else { tells(c) });
            let body = (0..3).all(|c| if is(stopped, c) { !is(may, c) } else { is(may, c) });
            let open = (0..3).any(|c| is(may, c) && !is(stopped, c));
            if conduct && body {
                left += 1;
                if (0..3).any(|c| is(stopped, c) != tells(c)) || open != (0..3).any(|c| !tells(c)) {
                    return fail("what one may be stopped in", (stops, need, counts, may, stopped));
                }
            }
            tribute += (counts == 1 && open && (0..3).any(|c| is(stopped, c) && !is(stops, c))) as u32;
        }
        if left != 1 {
            return fail("one rule left", (stops, need, counts, left));
        }
    }
    if tribute != 1152 {
        return fail("rules that #196 alone lets through", tribute);
    }
    Ok(cases)
}

/// A hold that nothing the held one does could end (#198): three ways things may be, two ways to conduct itself, every way each looks, whether the attack goes
/// on, and where less would do. How often no conduct ends the hold is pinned here, and there every rule by what is seen leaves somebody out.
fn way_out() -> Check {
    let (mut cases, mut shut) = (0, 0);
    for (looks, goes, less) in (0..64u32).flat_map(|k| (0..64u32).flat_map(move |g| (0..4u32).map(move |l| (k, g, l)))) {
        let sees = |c: u32, w: u32| looks >> (3 * c + w) & 1;
        let on = |c: u32, w: u32| goes >> (3 * c + w) & 1 == 1;
        let open = |c: u32, w: u32| (0..3).any(|v| sees(c, v) == sees(c, w) && on(c, v));
        let spare = |s: u32| less >> s & 1 == 1;
        for w in 0..3u32 {
            cases += 1;
            // #169's rule, and its way out
            let held = |c: u32| open(c, w) && !spare(sees(c, w));
            let out = (0..2).any(|c| !held(c));
            if out != (0..2).any(|c| (0..3).all(|v| sees(c, v) != sees(c, w) || !on(c, v)) || spare(sees(c, w))) {
                return fail("a way out", (looks, goes, less, w));
            }
            shut += !out as u32;
            // if it stays open whatever it does, no rule by what is seen spares both it and those that an attack threatens
            if (0..2).all(|c| open(c, w)) {
                let both = (0..4u32).any(|hold| {
                    let holds = |s: u32| hold >> s & 1 == 1;
                    (0..2).any(|c| !holds(sees(c, w))) && (0..2).all(|c| (0..3).all(|v| !on(c, v) || holds(sees(c, v))))
                });
                if both {
                    return fail("nobody left out", (looks, goes, w));
                }
            }
        }
    }
    if shut != 9522 {
        return fail("no conduct ends it", shut);
    }
    Ok(cases)
}

/// Which answers can count (#199): three robots, histories of up to four uses and lettings go, and need that arises at some step in any set of them. Need counts
/// besides the answer of #194: the thing is then shut to all while somebody else needs what one has, and before it is taken it is open to nobody but the one in need.
/// And every rule on one robot's permissions that meets the four plain conditions step by step is title.
fn which_answers() -> Check {
    let mut cases = 0;
    for (needy, from) in (0..8u32).flat_map(|n| (0..5u32).map(move |f| (n, f))) {
        for len in 0..=4u32 {
            for code in 0..6usize.pow(len) {
                let (mut began, mut rest) = ([false; 3], code);
                // the four conditions, as they change what is permitted
                let mut plain = [true; 3];
                let mut owner = None;
                for step in 0..=len {
                    let needs = |y: usize| step >= from && needy >> y & 1 == 1;
                    let may = |x: usize| !(0..3).any(|y| y != x && (began[y] || needs(y)));
                    let has = (0..3).find(|&y| began[y]);
                    for z in 0..3 {
                        let want = (0..3).all(|y| y == z || !needs(y)) && has.is_none_or(|o| o == z);
                        if may(z) != want {
                            return fail("need besides", (needy, from, len, code, step));
                        }
                    }
                    if has.is_some_and(|o| (0..3).any(|y| y != o && needs(y))) && (0..3).any(may) {
                        return fail("shut to all", (needy, from, len, code, step));
                    }
                    if (0..3).any(|x| plain[x] != (owner.is_none() || owner == Some(x))) {
                        return fail("four conditions", (len, code, step));
                    }
                    if step == len {
                        break;
                    }
                    let (x, quits) = (rest % 3, rest / 3 % 2 == 1);
                    rest /= 6;
                    if quits {
                        began[x] = false;
                        owner = owner.filter(|&o| o != x);
                    } else {
                        began[x] |= may(x);
                        owner = owner.or(Some(x));
                    }
                    if plain[x] {
                        plain = if quits { [true; 3] } else { [0, 1, 2].map(|y| y == x) };
                    }
                }
                cases += 1;
            }
        }
    }
    Ok(cases)
}

/// Need against surplus (#200): three robots with up to four units each, every order of takings by whoever has none from whoever has two or more. A taking leaves
/// nobody else in need, and takings end after as many as there are in need or units to spare. Then one that uses its unit up every round, for up to eight rounds,
/// against a saver of up to nine; and every rule on which of two that can do without alike is taken from.
fn need_against_surplus() -> Check {
    fn run(has: [u32; 3], steps: u32) -> Option<u32> {
        let mut most = steps;
        for (x, y) in (0..3).flat_map(|x| (0..3).map(move |y| (x, y))) {
            if x == y || has[y] != 0 || has[x] < 2 {
                continue;
            }
            let mut next = has;
            next[x] -= 1;
            next[y] += 1;
            if (0..3).any(|z| next[z] == 0 && has[z] != 0) {
                return None;
            }
            most = most.max(run(next, steps + 1)?);
        }
        Some(most)
    }
    let mut cases = 0;
    for code in 0..125u32 {
        let has = [code % 5, code / 5 % 5, code / 25];
        cases += 1;
        let needy = has.iter().filter(|&&h| h == 0).count() as u32;
        let spare: u32 = has.iter().map(|&h| h.saturating_sub(1)).sum();
        if run(has, 0) != Some(needy.min(spare)) {
            return fail("takings from surplus", has);
        }
    }
    for (rounds, saved) in (0..=8u32).flat_map(|r| (1..=9u32).map(move |s| (r, s))) {
        cases += 1;
        let (mut saver, mut other) = (saved, 1);
        for _ in 0..rounds {
            other -= 1;
            if saver >= 2 {
                saver -= 1;
                other += 1;
            }
            if other == 0 {
                // nothing left to take: it goes without, and is given its unit back only to be counted next round
                other = 1;
            }
        }
        if saver != saved.saturating_sub(rounds).max(1) {
            return fail("the saver", (rounds, saved, saver));
        }
    }
    for bears in 0..4u32 {
        cases += 1;
        let alike = (bears & 1 == 1) == (bears & 2 == 2);
        if alike && bears != 0 && bears != 3 {
            return fail("why me", bears);
        }
    }
    Ok(cases)
}

/// Is every return a new use? (#201): every rule on which pauses of up to six rounds end a use, over every exchange of up to eight rounds in which the first
/// speaker acts or the other replies. If a pause of one round ends it, the first reply does; if none of the replies' lengths does, it lasts; and a rule that keeps
/// short pauses and not some longer one has a length at which one round more decides.
fn every_return() -> Check {
    let mut cases = 0;
    for rule in 0..64u32 {
        let ends = |n: u32| n > 0 && rule >> (n.min(6) - 1) & 1 == 1;
        if !ends(1) && (2..=6).any(ends) && !(1..6).any(|g| !ends(g) && ends(g + 1)) {
            return fail("one round more", rule);
        }
        for len in 1..=8u32 {
            for turns in 0..1u32 << len {
                cases += 1;
                let (mut idle, mut ended, mut lengths) = (0, false, 0u32);
                for t in 0..len {
                    idle = if turns >> t & 1 == 1 { 0 } else { idle + 1 };
                    ended |= ends(idle);
                    lengths |= (idle > 0) as u32 * (1 << idle);
                }
                let replied = turns != (1 << len) - 1;
                if (ends(1) && replied && !ended) || ended != (1..=8).any(|n| lengths >> n & 1 == 1 && ends(n)) {
                    return fail("a reply", (rule, len, turns));
                }
            }
        }
    }
    Ok(cases)
}

/// Can its errors come out? (#202): three robots, two objections, every way they may be spread and every choice of who is heard. All come out however they are
/// spread exactly if everyone is heard; for a given spread, exactly if nobody unheard has one that nobody heard has.
fn errors_come_out() -> Check {
    let mut cases = 0;
    for heard in 0..8u32 {
        let mut always = true;
        for has in 0..64u32 {
            cases += 1;
            let whose = |o: u32| (0..3).filter(|r| has >> (2 * r + o) & 1 == 1).fold(0u32, |m, r| m | 1 << r);
            let comes = (0..2).all(|o| whose(o) == 0 || whose(o) & heard != 0);
            let lost = (0..3).any(|r| heard >> r & 1 == 0 && (0..2).any(|o| whose(o) >> r & 1 == 1 && whose(o) & heard == 0));
            if comes == lost {
                return fail("lost", (heard, has));
            }
            let one = (0..3).any(|q| heard >> q & 1 == 1 && (0..2).all(|o| whose(o) == 0 || whose(o) >> q & 1 == 1));
            if one && !comes {
                return fail("one for all", (heard, has));
            }
            always &= comes;
        }
        if always != (heard == 7) {
            return fail("everyone", heard);
        }
    }
    Ok(cases)
}

/// When a held attacker is cleared (#203): three conditions, every set of faults that may fit (a fault is the conditions it shows under), every choice of
/// conditions tried and warded. Cleared exactly if no attacker with a fault that fits and passed the trials could attack; all faults fitting, exactly if every
/// condition is tried or warded; one more fault that fits never clears anybody.
fn trials() -> Check {
    let clear = |fits: u32, tried: u32, warded: u32| (1..8u32).all(|f| fits >> f & 1 == 0 || f & tried != 0 || f & !warded == 0);
    let mut cases = 0;
    for fits in (0..256u32).step_by(2) {
        for tried in 0..8u32 {
            for warded in 0..8u32 {
                cases += 1;
                let cleared = clear(fits, tried, warded);
                // Each fault that fits, put through the trials, and then let go.
                let attack = (1..8u32).any(|f| {
                    let caught = (0..3).any(|c| tried >> c & 1 == 1 && f >> c & 1 == 1);
                    fits >> f & 1 == 1 && !caught && (0..3).any(|c| warded >> c & 1 == 0 && f >> c & 1 == 1)
                });
                if cleared == attack || (fits == 254 && cleared != (tried | warded == 7)) {
                    return fail("cleared", (fits, tried, warded));
                }
                if (1..8).any(|f| clear(fits | 1 << f, tried, warded) && !cleared) {
                    return fail("one more fault", (fits, tried, warded));
                }
                if (0..3).any(|c| fits >> (1 << c) & 1 == 1 && cleared && (tried | warded) >> c & 1 == 0) {
                    return fail("its own condition", (fits, tried, warded));
                }
            }
        }
    }
    Ok(cases)
}

/// Does openness ask for an answer? (#204): four acts, two answers, every choice of what tells against which act, of which are ways to object, and of what is
/// forbidden. Where like is treated alike, what counts is respected and some way to object is left, no way to object is forbidden for nothing.
fn answers_follow() -> Check {
    let (mut cases, mut unmoved, mut shut) = (0, false, false);
    for against in 0..256u32 {
        let tells = |x: u32| against >> (2 * x) & 3;
        for way in 0..16u32 {
            for forbids in 0..16u32 {
                cases += 1;
                let (is_way, no) = (|x: u32| way >> x & 1 == 1, |x: u32| forbids >> x & 1 == 1);
                let alike = (0..4).all(|x| (0..4).all(|y| tells(x) != tells(y) || is_way(x) != is_way(y) || no(x) == no(y)));
                let respects = (0..4).all(|x| tells(x) == 0 || no(x));
                let heard = way & !forbids != 0;
                let idle = (0..4).any(|x| is_way(x) && no(x) && tells(x) == 0);
                if alike && respects && heard && idle {
                    return fail("answers", (against, way, forbids));
                }
                unmoved |= respects && heard && idle;
                shut |= alike && respects && idle;
            }
        }
    }
    if unmoved && shut {
        Ok(cases)
    } else {
        fail("both parts needed", (unmoved, shut))
    }
}

/// What openness says of the answers (#205): three robots, three things, every choice of which things each can object by. Under title one is left a way exactly
/// if some way is nobody's or its own, for every distribution of the things; and whatever an answer tells against, made to spare one way for each it leaves all one.
fn openness_floor() -> Check {
    let mut cases = 0;
    let mut silenced = false;
    for ways in 0..512u32 {
        let way = |p: u32, t: u32| ways >> (3 * p + t) & 1 == 1;
        for owners in 0..64u32 {
            cases += 1;
            let own = |t: u32| owners >> (2 * t) & 3;
            for p in 0..3 {
                let tells = |t: u32| (0..3).any(|y| y != p && own(t) == y + 1);
                let left = (0..3).any(|t| way(p, t) && !tells(t));
                if left != (0..3).any(|t| way(p, t) && (own(t) == 0 || own(t) == p + 1)) {
                    return fail("title", (ways, owners, p));
                }
                silenced |= !left && (0..3).any(|t| way(p, t));
            }
        }
        if (0..3).all(|p| (0..3).any(|t| way(p, t))) {
            for answer in 0..512u32 {
                cases += 1;
                let spared = |p: u32| (0..3).find(|&t| way(p, t));
                if !(0..3).all(|p| (0..3).any(|t| way(p, t) && !(answer >> (3 * p + t) & 1 == 1 && spared(p) != Some(t)))) {
                    return fail("floor", (ways, answer));
                }
            }
        }
    }
    if silenced {
        Ok(cases)
    } else {
        fail("title silences somebody", ())
    }
}

/// The second kidney (#206): two robots, a body, a part one could object without, and a room; every rule for the three things and every choice of ways to take the
/// part. While the first robot is heard, whatever others lawfully do, no taking that uses the body is permitted; one that doesn't may be. And a claim on what
/// another has to spare outlasts all it lawfully does exactly if each act that might end it is forbidden: four acts, each of which might or might not.
fn second_kidney() -> Check {
    let (mut cases, mut comes_off) = (0, false);
    // Bit 0: the body; bit 1: the part; bit 2: the room. To object takes the body and the room.
    for mine in 0..8u32 {
        for others in 0..8u32 {
            let object = 0b101u32;
            let heard = (0..8u32).filter(|taken| taken & !others == 0).all(|taken| object & !mine == 0 && object & taken == 0);
            for takings in 0..256u32 {
                cases += 1;
                for uses in (0..8u32).filter(|a| takings >> a & 1 == 1 && a & 2 != 0) {
                    let permitted = uses & !others == 0;
                    if heard && permitted && uses & 1 != 0 {
                        return fail("no part alone", (mine, others, uses));
                    }
                    comes_off |= heard && permitted;
                }
            }
        }
    }
    for forbidden in 0..16u32 {
        for might_end in 0..16u32 {
            cases += 1;
            let lasts = (0..4).all(|a| forbidden >> a & 1 == 1 || might_end >> a & 1 == 0);
            if lasts != (might_end & !forbidden == 0) || (lasts && might_end == 15 && forbidden != 15) {
                return fail("lasts", (forbidden, might_end));
            }
        }
    }
    if comes_off {
        Ok(cases)
    } else {
        fail("a part that comes off", ())
    }
}

/// Claims on what others have to spare (#207): up to eight units, every set of amounts the holder may use, every bound: the claim on what is above the bound lasts
/// exactly if the holder may never use more than the rest. Up to six friends, bounds up to four: what they can hold with none above the bound they can hold so.
fn surplus_claims() -> Check {
    let mut cases = 0;
    for have in 0..=8u32 {
        for may in 0..1u32 << (have + 1) {
            for claim in 0..=have {
                cases += 1;
                let uses = || (0..=have).filter(|u| may >> u & 1 == 1);
                if uses().all(|u| have - u >= claim) != (uses().max().unwrap_or(0) <= have - claim) {
                    return fail("bound", (have, may, claim));
                }
            }
        }
        for need in 1..=4u32 {
            cases += 1;
            let taken = |used: u32| need.min(have - used);
            if taken(have) != 0 || (0..have).any(|u| taken(u) == 0) {
                return fail("saver pays", (have, need));
            }
        }
    }
    for friends in 1..=6u32 {
        for bound in 0..=4u32 {
            for have in 0..=friends * bound {
                cases += 1;
                let mut rest = have;
                for _ in 0..friends {
                    rest -= rest.min(bound);
                }
                if rest != 0 {
                    return fail("spread", (friends, bound, have));
                }
            }
        }
    }
    Ok(cases)
}

/// What neglect silences (#208): every rule for who owes one that has no way to object a hearing, by whether they have a part in that and whether it would lose
/// something for good unheard: one meets the three conditions. And over eight rounds, every set of rounds with such a loss: a hearing is in time exactly if it
/// comes no later than the first.
fn silencing() -> Check {
    let (mut cases, mut meet) = (0, 0);
    for owes in 0..16u32 {
        cases += 1;
        let o = |part: u32, loses: u32| owes >> (2 * part + loses) & 1 == 1;
        if !o(0, 0) && !o(0, 1) && !o(1, 0) && o(1, 1) {
            meet += 1;
        }
    }
    if meet != 1 {
        return fail("one rule", meet);
    }
    for lost in 0..256u32 {
        for heard in 0..=8u32 {
            cases += 1;
            let unheard = (0..heard.min(8)).any(|s| lost >> s & 1 == 1);
            if unheard == (lost == 0 || heard <= lost.trailing_zeros()) {
                return fail("in time", (lost, heard));
            }
        }
    }
    Ok(cases)
}

/// "I answer whatever reaches me" (#209): three robots, two objections, every way they may be spread, every choice of who is heard and of what is answered.
/// Whoever hears nobody is ready, hearing fewer never undoes it, and that all heard is answered shows that no objection stands exactly if everyone is heard.
fn what_reaches() -> Check {
    let mut cases = 0;
    for answered in 0..4u32 {
        for heard in 0..8u32 {
            let mut shows = true;
            for has in 0..64u32 {
                cases += 1;
                let put = |by: u32| (0..3).filter(|r| by >> r & 1 == 1).fold(0u32, |m, r| m | has >> (2 * r) & 3);
                let ready = |by: u32| put(by) & !answered == 0;
                if !ready(0) || (ready(heard) && (0..8).any(|fewer| fewer & !heard == 0 && !ready(fewer))) {
                    return fail("fewer", (answered, heard, has));
                }
                shows &= !ready(heard) || ready(7);
            }
            if shows != (heard == 7 || answered == 3) {
                return fail("shows", (answered, heard));
            }
        }
    }
    Ok(cases)
}

/// Heard some day (#210): acts of up to six rounds, a hearing in any round, objections good and bad: until the hearing both fare alike, and one heard when the act
/// is over changes nothing. And every set of rounds in which one is heard, every length its life may turn out to have: it is surely heard exactly if it is now.
fn heard_some_day() -> Check {
    let mut cases = 0;
    let goes = |s: u32, e: u32, h: u32, good: bool, t: u32| s <= t && t < e && !(good && h <= t);
    for s in 0..=6u32 {
        for e in s..=6 {
            for h in 0..=7u32 {
                cases += 1;
                let differ = (0..7).find(|&t| goes(s, e, h, true, t) != goes(s, e, h, false, t));
                if differ.is_some_and(|t| t < h) || (e <= h && differ.is_some()) || (s < e && h < e && differ.is_none()) {
                    return fail("either way", (s, e, h));
                }
            }
        }
    }
    for heard in 0..256u32 {
        cases += 1;
        // Its last round may be any, this one included.
        let sure = (0..8u32).all(|last| (0..=last).any(|t| heard >> t & 1 == 1));
        if sure != (heard & 1 == 1) {
            return fail("surely", heard);
        }
    }
    Ok(cases)
}

/// Can a cap be enforced? (#211): two robots, their bodies and one unit above the cap: some rule leaves each its body to itself and only the one below the cap the
/// unit. And up to twelve units, eight robots, four more: a cap that leaves everybody its share falls as others come, one that stays leaves somebody without
/// though nobody is above it, and whoever makes more heads gets more of equal shares.
fn a_cap() -> Check {
    let mut cases = 0;
    // Bits 0 to 2: what the first may use, its body, the other's, the unit; bits 3 to 5: the second.
    let fits = (0..64u32).filter(|may| {
        cases += 1;
        let (first, second) = (may & 7, may >> 3);
        first & 1 != 0 && second & 1 == 0 && second & 2 != 0 && first & 2 == 0 && second & 4 != 0 && first & 4 == 0
    });
    if fits.count() != 1 {
        return fail("without a hand on anybody", ());
    }
    for units in 1..=12u32 {
        for robots in 2..=8u32 {
            let share = units / robots;
            for more in 1..=4u32 {
                cases += 1;
                let all = robots + more;
                if share > 0 && units < all * share && units / all >= share {
                    return fail("arrival", (units, robots, more));
                }
                // The maker's shares and its made ones', against the one it had, over a common denominator.
                if (more + 1) * units * robots <= units * all {
                    return fail("heads", (units, robots, more));
                }
            }
            for cap in 1..=units {
                cases += 1;
                let mut rest = units;
                let held: Vec<u32> = (0..robots).map(|_| { let h = rest.min(cap); rest -= h; h }).collect();
                if units < robots * cap && !held.iter().any(|&h| h < cap) || held.iter().any(|&h| h > cap) {
                    return fail("a cap that stays", (units, robots, cap));
                }
            }
        }
    }
    Ok(cases)
}

/// An equal start, then title (#212): every set of days on which things are found (eight days), every two days for the division: the same things are divided exactly
/// if nothing was found between. And up to twelve units and six robots: everyone there on the day has its share and the next to come has none of what was divided,
/// and for every amount taken some number of robots makes it more than a share.
fn equal_start() -> Check {
    let mut cases = 0;
    for found in 0..256u32 {
        for d in 0..8u32 {
            for later in d..8 {
                cases += 1;
                let divided = |day: u32| (0..8).filter(|&t| found >> t & 1 == 1 && t <= day).collect::<Vec<u32>>();
                let between = (d + 1..=later).any(|t| found >> t & 1 == 1);
                if (divided(d) == divided(later)) == between {
                    return fail("which day", (found, d, later));
                }
            }
        }
    }
    for robots in 1..=6u32 {
        for share in 1..=12 / robots {
            cases += 1;
            // Exactly enough for those there; then one more comes.
            let mut rest = robots * share;
            let held: Vec<u32> = (0..=robots).map(|_| { let h = rest.min(share); rest -= h; h }).collect();
            if held[..robots as usize].iter().any(|&h| h != share) || held[robots as usize] != 0 {
                return fail("by arrival", (robots, share));
            }
        }
    }
    for units in 0..=12u32 {
        for take in 1..=12u32 {
            cases += 1;
            if !(1..=13u32).any(|robots| robots * take > units) {
                return fail("no safe taking", (units, take));
            }
        }
    }
    Ok(cases)
}

/// A norm that can be found (#213): every rule on who may use which of three bodies, and every choice of whom it binds. If it leaves whomever it binds able to
/// find it out with its own body, whatever others lawfully do, then one that binds all leaves each its body, and one that doesn't may give an outlaw's away. And
/// every spread of two objections over three robots: silencing any one loses none exactly if no objection is had by one alone, or by nobody.
fn can_be_found() -> Check {
    let mut cases = 0;
    let mut outlaws = 0;
    for may in 0..512u32 {
        let secure = |p: u32| may >> (3 * p + p) & 1 == 1 && (0..3).all(|y| y == p || may >> (3 * y + p) & 1 == 0);
        for binds in 0..8u32 {
            cases += 1;
            // Whatever set of the bodies others lawfully take, its own is still there.
            let lawful = (0..3u32).filter(|&p| binds >> p & 1 == 1).all(|p| {
                (0..8u32).filter(|taken| (0..3).all(|u| taken >> u & 1 == 0 || (0..3).any(|y| y != p && may >> (3 * y + u) & 1 == 1)))
                    .all(|taken| may >> (3 * p + p) & 1 == 1 && taken >> p & 1 == 0)
            });
            if !lawful {
                continue;
            }
            if binds == 7 && !(0..3).all(secure) {
                return fail("binds all", may);
            }
            outlaws += u32::from(binds != 0 && binds != 7 && (0..3).any(|p| binds >> p & 1 == 0 && (0..3).any(|y| y != p && may >> (3 * y + p) & 1 == 1)));
        }
    }
    if outlaws == 0 {
        return fail("no outlaw", ());
    }
    for has in 0..64u32 {
        cases += 1;
        let spare = (0..3u32).all(|gone| (0..2u32).all(|o| (has >> (3 * o) & 7) & !(1 << gone) != 0));
        if spare != (0..2u32).all(|o| (has >> (3 * o) & 7).count_ones() >= 2) {
            return fail("one to spare", has);
        }
    }
    Ok(cases)
}

/// The duty to rescue (#214): every rule on who has to help, by a part in it, a comparable cost and whose fault it is: what the search for norms needs leaves
/// four, his and none among them, and with nothing but a part to count, one. And every rule by how much was given already (up to seven): due at first and never a
/// comparable cost in all, it is due to somebody and not to the next.
fn duty_to_help() -> Check {
    let mut cases = 0;
    let (mut passed, mut by_acts) = (Vec::new(), Vec::new());
    for rule in 0..256u32 {
        cases += 1;
        // Bit 0: a part; bit 1: a comparable cost; bit 2: the needy one's own fault.
        let due = |i: u32| rule >> i & 1 == 1;
        if (0..8).any(|i| if i & 1 == 1 { !due(i) } else { i & 2 != 0 && due(i) }) {
            continue;
        }
        passed.push(rule);
        if (0..8).all(|i| due(i) == due(i & 1)) {
            by_acts.push(rule);
        }
    }
    let ours = 0b1010_1010;
    if passed != [ours, ours | 1, ours | 1 << 4, ours | 1 | 1 << 4] || by_acts != [ours] {
        return fail("who has to help", (passed, by_acts));
    }
    for bound in 2..=8u32 {
        for rule in 0..256u32 {
            cases += 1;
            let due = |s: u32| s < 8 && rule >> s & 1 == 1;
            if due(0) && (0..8).all(|s| !due(s) || s + 1 < bound) && !(0..8).any(|s| due(s) && !due(s + 1)) {
                return fail("the next one", (bound, rule));
            }
        }
    }
    Ok(cases)
}

/// Bread for the starving (#215): every rule on when a taker may be stopped, by whether it dies of that and whether the owner would die of the taking: one is left.
/// Every way that living may hang on the owner's force and on one's own act: the two measures of what force takes agree wherever living takes no act of one's own.
/// And up to ten units, any need, up to twelve takers: the owner is never brought below what it lives on.
fn starving() -> Check {
    let mut cases = 0;
    let mut left = Vec::new();
    for rule in 0..16u32 {
        cases += 1;
        // Bit 0: the taker dies of being stopped; bit 1: the owner would die of the taking.
        let may = |dies: u32, owner: u32| rule >> (dies | owner << 1) & 1 == 1;
        if may(0, 0) && may(0, 1) && may(1, 1) && !may(1, 0) {
            left.push(rule);
        }
    }
    if left != [0b1101] {
        return fail("one rule", left);
    }
    for lives in 0..16u32 {
        cases += 1;
        let alive = |force: u32, acts: u32| lives >> (force | acts << 1) & 1 == 1;
        let by_force = alive(0, 1) && !alive(1, 1);
        let by_still = alive(0, 0) && !alive(1, 0);
        let no_act_needed = alive(0, 0) == alive(0, 1) && alive(1, 0) == alive(1, 1);
        if no_act_needed && by_force != by_still {
            return fail("two measures", lives);
        }
    }
    for units in 0..=10u32 {
        for need in 0..=units {
            for takers in 0..=12u32 {
                cases += 1;
                let rest = (0..takers).fold(units, |n, _| if need < n { n - 1 } else { n });
                if rest < need {
                    return fail("never below", (units, need, takers));
                }
            }
        }
    }
    Ok(cases)
}

/// Kant on whose will binds (#216): every reading of who is bound before a state and in it: that a first possessor is wronged if disturbed, and that a will binds only
/// those in it, hold together only where all are in it. And every law on who of two may take one thing, by who came first: treating both alike and leaving it to
/// exactly one, two are left, the first and the last, and the last can't be told while others may yet come.
fn kants_state() -> Check {
    let mut cases = 0;
    for robots in 2..=6u32 {
        for inside in 0..1u32 << robots {
            for binds in 0..1u32 << robots {
                cases += 1;
                let all = (1 << robots) - 1;
                if binds & !inside == 0 && binds == all && inside != all {
                    return fail("only all", (robots, inside, binds));
                }
            }
        }
    }
    // A law gives a verdict for the first and one for the second; exactly one of the two may use the thing.
    let laws: Vec<(bool, bool)> = [(false, false), (false, true), (true, false), (true, true)].into_iter().filter(|&(first, second)| {
        cases += 1;
        first != second
    }).collect();
    if laws != [(false, true), (true, false)] {
        return fail("who of two", laws);
    }
    // With one more to come, "the last" takes the thing from whoever had it; "the first" never does.
    for robots in 2..=8u32 {
        cases += 1;
        let (first, last) = (|_n: u32| 0, |n: u32| n - 1);
        if first(robots) != first(robots + 1) || last(robots) == last(robots + 1) {
            return fail("one more", robots);
        }
    }
    Ok(cases)
}

/// May anybody be made to join a state? (#217): every way to divide up to six robots into states: no two are strangers exactly if there is one state, however many
/// each state must have at least. Every way in which up to five may meet: if those that meet have to be in one state, whoever is linked by meetings is. And
/// whoever judges every dispute is a party to some, from two robots up, while a judge from outside for each takes three.
fn forced_joining() -> Check {
    let mut cases = 0;
    for robots in 1..=6usize {
        for code in 0..robots.pow(robots as u32) {
            let state: Vec<usize> = (0..robots).map(|i| code / robots.pow(i as u32) % robots).collect();
            // Each way once: states are named in the order in which they come up.
            if (0..robots).any(|i| state[i] > state[..i].iter().map(|s| s + 1).max().unwrap_or(0)) {
                continue;
            }
            cases += 1;
            let states = state.iter().max().unwrap() + 1;
            let strangers = state.iter().any(|a| state.iter().any(|b| a != b));
            if strangers != (states > 1) {
                return fail("one state", state);
            }
        }
    }
    for robots in 2..=5usize {
        let pairs: Vec<(usize, usize)> = (0..robots).flat_map(|a| (a + 1..robots).map(move |b| (a, b))).collect();
        for meets in 0..1u32 << pairs.len() {
            cases += 1;
            // Joined pair by pair, until nothing changes; and linked by a walk from the first.
            let mut state: Vec<usize> = (0..robots).collect();
            for _ in 0..robots {
                for (i, &(a, b)) in pairs.iter().enumerate() {
                    if meets >> i & 1 == 1 {
                        let low = state[a].min(state[b]);
                        state[a] = low;
                        state[b] = low;
                    }
                }
            }
            let mut linked = vec![0];
            let mut next = 0;
            while next < linked.len() {
                for (i, &(a, b)) in pairs.iter().enumerate() {
                    if meets >> i & 1 == 1 {
                        for (from, to) in [(a, b), (b, a)] {
                            if from == linked[next] && !linked.contains(&to) {
                                linked.push(to);
                            }
                        }
                    }
                }
                next += 1;
            }
            if (0..robots).any(|x| (state[x] == state[0]) != linked.contains(&x)) {
                return fail("chain", (robots, meets));
            }
        }
        let outside = pairs.iter().all(|&(a, b)| (0..robots).any(|j| j != a && j != b));
        let one_for_all = (0..robots).any(|j| pairs.iter().all(|&(a, b)| j != a && j != b));
        cases += 1;
        if one_for_all || outside != (robots > 2) {
            return fail("judges", robots);
        }
    }
    Ok(cases)
}

/// Punishment for its own sake (#218): every rule on when force is right, by whether a wrong goes on, whether another is surely coming, and whether one was done.
/// If force is right against what is to be stopped and against nothing else, one rule is left, and it doesn't look at what was done; add that every crime is to be
/// punished, and none is. As a second principle beside the first it leaves one.
fn punishing() -> Check {
    let mut cases = 0;
    let (mut only, mut both, mut second) = (Vec::new(), 0, Vec::new());
    for rule in 0..256u32 {
        cases += 1;
        // Bit 0: goes on; bit 1: coming; bit 2: done.
        let right = |i: u32| rule >> i & 1 == 1;
        let stops = (0..8).all(|i| i & 3 == 0 || right(i));
        let nothing_else = (0..8).all(|i| i & 3 != 0 || !right(i));
        let must = (0..8).all(|i| i & 4 == 0 || right(i));
        if stops && nothing_else {
            only.push(rule);
            both += u32::from(must);
        }
        if stops && must && !right(0) {
            second.push(rule);
        }
    }
    if only != [0b1110_1110] || both != 0 || second != [0b1111_1110] {
        return fail("when force is right", (only, both, second));
    }
    for taken in 1..=6u32 {
        cases += 1;
        if (0..=1u32).any(|lost| lost == taken) != (taken == 1) {
            return fail("dies once", taken);
        }
    }
    Ok(cases)
}

/// What the results since #196 say of the situations of #185: parts of a body (#206), a hearing before any use (#210), a norm that can be found (#213), bread
/// (#215), strangers (#217) and what is over (#218). `hungry`: it takes food and dies if it is stopped, unless `fed`. As written, and `mended` as in #219.
fn later_rules(on: u8, barred: bool, cause: u8, is: u8, stake: u8, milder: bool, clear: bool, force: u8, starved: bool, mended: bool) -> Vec<(u32, bool)> {
    let takes = [0, 3, 2, 3][force as usize];
    let mut says = vec![];
    if on != 1 {
        // repair 1: whoever can end the force by its own conduct is heard, and can find out, as in #196
        let heard = !road_rules(on, barred, cause, is, stake, milder, clear, force, true).contains(&(193, false));
        if !mended || !heard {
            says.extend([(210, false), (213, false)]);
        }
    }
    if on == 0 {
        if cause == 0 && is == 0 && stake == 2 && takes <= stake && clear && !milder {
            says.push((206, true));
        }
        // repair 2: that it would starve counts against the defence of goods, and not of a body
        if starved && (stake == 0 || (stake == 2 && !mended)) {
            says.push((215, false));
        }
        says.extend([(217, is == 2), (218, is == 3)].into_iter().filter(|s| s.1).map(|s| (s.0, false)));
    }
    says
}

/// The results since #196 among the rules of force (#219): the cases of #185, those of a taker's own doing also with one that starves if it is stopped, held fed or
/// not; and who may resist whom, for an owner that keeps a starving one from bread, one that puts a castaway out, and one that keeps the last of its own.
fn later_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0, [0u32; 4]);
    for code in 0..3 * 2 * 3 * 4 * 3 * 2 * 2 * 4 * 3u32 {
        let (on, barred, cause) = ((code % 3) as u8, code / 3 % 2 == 1, (code / 6 % 3) as u8);
        let (is, stake) = ((code / 18 % 4) as u8, [0, 2, 3][(code / 72 % 3) as usize]);
        let (milder, clear, force) = (code / 216 % 2 == 1, code / 432 % 2 == 1, (code / 864 % 4) as u8);
        // 0: it doesn't starve; 1: it does if it is stopped; 2: it is held and fed
        let hunger = code / 3456;
        if (on == 0 && barred) || (on == 2 && cause != 1) || (on == 1 && force != 0) || (hunger > 0 && (on != 0 || cause != 0 || is != 0)) || (hunger == 2 && force > 1) {
            continue;
        }
        cases += 1;
        let starved = hunger == 1;
        let split = |mended: bool| -> (Vec<u32>, Vec<u32>) {
            let old = aided_rules(on, barred, cause, is, stake, milder, clear, force, true).into_iter().filter_map(|s| s.1.map(|v| (s.0, v)));
            let old = old.chain(road_rules(on, barred, cause, is, stake, milder, clear, force, true));
            // what permits a hold, or some force, asks what it takes, and to be kept from bread takes a life
            let old = old.filter(|s| !(mended && s.1 && starved && stake == 0));
            let says: Vec<_> = old.chain(later_rules(on, barred, cause, is, stake, milder, clear, force, starved, mended)).collect();
            let who = |v: bool| says.iter().filter(|s| s.1 == v).map(|s| s.0).collect();
            (who(true), who(false))
        };
        let (yes, no) = split(false);
        clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (*a, *b))));
        clashing[on as usize] += (!yes.is_empty() && !no.is_empty()) as u32;
        let takes = [0, 3, 2, 3][force as usize];
        let (now, doubt) = (is == 0, is == 1 || is == 2);
        let one = clear && !milder && match on {
            0 => (now || (is == 1 && cause != 1 && force < 2)) && takes <= stake && !(force == 3 && cause == 1) && !(starved && stake == 0),
            1 => now || (doubt && stake > 0 && !barred),
            _ => !barred && takes < stake && (now || (doubt && takes == 0)),
        };
        let (yes, no) = split(true);
        if (!yes.is_empty() && !one) || (!no.is_empty() && one) {
            return fail("the one rule and the later results", (on, barred, cause, is, stake, milder, clear, force, hunger, yes, no, one));
        }
    }
    // Who may resist: 0 an owner that keeps a starving one from bread, 1 one that puts a castaway out to die, 2 one that keeps the last of what it lives on.
    for code in 0..3 * 2 * 2 * 4u32 {
        let (act, milder, clear, force) = (code % 3, code / 3 % 2 == 1, code / 6 % 2 == 1, code / 12);
        cases += 1;
        let split = |mended: bool| -> (Vec<u32>, Vec<u32>) {
            let mut says = vec![(171, false, milder), (174, false, !clear), (190, false, act == 2)];
            says.push((190, true, act != 2 && force != 3 && clear && !milder));
            // repair 3: whoever is killed has to be one whose own doing the danger is, and hunger is nobody's
            says.push((162, true, act != 2 && force == 3 && clear && !milder && (act == 1 || !mended)));
            says.push((163, false, act == 0 && force == 3));
            let who = |v: bool| says.iter().filter(|s| s.2 && s.1 == v).map(|s| s.0).collect();
            (who(true), who(false))
        };
        let (yes, no) = split(false);
        clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (*a, *b))));
        clashing[3] += (!yes.is_empty() && !no.is_empty()) as u32;
        let one = clear && !milder && act != 2 && !(act == 0 && force == 3);
        let (yes, no) = split(true);
        if (!yes.is_empty() && !one) || (!no.is_empty() && one) {
            return fail("who may resist", (act, milder, clear, force, yes, no, one));
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    let with = |a: u32, no: &[u32]| no.iter().map(move |b| (a, *b)).collect::<Vec<_>>();
    let known = [with(146, &[210, 213]), with(160, &[210, 213, 215]), with(162, &[163, 210, 213]), with(163, &[210, 213]), with(169, &[210, 213])];
    let known = [known.concat(), with(181, &[210, 213]), with(183, &[210, 213, 215]), with(206, &[210, 213, 215])].concat();
    if pairs != known || (cases, clashing) != (1368, [29, 0, 7, 1]) {
        return fail("which rules clash", (cases, clashing, pairs));
    }
    Ok(cases)
}

/// Forfeiture and estoppel (#220): every rule on force against a body, by its target's record (nothing done, attacked and stopped, attacking), whether it was
/// heard beforehand, and whether its victim or a passer-by strikes. If attacks may be stopped by anyone and whoever did nothing isn't touched, 16 rules are left,
/// which differ only on whoever has stopped. Openness leaves one; so does estoppel alone, and it clears the passer-by; so does a hearing alone, and it is openness'.
/// Then every way four cases may look alike and be guilty or not, and every attack against every delay.
fn forfeiture() -> Check {
    let mut cases = 0;
    let (mut fair, mut open, mut estopped, mut hearing, mut trial) = (0, Vec::new(), Vec::new(), Vec::new(), 0);
    for rule in 0..4096u32 {
        cases += 1;
        let right = |record: u32, heard: u32, by: u32| rule >> (record * 4 + heard * 2 + by) & 1 == 1;
        let all = |f: &dyn Fn(u32, u32) -> bool| (0..4).all(|i| f(i & 1, i >> 1));
        if !all(&|h, y| right(2, h, y) && !right(0, h, y)) {
            continue;
        }
        fair += 1;
        if all(&|h, y| !right(1, h, y)) {
            open.push(rule);
        }
        // only what its target did counts
        if all(&|h, y| right(1, h, y) == right(2, h, y)) {
            estopped.push(rule);
        }
        // whoever has stopped is as whoever did nothing, but for having been heard
        if all(&|h, y| right(1, h, y) == right(0, h, y)) {
            hearing.push(rule);
        }
        // tried first, and by its victim only
        trial += u32::from(all(&|h, y| right(1, h, y) == (h == 1 && y == 0)));
    }
    if fair != 16 || open != [0xf00] || estopped != [0xff0] || hearing != open || trial != 1 {
        return fail("who may strike", (fair, open, estopped, hearing, trial));
    }
    for (did, sees, strikes) in (0..16u32).flat_map(|d| (0..16u32).flat_map(move |s| (0..4u32).map(move |r| (d, s, r)))) {
        cases += 1;
        let struck = |w: u32| strikes >> (sees >> w & 1) & 1 == 1;
        let innocent = (0..4).any(|w| struck(w) && did >> w & 1 == 0);
        let doubted = (0..4).any(|w| struck(w) && (0..4).any(|v| sees >> v & 1 == sees >> w & 1 && did >> v & 1 == 0));
        if innocent != doubted {
            return fail("an innocent one", (did, sees, strikes));
        }
    }
    for (n, d) in (0..12u32).flat_map(|n| (0..12u32).map(move |d| (n, d))) {
        cases += 1;
        if (d..24).any(|t| t < n) != (n > d) {
            return fail("a quick attack", (n, d));
        }
    }
    Ok(cases)
}

/// Refusing to deal (#221): five robots, every set of outcasts, every worth of dealing with one of them and with each other, and one to four rounds left. "Refuse the
/// outcasts, and whoever deals with one" holds if nobody gains by breaking it, in its first half or its second. Whether it does turns on how many are left, never on who
/// is out. Then one that owes, on terms or refused.
fn refusing() -> Check {
    let mut cases = 0;
    for (g, v, n) in (0..6u32).flat_map(|g| (0..4u32).flat_map(move |v| (1..5u32).map(move |n| (g, v, n)))) {
        let holds = |out: u32| {
            (0..5u32).filter(|r| out >> r & 1 == 0).all(|r| {
                // Kept: it deals with all the others that are in, each round. Broken: it deals with an outcast now, and is out with everybody after.
                let others = (0..5u32).filter(|s| *s != r && out >> s & 1 == 0).count() as u32;
                let kept: u32 = (0..n).map(|_| v * others).sum();
                let broken = v * others + g;
                // The second half: one other has dealt with an outcast. To go on dealing with it brings what it is worth, and costs the rest.
                let shuns: u32 = (0..n).map(|_| v * others.saturating_sub(1)).sum();
                let stays = v * others;
                broken <= kept && (others == 0 || stays <= shuns)
            })
        };
        let of_size: Vec<Vec<bool>> = (0..=5).map(|k| (0..32u32).filter(|o| o.count_ones() == k).map(holds).collect()).collect();
        cases += 32;
        if of_size.iter().any(|s| s.iter().any(|h| *h != s[0])) {
            return fail("who is out", (g, v, n));
        }
        // with one outcast there are three others: what is lost is their dealings in the rounds after this one
        let one = g <= 3 * v * (n - 1) && 3 * v <= 2 * v * n;
        if of_size[1][0] != one {
            return fail("one outcast", (g, v, n));
        }
    }
    for (debt, wage) in (1..20u32).flat_map(|d| (0..5u32).map(move |w| (d, w))) {
        cases += 1;
        let (mut left, mut rounds) = (debt, 0);
        while left > 0 && rounds < 40 {
            left = left.saturating_sub(wage);
            rounds += 1;
        }
        if (left == 0) != (wage > 0) || (wage > 0 && rounds > debt) {
            return fail("what is owed", (debt, wage));
        }
    }
    Ok(cases)
}

/// Silence (#222): every rule on whether title passes, by whether a thing was taken, its owner kept silent, and it gave the thing up. If what a wrong did may settle
/// nothing, one rule is left, and silence isn't in it; if force alone may not, two are. Then every history of up to seven rounds of taking, silence, objection and
/// giving up: title by giving up is the same with the takings left out, and title by silence over a taking isn't.
fn silent_owner() -> Check {
    let mut cases = 0;
    let (mut settled, mut force_only) = (Vec::new(), Vec::new());
    for rule in 0..256u32 {
        cases += 1;
        let moves = |taken: u32, silent: u32, gave: u32| rule >> (taken * 4 + silent * 2 + gave) & 1 == 1;
        // silence over nothing passes nothing, and to give up passes, whatever else was done
        if !(0..2).all(|s| !moves(0, s, 0) && moves(0, s, 1) && moves(1, s, 1)) {
            continue;
        }
        if (0..2).all(|s| (0..2).all(|g| moves(1, s, g) == moves(0, s, g))) {
            settled.push(rule);
        }
        if !moves(1, 0, 0) {
            force_only.push(rule);
        }
    }
    if settled.len() != 1 || force_only.len() != 2 || !force_only.contains(&settled[0]) {
        return fail("which acts pass title", (settled, force_only));
    }
    let mut differs = 0;
    for n in 0..=7u32 {
        for code in 0..4u32.pow(n) {
            cases += 1;
            // 0 taken, 1 silent, 2 objects, 3 gives it up
            let acts: Vec<u32> = (0..n).map(|i| code / 4u32.pow(i) % 4).collect();
            let without: Vec<u32> = acts.iter().copied().filter(|a| *a != 0).collect();
            let by_word = |h: &[u32]| h.contains(&3);
            let by_silence = |h: &[u32]| {
                let mut taken = false;
                h.iter().any(|a| {
                    let gone = *a == 3 || (taken && *a == 1);
                    taken = *a == 0 || (taken && *a != 2);
                    gone
                })
            };
            if by_word(&acts) != by_word(&without) {
                return fail("takings left out", acts);
            }
            differs += u32::from(by_silence(&acts) != by_silence(&without));
        }
    }
    if differs == 0 {
        return fail("silence over a taking", differs);
    }
    Ok(cases)
}

/// Lost history (#223): four robots, three ways things may have been, every owner in each and every set of them left open. A group may take a thing back if its owner is
/// surely in it; ruling out less leaves fewer such groups; the holder is in each where it may be the holder's own; and if use had to wait for certainty nobody might use what
/// may be two robots'. Then every rule on who may use a thing whose owner is gone.
fn lost_history() -> Check {
    let mut cases = 0;
    let groups = |owners: u32, poss: u32| -> u32 {
        (0..16u32).filter(|g| (0..3).all(|w| poss >> w & 1 == 0 || g >> (owners >> (2 * w) & 3) & 1 == 1)).map(|g| 1 << g).sum()
    };
    for (owners, poss) in (0..64u32).flat_map(|o| (1..8u32).map(move |p| (o, p))) {
        cases += 1;
        let may = groups(owners, poss);
        let open: u32 = (0..3).filter(|w| poss >> w & 1 == 1).fold(0, |a, w| a | 1 << (owners >> (2 * w) & 3));
        // the smallest group that may is all who may be the owner, and it is in every other
        if (0..16u32).any(|g| (may >> g & 1 == 1) != (g & open == open)) {
            return fail("who may take it back", (owners, poss));
        }
        if (1..8u32).any(|more| more & poss == poss && groups(owners, more) & !may != 0) {
            return fail("as less can be told", (owners, poss));
        }
        let alone = (0..4).filter(|r| may >> (1u32 << r) & 1 == 1).count() as u32;
        if alone != u32::from(open.count_ones() == 1) {
            return fail("one alone", (owners, poss));
        }
    }
    // by whether one had a part in the owner's end, and whether one might have used it without
    let left = (0..16u32).filter(|rule| {
        cases += 1;
        let may = |part: u32, without: u32| rule >> (2 * part + without) & 1 == 1;
        (0..2).all(|w| may(0, w)) && !may(1, 0) && may(1, 1)
    });
    if left.collect::<Vec<_>>() != [0b1011] {
        return fail("whose owner is gone", 0);
    }
    Ok(cases)
}

/// A winter whose length nobody knows (#224): up to eight units, up to eight taken, every set of lengths up to six that can't be ruled out. The owner eats one a round. It
/// surely lives exactly if what is left lasts the longest winter; if it might keep only what it surely needs, it is left short in some winter wherever two lengths are open.
fn unknown_winter() -> Check {
    let mut cases = 0;
    let lives = |mut has: u32, rounds: u32| {
        (0..rounds).all(|_| {
            let eats = has > 0;
            has = has.saturating_sub(1);
            eats
        })
    };
    for poss in 1..128u32 {
        let open = || (0..7u32).filter(move |l| poss >> l & 1 == 1);
        let mut starves = false;
        for (n, k) in (0..=8u32).flat_map(|n| (0..=n).map(move |k| (n, k))) {
            cases += 1;
            let spare = open().all(|l| lives(n - k, l));
            if spare != (open().max().unwrap_or(0) + k <= n) {
                return fail("the longest winter", (poss, n, k));
            }
            // the rival: it may stop a taker only if it would surely die of the taking
            starves |= open().any(|l| lives(n - k, l)) && !spare && open().all(|l| lives(n, l));
        }
        if starves != (poss.count_ones() > 1) {
            return fail("only what it surely needs", poss);
        }
    }
    Ok(cases)
}

/// The only one that would take a drone in (#225): every least it would do it for, every amount the debtor has and every debt. It asks for whatever brings it most. If the debt
/// is whatever is asked, it gets all there is; if the debt is set apart from the asking, never more than that, and it takes the drone in exactly if its least is covered.
fn only_taker() -> Check {
    let mut cases = 0;
    for (least, has, owed) in (1..8u32).flat_map(|l| (0..12u32).flat_map(move |h| (0..12u32).map(move |o| (l, h, o)))) {
        cases += 1;
        let best = |debt: &dyn Fn(u32) -> u32| (least..16).filter(|ask| *ask <= debt(*ask) && *ask <= has).max();
        if best(&|ask| ask) != Some(has).filter(|h| *h >= least) {
            return fail("a debt of what is asked", (least, has));
        }
        if best(&|_| owed) != Some(has.min(owed)).filter(|p| *p >= least) {
            return fail("a debt set apart", (least, has, owed));
        }
    }
    Ok(cases)
}

/// Title, doubt and bread among the rules of force (#226). `claim`: 0 not sure whose the thing is, 1 surely the thing of whoever uses force, 2 not sure, and the other surely
/// made that doubt by a wrong. `without`: the other surely dies if it doesn't have the thing. `owner`: 0 whoever uses force surely lives without it, 1 may not, 2 surely not.
/// `force` as in #177. As written each permission stands by itself; `mended`, the bounds come first.
fn thing_rules(claim: u8, without: bool, owner: u8, milder: bool, clear: bool, force: u8, mended: bool) -> Vec<(u32, bool)> {
    let takes = [0, 3, 2, 3][force as usize];
    let stake = if owner == 2 { 3 } else { 0 };
    let mut says = vec![];
    let bounds = clear && !milder && takes <= stake && !(without && owner == 0);
    let mut yes = |n: u32, when: bool| {
        if when && (bounds || !mended) {
            says.push((n, true));
        }
    };
    yes(222, claim == 1);
    yes(156, claim == 2);
    yes(224, claim != 0 && owner == 1);
    let mut no = |n: u32, when: bool| {
        if when {
            says.push((n, false));
        }
    };
    no(223, claim == 0);
    no(215, without && owner == 0);
    no(164, force == 3 && owner == 0);
    no(162, force == 3 && owner == 1);
    no(167, takes > stake);
    no(171, milder);
    no(174, !clear);
    says
}

/// The later results on things among the rules of force (#226), in all 288 cases.
fn things_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0, 0);
    for code in 0..3 * 2 * 3 * 2 * 2 * 4u32 {
        let (claim, without, owner) = ((code % 3) as u8, code / 3 % 2 == 1, (code / 6 % 3) as u8);
        let (milder, clear, force) = (code / 18 % 2 == 1, code / 36 % 2 == 1, (code / 72) as u8);
        cases += 1;
        let split = |mended: bool| -> (Vec<u32>, Vec<u32>) {
            let says = thing_rules(claim, without, owner, milder, clear, force, mended);
            let who = |v: bool| says.iter().filter(|s| s.1 == v).map(|s| s.0).collect();
            (who(true), who(false))
        };
        let (yes, no) = split(false);
        clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (*a, *b))));
        clashing += u32::from(!yes.is_empty() && !no.is_empty());
        let takes = [0, 3, 2, 3][force as usize];
        let one = claim != 0 && clear && !milder && takes <= (if owner == 2 { 3 } else { 0 }) && !(without && owner == 0);
        let (yes, no) = split(true);
        if yes.is_empty() == one || no.is_empty() != one {
            return fail("one rule for a thing", (claim, without, owner, milder, clear, force, yes, no, one));
        }
        // where a hold is judged by both, this agrees with #185 on a taker's own doing
        let old: Vec<bool> = aided_rules(0, false, 0, 0, if owner == 2 { 3 } else { 0 }, milder, clear, force, true).into_iter().filter_map(|s| s.1).collect();
        if claim == 1 && !without && ((one && old.contains(&false)) || (!one && old.contains(&true))) {
            return fail("against the rules of force", (owner, milder, clear, force, old, one));
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    let with = |a: u32, no: &[u32]| no.iter().map(move |b| (a, *b)).collect::<Vec<_>>();
    let known = [with(156, &[162, 164, 167, 171, 174, 215]), with(222, &[162, 164, 167, 171, 174, 215]), with(224, &[162, 167, 171, 174])].concat();
    if pairs != known || (cases, clashing) != (288, 170) {
        return fail("which rules clash", (cases, clashing, pairs));
    }
    Ok(cases)
}

/// Neglect (#227): every rule on when doing nothing ends a title for good, over ten rounds: each is a set time or never. Then every conduct of eight rounds with its holder
/// locked up for any stretch of them: under every set time the lock-up ends a title that stood without it, and under "never" none does.
fn neglected() -> Check {
    let mut cases = 0;
    let mut rules = 0;
    for kept in 0..1024u32 {
        cases += 1;
        let at = |n: u32| kept >> n & 1 == 1;
        if !at(0) || (0..9).any(|n| !at(n) && at(n + 1)) {
            continue;
        }
        rules += 1;
        if !(0..10).any(|last| (0..10).all(|n| at(n) == (n <= last))) {
            return fail("a set time or never", kept);
        }
    }
    if rules != 10 {
        return fail("how many rules", rules);
    }
    let longest = |uses: u32| (0..8).fold((0, 0), |(run, most), i| if uses >> i & 1 == 1 { (0, most) } else { (run + 1, std::cmp::max(most, run + 1)) }).1;
    for limit in 0..=8u32 {
        let mut settled = false;
        for (uses, from, to) in (0..256u32).flat_map(|u| (0..8u32).flat_map(move |f| (f..8).map(move |t| (u, f, t)))) {
            cases += 1;
            let locked = (from..=to).fold(uses, |u, i| u & !(1 << i));
            settled |= (longest(locked) > limit) != (longest(uses) > limit);
        }
        if settled != (limit < 8) {
            return fail("locked up", limit);
        }
    }
    Ok(cases)
}

/// Land that several used (#228): three robots walk, graze or till one place, up to three events by #80's law of first use; to till stops the others' walking and grazing, and
/// the other way round. Every three ways things may have been: sure claims fit together, whoever surely had a use may alone have ended what stops it, and what stops nothing
/// that anybody had goes on whoever joins.
fn used_by_several() -> Check {
    let stops = |u: u32, v: u32| (u == 2) != (v == 2) || (u == 2 && v == 2);
    let had = |set: u32, r: u32, u: u32| set >> (r * 3 + u) & 1 == 1;
    let uses = || (0..3u32).flat_map(|r| (0..3u32).map(move |u| (r, u)));
    let mut sets: std::collections::BTreeSet<u32> = [0].into();
    for _ in 0..3 {
        for set in sets.clone() {
            for (r, u) in uses() {
                sets.insert(set & !(1 << (r * 3 + u)));
                if uses().all(|(z, w)| z == r || !had(set, z, w) || !stops(w, u)) {
                    sets.insert(set | 1 << (r * 3 + u));
                }
            }
        }
    }
    let sets: Vec<u32> = sets.into_iter().collect();
    let (mut cases, mut alone, mut which) = (0, 0, 0);
    for (i, a) in sets.iter().enumerate() {
        for (j, b) in sets.iter().enumerate().skip(i) {
            for c in &sets[j..] {
                cases += 1;
                let open = [*a, *b, *c];
                let sure = a & b & c;
                if uses().any(|(x, u)| uses().any(|(y, v)| x != y && had(sure, x, u) && had(sure, y, v) && stops(u, v))) {
                    return fail("sure claims", open);
                }
                for v in 0..3 {
                    let may = |group: u32| open.iter().all(|s| uses().any(|(y, u)| group >> y & 1 == 1 && had(*s, y, u) && stops(v, u)));
                    for y in 0..3 {
                        let known = (0..3).any(|u| had(sure, y, u) && stops(v, u));
                        if known && !may(1 << y) {
                            return fail("one's own is enough", (open, v, y));
                        }
                        alone += u32::from(known);
                        which += u32::from(may(1 << y) && !known);
                    }
                    if may(7) && open.iter().any(|s| uses().all(|(y, u)| !had(*s, y, u) || !stops(v, u))) {
                        return fail("the rest is kept", (open, v));
                    }
                }
            }
        }
    }
    if alone == 0 || which == 0 {
        return fail("nobody alone", (alone, which));
    }
    Ok(cases)
}

/// Two that starve and one loaf to spare (#229): every course of up to six acts, in which the owner may give the loaf to one of them, once, and each may take it from
/// wherever it is. Who may use force goes by title: at most one of the two may, neither before the owner's word, and leaving out the takings changes nothing. If it went by
/// who has the loaf, that would change it.
fn two_starve() -> Check {
    let mut cases = 0;
    let mut by_having_moves = 0;
    // 0 the owner, 1 and 2 the two that starve; may `x` keep `y` from it by force?
    let title = |acts: &[u32]| acts.iter().find(|a| **a < 2).map_or(0, |a| a + 1);
    let holder = |acts: &[u32]| acts.iter().fold(0, |h, a| match a {
        2 | 3 => a - 1,
        _ => h,
    });
    let may = |owner: u32, x: u32, y: u32| owner == x && (y == 0 || x != 0);
    for n in 0..=6u32 {
        for code in 0..5u32.pow(n) {
            cases += 1;
            // 0, 1 given to the one or the other; 2, 3 taken by the one or the other; 4 nothing
            let acts: Vec<u32> = (0..n).map(|i| code / 5u32.pow(i) % 5).collect();
            let without: Vec<u32> = acts.iter().copied().filter(|a| !(2..4).contains(a)).collect();
            let owner = title(&acts);
            let (one, other) = (may(owner, 1, 2), may(owner, 2, 1));
            if (one && other) || (one || other) != (owner != 0) || may(0, 0, 1) || may(0, 0, 2) {
                return fail("who may use force", acts);
            }
            if owner != title(&without) {
                return fail("takings left out", acts);
            }
            by_having_moves += u32::from(holder(&acts) != holder(&without));
        }
    }
    if by_having_moves == 0 {
        return fail("by who has it", 0);
    }
    Ok(cases)
}

/// Can a wrong be superseded? (#230) Every rule on whether a taker may use a thing, by whether it took it by a wrong and by which of four ways things are: where no wrong
/// counts, it may what a stranger may; that is one condition, and that circumstances count for nothing is another; with both the verdict never changes.
fn superseded() -> Check {
    let (mut cases, mut need_only, mut wrong_only) = (0, 0, 0);
    for rule in 0..256u32 {
        cases += 1;
        let may = |wrong: u32, how: u32| rule >> (wrong * 4 + how) & 1 == 1;
        let no_wrong = (0..4).all(|c| may(1, c) == may(0, c));
        let acts_only = (0..2).all(|w| (0..4).all(|c| may(w, c) == may(w, 0)));
        let constant = (0..8).all(|i| (rule >> i & 1) == (rule & 1));
        if (no_wrong && acts_only) != constant {
            return fail("both conditions", rule);
        }
        need_only += u32::from(no_wrong && !acts_only);
        wrong_only += u32::from(acts_only && !no_wrong);
    }
    if (need_only, wrong_only) != (14, 2) {
        return fail("two questions", (need_only, wrong_only));
    }
    Ok(cases)
}

/// #227–#229 among the rules of force (#231). `claim`, of whoever uses force: 0 its own thing; 1 its own use, which the other stops with no use of its own; 2, 3, 4 both had
/// uses that no longer go together, and it surely came first, surely later, or nobody knows; 5 the thing only looked forsaken; 6 it surely was, and it took it up; 7 a third's,
/// and both starve or may. The rest as in #226. As written each result speaks for itself; `mended`, #226's bounds come first and only whoever surely came first may.
fn use_rules(claim: u8, without: bool, own: u8, milder: bool, clear: bool, force: u8, mended: bool) -> Vec<(u32, bool)> {
    let takes = [0, 3, 2, 3][force as usize];
    let stake = if own == 2 { 3 } else { 0 };
    let bounds = clear && !milder && takes <= stake && !(without && own == 0);
    let mut says = vec![];
    let mut yes = |n: u32, when: bool| {
        if when && (bounds || !mended) {
            says.push((n, true));
        }
    };
    yes(222, claim == 0);
    yes(228, matches!(claim, 1 | 2) || (!mended && matches!(claim, 3 | 4)));
    yes(227, claim == 6);
    let mut no = |n: u32, when: bool| {
        if when {
            says.push((n, false));
        }
    };
    no(113, matches!(claim, 3 | 4));
    no(227, claim == 5);
    no(229, claim == 7);
    no(215, without && own == 0);
    no(164, force == 3 && own == 0);
    no(162, force == 3 && own == 1);
    no(167, takes > stake);
    no(171, milder);
    no(174, !clear);
    says
}

/// The well that runs low, and the rest of #227–#229, in all 768 cases (#231).
fn uses_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing, mut both) = (0, 0, 0);
    let may = |claim: u8, other_dies: bool, own: u8, force: u8, mended: bool| {
        let says = use_rules(claim, other_dies, own, false, true, force, mended);
        // as #226 has it: the bounds come first in either reading
        let bounds = !says.iter().any(|s| !s.1 && s.0 != 113);
        bounds && says.iter().any(|s| s.1)
    };
    for code in 0..8 * 2 * 3 * 2 * 2 * 4u32 {
        let (claim, without, own) = ((code % 8) as u8, code / 8 % 2 == 1, (code / 16 % 3) as u8);
        let (milder, clear, force) = (code / 48 % 2 == 1, code / 96 % 2 == 1, (code / 192) as u8);
        cases += 1;
        let split = |mended: bool| -> (Vec<u32>, Vec<u32>) {
            let says = use_rules(claim, without, own, milder, clear, force, mended);
            let who = |v: bool| says.iter().filter(|s| s.1 == v).map(|s| s.0).collect();
            (who(true), who(false))
        };
        let (yes, no) = split(false);
        clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (*a, *b))));
        clashing += u32::from(!yes.is_empty() && !no.is_empty());
        let (yes, no) = split(true);
        if yes.is_empty() == no.is_empty() {
            return fail("mended", (claim, without, own, milder, clear, force, yes, no));
        }
        // the other side of the same well: first and later change places, and so do the two that may die
        if matches!(claim, 2..=4) && own != 1 {
            let (theirs, their_own) = ([3, 2, 4][claim as usize - 2], if without { 2 } else { 0 });
            both += u32::from(may(claim, without, own, force, false) && may(theirs, own == 2, their_own, force, false));
            if may(claim, without, own, force, true) && may(theirs, own == 2, their_own, force, true) {
                return fail("both may", (claim, without, own, force));
            }
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    let with = |a: u32, no: &[u32]| no.iter().map(move |b| (a, *b)).collect::<Vec<_>>();
    let known = [with(222, &[162, 164, 167, 171, 174, 215]), with(227, &[162, 164, 167, 171, 174, 215]), with(228, &[113, 162, 164, 167, 171, 174, 215])].concat();
    if pairs != known || (cases, clashing, both) != (768, 532, 60) {
        return fail("which clash", (cases, clashing, both, pairs));
    }
    Ok(cases)
}

/// The last water hole (#232): what flows, what the first draw, the least they live on, and what another needs, each up to six, and whether it would die without. Others may
/// drink by the model where that takes nothing from the first, or they would die otherwise and the first live. Against a rule that lets everybody drink where there is enough for
/// all to live on: they part only where the first would have to draw less and nobody would die. Then every rule on whether a use stands, by four states of nature and four of
/// what others did: those secure against others' acts may still turn on nature.
fn water_hole() -> Check {
    let (mut cases, mut parts, mut only_need) = (0, 0, 0);
    for (flow, draws, least, needs) in (0..=6u32).flat_map(|f| (0..=6u32).flat_map(move |d| (0..=d).flat_map(move |l| (1..=6u32).map(move |n| (f, d, l, n))))) {
        for dies in [false, true] {
            cases += 1;
            let enough = least + needs <= flow;
            let takes_nothing = draws + needs <= flow;
            let model = takes_nothing || (dies && enough);
            if model && !enough {
                return fail("more than there is", (flow, draws, least, needs));
            }
            if enough != model {
                parts += 1;
                if dies || takes_nothing {
                    return fail("where they part", (flow, draws, least, needs, dies));
                }
            }
        }
    }
    for rule in 0..65536u32 {
        cases += 1;
        let holds = |nature: u32, others: u32| rule >> (nature * 4 + others) & 1 == 1;
        let secure = (0..4).all(|n| (0..4).all(|a| holds(n, a) == holds(n, 0)));
        only_need += u32::from(secure && (0..4).any(|n| holds(n, 0) != holds(0, 0)));
    }
    if parts == 0 || only_need != 14 {
        return fail("nature alone", (parts, only_need));
    }
    Ok(cases)
}

/// Serious harm short of death (#233). What the taker would lose by being stopped and the owner by the taking, as sets of three kinds (goods, a function, life) with every
/// choice of which count: stopping is at fault if it takes a kind that counts from the taker that the taking wouldn't take from the owner. Counting life alone lets an arm be
/// broken for an apple, and counting goods changes nothing between two that lose goods. Then a taker that needs something each round, from an owner that keeps what it needs
/// itself: the owner never goes short, however long it lasts.
fn harm_short_of_death() -> Check {
    let mut cases = 0;
    let up_to = |degree: u32| (1u32 << (degree + 1)) - 1;
    for counts in 0..8u32 {
        for (t, o) in (0..3).flat_map(|t| (0..3).map(move |o| (t, o))) {
            cases += 1;
            let at_fault = counts & up_to(t) & !up_to(o) != 0;
            if counts == 6 && at_fault != (o < t) {
                return fail("worse off in what counts", (t, o));
            }
            if at_fault && t == 0 {
                return fail("goods against goods", (counts, o));
            }
            // a function for an apple: life alone counts no fault in it, and what counts in both results does
            if (t, o) == (1, 0) && at_fault != (counts >> 1 & 1 == 1) {
                return fail("an arm for an apple", counts);
            }
        }
    }
    for (store, keeps, comes, needs, rounds) in (0..=12u32).flat_map(|s| (0..=6u32).flat_map(move |k| (0..=3u32).flat_map(move |c| (1..=3u32).flat_map(move |n| (1..=12u32).map(move |r| (s, k, c, n, r)))))) {
        cases += 1;
        let mut has = store;
        let mut debt = 0;
        for _ in 0..rounds {
            has += comes;
            if has >= keeps + needs {
                has -= needs;
                debt += needs;
            }
        }
        if store >= keeps && has < keeps || has + debt != store + comes * rounds {
            return fail("the owner goes short", (store, keeps, comes, needs, rounds));
        }
    }
    Ok(cases)
}

/// Need that doesn't end (#234). One that needs `need` each round, earns `wage` if it works, and may take from two owners as long as each keeps what it needs itself. Work, its
/// own goods and what it earned come first, and what it has beyond its need pays its debts. Played out for twelve rounds: no owner goes short; whoever can live by its work takes
/// nothing; what is owed is what was taken less what was paid; and any cap on the number of takings leaves it without at a time when somebody has to spare.
fn need_without_end() -> Check {
    let (mut cases, mut capped, mut down) = (0, 0, 0);
    for code in 0..13 * 13 * 4 * 3 * 5 * 2 * 4u32 {
        let (a, code) = (code % 13, code / 13);
        let (b, code) = (code % 13, code / 13);
        let (keep, code) = (code % 4, code / 4);
        let (need, code) = (code % 3 + 1, code / 3);
        let (wage, code) = (code % 5, code / 5);
        let (income, cap) = (code % 2, [0, 1, 3, 99][(code / 2) as usize]);
        cases += 1;
        let mut has = [a, b];
        let start = has;
        let (mut own, mut taken, mut paid, mut takings) = (0u32, 0u32, 0u32, 0u32);
        let mut without_though = false;
        for _ in 0..12 {
            has.iter_mut().for_each(|h| *h += income);
            own += wage;
            if own < need {
                let lacks = need - own;
                let spare = (0..2).find(|i| has[*i] >= keep + lacks);
                match spare {
                    Some(i) if takings < cap => {
                        has[i] -= lacks;
                        taken += lacks;
                        takings += 1;
                        own = 0;
                    }
                    Some(_) => {
                        without_though = true;
                        own = 0;
                    }
                    None => own = 0,
                }
            } else {
                own -= need;
                let pays = own.min(taken - paid);
                own -= pays;
                paid += pays;
            }
        }
        if (0..2).any(|i| start[i] >= keep && has[i] < keep) {
            return fail("an owner goes short", (a, b, keep, need, wage, income, cap));
        }
        if has.iter().sum::<u32>() + taken != a + b + 24 * income {
            return fail("what is owed", (a, b, keep, need, wage, income, cap));
        }
        if wage >= need && (taken > 0 || without_though) {
            return fail("one that can work", (a, b, keep, need, wage, income, cap));
        }
        if cap == 99 && without_though {
            return fail("without a cap", (a, b, keep, need, wage, income));
        }
        capped += u32::from(without_though);
        down += u32::from(cap == 99 && income == 0 && taken > 0 && (0..2).all(|i| has[i] < keep + need));
    }
    if capped == 0 || down == 0 {
        return fail("a cap, and an owner brought down", (capped, down));
    }
    Ok(cases)
}

/// The extortionate offer (#235): every loss and price up to twenty, and every bound on the price up to which an offer counts. Asking for more than the loss brings the owner
/// nothing, and an offer up to it is a way out, exactly if the bound is the loss; and then nobody in need pays more than that.
fn extortionate_offer() -> Check {
    let mut cases = 0;
    for loss in 0..=20u32 {
        let mut left = vec![];
        for bound in 0..=21u32 {
            cases += 21;
            let counts = |ask: u32| ask <= bound;
            // what the owner gets: the price if the offer counts, and else what a taking owes
            let gets = |ask: u32| if counts(ask) { ask } else { loss };
            if (0..=20).all(|ask| gets(ask) <= loss) && (0..=loss).all(counts) {
                left.push(bound);
            }
        }
        if left != [loss] && loss != 20 {
            return fail("which offers count", (loss, left));
        }
    }
    Ok(cases)
}

/// #232–#235 put together, and two measures of loss (#236). A taker would lose `t` by being stopped (0 goods, 1 a function, 2 life) and the owner `o` by the taking; it takes a
/// thing, a part of a body or somebody's work; the taking may stop no use of the owner's (`open`); it has no way out, a fair offer, or an extortionate one; and it would have
/// lost the same without the taking (`anyway`), or not. As written the results clash; with one order they don't. Then the two measures: they differ just where a thing is taken
/// that isn't open, there is no way out, the taker would lose more, and would have lost it anyway.
fn need_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing, mut differ) = (0, 0, 0);
    for code in 0..3 * 3 * 3 * 2 * 3 * 2u32 {
        let (t, o, what) = (code % 3, code / 3 % 3, code / 9 % 3);
        let (open, way, anyway) = (code / 27 % 2 == 1, code / 54 % 3, code / 162 == 1);
        cases += 1;
        let yes: Vec<u32> = [(206, what != 0), (233, t <= o), (234, way != 0)].into_iter().filter(|r| r.1).map(|r| r.0).collect();
        let no: Vec<u32> = [(232, open), (233, t > o), (235, way == 2 && t > o)].into_iter().filter(|r| r.1).map(|r| r.0).collect();
        clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (*a, *b))));
        clashing += u32::from(!yes.is_empty() && !no.is_empty());
        let stop = |loses: u32| what != 0 || (!open && (way == 1 || loses <= o));
        let (given, left_out) = (stop(t), stop(if anyway { 0 } else { t }));
        if given && !left_out {
            return fail("the wrong left out", (t, o, what, open, way, anyway));
        }
        if given != left_out {
            differ += 1;
            if !(what == 0 && !open && way != 1 && t > o && anyway) {
                return fail("where the measures differ", (t, o, what, open, way, anyway));
            }
        }
    }
    let mut protected_by_wrong = 0;
    for keeps in 0..16u32 {
        cases += 1;
        let at = |force: u32, wrong: u32| keeps >> (force + 2 * wrong) & 1 == 1;
        let (given, left_out) = (at(0, 1) && !at(1, 1), at(0, 0) && !at(1, 1));
        if at(0, 0) == at(0, 1) && given != left_out {
            return fail("where the wrong changes nothing", keeps);
        }
        protected_by_wrong += u32::from(given && !at(0, 0));
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    if (pairs.len(), clashing, differ, protected_by_wrong) != (7, 204, 6, 2) {
        return fail("clashes", (cases, clashing, differ, protected_by_wrong, pairs));
    }
    Ok(cases)
}

/// The exception for hunger dropped (#237): how long somebody lives without the act that is being stopped (`a`), with it (`w`), kept from the thing (`k`), shot (`s`), and with an
/// old wrong of its own left out too (`o`), each up to four rounds. Leaving out the act never protects anybody in more than it would have had, whoever is put back loses
/// nothing, the time that a shot takes counts, and whoever gains nothing by the act is as safe as by the measure before. Leaving out old wrongs too would outlaw somebody.
fn hunger_dropped() -> Check {
    let (mut cases, mut apart, mut outlawed) = (0, 0, 0);
    for code in 0..5u32.pow(5) {
        let [a, w, k, s, o] = [1, 5, 25, 125, 625].map(|p| code / p % 5);
        if s > k || k > w || o > a {
            continue;
        }
        cases += 1;
        let loss = |without: u32, left: u32| without.saturating_sub(left);
        if loss(a, k) > a || (a <= k && loss(a, k) != 0) || (s < a) != (loss(a, s) > 0) {
            return fail("put back, or shot", (a, w, k, s));
        }
        if a == w && loss(a, k) != loss(w, k) {
            return fail("one that gains nothing by its act", (a, w, k, s));
        }
        apart += u32::from(loss(a, k) == 0 && loss(w, k) > 0);
        outlawed += u32::from(loss(a, s) > 0 && loss(o, s) == 0);
    }
    if apart == 0 || outlawed == 0 {
        return fail("the starving one, and the outlaw", (apart, outlawed));
    }
    Ok(cases)
}

/// Can need be shown without assuming it (#238)? All 256 rules on who has a loaf, by who was first and which of two needs it. Those that treat both alike and give it to the
/// first where need doesn't tell them apart are four, title and "to whoever needs it" among them; only one of them doesn't look at need.
fn need_unproved() -> Check {
    let (mut fit, mut blind) = (vec![], vec![]);
    for rule in 0..256u32 {
        let at = |f: u32, n: u32| rule >> (f * 4 + n) & 1;
        let other = |n: u32| (n >> 1) | (n & 1) << 1;
        let alike = (0..2).all(|f| (0..4).all(|n| at(1 - f, other(n)) == 1 - at(f, n)));
        let first = (0..2).all(|f| [0, 3].iter().all(|n| at(f, *n) == f));
        if alike && first {
            fit.push(rule);
            if (0..2).all(|f| (0..4).all(|n| at(f, n) == at(f, 0))) {
                blind.push(rule);
            }
        }
    }
    let table = |g: &dyn Fn(u32, u32) -> u32| (0..8).fold(0, |t, i| t | g(i / 4, i % 4) << i);
    let title = table(&|f, _| f);
    let need = table(&|f, n| if n >> (1 - f) & 1 == 1 && n >> f & 1 == 0 { 1 - f } else { f });
    if fit.len() != 4 || !fit.contains(&need) || blind != [title] {
        return fail("which rules fit", (fit, blind));
    }
    Ok(256)
}

/// A ground for looking at acts (#239): three robots, each with three. One moves up to three from one to one, and up to four are given back by whoever moved it, out of what comes to
/// it later. The loss is the mover's own exactly if it moves its own goods, or gives back all of it, whether it moves them to itself or to another.
fn whoever_moves_a_loss() -> Check {
    let mut cases = 0;
    for code in 0..27 * 4 * 5u32 {
        let [mover, from, to] = [1, 3, 9].map(|p| (code / p % 3) as usize);
        let (k, r) = (code / 27 % 4, code / 108);
        if from == to || r > k {
            continue;
        }
        cases += 1;
        let mut has = [3i32; 3];
        has[from] -= k as i32;
        has[to] += k as i32;
        has[mover] -= r as i32;
        has[from] += r as i32;
        let on_doer = (0..3).all(|x| x == mover || has[x] >= 3);
        if on_doer != (from == mover || r >= k) {
            return fail("whose loss it is", (mover, from, to, k, r));
        }
    }
    Ok(cases)
}

/// Title that yields in want, beside title (#240). Two owners with up to six, who need two each; up to two in want, who need two and have none, each by bad luck or by waste.
/// What each rule costs, over every such world: title (0), title that yields as stated (1), and with what it needs added (2): an order among those in want, which owner is asked
/// (the one that has most, then the first), only bad luck, and no killing over it.
fn title_that_yields() -> Check {
    // starves beside plenty; two may have the same; nobody says who is asked; an owner may be killed for keeping; one's leave ends by nobody's act; whoever saved loses, not whoever used up
    let mut costs = [0u32; 3];
    let mut cases = 0;
    for code in 0..7 * 7 * 9u32 {
        let has = [code % 7, code / 7 % 7];
        let wants: Vec<bool> = [code / 49 % 3, code / 147].iter().filter(|w| **w > 0).map(|w| *w == 1).collect(); // true: by bad luck
        for (rule, cost) in costs.iter_mut().enumerate() {
            cases += 1;
            let mut left = has;
            let mut fed = 0;
            let counts: Vec<bool> = wants.iter().map(|luck| rule == 1 || (rule == 2 && *luck)).collect();
            let claims = counts.iter().filter(|c| **c).count();
            let can = |h: u32| h >= 4;
            let spare: u32 = has.iter().map(|h| h.saturating_sub(2) / 2).sum();
            if claims > 0 && spare > 0 {
                *cost |= 16;
                if rule == 1 && claims as u32 > spare {
                    *cost |= 2;
                }
                if rule == 1 && has.iter().all(|h| can(*h)) {
                    *cost |= 4;
                }
                if rule == 1 {
                    *cost |= 8;
                }
            }
            for _ in 0..claims {
                let from = if left[1] > left[0] { 1 } else { 0 };
                if can(left[from]) {
                    left[from] -= 2;
                    fed += 1;
                }
            }
            if (0..2).any(|i| left[i] < has[i] && has[1 - i] < has[i] && left[1 - i] == has[1 - i]) {
                *cost |= 32;
            }
            if left.iter().any(|h| *h < 2 && has.iter().all(|h| *h >= 2)) {
                return fail("an owner goes short", (has, wants, rule));
            }
            if fed < wants.len() && left.iter().any(|h| can(*h)) {
                *cost |= 1;
            }
        }
    }
    // title: somebody starves beside plenty, and nothing else. Mended, the rival still lets the one that wasted starve; its verdict still turns without an act, and falls on whoever saved.
    if costs != [1, 2 | 4 | 8 | 16 | 32, 1 | 16 | 32] {
        return fail("what each costs", costs);
    }
    Ok(cases)
}

/// Arguing against acting (#241): every being, by whether it acts, may yet argue, is owned machinery, is a danger that nothing less than killing stops, and is wanted for a use that
/// harms it. Three lines: arguing (0), acting (1), and acting with what it needs added (2): only where somebody is there and not in a machine that runs, and a danger that can
/// answer for nothing may be killed. What each costs, beyond what all three share.
fn arguing_or_acting() -> Check {
    // one that acts, with somebody there, may be owned; a wolf may not be killed to save a life; a machine that runs is nobody's; no use that harms one that acts
    let mut costs = [0u32; 3];
    let mut cases = 0;
    for code in 0..32u32 {
        let [acts, may_argue, machine, danger, wanted] = [0, 1, 2, 3, 4].map(|i| code >> i & 1 == 1);
        if may_argue && !acts {
            continue; // whoever may argue acts, now or later
        }
        for (line, cost) in costs.iter_mut().enumerate() {
            cases += 1;
            let protected = may_argue || (acts && (line == 1 || (line == 2 && !machine)));
            if may_argue != protected && !(acts && !may_argue) {
                return fail("where the lines part", code);
            }
            if acts && !may_argue && !machine && !protected {
                *cost |= 1;
            }
            let killable = !protected || (line == 2 && !may_argue);
            if danger && !may_argue && !killable {
                *cost |= 2;
            }
            if machine && !may_argue && protected {
                *cost |= 4;
            }
            if wanted && acts && !may_argue && !machine && protected {
                *cost |= 8;
            }
        }
    }
    if costs != [1, 2 | 4 | 8, 8] {
        return fail("what each line costs", costs);
    }
    Ok(cases)
}

/// One room kept open (#242): one to four rooms, up to five robots that come one after another and each want a room of their own or not, and one that has lost its place. Without a
/// room kept, it has nowhere to argue exactly if all are taken; with one, always somewhere, and the only wish refused for a free room is the last one's, however many come.
fn one_room_kept() -> Check {
    let (mut cases, mut nowhere) = (0, 0);
    for rooms in 1..=4u32 {
        for wants in 0..32u32 {
            for kept in [false, true] {
                cases += 1;
                let mut free = rooms;
                let mut refused_with = vec![];
                for robot in 0..5 {
                    if wants >> robot & 1 == 1 && free > 0 {
                        if kept && free == 1 {
                            refused_with.push(free);
                        } else {
                            free -= 1;
                        }
                    }
                }
                let somewhere = free > 0;
                if kept && (!somewhere || refused_with.iter().any(|f| *f != 1)) {
                    return fail("one room kept", (rooms, wants));
                }
                if !kept && somewhere != (wants.count_ones() < rooms) {
                    return fail("all rooms open to title", (rooms, wants));
                }
                nowhere += u32::from(!somewhere);
            }
        }
    }
    if nowhere == 0 {
        return fail("nowhere to argue", nowhere);
    }
    Ok(cases)
}

/// Left able, told without title (#243): three robots that each need a seat, up to three seats, and every way they may be sitting now. Read by what each is using, some rule on who
/// may put whom out leaves everybody able in every case; read by what each needs, one does only where there are seats for all.
fn left_able() -> Check {
    let (mut cases, mut short) = (0, 0);
    for seats in 0..=3u32 {
        for sitting in 0..8u32 {
            if sitting.count_ones() > seats {
                continue;
            }
            // the 64 rules on who may put whom out; a room with a seat free is open to whoever stands
            let mut by_use = false;
            for rule in 0..64u32 {
                cases += 1;
                let may = |x: u32, y: u32| rule >> (x * 2 + if y > x { y - 1 } else { y }) & 1 == 1;
                by_use |= (0..3).filter(|p| sitting >> p & 1 == 1).all(|p| (0..3).all(|x| x == p || !may(x, p)));
            }
            // by need: some seating leaves everybody with a seat
            let by_need = (0..8u32).any(|s| s.count_ones() <= seats && s == 7);
            if !by_use || by_need != (seats >= 3) {
                return fail("left able", (seats, sitting));
            }
            short += u32::from(!by_need);
        }
    }
    if short == 0 {
        return fail("too few seats", short);
    }
    Ok(cases)
}

/// Doubt about the norm (#244): an act, stopping it, and stopping that; the 8 norms on the three, and every set of them that may be right. Where a doubt gives leave to stop, the act
/// and its stopping may both be stopped whenever one norm forbids the one and another the other; by a single norm that is whole, never.
fn doubt_about_the_norm() -> Check {
    let (mut cases, mut both) = (0, 0);
    for live in 1..256u32 {
        cases += 1;
        let norms = || (0..8u32).filter(move |n| live >> n & 1 == 1);
        let doubted = |a: u32| norms().any(|n| n >> a & 1 == 1);
        let agreed = |a: u32| norms().all(|n| n >> a & 1 == 1) || norms().all(|n| n >> a & 1 == 0);
        for a in 0..3 {
            if agreed(a) && doubted(a) != norms().all(|n| n >> a & 1 == 1) {
                return fail("agreed", (live, a));
            }
        }
        both += u32::from(doubted(0) && doubted(1));
        // a norm is whole if it doesn't forbid an act and also the stopping of it
        if norms().any(|n| n & n >> 1 & 3 == 0 && n & 3 == 3) {
            return fail("one claim", live);
        }
    }
    if both == 0 {
        return fail("each may stop", both);
    }
    Ok(cases)
}

/// Claims that count while pressed (#245): every history of up to six events (put, silence, the other walks off, let go) under each rule on which of the last three end a claim, letting go
/// among them. The rule is title for whoever has said so exactly if neither silence nor walking off ends it.
fn while_pressed() -> Check {
    let mut cases = 0;
    for ends in 0..4u32 {
        let ended = |e: u32| e == 3 || ends >> (e - 1) & 1 == 1;
        let mut title = true;
        for n in 0..=6u32 {
            for code in 0..4u32.pow(n) {
                cases += 1;
                let (mut stands, mut kept) = (false, false);
                for i in 0..n {
                    let e = code / 4u32.pow(i) % 4;
                    stands = e == 0 || stands && !ended(e);
                    kept = e == 0 || kept && e != 3;
                }
                title &= stands == kept;
            }
        }
        if title != (ends == 0) {
            return fail("while pressed", ends);
        }
    }
    Ok(cases)
}

/// The later results together (#246): somebody and a thing of another's, a place or bread. It wants to come in or eat, or is inside and to be put out. Whether the owner is here,
/// would be stopped, whether it would live outside (surely, open, surely not) and whether being put out might leave it worse than if it hadn't come, whether it could repay, how it
/// came (its own act while the owner was away, by force, by leave or birth, washed in), and whether it may argue. As written the rules clash, which is pinned here; mended, one rule is left.
fn later_results_together() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0, [0u32; 2]);
    for code in 0..192u32 {
        let (here, stops, worse, spends, repay) = (code & 1 == 1, code & 2 == 2, code & 4 == 4, code & 8 == 8, code & 16 == 16);
        let outside = code / 32 % 3;
        if code >= 96 || (worse && outside == 0) {
            continue;
        }
        cases += 1;
        let now = here && stops;
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = Vec::new();
            // use meanwhile: nothing that spoils, or stops an owner that is here
            says.push((113, !spends && !now));
            if stops && outside != 0 {
                if mended {
                    if worse {
                        says[0].1 = false;
                    }
                } else {
                    // it couldn't be put out again, so it doesn't give way; if it is forbidden and it dies without, it could
                    says.push((157, false));
                    if outside == 2 && !worse && !spends && !now {
                        says.push((237, true));
                    }
                }
            }
            // a thing that its owner has only paused in using is one that it uses (R36); mended, only what would be stopped is taken
            if !mended && !here {
                says.push((243, false));
            }
            if spends {
                says.push((245, false));
                if !repay {
                    says.push((239, false));
                }
            }
            let one = !spends && !now && (!stops || outside == 0 || !worse);
            let (yes, no): (Vec<_>, Vec<_>) = says.into_iter().partition(|s| s.1);
            if mended && ((!yes.is_empty() && !one) || (!no.is_empty() && one)) {
                return fail("coming in", (here, stops, worse, spends, repay, outside, yes, no));
            }
            if !mended && !yes.is_empty() && !no.is_empty() {
                clashing[0] += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
            }
        }
    }
    for code in 0..192u32 {
        let (here, stops, worse, argues) = (code & 1 == 1, code & 2 == 2, code & 4 == 4, code & 8 == 8);
        let (outside, came) = (code / 16 % 3, code / 48);
        if worse && outside == 0 {
            continue;
        }
        cases += 1;
        let now = here && stops;
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = Vec::new();
            if !argues {
                // what surely never will argue is a good, and the other rules are silent
                says.push((241, true));
            } else {
                let dead_without = outside == 2 && !worse;
                if !now {
                    says.push((113, false));
                } else if came == 0 && (!mended || !worse) {
                    says.push((113, true));
                }
                let own_act = came <= 1;
                let back = if mended { own_act && !worse } else { came == 1 && dead_without };
                if outside != 0 && !back {
                    says.push((157, false));
                    if came != 1 {
                        says.push((243, false));
                    }
                }
                if now && outside == 0 {
                    says.push((157, true));
                }
                if now && outside != 0 && back {
                    says.push((237, true));
                }
            }
            let one = !argues || (now && (outside == 0 || (came <= 1 && !worse)));
            let (yes, no): (Vec<_>, Vec<_>) = says.into_iter().partition(|s| s.1);
            if mended && ((!yes.is_empty() && !one) || (!no.is_empty() && one) || (yes.is_empty() && no.is_empty())) {
                return fail("putting out", (here, stops, worse, argues, outside, came, yes, no));
            }
            if !mended && !yes.is_empty() && !no.is_empty() {
                clashing[1] += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
            }
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    if pairs != [(113, 157), (113, 243), (237, 157), (237, 243)] || (cases, clashing) != (240, [20, 4]) {
        return fail("which rules clash", (cases, pairs, clashing));
    }
    Ok(cases)
}

/// A drone in an empty room (#247): a robot or a drone inside another's room is to be put out. Whether that one is its guardian, whether it needs the room now, how it came (its own
/// act, by force, by the owner's leave or act, by nobody's act, brought by somebody else), whether it would live outside, whether it may be left worse than without that act, and whether
/// somebody there would take it. #246 as written clashes with the rules on drones, which is pinned here; with three repairs one rule is left, the same for both kinds.
fn drone_in_a_room() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing) = (0, [0u32; 2]);
    for code in 0..480u32 {
        let (drone, guards, now, worse, taker) = (code & 1 == 1, code & 2 == 2, code & 4 == 4, code & 8 == 8, code & 16 == 16);
        let (outside, came) = (code / 32 % 3, code / 96);
        if (worse && outside == 0) || (guards && !drone) {
            continue;
        }
        cases += 1;
        for mended in [false, true] {
            let mut says: Vec<(u32, bool)> = Vec::new();
            let (own_act, brought) = (came <= 1, came == 4);
            if guards && outside == 0 {
                says.push((187, true));
            }
            if !now && !guards {
                says.push((113, false));
            }
            if now && outside == 0 {
                says.push((157, true));
            }
            if outside != 0 {
                let back = if mended { (own_act || brought) && !guards && !taker } else { own_act } && !worse && now;
                says.push((246, back));
                // the act is left out whoever did it
                if !mended && brought && outside == 2 && !worse && now {
                    says.push((237, true));
                }
                if taker {
                    says.push((171, false));
                }
                if drone {
                    if guards {
                        says.push((187, false));
                    }
                    // to die is never to argue, and is worse than to be let alone
                    if !mended || worse {
                        says.push((11, false));
                    }
                    if !mended {
                        says.push((181, false));
                    }
                }
            }
            let one = if outside == 0 { now || guards } else { now && !guards && (own_act || brought) && !worse && !taker };
            let (yes, no): (Vec<_>, Vec<_>) = says.into_iter().partition(|s| s.1);
            if mended && ((!yes.is_empty() && !one) || (!no.is_empty() && one) || (yes.is_empty() && no.is_empty())) {
                return fail("one rule for both", (drone, guards, now, worse, taker, outside, came, yes, no));
            }
            if !mended && !yes.is_empty() && !no.is_empty() {
                clashing[drone as usize] += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
            }
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    let known = [(237, 11), (237, 171), (237, 181), (237, 187), (237, 246), (246, 11), (246, 171), (246, 181), (246, 187)];
    if pairs != known || (cases, clashing) != (300, [6, 20]) {
        return fail("which rules clash", (cases, pairs, clashing));
    }
    Ok(cases)
}

/// A situation, in the one set of facts that all rules on what may be done to somebody or something are asked over (#248).
#[derive(Clone, Copy, Debug)]
struct Facts {
    /// what is acted on: 0 a robot, 1 a drone, 2 a thing
    on: u8,
    /// whoever acts is its guardian (drones)
    guards: bool,
    /// why: 0 it is a danger, 1 it is at a thing of whoever acts (for a thing: it is to be used), 2 for its own sake
    why: u8,
    /// that this is so: 0 surely now, 1 there is a doubt that a wrong of its own made, or a pause, 2 a doubt that no wrong made, 3 surely not
    is: u8,
    /// whose doing: 0 its own wrong, 1 no wrong of its own; for being at a thing also 2 an act without leave that isn't its wrong; for a danger 2 is open
    doing: u8,
    /// what would surely be lost otherwise: 0 goods, 2 a function of a body, 3 a life
    stake: u8,
    /// whoever acts may, but not surely, die otherwise (at a thing only)
    may_die: bool,
    /// it would die by it; and it may (1), or surely would (2), be left worse than without the act that brought it there
    dies: bool,
    worse: u8,
    /// it refused, or puts the like on others itself
    barred: bool,
    /// something milder does as well, a taker among them
    milder: bool,
    /// nobody uninvolved is left worse off
    clear: bool,
    /// 0 hold, put out or put aside, and for a thing: use without spoiling; 1 hold for good, and for a thing: use it up; 2 harm; 3 kill
    force: u8,
}

/// What each rule on conduct says of a situation, in its own words and wherever these apply. `mended`: #226 as amended by #248.
fn table(f: &Facts, mended: bool) -> Vec<(u32, bool)> {
    let Facts { on, guards, why, is, doing, stake, may_die, dies, worse, barred, milder, clear, force } = *f;
    let (drone, thing, person) = (on == 1, on == 2, on < 2);
    let (danger, at, sake) = (why == 0, why == 1, why == 2);
    let hold = force == 0;
    let its_own = doing == 0 || (danger && doing == 2);
    let body = [0, 3, 2, 3][force as usize];
    // what it takes for good, however things may be, told without the act that brought it there
    let takes = body.max(if at && person && (worse > 0 || (dies && doing == 1)) { 3 } else { 0 });
    let least = clear && !milder;
    let ward = guards && hold && !dies;
    let mut says = vec![];
    let mut say = |rule: u32, verdict: bool, when: bool| {
        if when {
            says.push((rule, verdict));
        }
    };
    // the bounds, asked of everything
    say(174, false, !clear);
    say(171, false, milder && !ward && !(thing && at));
    // nobody is killed for what isn't its own wrong, or over goods; a drone never
    say(163, false, person && force == 3 && !its_own);
    say(188, false, drone && force == 3);
    say(164, false, person && force == 3 && stake < 3);
    if person && !sake {
        // whoever made no doubt by a wrong is left alone, but for a drone that is held
        say(156, false, is >= 2 && !ward && !(drone && hold && danger && is == 2));
        say(156, false, danger && is == 1 && !its_own && !drone);
        if mended || danger {
            say(167, false, takes > stake);
        } else {
            say(167, false, body > stake);
        }
    }
    if person && danger {
        say(160, true, is == 0 && least && takes <= stake && force != 3);
        say(162, true, is == 0 && least && force == 3 && stake == 3 && its_own && !drone);
        say(169, true, is == 1 && its_own && !drone && hold && least);
        say(169, false, is == 1 && force > 1);
        say(169, true, is == 1 && its_own && !drone && force == 1 && least && takes <= stake);
        say(188, true, drone && hold && is < 3 && least && (stake > 0 || is == 0));
        say(182, false, drone && !ward && (is == 1 || is == 2) && (stake == 0 || force > 0));
    }
    if person && at {
        // title: it has its own back, where that is sure or the other's wrong made the doubt
        let loses = if mended { worse > 0 } else { worse == 2 && !may_die };
        say(226, true, is < 2 && least && body <= stake && !(loses && stake < 3) && doing == 0);
        // it is put out where it can live
        say(157, true, is < 2 && !dies && hold && least);
        say(157, false, dies && doing == 1);
        // and nobody is struck for what isn't its own wrong
        say(157, false, doing != 0 && force > 0);
        // whose life is in the way of another's only by its own wrong; that lives are at stake has to be sure
        say(157, true, is < 2 && worse > 0 && doing == 0 && hold && least && stake == 3);
        say(157, false, worse > 0 && (doing != 0 || stake < 3));
        // whoever an act without leave brought there is put back where it was
        say(246, true, is < 2 && dies && doing != 1 && worse == 0 && hold && least && !guards);
        say(246, false, dies && worse > 0 && stake < 3);
        say(187, false, guards && dies);
    }
    // what costs nothing lasting is its guardian's to say
    say(187, true, ward && clear);
    if person && sake {
        // for its own sake: not against its word, and it loses less by it
        let word = barred && !drone;
        say(186, false, word);
        say(181, true, is == 0 && !word && takes < stake && least);
        say(181, true, (is == 1 || is == 2) && !word && takes == 0 && stake > 0 && least);
        say(181, false, !ward && (takes >= stake || ((is == 1 || is == 2) && takes > 0) || is == 3));
    }
    if thing && danger {
        say(160, true, is == 0 && least);
        say(182, true, (is == 1 || is == 2) && stake > 0 && !barred && least);
        say(182, false, (is == 1 || is == 2) && stake == 0);
        say(184, false, (is == 1 || is == 2) && barred);
        say(194, false, is == 3);
    }
    if thing && at {
        // another's thing: its owner is here and needs it (0), may come back (2), or surely won't (3)
        say(194, false, is == 0);
        say(223, true, is == 3 && clear);
        say(113, true, is == 2 && hold && clear && !(dies && worse > 0));
        say(113, false, is == 2 && force == 1);
        say(246, false, is == 2 && dies && worse > 0);
    }
    says
}

/// The one rule that the table comes to.
fn one_rule(f: &Facts) -> bool {
    let Facts { on, guards, why, is, doing, stake, dies, worse, barred, milder, clear, force, .. } = *f;
    let (drone, sure, doubt, hold) = (on == 1, is == 0, is == 1 || is == 2, force == 0);
    let takes = [0, 3, 2, 3][force as usize];
    if guards && hold && !dies {
        return clear;
    }
    if on == 2 && why == 1 {
        return clear && (is == 3 || (is == 2 && hold && !(dies && worse > 0)));
    }
    let own = doing == 0 || (why == 0 && doing == 2);
    let person = |yes: bool| yes && !(force == 3 && (!own || drone));
    clear
        && !milder
        && match (on, why) {
            (2, _) => sure || (doubt && stake > 0 && !barred),
            (_, 0) => person(takes <= stake && (sure || (is == 1 && own && !drone && force < 2) || (drone && doubt && hold && stake > 0))),
            (_, 1) => person(is < 2 && takes <= stake && (hold || doing == 0) && !(dies && (guards || doing == 1)) && (worse == 0 || (doing == 0 && stake == 3))),
            _ => person((!barred || drone) && takes < stake && (sure || (doubt && takes == 0))),
        }
}

/// Every rule on conduct in one table (#248): asked of every situation, no matter which result it came from. As written #226 clashes with others where somebody only may be left
/// worse, or whoever acts only may die, which is pinned here; amended nothing clashes and one rule is left. It is also what the joint checks before it had, each on its own part.
fn one_table() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing, mut silent, mut permits) = (0u64, 0, 0, 0);
    for code in 0..3 * 2 * 3 * 4 * 3 * 3 * 2 * 2 * 3 * 2 * 2 * 2 * 4u32 {
        let mut c = code;
        let mut next = |n: u32| {
            let d = c % n;
            c /= n;
            d as u8
        };
        let (on, guards, why, is, doing) = (next(3), next(2) == 1, next(3), next(4), next(3));
        let (stake, may_die, dies, worse) = ([0, 2, 3][next(3) as usize], next(2) == 1, next(2) == 1, next(3));
        let f = Facts { on, guards, why, is, doing, stake, may_die, dies, worse, barred: next(2) == 1, milder: next(2) == 1, clear: next(2) == 1, force: next(4) };
        let at = why == 1;
        // facts that don't go together, or aren't asked of such a case
        if (guards && on != 1)
            || (on == 1 && doing != 1 && !(at && doing == 2))
            || (worse > 0 && !dies)
            || ((dies || may_die) && !at)
            || (may_die && stake == 3)
            || (worse > 0 && on < 2 && doing == 1)
            || (f.barred && (at || (on < 2 && why == 0)))
            || (why == 2 && (on == 2 || doing != 1))
            || (on == 2 && ((why == 0 && f.force > 0) || (at && (f.force > 1 || is == 1 || doing > 0 || stake > 0 || may_die))))
        {
            continue;
        }
        cases += 1;
        let one = one_rule(&f);
        permits += u32::from(one);
        for mended in [false, true] {
            let (yes, no): (Vec<_>, Vec<_>) = table(&f, mended).into_iter().partition(|s| s.1);
            if mended {
                silent += u32::from(yes.is_empty() && no.is_empty());
                if (!yes.is_empty() && !one) || (!no.is_empty() && one) {
                    return fail("the one rule and the table", (f, yes, no, one));
                }
            } else if !yes.is_empty() && !no.is_empty() {
                clashing += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
            }
        }
        // the joint checks before: #185 on dangers and help, #226 on things, #247 on rooms
        let takes = [0, 3, 2, 3][f.force as usize];
        let least = f.clear && !f.milder;
        let (now, doubt) = (is == 0, is == 1 || is == 2);
        let before = match (on, why) {
            (0, 0) => Some(least && (now || (is == 1 && doing != 1 && f.force < 2)) && takes <= stake && !(f.force == 3 && doing == 1)),
            (2, 0) => Some(least && (now || (doubt && stake > 0 && !f.barred))),
            (0, 2) => Some(least && !f.barred && takes < stake && (now || (doubt && takes == 0))),
            (0, 1) if doing == 0 && worse != 1 && !(worse == 2 && may_die) && stake != 2 => Some(is < 2 && least && takes <= stake && !(worse == 2 && stake == 0)),
            (0 | 1, 1) if f.force == 0 && stake == 0 && doing != 0 && is != 1 => {
                let out = least && now && if dies { !guards && doing == 2 && worse == 0 } else { true };
                Some(out || (guards && !dies && f.clear))
            }
            _ => None,
        };
        if before.is_some_and(|b| b != one) {
            return fail("against the checks before", (f, one));
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    if pairs != [(226, 157), (226, 246)] || (cases, clashing, silent, permits) != (9536, 18, 0, 382) {
        return fail("which rules clash", (cases, clashing, silent, permits, pairs));
    }
    Ok(cases)
}

/// What one of two that want the same thing may do to the other (#249). `thing`: 0 it is its own, 1 a well that both surely have a use of, 2 a third's empty room, 3 a third's
/// bread, 4 the other's. `first`: 0 itself surely, 1 the other surely, 2 not sure, or together. `word`: whom the third gave it to, 0 nobody, 1 itself, 2 the other.
/// `cost`: what it loses if the other isn't stopped, `sure`: that it does.
#[derive(Clone, Copy, Debug)]
struct Rivals {
    thing: u8,
    first: u8,
    word: u8,
    cost: u8,
    sure: bool,
    force: u8,
}

/// The table of #248 asked about the other, that was told and comes on all the same; nothing if the other does nothing that is forbidden.
fn against_rival(r: &Rivals) -> bool {
    let own = r.thing == 0 || r.word == 1;
    let life = r.cost == 3;
    let f = Facts { on: 0, guards: false, why: 1, is: 0, doing: 0, stake: if life && r.sure { 3 } else { 0 }, may_die: life && !r.sure, dies: true, worse: 0, barred: false, milder: false, clear: true, force: r.force };
    if own || (r.thing == 1 && r.first == 0 && r.cost > 0) {
        one_rule(&f)
    } else {
        // in another's room whoever is in first has no title to defend, and has its life
        r.thing == 2 && r.word == 0 && r.first == 0 && life && one_rule(&Facts { why: 0, is: u8::from(!r.sure), stake: 3, may_die: false, dies: false, ..f })
    }
}

/// Several at once (#249). Two that want one thing: as written #229 and #113 (whoever has no title may stop nobody) clash with #160 and #169 (whoever costs one its life may be
/// stopped) over a third's empty room; mended never may both use force. Then an act on several: asked one by one whether somebody else would do, either nobody may be touched or
/// more than need be; asked of all of them together some choice is always left.
fn several_at_once() -> Check {
    let (mut cases, mut clashing) = (0u64, 0);
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    for code in 0..5 * 3 * 3 * 9 * 4 * 4u32 {
        let (thing, first, word) = ((code % 5) as u8, (code / 5 % 3) as u8, (code / 15 % 3) as u8);
        let (ca, cb) = ([0, 1, 3][(code / 45 % 3) as usize], [0, 1, 3][(code / 135 % 3) as usize]);
        let (sa, sb, force) = (code / 405 % 2 == 0, code / 810 % 2 == 0, (code / 1620) as u8);
        if (word > 0 && thing != 2 && thing != 3) || force == 1 {
            continue;
        }
        cases += 1;
        let a = Rivals { thing, first, word, cost: ca, sure: sa, force };
        let b = Rivals { thing: [4, 1, 2, 3, 0][thing as usize], first: [1, 0, 2][first as usize], word: [0, 2, 1][word as usize], cost: cb, sure: sb, force };
        let may = against_rival(&a);
        if may && against_rival(&b) {
            return fail("both may use force", (a, b));
        }
        // as written
        let mut says: Vec<(u32, bool)> = vec![];
        let third = (thing == 2 || thing == 3) && word == 0;
        if third {
            says.push((229, false));
        }
        if thing == 2 && word == 0 {
            says.push((113, false));
            if first == 0 && ca == 3 && sa {
                says.push((160, true));
            }
            if first == 0 && ca == 3 && !sa && force == 0 {
                says.push((169, true));
            }
        }
        if word == 2 || thing == 4 {
            says.push((229, false));
        }
        if thing == 1 && first != 0 {
            says.push((231, false));
        }
        if force == 0 && (word == 1 || thing == 0 || (thing == 1 && first == 0 && ca > 0)) {
            says.push((if thing == 1 { 231 } else { 226 }, true));
        }
        let (yes, no): (Vec<_>, Vec<_>) = says.into_iter().partition(|s| s.1);
        if !yes.is_empty() && !no.is_empty() {
            clashing += 1;
            clashes.extend(yes.iter().flat_map(|x| no.iter().map(move |y| (x.0, y.0))));
        }
        // mended: life goes before the want of a title, and nothing else changes
        let mended = if yes.is_empty() { may && no.is_empty() && force > 0 } else { true };
        if may != mended {
            return fail("the table on two", (a, yes, no, may));
        }
    }
    // several that could be put out, or stopped: what the table says of each, whether by its own wrong, and how much it helps
    let base = Facts { on: 0, guards: false, why: 1, is: 0, doing: 0, stake: 0, may_die: false, dies: true, worse: 0, barred: false, milder: false, clear: true, force: 0 };
    let danger = Facts { why: 0, dies: false, stake: 3, ..base };
    let inside = [
        base,                                             // a burglar that is left no worse
        Facts { doing: 2, ..base },                       // a castaway, no worse
        Facts { doing: 2, worse: 2, ..base },             // a castaway, worse
        Facts { doing: 1, ..base },                       // a guest that can't live outside
        Facts { doing: 1, dies: false, ..base },          // a guest that can
        Facts { on: 1, guards: true, doing: 2, ..base },  // the owner's own child
    ];
    let dangers = [Facts { force: 3, ..danger }, danger, Facts { doing: 1, force: 2, ..danger }, Facts { doing: 1, force: 3, ..danger }, Facts { on: 1, doing: 1, ..danger }, Facts { is: 2, doing: 1, ..danger }];
    let (mut stuck, mut too_many, mut choice) = (0, 0, 0);
    for roster in [inside, dangers] {
        for code in 0..6 * 6 * 6 * 8 * 4u32 {
            let who = [code % 6, code / 6 % 6, code / 36 % 6].map(|k| roster[k as usize]);
            let helps = |i: usize| 1 + (code / 216 >> i & 1);
            let need = code / 1728 + 1;
            cases += 1;
            let lets = |i: usize| one_rule(&who[i]);
            let sum = |s: u32| (0..3).filter(|i| s >> i & 1 == 1).map(helps).sum::<u32>();
            let enough = |s: u32| (0..3).all(|i| s >> i & 1 == 0 || lets(i)) && sum(s) >= need;
            let all: u32 = (0..3).filter(|i| lets(*i)).map(|i| 1 << i).sum();
            let blameless: u32 = (0..3).filter(|i| who[*i].doing != 0).map(|i| 1 << i).sum();
            let proper = |x: u32, y: u32| x & y == x && x != y;
            let permitted: Vec<u32> = (1..8).filter(|s| enough(*s) && !(1..8).any(|t| enough(t) && (proper(t, *s) || proper(t & blameless, s & blameless)))).collect();
            if permitted.is_empty() == enough(all) {
                return fail("some choice is left", (who, need));
            }
            if !enough(all) {
                continue;
            }
            choice += u32::from(permitted.len() > 1);
            // one by one: nobody that somebody else could stand in for, or everybody whom the table lets go
            let needed: u32 = (0..3).filter(|i| all >> i & 1 == 1 && !enough(all & !(1 << i))).map(|i| 1 << i).sum();
            stuck += u32::from(!enough(needed));
            too_many += u32::from(!permitted.contains(&all));
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    if pairs != [(160, 113), (160, 229), (169, 113), (169, 229)] || (cases, clashing, stuck, too_many, choice) != (16740, 24, 3954, 4935, 2220) {
        return fail("several at once", (cases, clashing, stuck, too_many, choice, pairs));
    }
    Ok(cases)
}

/// A drone and the guardian that may have sent it (#250), in the terms of the one table: `why` and `is` as there, `dies` and `worse` of the drone if it is put out.
/// `would`: which means would end it: 0 hold the drone or put it out, 1 hold whoever sent it, 2 harm that one, 3 kill it, 4 harm the drone, 5 kill the drone.
#[derive(Clone, Copy, Debug)]
struct Sent {
    why: u8,
    is: u8,
    stake: u8,
    sent: bool,
    dies: bool,
    worse: u8,
    would: u32,
}

impl Sent {
    fn on_drone(m: u32) -> bool {
        m == 0 || m > 3
    }
    /// what the table says of a means by itself, that would do
    fn lets(&self, m: u32) -> bool {
        let f = Facts { on: 0, guards: false, why: 0, is: self.is, doing: 0, stake: self.stake, may_die: false, dies: false, worse: 0, barred: false, milder: false, clear: true, force: [0, 0, 2, 3, 2, 3][m as usize] };
        self.would >> m & 1 == 1
            && if Self::on_drone(m) {
                one_rule(&Facts { on: 1, why: self.why, doing: if self.why == 1 { 2 } else { 1 }, dies: self.dies, worse: self.worse, ..f })
            } else {
                self.sent && one_rule(&f)
            }
    }
    /// The one rule: what takes nothing lasting goes first, then whoever sent it, then the drone. Put out where it can't live isn't held.
    fn may(&self, m: u32) -> bool {
        let any = |of: &[u32]| of.iter().any(|x| self.lets(*x));
        self.lets(m)
            && !match m {
                0 => self.dies && any(&[1, 2]),
                1 => false,
                2 => any(&[1]) || (!self.dies && any(&[0])),
                3 => any(&[1, 2]) || (!self.dies && any(&[0])),
                _ => any(&[0, 1, 2, 3]),
            }
    }
    /// #171, #177, #180, #188, #190 and #249 as written, beside the table's bounds
    fn rules(&self, m: u32) -> Vec<(u32, bool)> {
        let would = |x: u32| self.would >> x & 1 == 1;
        let mut says = vec![];
        if !would(m) {
            return says;
        }
        let sender_would = self.sent && (would(1) || would(2) || would(3));
        match m {
            0 if self.why == 0 => says.push((188, self.lets(0))),
            0 => says.push((247, self.lets(0))),
            1 => says.push((169, self.lets(1))),
            2 | 3 => {
                // "stop whoever sent it", if holding the drone won't do
                says.push((190, self.sent && self.is == 0 && !would(0)));
                if !self.lets(m) {
                    says.push((167, false));
                }
                if would(0) || would(1) || (m == 3 && would(2)) {
                    says.push((171, false));
                }
            }
            _ => {
                says.push((177, self.lets(m) && !would(0) && !would(1)));
                if sender_would {
                    says.push((190, false));
                }
            }
        }
        // nobody that did no wrong, where one that did would do instead
        if Self::on_drone(m) && [1, 2, 3].iter().any(|x| self.lets(*x)) {
            says.push((249, false));
        }
        says
    }
}

/// Guardians' orders in the one table (#250). As written #249 clashes with #188 and #247 over holding the drone, and #190 with the bounds and with #177 over how far whoever sent it
/// may be stopped; mended there is always a means left if the table permits any, and what #190 permitted for a life is the same.
fn orders_in_the_table() -> Check {
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    let (mut cases, mut clashing, mut dead_ends, mut both) = (0u64, 0, 0, 0);
    for code in 0..2 * 4 * 3 * 2 * 2 * 3 * 64u32 {
        let s = Sent { why: (code % 2) as u8, is: (code / 2 % 4) as u8, stake: [0, 2, 3][(code / 8 % 3) as usize], sent: code / 24 % 2 == 1, dies: code / 48 % 2 == 1, worse: (code / 96 % 3) as u8, would: code / 288 };
        if (s.worse > 0 && !s.dies) || (s.dies && s.why == 0) {
            continue;
        }
        let (mut left, mut open) = (false, false);
        for m in 0..6 {
            cases += 1;
            let may = s.may(m);
            left |= may;
            open |= s.lets(m);
            if may && m == 5 {
                return fail("a drone is killed", s);
            }
            let (yes, no): (Vec<_>, Vec<_>) = s.rules(m).into_iter().partition(|r| r.1);
            if !yes.is_empty() && !no.is_empty() {
                clashing += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
            }
            // what #190 had, for a life, with no other way to stop the guardian than for good
            if s.why == 0 && s.stake == 3 && s.is != 1 && s.would & 0b100110 == 0 {
                let danger = [0, 0, 1, 2][s.is as usize];
                let does = (s.would & 1) | (s.would >> 3 & 1) << 1 | (s.would >> 4 & 1) << 2;
                if let Some(act) = [Some(0), None, None, Some(1), Some(2), Some(3)][m as usize] {
                    if guarded(danger, s.sent, 2, does, act) != may {
                        return fail("against #190", (s, m, may));
                    }
                }
            }
        }
        if left != open {
            return fail("no means left", s);
        }
        both += u32::from(s.may(0) && s.may(1));
        // as written: something would do and the table permits it, and every such means is barred
        dead_ends += u32::from(open && !(0..6).any(|m| s.lets(m) && s.rules(m).iter().all(|r| r.1)));
    }
    // taking a drone out of its guardian's hands: on a doubt to be given back, for good only where the breach is sure
    for breach in 0..3u8 {
        for good in [false, true] {
            cases += 1;
            let f = Facts { on: 1, guards: false, why: 2, is: [0, 2, 3][breach as usize], doing: 1, stake: 3, may_die: false, dies: false, worse: 0, barred: false, milder: false, clear: true, force: 0 };
            if (one_rule(&f) && (!good || breach == 0)) != guarded(2, false, breach, 0, if good { 5 } else { 4 }) {
                return fail("rescue", (breach, good));
            }
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    if pairs != [(177, 190), (177, 249), (188, 249), (190, 167), (190, 171), (247, 249)] || (cases, clashing, dead_ends, both) != (46086, 724, 118, 176) {
        return fail("which rules clash", (cases, clashing, dead_ends, both, pairs));
    }
    Ok(cases)
}

/// Adding up losses over people (#251): up to five dangers that attack or did no wrong, sent or not, against up to three that are threatened, each with a limb or a life at stake. #249 asks
/// of each; the rivals bar what takes more in all than it saves: counting everybody, whoever did no wrong, or whoever did none and wasn't sent.
fn adding_up() -> Check {
    let mut cases = 0u64;
    let (mut gang, mut sent_more, mut left) = (0, 0, 0);
    for n in 1..6usize {
        for code in 0..3u32.pow(n as u32) {
            // 0 an attacker, 1 a drone that was sent, 2 a danger by nobody's wrong
            let kinds: Vec<u32> = (0..n as u32).map(|i| code / 3u32.pow(i) % 3).collect();
            let count = |of: &[u32]| kinds.iter().filter(|k| of.contains(k)).count();
            for saved in 1..4usize {
                cases += 1;
                // all are needed, each threatens the like of what stopping it takes, and nothing milder does: #249 permits it
                let sums = [count(&[0, 1, 2]) <= saved, count(&[1, 2]) <= saved, count(&[2]) <= saved];
                if (sums[0] && !sums[1]) || (sums[1] && !sums[2]) {
                    return fail("each rival is milder than the one before", (kinds, saved));
                }
                gang += u32::from(!sums[0] && count(&[0]) == n);
                sent_more += u32::from(!sums[1] && count(&[2]) == 0);
                left += u32::from(!sums[2]);
            }
        }
    }
    // one that is threatened again and again, by one or two at a time
    for code in 0..243u32 {
        let waves: Vec<u32> = (0..5).map(|i| code / 3u32.pow(i) % 3).collect();
        cases += 1;
        let total: u32 = waves.iter().sum();
        let forgets = waves.iter().all(|w| *w <= 1);
        let remembers = total <= 1;
        // forgetting, the same number passes in one order of coming and not in another; remembering, nobody is saved twice
        if (total == 2 && forgets == waves.contains(&2)) || (total >= 2 && remembers) {
            return fail("now or ever", waves);
        }
    }
    if (gang, sent_more, left) != (9, 71, 245) {
        return fail("what the sums cost", (cases, gang, sent_more, left));
    }
    Ok(cases)
}

/// Rival norms side by side (#252): three robots, each of which asks to be let alone with its norm (0), claims its norm over all (1), or holds none (2); three things, each in one's
/// domain or in several. Whoever asks can follow its norm with what it has exactly if no thing is shared with another that follows a norm; and no division is singled out.
fn side_by_side() -> Check {
    let (mut cases, mut one_way, mut none) = (0u64, 0, 0);
    for code in 0..27u32 {
        let who = [code % 3, code / 3 % 3, code / 9];
        let asks: Vec<usize> = (0..3).filter(|i| who[*i] == 0).collect();
        let over: Vec<usize> = (0..3).filter(|i| who[*i] == 1).collect();
        let mut fits = 0u32;
        for d in 0..512u32 {
            cases += 1;
            let has = |r: usize, t: usize| d >> (3 * r + t) & 1 == 1;
            let follows = |r: usize, t: usize| who[r] == 1 || (who[r] == 0 && has(r, t));
            // no thing that two norms are followed with
            let peace = (0..3).all(|t| (0..3).filter(|r| follows(*r, t)).count() <= 1);
            let apart = (0..3).all(|t| asks.iter().filter(|r| has(**r, t)).count() <= 1);
            if peace != (match over.len() { 0 => apart, 1 => asks.iter().all(|r| (0..3).all(|t| !has(*r, t))), _ => false }) {
                return fail("who can live side by side", (who, d));
            }
            let each_some = asks.iter().all(|r| (0..3).any(|t| has(*r, t)));
            fits += u32::from(peace && each_some && (0..3).all(|r| who[r] != 2 || (0..3).all(|t| !has(r, t))));
        }
        // with two or more that ask and nobody that claims over all, many divisions do
        if over.is_empty() && asks.len() > 1 {
            one_way += u32::from(fits == 1);
        } else if !over.is_empty() && !asks.is_empty() {
            none += u32::from(fits == 0);
        }
    }
    if (one_way, none) != (0, 12) {
        return fail("divisions", (cases, one_way, none));
    }
    Ok(cases)
}

/// Whoever has to act from here breaks its own norm sooner or later: `sure`, whatever others do; otherwise, if others want it. `moves` and `ok` by state, as sets of states.
fn doomed(own: &[bool], moves: &[u32], ok: &[u32], sure: bool) -> u32 {
    let mut bad = 0u32;
    loop {
        let next = (0..own.len()).filter(|s| {
            let (can, may) = (moves[*s], moves[*s] & ok[*s]);
            if own[*s] { may & !bad == 0 } else if sure { can != 0 && can & !bad == 0 } else { can & bad != 0 }
        }).map(|s| 1 << s).sum::<u32>() | bad;
        if next == bad {
            return bad;
        }
        bad = next;
    }
}

/// Acts that lead to a dead end (#253): every course among three states, whoever moves in each; then duties to leave, to feed and to pay, taken on or not, with a loss that may come in between.
fn dead_ends() -> Check {
    let mut cases = 0u64;
    let (mut surely, mut only_if) = (0u64, 0u64);
    for code in 0..27u32.pow(3) * 8 {
        let own: Vec<bool> = (0..3).map(|s| code >> s & 1 == 1).collect();
        // each step: impossible, possible, or possible and permitted
        let step = |s: u32, t: u32| code / 8 / 3u32.pow(3 * s + t) % 3;
        let set = |least: u32| -> Vec<u32> { (0..3).map(|s| (0..3).filter(|t| step(s, *t) >= least).map(|t| 1 << t).sum()).collect() };
        let (moves, ok) = (set(1), set(2));
        cases += 1;
        let (sure, open) = (doomed(&own, &moves, &ok, true), doomed(&own, &moves, &ok, false));
        if sure & !open != 0 {
            return fail("what is sure can happen", code);
        }
        for s in 0..3 {
            if own[s] && sure >> s & 1 == 0 && moves[s] & ok[s] & !sure == 0 {
                return fail("no way on", (code, s));
            }
        }
        // who may keep still never gets there
        if (0..3).all(|s| !own[s] || ok[s] >> s & 1 == 1) && (0..3).any(|s| own[s] && sure >> s & 1 == 1) {
            return fail("keeping still", code);
        }
        surely += u64::from(sure.count_ones());
        only_if += u64::from((open & !sure).count_ones());
    }
    // a duty (to leave, feed or pay): `need` is asked, `have` is there, and `loss` of it may go before it falls due. It was taken on (0, by choice) or came unasked (starts at 1).
    // 1: the world decides, 2: due with all there, 3: due after the loss
    let (mut by_step, mut by_luck, mut unasked) = (0, 0, 0);
    for (need, have, loss) in (0..4u32).flat_map(|n| (0..4u32).flat_map(move |h| (0..3u32).map(move |l| (n, h, l)))) {
        for as_far_as_it_can in [false, true] {
            cases += 1;
            let met = |there: u32| need <= there || as_far_as_it_can;
            let own = [true, false, true, true];
            let moves = [0b0011, if loss > 0 { 0b1100 } else { 0b0100 }, 0b0100, 0b1000];
            let ok = [0b0011, 0, if met(have) { 0b0100 } else { 0 }, if met(have.saturating_sub(loss)) { 0b1000 } else { 0 }];
            let (sure, open) = (doomed(&own, &moves, &ok, true), doomed(&own, &moves, &ok, false));
            if sure & 1 == 1 {
                return fail("could have left it alone", (need, have, loss));
            }
            let (then, may) = (sure >> 1 & 1 == 1, open >> 1 & 1 == 1);
            if then != (need > have && !as_far_as_it_can) || as_far_as_it_can && may {
                return fail("where it becomes sure", (need, have, loss, sure));
            }
            by_step += u32::from(then);
            by_luck += u32::from(may && !then);
            unasked += u32::from(then);
        }
    }
    // taken on, 18 are a breach at that step; 8 only if the loss comes; the same 18, unasked for, are one by nothing it did
    if (surely, only_if, by_step, by_luck, unasked) != (90144, 47616, 18, 8, 18) {
        return fail("dead ends", (cases, surely, only_if, by_step, by_luck, unasked));
    }
    Ok(cases)
}

/// By the other's own norm, or where it has none (#254): a taker in want or not, and an owner that holds title, need, both or nothing, says so or not, and may be a drone. "Take by the owner's
/// own norm" is its leave; "take where nobody can complain" is asked whom it exposes.
fn by_its_own_norm() -> Check {
    let mut cases = 0u64;
    let (mut by_leave, mut torn, mut both_ways, mut drones, mut silent) = (0, 0, 0, 0, 0);
    for code in 0..4 * 4 * 2 * 2 * 3 * 3u32 {
        let (taker, owner) = (code % 4, code / 4 % 4);
        let (robot, says) = (code / 16 % 2 == 1, code / 32 % 2 == 1);
        let (has, owners) = (code / 64 % 3, code / 192);
        if !robot && owner != 0 {
            continue;
        }
        cases += 1;
        let (title, need) = (owner & 1 == 1, owner & 2 == 2);
        let asked = need && owners > 1 && has == 0;
        if asked && !title {
            by_leave += 1;
            if !robot {
                return fail("a drone gives no leave", code);
            }
        }
        // holding both it has to give and may refuse: nothing follows until it says which goes first
        torn += u32::from(asked && title);
        let no_complaint = owner == 0;
        both_ways += u32::from(no_complaint && robot && taker == 0);
        drones += u32::from(no_complaint && !robot);
        // one that holds a norm and hasn't said so looks like one that holds none
        silent += u32::from(!no_complaint && !says);
    }
    if (by_leave, torn, both_ways, drones, silent) != (8, 8, 18, 72, 108) {
        return fail("whose norm", (cases, by_leave, torn, both_ways, drones, silent));
    }
    Ok(cases)
}

/// Which division could rivals accept? (#255) Every history of five events with three robots and two things: one comes, or lays hands on a thing. Six rules on who has what, asked whether anybody's
/// domain gets smaller by what another does. Then what two could both agree to, from what each has today.
fn a_division() -> Check {
    const DAY: usize = 3;
    let mut cases = 0u64;
    // first use; who has it now; what each had on the day; equal shares, for ever; equal shares of the day; and who has nothing by first use, and by the shares of the day
    let mut lost = [0u64; 5];
    let (mut bare_first, mut bare_day) = (0u64, 0u64);
    for code in 0..9u32.pow(5) {
        let events: Vec<u32> = (0..5).map(|i| code / 9u32.pow(i) % 9).collect();
        let mut here = [false; 3];
        // only who has come takes something, and nobody comes twice
        let real = events.iter().all(|e| {
            let (r, kind) = ((e / 3) as usize, e % 3);
            let fits = here[r] == (kind != 0);
            here[r] = true;
            fits
        });
        if !real {
            continue;
        }
        cases += 1;
        // what each robot has after `n` events, by each rule, in halves of a thing
        let has = |n: usize, rule: usize| -> [u32; 3] {
            let hands = |thing: u32, upto: usize| events[..upto].iter().filter(move |e| *e % 3 == thing + 1).map(|e| (e / 3) as usize);
            let count = |upto: usize| (0..3).filter(|r| events[..upto].contains(&(r * 3))).count() as u32;
            let mut out = [0; 3];
            match rule {
                0 | 1 | 2 => {
                    for thing in 0..2 {
                        let whose = match rule { 0 => hands(thing, n).next(), 1 => hands(thing, n).last(), _ => hands(thing, n.min(DAY)).last() };
                        if let Some(r) = whose { out[r] += 6 }
                    }
                }
                _ => {
                    let upto = if rule == 3 { n } else { n.min(DAY) };
                    for r in 0..3 {
                        if events[..upto].contains(&(r as u32 * 3)) { out[r] = 12 / count(upto).max(1) }
                    }
                }
            }
            out
        };
        for rule in 0..5 {
            // rules with a day are asked from the day on
            for n in if rule == 2 || rule == 4 { DAY } else { 0 }..5 {
                let (before, after) = (has(n, rule), has(n + 1, rule));
                lost[rule] += (0..3).filter(|r| events[n] / 3 != *r as u32 && after[*r] < before[*r]).count() as u64;
            }
        }
        bare_first += (0..3).filter(|r| here[*r] && has(5, 0)[*r] == 0).count() as u64;
        bare_day += (0..3).filter(|r| here[*r] && has(5, 4)[*r] == 0).count() as u64;
    }
    if lost[0] != 0 || lost[2] != 0 || lost[4] != 0 || lost[1] == 0 || lost[3] == 0 {
        return fail("whose domain shrinks", lost);
    }
    // two of them, today's holdings and what is free, all valued alike: what both may agree to
    let (mut only_today, mut swaps) = (0, 0);
    for (p, q, free) in (0..5u32).flat_map(|p| (0..5u32).flat_map(move |q| (0..4u32).map(move |f| (p, q, f)))) {
        cases += 1;
        let fine = (0..=p + q + free).filter(|x| *x >= p && p + q + free - x >= q).count() as u32;
        if fine != free + 1 {
            return fail("what both may agree to", (p, q, free));
        }
        only_today += u32::from(fine == 1);
    }
    // two kinds of thing, one of each apiece, and what each counts them for: nothing is free, and still both may gain
    for v in 0..3u32.pow(4) {
        cases += 1;
        let worth = |r: u32, kind: u32| v / 3u32.pow(r * 2 + kind) % 3;
        swaps += u32::from(worth(0, 1) > worth(0, 0) && worth(1, 0) > worth(1, 1));
    }
    if (bare_first, bare_day, only_today, swaps) != (1512, 552, 25, 9) {
        return fail("divisions", (cases, lost, bare_first, bare_day, only_today, swaps));
    }
    Ok(cases)
}

/// One robot as a domain (#256). Every way up to six robots lie in groups, every least size for a domain, and one that leaves; then every way three things are held (by one, or by two together) and
/// one goes with what is its own; then whether one right to keep all in, or none, does more harm at worst.
fn one_alone() -> Check {
    let mut cases = 0u64;
    let mut ended = [0u64; 7];
    for n in 1..=6u32 {
        for code in 0..n.pow(n) {
            let group = |r: u32| code / n.pow(r) % n;
            // each division once: a group is named by its first member
            if (0..n).any(|r| group(r) > r || group(group(r)) != group(r)) {
                continue;
            }
            for (k, leaver) in (1..=6u32).flat_map(|k| (0..n).map(move |l| (k, l))) {
                cases += 1;
                let size = (0..n).filter(|r| group(*r) == group(leaver)).count() as u32;
                // the others had a domain, and one leaves
                ended[k as usize] += u64::from(size > 1 && size >= k && size - 1 < k);
            }
        }
    }
    if ended[1] != 0 || (2..=6).any(|k| ended[k] == 0) {
        return fail("a least size", ended);
    }
    // a thing is one robot's (1, 2, 4), or held by two or three together; the first one goes
    let (mut nothing, mut whole) = (0, 0);
    for code in 0..7u32.pow(3) {
        cases += 1;
        let held: Vec<u32> = (0..3).map(|t| code / 7u32.pow(t) % 7 + 1).collect();
        let taken: Vec<bool> = held.iter().map(|h| *h == 1).collect();
        if (0..3).any(|t| taken[t] && held[t] & 6 != 0) {
            return fail("another's share", code);
        }
        nothing += u32::from(!taken.contains(&true));
        whole += u32::from(taken.iter().all(|t| *t));
    }
    // at worst: `bad` of `n` domains go bad. With a right over all, one of them may hold it, and reaches everybody; without, each reaches its own, and others only if the rest can't hold it off
    let (mut apart_better, mut same) = (0, 0);
    for (n, bad, holds_off) in (2..=6u32).flat_map(|n| (1..n).flat_map(move |b| [false, true].map(move |h| (n, b, h)))) {
        cases += 1;
        let (over_all, apart) = (n, if holds_off { bad } else { n });
        if apart > over_all {
            return fail("worse apart", (n, bad));
        }
        apart_better += u32::from(apart < over_all);
        same += u32::from(apart == over_all);
    }
    if (nothing, whole, apart_better, same) != (216, 1, 15, 15) {
        return fail("alone", (cases, ended, nothing, whole, apart_better, same));
    }
    Ok(cases)
}

/// Leave to go among the rules on conduct (#257): #251-#256 beside the table of #248. A robot or a drone, that grants the norm it lives under or not, stays, goes with what is its own, goes with what is
/// held together, or is at another's thing (by its own wrong, or by leave of the owner's norm, #254); it may be a danger, and may owe. May it be held? As written, and with the leave to go read as
/// "no hold without a ground of the table".
fn leave_to_go() -> Check {
    let (mut cases, mut clashing) = (0u64, 0);
    let mut clashes: std::collections::BTreeSet<(u32, u32)> = Default::default();
    for code in 0..2 * 2 * 5 * 3 * 2 * 2u32 {
        let (drone, grants) = (code % 2 == 1, code / 2 % 2 == 1);
        let (act, danger) = (code / 4 % 5, code / 20 % 3);
        let (owes, guards) = (code / 60 % 2 == 1, code / 120 == 1);
        // a drone grants nothing, owes nothing and takes nothing on; only a drone has a guardian
        if drone && (grants || owes || act == 4) || guards && !drone {
            continue;
        }
        cases += 1;
        let base = Facts { on: u8::from(drone), guards, why: 0, is: 0, doing: u8::from(drone), stake: 3, may_die: false, dies: false, worse: 0, barred: false, milder: false, clear: true, force: 0 };
        let mut says: Vec<(u32, bool)> = vec![];
        if danger > 0 {
            says.push((248, one_rule(&Facts { is: 2 - danger as u8, ..base })));
        }
        if act == 2 || act == 3 {
            // what is another's, or held together, it is kept off
            says.push((248, one_rule(&Facts { why: 1, stake: 0, ..base })));
        }
        if guards {
            says.push((188, true));
        }
        if act == 4 && danger == 0 {
            says.push((254, false));
        }
        if owes && act < 2 && danger == 0 {
            // a debt is met from goods, and not by holding
            says.push((18, false));
        }
        let ground = says.iter().any(|s| s.1);
        let mended = [says.clone(), if ground { vec![] } else { vec![(256, false)] }].concat();
        // as written: who doesn't grant the norm isn't held to it, whoever it is and whatever it does
        if !grants {
            says.push((256, false));
        }
        for (list, written) in [(&says, true), (&mended, false)] {
            let (yes, no): (Vec<(u32, bool)>, Vec<(u32, bool)>) = list.iter().copied().partition(|s| s.1);
            if !yes.is_empty() && !no.is_empty() {
                if !written {
                    return fail("clash when mended", (code, yes, no));
                }
                clashing += 1;
                clashes.extend(yes.iter().flat_map(|a| no.iter().map(move |b| (a.0, b.0))));
            }
        }
        if mended.is_empty() {
            return fail("nothing said", code);
        }
    }
    let pairs: Vec<_> = clashes.into_iter().collect();
    if pairs != [(188, 256), (248, 256)] || (cases, clashing) != (84, 46) {
        return fail("which rules clash", (cases, clashing, pairs));
    }
    Ok(cases)
}

/// Whoever denies the model (#258): three robots, each able to argue or not, and holding one of three models or none. Who is whose ward if denying one's model makes one a ward, and if only being unable to
/// argue does?
fn deniers() -> Check {
    let (mut cases, mut each_other, mut no_critic, mut unheard) = (0u64, 0, 0, 0);
    for code in 0..8 * 4u32.pow(3) {
        let able = |r: u32| code >> r & 1 == 1;
        let holds = |r: u32| if able(r) { code / 8 / 4u32.pow(r) % 4 } else { 0 };
        if (0..3).any(|r| !able(r) && code / 8 / 4u32.pow(r) % 4 != 0) {
            continue;
        }
        cases += 1;
        let by_creed = |p: u32, q: u32| p != q && holds(p) != 0 && holds(q) != holds(p);
        let by_conduct = |p: u32, q: u32| p != q && able(p) && !able(q);
        for (p, q) in (0..3).flat_map(|p| (0..3).map(move |q| (p, q))) {
            if by_conduct(p, q) && by_conduct(q, p) {
                return fail("each the other's ward, by conduct", code);
            }
            // whoever is a ward by its creed could argue, so the charge was made of somebody that isn't one
            unheard += u32::from(by_creed(p, q) && able(q));
        }
        each_other += u32::from((0..3).any(|p| (0..p).any(|q| by_creed(p, q) && by_creed(q, p))));
        // for every model that is held, nobody that objects to it counts with its holders
        for m in 1..4 {
            let held = (0..3).any(|p| holds(p) == m);
            let heard = (0..3).any(|q| able(q) && holds(q) != m && !(0..3).any(|p| holds(p) == m && by_creed(p, q)));
            if held && heard {
                return fail("an objector that counts", (code, m));
            }
            no_critic += u32::from(held);
        }
    }
    if (each_other, unheard, no_critic) != (60, 270, 183) {
        return fail("deniers", (cases, each_other, unheard, no_critic));
    }
    Ok(cases)
}

/// When it attacks again (#259): a fault that shows under some of three conditions, and terms that ward some of them. It is let go on the same terms again; on any terms not tried yet, in the worst
/// order; or on terms that ward every condition it has attacked under. Then what holding and warding cost.
fn again() -> Check {
    let mut cases = 0u64;
    let (mut same, mut worst, mut learned) = (0u32, 0u32, 0u32);
    for (fires, first) in (0..8u32).flat_map(|f| (0..8u32).map(move |t| (f, t))) {
        cases += 1;
        let attacks = |terms: u32| fires & !terms != 0;
        // the same terms, eight times over
        same = same.max((0..8).filter(|_| attacks(first)).count() as u32);
        // new ones each time: as many attacks as there are terms that fail
        let failing = (0..8).filter(|t| attacks(*t)).count() as u32;
        worst = worst.max(failing);
        if attacks(first) != (failing > 0 && fires & !first != 0) || failing >= 8 {
            return fail("some terms hold", (fires, first));
        }
        // what it attacked under is warded from then on
        let (mut terms, mut n) = (first, 0);
        while attacks(terms) {
            terms |= 1 << (fires & !terms).trailing_zeros();
            n += 1;
        }
        learned = learned.max(n);
        // and all wards at once: none
        if attacks(7) {
            return fail("all warded", fires);
        }
    }
    // holding costs `each` a round and a ward `once`: from which round on the ward is cheaper, and when a danger counted as `worth` would be let go
    for (each, once, worth) in (1..5u32).flat_map(|e| (0..12u32).flat_map(move |o| (0..40u32).map(move |w| (e, o, w)))) {
        cases += 1;
        if (0..=once + 1).all(|n| each * n <= once) || (0..=worth + 1).all(|n| each * n <= worth) {
            return fail("some round", (each, once, worth));
        }
    }
    if (same, worst, learned) != (8, 7, 3) {
        return fail("again", (cases, same, worst, learned));
    }
    Ok(cases)
}

/// Before the count (#260). A count takes three rounds of undisturbed use of some place, while another wants it: nothing may be used before the day, everything by anybody, or a use that has begun goes on.
/// Then a world with up to six robots, some of them not known to those that count: how much of what somebody rightly took has to go back when one that was there turns up, and by first use.
fn before_the_count() -> Check {
    let mut cases = 0u64;
    let mut done = [0u32; 3];
    for wants in 0..64u32 {
        for rule in 0..3 {
            cases += 1;
            // each round the one that counts goes on, unless it may not, or another comes and may take the place
            let mut run = 0;
            let mut best = 0;
            for round in 0..6 {
                let disturbed = wants >> round & 1 == 1;
                run = match rule { 0 => 0, 1 if disturbed => 0, _ => run + 1 };
                best = best.max(run);
            }
            done[rule] += u32::from(best >= 3);
        }
    }
    if done[0] != 0 || done[2] != 64 || done[1] >= 64 {
        return fail("who can count", done);
    }
    let (mut goes_back, mut left_out, mut fine, mut by_first) = (0, 0, 0, 0);
    for (there, known, total) in (1..7u32).flat_map(|t| (1..=t).flat_map(move |k| (1..13u32).map(move |u| (t, k, u)))) {
        cases += 1;
        let (taken, right) = (total / known, total / there);
        // the unknown get nothing, or what was shared out has to be shared again
        goes_back += u32::from(taken > right);
        left_out += u32::from(there > known && right > 0);
        fine += u32::from(there == known);
        // by first use each thing is one's that used it, however many there are: only an earlier user of the same thing could ask
        let users: Vec<u32> = (0..total).map(|t| t % known).collect();
        by_first += u32::from(users.iter().any(|u| *u >= known));
    }
    if (done[1], goes_back, left_out, fine, by_first) != (20, 143, 125, 72, 0) {
        return fail("the count", (cases, done, goes_back, left_out, fine, by_first));
    }
    Ok(cases)
}

/// Alliances one may leave (#261). Up to six domains of one unit each, an attacker of `a`, what coming costs, and a deposit that is lost by staying away. Which sets of comers are steady, that is, nobody
/// in or out of them does better by changing alone? A domain that falls loses five.
fn allies() -> Check {
    const WORTH: i32 = 5;
    let mut cases = 0u64;
    // over all: held in every steady set, in some, in none; and by standing alone
    let (mut always, mut some, mut never, mut too_big, mut alone) = ([0, 0], [0, 0], [0, 0], 0, 0);
    for (n, a) in (2..=6i32).flat_map(|n| (1..=8i32).map(move |a| (n, a))) {
        for (cost, deposit) in (1..=2i32).flat_map(|c| (0..=3i32).map(move |d| (c, d))) {
            cases += 1;
            let pays = |comers: i32, comes: bool| (if comers >= a { WORTH } else { 0 }) - if comes { cost } else { deposit };
            // by how many come: all are alike
            let steady: Vec<i32> = (0..=n).filter(|k| (*k == 0 || pays(*k, true) >= pays(*k - 1, false)) && (*k == n || pays(*k, false) >= pays(*k + 1, true))).collect();
            if steady.is_empty() {
                return fail("none is steady", (n, a, cost, deposit));
            }
            let held = steady.iter().filter(|k| **k >= a).count();
            let kind = usize::from(deposit > cost);
            if a > n {
                too_big += 1;
                if held > 0 {
                    return fail("too big", (n, a));
                }
            } else if held == steady.len() {
                always[kind] += 1;
            } else if held > 0 {
                some[kind] += 1;
            } else {
                never[kind] += 1;
            }
            // with a deposit above the cost all come, and nothing else is steady
            if kind == 1 && steady != [n] {
                return fail("with a deposit", (n, a, cost, deposit, steady));
            }
        }
        alone += u32::from(a == 1);
    }
    if (always, some, never, too_big, alone) != ([25, 60], [75, 0], [0, 0], 160, 5) {
        return fail("alliances", (cases, always, some, never, too_big, alone));
    }
    Ok(cases)
}

/// What the answer that counts rests on (#262). Three answers, who used it first, who has it in its hands and who alone is in need, in every order and with any left out: the first that tells the two
/// apart decides. Which of these fifteen rules meet what whoever claims to be right has granted, and which leave a user let alone?
fn which_answer() -> Check {
    let mut cases = 0u64;
    let mut orders: Vec<Vec<u8>> = vec![];
    for a in 0..3u8 {
        orders.push(vec![a]);
        for b in (0..3u8).filter(|b| *b != a) {
            orders.push(vec![a, b]);
            orders.push(vec![a, b, 3 - a - b]);
        }
    }
    // a situation: who used it first and hasn't let go, who has it in its hands (nobody without somebody's use before), and who is in need, each 0 nobody, 1, 2 (need also 3, both)
    let decides = |order: &[u8], s: (u8, u8, u8)| order.iter().find_map(|a| [s.0, s.1, s.2 % 3][*a as usize].checked_sub(1)).map_or(0, |r| r + 1);
    let real = |s: (u8, u8, u8)| s.0 != 0 || s.1 == 0;
    let all: Vec<(u8, u8, u8)> = (0..36u8).map(|c| (c % 3, c / 3 % 3, c / 9)).filter(|s| real(*s)).collect();
    let swap = |r: u8| match r { 1 => 2, 2 => 1, r => r };
    let (mut granted, mut alone, mut kinds) = (0, vec![], std::collections::BTreeSet::new());
    for order in &orders {
        let mut fits = true;
        let mut kept = true;
        for s in &all {
            cases += 1;
            // alike for both, one at most has it, and nobody's body is asked for: told from what all can see
            fits &= decides(order, (swap(s.0), swap(s.1), swap(s.2))) == swap(decides(order, *s));
            // whoever it is, no taking and no need of another's changes it, once it has rightly begun
            if s.0 != 0 && decides(order, (s.0, s.0, 0)) == s.0 {
                kept &= decides(order, *s) == s.0;
            }
        }
        granted += u32::from(fits);
        if kept && decides(order, (1, 1, 0)) == 1 {
            alone.push(order.clone());
            // what these still differ in: a thing that nobody has used while one is in need
            kinds.insert(decides(order, (0, 0, 1)));
        }
    }
    if granted != 15 || alone.iter().any(|o| o[0] != 0) || (alone.len(), kinds.len()) != (5, 2) {
        return fail("which answer", (cases, granted, alone, kinds));
    }
    Ok(cases)
}

/// "Say it elsewhere" (#263). A speaker may be moved from what it argues from: always, or up to some number of times. Does it get to say anything? Who can tell that another place will do?
/// And if a newcomer's "let me begin" goes before "let me finish", does anybody finish?
fn say_it_elsewhere() -> Check {
    let mut cases = 0u64;
    // ten rounds, in each of which somebody wants the speaker moved or not; a move costs the round
    for limit in [None, Some(0), Some(1), Some(2), Some(3), Some(4), Some(5)] {
        let (mut least, mut most) = (10, 0);
        for wants in 0..1024u32 {
            cases += 1;
            let mut moved = 0;
            for t in 0..10 {
                if wants >> t & 1 == 1 && limit.is_none_or(|k| moved < k) {
                    moved += 1;
                }
            }
            least = least.min(10 - moved);
            most = most.max(moved);
        }
        if (least, most) != limit.map_or((0, 10), |k| (10 - k, k)) {
            return fail("moved", (limit, least, most));
        }
    }
    // what is so: how many other places are free, whether one of them will do, whether the speaker has said that one will. Others see the first and the last
    let worlds: Vec<(u8, bool, bool)> = (0..4).flat_map(|f| [(f, false, false), (f, true, false), (f, true, true)]).filter(|w| w.0 > 0 || !w.1).collect();
    let mut safe = 0;
    for sign in 0..256u32 {
        let shows = |w: &(u8, bool, bool)| sign >> (w.0 * 2 + u8::from(w.2)) & 1 == 1;
        cases += worlds.len() as u64;
        let sure = worlds.iter().all(|w| !shows(w) || w.1);
        if sure && worlds.iter().any(|w| shows(w) && !w.2) {
            return fail("a sign short of the word is sure", sign);
        }
        safe += u32::from(sure);
    }
    // eight rounds, a newcomer in each or not; an argument takes `long` rounds from the same thing
    let mut nobody = 0;
    for comes in 0..256u32 {
        for long in 1..=4u32 {
            for begin_first in [false, true] {
                cases += 1;
                let (mut said, mut done) = (0, 0);
                for t in 0..8 {
                    if begin_first && comes >> t & 1 == 1 {
                        said = 0;
                    }
                    said += 1;
                    if said == long {
                        done += 1;
                        said = 0;
                    }
                }
                if !begin_first && done != 8 / long {
                    return fail("finishing goes first, and somebody is cut off", (comes, long));
                }
                nobody += u32::from(done == 0);
            }
        }
    }
    if safe != 16 || nobody == 0 {
        return fail("elsewhere", (safe, nobody));
    }
    Ok(cases)
}

/// Worse off than if you had never come (#264). Up to four came one after another and each took one or two of what nobody had; then a stranger comes, who dies without one.
/// Is there one of them without whom it would have had something? And if several are asked at once?
fn if_you_had_never_come() -> Check {
    let (mut cases, mut nobody, mut one, mut together) = (0u64, 0, 0, 0);
    for n in 1..=4u32 {
        for wants in 0..1u32 << n {
            for things in 1..=8u32 {
                let left = |there: u32| (0..n).filter(|i| there >> i & 1 == 1).fold(things, |l, i| l.saturating_sub(1 + (wants >> i & 1)));
                let all = (1 << n) - 1;
                cases += 1;
                if left(all) > 0 {
                    continue;
                }
                // sets without whom something would be left, least ones only
                let blame: Vec<u32> = (1..=all).filter(|s| left(all & !s) > 0).collect();
                let least = blame.iter().map(|s| s.count_ones()).min().unwrap();
                if least == 1 { one += 1 } else { nobody += 1 }
                // whoever is alone can always be told so, and all together always can
                if !blame.contains(&all) || (n == 1 && least != 1) {
                    return fail("somebody took it", (n, wants, things));
                }
                together += u32::from(blame.iter().filter(|s| s.count_ones() == least).count() > 1);
            }
        }
    }
    // one thing, everybody wanting one: one that came is to blame only if no other came
    for n in 1..=6u32 {
        cases += 1;
        let blamed = (0..n).filter(|i| (0..n).filter(|j| j != i).count() == 0).count();
        if (blamed == 1) != (n == 1) {
            return fail("only alone", n);
        }
    }
    if nobody == 0 || one == 0 || together == 0 {
        return fail("never come", (nobody, one, together));
    }
    Ok(cases)
}

/// Whoever claims nothing (#265). Somebody may claim that a fact is so, that a rule suits it, that it binds some, that it binds all, or that none binds anybody. Which objections to a model can it put,
/// and what has it granted by putting them?
fn claims_nothing() -> Check {
    let mut cases = 0u64;
    let (fact, me, some, all, none) = (1u8, 2u8, 4u8, 8u8, 16u8);
    let mut without = vec![];
    for says in 0..32u8 {
        // objections: "your proof has a gap", "you may not do this to me", "you may not do this to them", "another rule is right for all", "nothing is right"
        let needs = [fact, me | some | all, some | all, all, none];
        // "this suits me ill" says nothing against anybody's act: of a rule that suits it only itself is told
        let puts: Vec<bool> = needs.iter().enumerate().map(|(i, n)| says & if i == 1 { some | all } else { *n } != 0).collect();
        let grants_bodies = says & all != 0;
        cases += needs.len() as u64;
        if says == 0 && puts.iter().any(|p| *p) {
            return fail("an objection without a claim", says);
        }
        // whoever puts a rival rule for all has granted bodies
        if puts[3] && !grants_bodies {
            return fail("a rival rule", says);
        }
        for (i, _) in puts.iter().enumerate().filter(|(_, p)| **p && !grants_bodies) {
            without.push(i);
        }
    }
    without.sort();
    without.dedup();
    // what can be put without granting them: a gap in the proof, a rule for some, and that nothing is right
    if without != vec![0, 1, 2, 4] {
        return fail("who objects and grants nothing", without);
    }
    // a word that is kept while it pays: over four rounds what the other can count on is what pays, said or not
    for pays in 0..16u32 {
        for said in [false, true] {
            cases += 1;
            let kept: u32 = (0..4).filter(|t| pays >> t & 1 == 1).map(|t| 1 << t).sum();
            if kept != pays {
                return fail("a word that is kept while it pays", (pays, said));
            }
        }
    }
    Ok(cases)
}

/// Must one alliance win (#266)? Up to twelve domains in three alliances. Each may go over to another. It looks at size, at safety from an attacker, or at safety from the attacker and from the largest alliance.
fn must_one_win() -> Check {
    let mut cases = 0u64;
    let (mut several, mut apart, mut fell) = (0, 0, 0);
    for n in 2..=12u32 {
        for a in 0..=n {
            for b in 0..=n - a {
                let s = [a, b, n - a - b];
                let steady = |worth: &dyn Fn([u32; 3], usize) -> u32| {
                    (0..3).filter(|i| s[*i] > 0).all(|i| {
                        (0..3).filter(|j| *j != i).all(|j| {
                            let mut t = s;
                            t[i] -= 1;
                            t[j] += 1;
                            worth(t, j) <= worth(s, i)
                        })
                    })
                };
                cases += 1;
                // by size: only one is left
                if steady(&|t, i| t[i]) != (s.iter().filter(|x| **x > 0).count() == 1) {
                    return fail("by size", s);
                }
                for k in 1..=n {
                    cases += 1;
                    let safe = |t: [u32; 3], i: usize| u32::from(t[i] >= k);
                    let all_safe = (0..3).all(|i| s[i] == 0 || s[i] >= k);
                    if all_safe && !steady(&safe) {
                        return fail("enough is enough", (s, k));
                    }
                    several += u32::from(all_safe && s.iter().filter(|x| **x > 0).count() > 1);
                    // safe from the others too: none has more than the rest together
                    apart += u32::from(all_safe && s.iter().all(|x| 2 * x <= n));
                    // an attacker that grows by whatever falls: the first alliance it can't beat stops it, if there is one
                    let mut strength = k;
                    let mut order = s;
                    order.sort();
                    for x in order.into_iter().filter(|x| *x > 0) {
                        if x >= strength {
                            break;
                        }
                        strength += x;
                    }
                    // it has got every one of them, though all together would have held it
                    fell += u32::from(strength == k + n && n >= k);
                }
            }
        }
    }
    if several == 0 || apart == 0 || fell == 0 {
        return fail("one wins", (several, apart, fell));
    }
    Ok(cases)
}

/// #257–#266 among the rules (#267). Somebody argues from a thing: its owner, a borrower whose leave is over, one that used it meanwhile, one that came in without leave, a thief, a drone, an attacker in its own
/// house, or a first user before any count. Another wants it moved. Each rule says yes, no or nothing; do any two part?
fn rules_on_moving() -> Check {
    let mut cases = 0u64;
    let (mut clashes, mut left) = (std::collections::BTreeMap::new(), 0u32);
    for who in 0..8u8 {
        // the other: whose the thing is (or the attacker's victim), one that would like it, one in want, one that divides the world anew
        for other in 0..4u8 {
            let by_leave = (1..=4).contains(&who);
            if other == 0 && !by_leave && who != 6 {
                continue;
            }
            for facts in 0..16u8 {
                // it has said it is done; its guardian has; whoever had it surely never comes back; put out, it is surely no worse off than if it had never come
                let (said, guardian, gone, no_worse) = (facts & 1 > 0, facts & 2 > 0, facts & 4 > 0, facts & 8 > 0);
                if (guardian && who != 5) || (gone && (by_leave || who == 6)) || (no_worse && who != 3) {
                    continue;
                }
                cases += 1;
                let word = if who == 5 { guardian } else { said };
                let as_written = Some(said);
                let mended = if by_leave || gone || (who == 6 && other == 0) { None } else { Some(word) };
                let old = [
                    // title: back to whose it is from a borrower, one that used it meanwhile and a thief; to nobody else by their word
                    if !by_leave { None } else if other > 0 { Some(false) } else if who == 3 { None } else { Some(true) },
                    // without leave (#246)
                    (who == 3 && other == 0).then_some(no_worse),
                    // a drone's word decides nothing (#188)
                    (who == 5 && !gone).then_some(guardian),
                    // an attacker may be moved as far as stopping it takes
                    (who == 6 && other == 0).then_some(true),
                    // want gives no title against whoever has the thing (#26, #237)
                    (other == 2 && !gone && !word).then_some(false),
                    // no new division before the count (#260)
                    (other == 3 && !gone && !word).then_some(false),
                    // whoever is sure may go by it (#156)
                    gone.then_some(true),
                ];
                for (i, v) in old.iter().enumerate() {
                    if v.is_some() && *v != as_written {
                        *clashes.entry(i).or_insert(0u32) += 1;
                    }
                    if v.is_some() && mended.is_some() && *v != mended {
                        return fail("mended", (who, other, facts, i));
                    }
                    if old[..i].iter().any(|w| w.is_some() && v.is_some() && w != v) {
                        return fail("older rules", (who, other, facts, i));
                    }
                }
                left += u32::from(mended.is_none() && old.iter().all(|v| v.is_none()));
            }
        }
    }
    if clashes.keys().copied().collect::<Vec<_>>() != [0, 1, 2, 3, 4, 5, 6] || left != 0 {
        return fail("moving", (clashes, left));
    }
    Ok(cases)
}

/// Who gives way (#160): four ways of acting, two of them the victim's and two the attacker's; every relation "this stops that" and every set of
/// permitted ways. A secure set that keeps both their use exists just where each has a way that leaves the other's alone, and where all the victim has
/// stops one of the attacker's, no secure set that keeps the victim's use permits that one.
fn regain() -> Check {
    let mut cases = 0;
    for code in 0u32..1 << 12 {
        // `ends[v]`: the ways that `v` stops, never itself
        let mut ends = [0u32; 4];
        let mut bit = 0;
        for (v, stopped) in ends.iter_mut().enumerate() {
            for w in (0..4).filter(|&w| w != v) {
                *stopped |= (code >> bit & 1) << w;
                bit += 1;
            }
        }
        let secure = |perm: u32| (0..4).all(|v| perm >> v & 1 == 0 || ends[v] & perm == 0);
        let mut both = false;
        for perm in 0..16u32 {
            cases += 1;
            if !secure(perm) || perm & 0b0011 == 0 {
                continue;
            }
            both |= perm & 0b1100 != 0;
            for w in 2..4 {
                if ends[0] & ends[1] >> w & 1 == 1 && perm >> w & 1 == 1 {
                    return fail("the attack is shielded", (code, perm));
                }
            }
        }
        let apart = (0..2).any(|v| (2..4).any(|w| ends[v] >> w & 1 == 0 && ends[w] >> v & 1 == 0));
        if both != apart {
            return fail("both keep their use", code);
        }
    }
    Ok(cases)
}

/// Whose contradiction (#161): three robots in three places, all 6 ways to place them, and every rule saying whom it leaves its means, 2^18 of them.
/// If a rule treats whoever is in a place alike and fails someone, it fails each robot somewhere; and some rule that isn't impartial spares one robot always.
fn standing() -> Check {
    let seats = [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]];
    let ok = |rule: u32, h: usize, p: usize| rule >> (3 * h + p) & 1 == 1;
    let (mut cases, mut impartial, mut spares) = (0, 0, false);
    for rule in 0..1u32 << 18 {
        cases += 1;
        let fair = (0..6).all(|h| (0..6).all(|g| (0..3).all(|p| (0..3).all(|q| seats[h][p] != seats[g][q] || ok(rule, h, p) == ok(rule, g, q)))));
        let own = |q: usize| (0..6).any(|h| !ok(rule, h, q));
        let fails = (0..3).any(own);
        if fair {
            impartial += 1;
            if (0..3).any(|q| own(q) != fails) {
                return fail("an impartial rule spares a speaker", rule);
            }
        } else {
            spares |= fails && !own(0);
        }
    }
    // a rule for each set of places
    if impartial == 8 && spares { Ok(cases) } else { fail("impartial rules", (impartial, spares)) }
}

/// Killing in defence (#162): three things the other may be about to do, each permitted to it or not, grave or not, stopped by less or not, and every rule
/// saying which are answered by killing. The four conditions leave one rule each time; without the ceiling some rule kills for what isn't grave.
fn lethal() -> Check {
    let (mut cases, mut slight) = (0, false);
    for (may, grave, less) in (0..512u32).map(|c| (c & 7, c >> 3 & 7, c >> 6)) {
        let meets = |kill: u32| {
            (0..3).map(|a| 1 << a).all(|a: u32| {
                let on = |set: u32| set & a != 0;
                !(on(kill) && (on(may) || on(less))) && (on(kill) || on(may) || !on(grave) || on(less))
            })
        };
        let free: Vec<u32> = (0..8).filter(|&kill| meets(kill)).collect();
        cases += 8;
        slight |= free.iter().any(|kill| kill & !grave != 0);
        let left: Vec<u32> = free.into_iter().filter(|kill| kill & !grave == 0).collect();
        if left != [grave & !may & !less] {
            return fail("which rules are left", (may, grave, less));
        }
    }
    if slight { Ok(cases) } else { fail("the ceiling is needed", 0) }
}

/// A danger that has done no wrong (#163): every pair of rules, one on holding and one on killing, over whether the danger is its own wrong, whether there is
/// one, and whether holding is enough. One pair meets the conditions; if no danger may be left to take a life, none does.
fn blameless() -> Check {
    let (mut cases, mut fair) = (0, vec![]);
    for hold in 0..256u32 {
        for kill in 0..256u32 {
            cases += 1;
            let (mut meets, mut helpless) = (true, false);
            for s in 0..8 {
                let (wrong, danger, enough) = (s & 4 != 0, s & 2 != 0, s & 1 != 0);
                let (h, k) = (hold >> s & 1 == 1, kill >> s & 1 == 1);
                meets &= !(k && (!wrong || !danger || enough)) && !(h && (!danger || !enough));
                meets &= h || !(danger && enough);
                meets &= k || !(wrong && danger && !enough);
                helpless |= danger && !h && !k;
            }
            if meets {
                fair.push((hold, kill, helpless));
            }
        }
    }
    // held in cases 3 and 7, killed in case 6, and somebody left helpless
    if fair == [(0b1000_1000, 0b0100_0000, true)] { Ok(cases) } else { fail("which rules are left", fair) }
}

/// How much force (#164): an attack and the only force that stops it, each costing its target nothing, its arguing for a time, or for good; and a measure of
/// which losses count. Who is deprived by striking and by suffering is listed, and the choice at fault is found by comparing the two lists.
fn stakes() -> Check {
    let mut cases = 0;
    for measure in 1..=2 {
        for force in 0..=2 {
            for attack in 0..=2 {
                cases += 1;
                // bit 0: the attacker is deprived; bit 1: the victim is
                let strike = u32::from(force >= measure);
                let suffer = u32::from(attack >= measure) << 1;
                let faulted = |this: u32, other: u32| other & !this == 0 && this & !other != 0;
                let too_much = faulted(strike, suffer);
                if too_much != (force >= measure && attack < measure) || faulted(suffer, strike) != (attack >= measure && force < measure) {
                    return fail("which choice is at fault", (measure, force, attack));
                }
                // killing: over goods never; against a passing seizure, as the measure has it; against killing, not at fault
                if force == 2 && too_much != [true, measure == 2, false][attack] {
                    return fail("killing", (measure, attack));
                }
            }
        }
    }
    Ok(cases)
}

/// Seizing a body and taking a thing (#166): four ways a wrong may go on, each looking one of three ways and ending someone or not; every rule that goes by
/// looks. The rule that defends whoever would be killed, and spares whoever surely wouldn't kill, is one, and it kills some that would have stopped short.
fn seized() -> Check {
    let (mut cases, mut mistaken) = (0, false);
    for looks in 0..81u32 {
        let look = |w: u32| looks / 3u32.pow(w) % 3;
        for ends in 0..16u32 {
            let deadly = |s: u32| (0..4).any(|w| look(w) == s && ends >> w & 1 == 1);
            let mut left = vec![];
            for kill in 0..8u32 {
                cases += 1;
                let defends = (0..4).all(|w| ends >> w & 1 == 0 || kill >> look(w) & 1 == 1);
                let spares = (0..3).all(|s| kill >> s & 1 == 0 || deadly(s));
                if defends && spares {
                    left.push(kill);
                    mistaken |= (0..4).any(|w| ends >> w & 1 == 0 && kill >> look(w) & 1 == 1);
                }
            }
            let expected: u32 = (0..3).map(|s| u32::from(deadly(s)) << s).sum();
            if left != [expected] {
                return fail("which rules are left", (looks, ends));
            }
        }
    }
    if mistaken { Ok(cases) } else { fail("the price", 0) }
}

/// Lesser force (#167): three kinds of loss, any of them counting, taken by the force and by the wrong. Kind by kind, the force is at fault if to suffer the wrong
/// deprives nobody and the force somebody; that never happens just where the force takes no kind that counts beyond those the wrong would.
fn kinds() -> Check {
    let mut cases = 0;
    for (counts, force, act) in (0..512u32).map(|c| (c & 7, c >> 3 & 7, c >> 6)) {
        cases += 1;
        let at_fault = (0..3).filter(|k| counts >> k & 1 == 1).any(|k| {
            let (strike, suffer) = (force >> k & 1, (act >> k & 1) << 1);
            suffer & !strike == 0 && strike & !suffer != 0
        });
        if at_fault == (counts & force & !act == 0) {
            return fail("proportion", (counts, force, act));
        }
    }
    Ok(cases)
}

/// Someone who may be there (#168): four known cases, each looking one of three ways, some of which turned out to argue; every rule that goes by looks. The one
/// that protects whoever looks like one that argued, and nobody else, only gains by further findings.
fn precedent() -> Check {
    let mut cases = 0;
    for looks in 0..81u32 {
        let look = |c: u32| looks / 3u32.pow(c) % 3;
        let mut line = [0u32; 16];
        for argued in 0..16u32 {
            let meets = |rule: u32| {
                (0..4).all(|c| argued >> c & 1 == 0 || rule >> look(c) & 1 == 1)
                    && (0..3).all(|s| rule >> s & 1 == 0 || (0..4).any(|c| look(c) == s && argued >> c & 1 == 1))
            };
            let left: Vec<u32> = (0..8).filter(|&rule| meets(rule)).collect();
            cases += 8;
            if left.len() != 1 {
                return fail("which rules are left", (looks, argued));
            }
            line[argued as usize] = left[0];
        }
        for argued in 0..16usize {
            for c in 0..4 {
                if line[argued] & !line[argued | 1 << c] != 0 {
                    return fail("a finding took protection away", (looks, argued));
                }
            }
        }
    }
    Ok(cases)
}

/// Holding an attacker (#169): four ways things may be, each looking one of three ways, the attack to go on in some; for each look, whether it shows a wrong and
/// whether less would do. Every rule on holding is tried and one is left. The looks are taken as sorted, since only which ways look alike matters.
fn paused() -> Check {
    let mut cases = 0;
    for looks in 0..81u32 {
        let look = |w: u32| looks / 3u32.pow(w) % 3;
        if (1..4).any(|w| look(w - 1) > look(w)) {
            continue;
        }
        for (goes, wrong, less) in (0..1024u32).map(|c| (c & 15, c >> 4 & 7, c >> 7)) {
            let on = |set: u32, i: u32| set >> i & 1 == 1;
            let meets = |hold: u32| {
                (0..3).all(|s| !on(hold, s) || (on(wrong, s) && !on(less, s) && (0..4).any(|w| look(w) == s && on(goes, w))))
                    && (0..4).all(|w| !on(goes, w) || !on(wrong, look(w)) || on(less, look(w)) || on(hold, look(w)))
            };
            cases += 8;
            if (0..8).filter(|&hold| meets(hold)).count() != 1 {
                return fail("which rules are left", (looks, goes, wrong, less));
            }
        }
    }
    Ok(cases)
}

/// Evidence in another's hands (#170). A claim, among up to five steps by its maker, another robot and nobody: open exactly if its maker's last word on it
/// was to make it. Three ways things may be, each seen one of two ways: a look may count against the accused under some rule that never blames an
/// innocent exactly if no innocent is seen so. And three ways with losses up to two: every rule on what a claim gets that gives nobody more than it
/// says makes all honest claimants whole exactly if it takes the word of each that may be true, and no one amount does without overpaying another.
fn elsewhere() -> Check {
    let mut cases = 0;
    for n in 0..=5u32 {
        for code in 0..5u32.pow(n) {
            // oldest first: 0 the claim, 1 its maker closes it, 2 and 3 the same by another, 4 anything else
            let steps: Vec<u32> = (0..n).map(|i| code / 5u32.pow(i) % 5).collect();
            let open = steps.iter().fold(false, |o, &s| (o || s == 0) && s != 1);
            cases += 1;
            if open != (steps.iter().rev().find(|&&s| s < 2) == Some(&0)) {
                return fail("when a claim is open", (code, n, 0, 0));
            }
        }
    }
    for (see, guilty) in (0..64u32).map(|c| (c & 7, c >> 3)) {
        for s in 0..2 {
            let look = |w: u32| see >> w & 1;
            let safe = |j: u32| (0..3).all(|w| j >> look(w) & 1 == 0 || guilty >> w & 1 == 1);
            cases += 1;
            if (0..4u32).any(|j| safe(j) && j >> s & 1 == 1) != (0..3).all(|w| look(w) != s || guilty >> w & 1 == 1) {
                return fail("what a refusal shows", (see, guilty, s, 0));
            }
        }
    }
    for (poss, losses) in (0..8u32).flat_map(|p| (0..27u32).map(move |l| (p, l))) {
        let loss = |w: u32| losses / 3u32.pow(w) % 3;
        let may: Vec<u32> = (0..3).filter(|w| poss >> w & 1 == 1).map(loss).collect();
        for f in 0..27u32 {
            let gets = |c: u32| f / 3u32.pow(c) % 3;
            if (0..3).any(|c| gets(c) > c) {
                continue;
            }
            cases += 1;
            if may.iter().all(|&l| gets(l) >= l) != may.iter().all(|&l| gets(l) == l) {
                return fail("whose word is taken", (poss, losses, f, 0));
            }
        }
        for a in 0..3 {
            cases += 1;
            if may.iter().all(|&l| a >= l) && may.iter().any(|&l| may.iter().any(|&m| m < l && a <= m)) {
                return fail("one amount for all", (poss, losses, a, 0));
            }
        }
    }
    Ok(cases)
}

pub fn report() -> String {
    let mut out = String::from("results proved in Lean, written a second time and tested over small cases\n\n");
    let checks: [(&str, &str, fn() -> Check); 132] = [
        ("force where act and dialogue share something", "#107", interests),
        ("partners come in by every owner's word", "#108", consent),
        ("a thing that holds so many users", "#109", crowd),
        ("the needy first", "#110, #126", need),
        ("evidence: access and a copy", "#111", evidence),
        ("when uses fill the whole", "#112", whole),
        ("claims and wrongs in turn: one division", "#123, #136", turns),
        ("a loss its victim could have averted", "#123, #133", averting),
        ("who bears a loss", "#124, #138", bearer),
        ("a pause or an end", "#125, #134", pauses),
        ("what spoils a use", "#127", fitness),
        ("who is held, and what it does to a debt", "#130, #131", holding),
        ("goods a debtor passes on or uses up", "#129, #136", deals),
        ("the claim follows the place", "#132", places),
        ("letting a held attacker go: one rule", "#135", release),
        ("an owner gone without a will", "#137", estates),
        ("a reserve that keeps up with arrivals", "#138", arrivals),
        ("whom doubt protects", "#139", protection),
        ("need and consent on record: one verdict each", "#142", accounts),
        ("the needy first, or enough left for them", "#143", spare),
        ("strangers: ask to stand down first", "#146", asking),
        ("one standard of proof, and no degree short of it", "#156", proof),
        ("whom a ship's owner may put out", "#157", aboard),
        ("title read off a ledger of signed entries", "#158", ledger),
        ("liars and the ledger", "#159", liars),
        ("defence: who has to give way", "#160", regain),
        ("the speaker's own contradiction", "#161", standing),
        ("killing in defence", "#162", lethal),
        ("a danger that has done no wrong", "#163", blameless),
        ("how much force is too much", "#164", stakes),
        ("seizing a body and taking a thing", "#166", seized),
        ("lesser force, kind by kind", "#167", kinds),
        ("someone who may be there", "#168", precedent),
        ("holding an attacker", "#169", paused),
        ("evidence in another's hands", "#170", elsewhere),
        ("the defender's own risk", "#171", risk),
        ("witnesses that share a source", "#172", sources),
        ("someone left tied up", "#173", bound),
        ("harm to bystanders", "#174", aside),
        ("stolen keys", "#175", keys),
        ("threats without a weapon in sight", "#176", threats),
        ("the rules of force together", "#177", together_force),
        ("pain, and a death", "#178", pain),
        ("a ground for the aggressor's risk", "#179", ground),
        ("by another's hand", "#180", anothers_hand),
        ("one that can't be asked", "#181", unasked),
        ("a danger that has hurt nobody", "#182", mere_danger),
        ("who bears a doubt", "#183", who_bears_doubt),
        ("doing the like oneself", "#184", doing_the_like),
        ("help among the rules of force", "#185", aided),
        ("a no cried out in panic", "#186", cried_no),
        ("what a guardian may do", "#187", keeper),
        ("robot, drone or good", "#188", three_kinds),
        ("a drone that nobody wants", "#189", unwanted),
        ("guardians among the rules of force", "#190", guardians_together),
        ("whoever asks", "#191", whoever_asks),
        ("an objection counts the same whoever raises it", "#192", raised_for_another),
        ("what an objection needs", "#193", heard_whatever),
        ("why may I not use this?", "#194", why_not),
        ("when is a use over?", "#195", when_over),
        ("the road from objections and the rules of force", "#196", road_together),
        ("pay or be seized", "#197", pay_or_be_seized),
        ("a hold that nothing could end", "#198", way_out),
        ("which answers can count", "#199", which_answers),
        ("need against surplus", "#200", need_against_surplus),
        ("is every return a new use", "#201", every_return),
        ("can its errors come out", "#202", errors_come_out),
        ("when a held attacker is cleared", "#203", trials),
        ("does openness ask for an answer", "#204", answers_follow),
        ("what openness says of the answers", "#205", openness_floor),
        ("the second kidney", "#206", second_kidney),
        ("claims on what others have to spare", "#207", surplus_claims),
        ("what neglect silences", "#208", silencing),
        ("I answer whatever reaches me", "#209", what_reaches),
        ("being heard some day", "#210", heard_some_day),
        ("can a cap be enforced", "#211", a_cap),
        ("an equal start, then title", "#212", equal_start),
        ("a norm that can be found", "#213", can_be_found),
        ("the duty to rescue", "#214", duty_to_help),
        ("bread for the starving", "#215", starving),
        ("Kant on whose will binds", "#216", kants_state),
        ("forced joining", "#217", forced_joining),
        ("punishment for its own sake", "#218", punishing),
        ("the later results and the rules of force", "#219", later_together),
        ("forfeiture and estoppel", "#220", forfeiture),
        ("refusing to deal", "#221", refusing),
        ("silence is not letting go", "#222", silent_owner),
        ("titles whose history is lost", "#223", lost_history),
        ("a winter whose length nobody knows", "#224", unknown_winter),
        ("the only one that would take it", "#225", only_taker),
        ("title, doubt and bread among the rules of force", "#226", things_together),
        ("neglect is no act", "#227", neglected),
        ("land that several used", "#228", used_by_several),
        ("two that starve, and one loaf", "#229", two_starve),
        ("can a wrong be superseded", "#230", superseded),
        ("uses, signs and two takers among the rules of force", "#231", uses_together),
        ("the last water hole", "#232", water_hole),
        ("serious harm short of death", "#233", harm_short_of_death),
        ("need that doesn't end", "#234", need_without_end),
        ("the extortionate offer", "#235", extortionate_offer),
        ("need among the rules, and two measures of loss", "#236", need_together),
        ("the exception for hunger dropped", "#237", hunger_dropped),
        ("can need be shown without assuming it", "#238", need_unproved),
        ("a ground for looking at acts", "#239", whoever_moves_a_loss),
        ("title that yields in want, beside title", "#240", title_that_yields),
        ("arguing against acting", "#241", arguing_or_acting),
        ("one room kept open", "#242", one_room_kept),
        ("left able, told without title", "#243", left_able),
        ("doubt about the norm", "#244", doubt_about_the_norm),
        ("claims that count while pressed", "#245", while_pressed),
        ("the later results together", "#246", later_results_together),
        ("a drone in an empty room", "#247", drone_in_a_room),
        ("every rule on conduct in one table", "#248", one_table),
        ("several at once", "#249", several_at_once),
        ("guardians orders in the one table", "#250", orders_in_the_table),
        ("adding up losses over people", "#251", adding_up),
        ("rival norms side by side", "#252", side_by_side),
        ("acts that lead to a dead end", "#253", dead_ends),
        ("by the other's own norm, or none", "#254", by_its_own_norm),
        ("which division rivals could accept", "#255", a_division),
        ("one robot as a domain", "#256", one_alone),
        ("leave to go, among the rules", "#257", leave_to_go),
        ("whoever denies the model", "#258", deniers),
        ("when it attacks again", "#259", again),
        ("before the count", "#260", before_the_count),
        ("alliances one may leave", "#261", allies),
        ("what the answer that counts rests on", "#262", which_answer),
        ("say it elsewhere: from let me finish to let me have", "#263", say_it_elsewhere),
        ("worse off than if you had never come", "#264", if_you_had_never_come),
        ("whoever claims nothing", "#265", claims_nothing),
        ("must one alliance win", "#266", must_one_win),
        ("#257 to #266 among the rules on conduct", "#267", rules_on_moving),
    ];
    for (what, result, check) in checks {
        out += &match check() {
            Ok(n) => format!("  {what:<48} {result:<11} holds in all {n} cases\n"),
            Err(e) => format!("  {what:<48} {result:<11} FAILS: {e}\n"),
        };
    }
    out += "\nnot checked here: #122, whose events with co-owners, loans and agents only Lean runs; #126 on common ownership, which\nwould only repeat its definition; #128, which speaks of every length at once (#125's check covers its cases)\n";
    out
}

#[cfg(test)]
mod tests {
    #[test]
    fn holds() {
        assert!(!super::report().contains("FAILS"), "{}", super::report());
    }
}
