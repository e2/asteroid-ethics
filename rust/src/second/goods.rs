//! Part of `ae justify second` (mod.rs): whose a thing is, what a use needs, when it is over, and what a ledger can show.

use super::*;

/// Approvals: an owner agrees to a partner or takes it back, an owner leaves. The partner is in at the approval that completes the set.
pub(super) fn consent() -> Check {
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
pub(super) fn crowd() -> Check {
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

/// Evidence: who may only look keeps the thing as it was until the claim closes; a defence is sure if the thing or a copy is
/// there, whatever the witness does.
pub(super) fn evidence() -> Check {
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
pub(super) fn whole() -> Check {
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
pub(super) fn turns() -> Check {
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

/// Uses of six rounds by one that could be at it only in some: shut at `t` exactly if a use fitting what was seen has rounds to
/// come, exactly if it could still come back.
pub(super) fn pauses() -> Check {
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
pub(super) fn fitness() -> Check {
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

/// Goods passed on: every two deals among three robots, with every claim on them. What the creditor reaches never falls, and only
/// the giver's own shrinks; less of the claim passed on would cost the creditor.
pub(super) fn deals() -> Check {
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
pub(super) fn places() -> Check {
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

/// Every rule for three robots that says who may use a thing whose owner is gone, given whom its will names (none, or one of them):
/// if names make no difference and nothing is shut to all, a thing with no will is open to all. A rule that looks at the next of kin escapes.
pub(super) fn estates() -> Check {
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
pub(super) fn arrivals() -> Check {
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

/// Two robots, one thing, and rounds that record who holds it, who is in need and who agrees. For four accounts of when a claim
/// begins and ends, every set of dialogues a standard could count, history by history up to three rounds: the sets that meet
/// the test and start afresh all give one verdict, and there is one. The accounts are title, title that passes by agreement, title that yields to need, and the needy first.
pub(super) fn accounts() -> Check {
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

/// Ground and doubt over three ways things may be: of the two answers, may one act or not, just one meets the three conditions of #156, whatever
/// is known, and it is the one stated there. Then the draw: whatever share below all is asked for, each of `m` may be struck and one is innocent.
pub(super) fn proof() -> Check {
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
pub(super) fn aboard() -> Check {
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
pub(super) fn ledger() -> Check {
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
pub(super) fn liars() -> Check {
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

/// Witnesses that share a source (#172): four things a word may rest on, up to four witnesses, every choice of what each rests on, up to four failures.
/// As many that share nothing as may fail, and one more, are enough; one thing under all of them is too little; and counting only those that share
/// nothing may count too few, as with three of which each two share something.
pub(super) fn sources() -> Check {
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

/// Stolen keys (#175): how many keys to ask for, by counting; and every record of up to five lines by two robots, with notices. A notice moves nothing,
/// a stopped key moves nothing after it, and what it signed before stands.
pub(super) fn keys() -> Check {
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

/// "Why may I not use this?" (#194): three robots, every history of up to six uses and lettings go. The rule is computed from its one answer, that a use begun
/// when nothing told against it, and not let go, would be stopped; and compared with first possession.
pub(super) fn why_not() -> Check {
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
pub(super) fn when_over() -> Check {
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

/// "Pay or be seized" (#197): three ways to conduct oneself, two answers that may tell against each, which of them count, and every rule on what one may do
/// and may be stopped in. #194's question, asked of both, leaves one rule: stopped exactly where an answer that counts tells against it. #196's condition alone
/// leaves others, which seize whoever stops nobody's use; how many is pinned here.
pub(super) fn pay_or_be_seized() -> Check {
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

/// Which answers can count (#199): three robots, histories of up to four uses and lettings go, and need that arises at some step in any set of them. Need counts
/// besides the answer of #194: the thing is then shut to all while somebody else needs what one has, and before it is taken it is open to nobody but the one in need.
/// And every rule on one robot's permissions that meets the four plain conditions step by step is title.
pub(super) fn which_answers() -> Check {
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

/// Is every return a new use? (#201): every rule on which pauses of up to six rounds end a use, over every exchange of up to eight rounds in which the first
/// speaker acts or the other replies. If a pause of one round ends it, the first reply does; if none of the replies' lengths does, it lasts; and a rule that keeps
/// short pauses and not some longer one has a length at which one round more decides.
pub(super) fn every_return() -> Check {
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

/// Can a cap be enforced? (#211): two robots, their bodies and one unit above the cap: some rule leaves each its body to itself and only the one below the cap the
/// unit. And up to twelve units, eight robots, four more: a cap that leaves everybody its share falls as others come, one that stays leaves somebody without
/// though nobody is above it, and whoever makes more heads gets more of equal shares.
pub(super) fn a_cap() -> Check {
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
pub(super) fn equal_start() -> Check {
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

/// Refusing to deal (#221): five robots, every set of outcasts, every worth of dealing with one of them and with each other, and one to four rounds left. "Refuse the
/// outcasts, and whoever deals with one" holds if nobody gains by breaking it, in its first half or its second. Whether it does turns on how many are left, never on who
/// is out. Then one that owes, on terms or refused.
pub(super) fn refusing() -> Check {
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
pub(super) fn silent_owner() -> Check {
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
pub(super) fn lost_history() -> Check {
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

/// Land that several used (#228): three robots walk, graze or till one place, up to three events by #80's law of first use; to till stops the others' walking and grazing, and
/// the other way round. Every three ways things may have been: sure claims fit together, whoever surely had a use may alone have ended what stops it, and what stops nothing
/// that anybody had goes on whoever joins.
pub(super) fn used_by_several() -> Check {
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

/// Can a wrong be superseded? (#230) Every rule on whether a taker may use a thing, by whether it took it by a wrong and by which of four ways things are: where no wrong
/// counts, it may what a stranger may; that is one condition, and that circumstances count for nothing is another; with both the verdict never changes.
pub(super) fn superseded() -> Check {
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

/// Title that yields in want, beside title (#240). Two owners with up to six, who need two each; up to two in want, who need two and have none, each by bad luck or by waste.
/// What each rule costs, over every such world: title (0), title that yields as stated (1), and with what it needs added (2): an order among those in want, which owner is asked
/// (the one that has most, then the first), only bad luck, and no killing over it.
pub(super) fn title_that_yields() -> Check {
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

/// One room kept open (#242): one to four rooms, up to five robots that come one after another and each want a room of their own or not, and one that has lost its place. Without a
/// room kept, it has nowhere to argue exactly if all are taken; with one, always somewhere, and the only wish refused for a free room is the last one's, however many come.
pub(super) fn one_room_kept() -> Check {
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

/// Claims that count while pressed (#245): every history of up to six events (put, silence, the other walks off, let go) under each rule on which of the last three end a claim, letting go
/// among them. The rule is title for whoever has said so exactly if neither silence nor walking off ends it.
pub(super) fn while_pressed() -> Check {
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

/// Which division could rivals accept? (#255) Every history of five events with three robots and two things: one comes, or lays hands on a thing. Six rules on who has what, asked whether anybody's
/// domain gets smaller by what another does. Then what two could both agree to, from what each has today.
pub(super) fn a_division() -> Check {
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

/// Before the count (#260). A count takes three rounds of undisturbed use of some place, while another wants it: nothing may be used before the day, everything by anybody, or a use that has begun goes on.
/// Then a world with up to six robots, some of them not known to those that count: how much of what somebody rightly took has to go back when one that was there turns up, and by first use.
pub(super) fn before_the_count() -> Check {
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

/// What the answer that counts rests on (#262). Three answers, who used it first, who has it in its hands and who alone is in need, in every order and with any left out: the first that tells the two
/// apart decides. Which of these fifteen rules meet what whoever claims to be right has granted, and which leave a user let alone?
pub(super) fn which_answer() -> Check {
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
pub(super) fn say_it_elsewhere() -> Check {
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

/// Evidence in another's hands (#170). A claim, among up to five steps by its maker, another robot and nobody: open exactly if its maker's last word on it
/// was to make it. Three ways things may be, each seen one of two ways: a look may count against the accused under some rule that never blames an
/// innocent exactly if no innocent is seen so. And three ways with losses up to two: every rule on what a claim gets that gives nobody more than it
/// says makes all honest claimants whole exactly if it takes the word of each that may be true, and no one amount does without overpaying another.
pub(super) fn elsewhere() -> Check {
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
