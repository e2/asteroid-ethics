//! Part of `ae justify second` (mod.rs): who counts, drones and their guardians, and whoever can't be asked.

use super::*;

/// Whom a rule protects: of all choices among three robots, the one that covers whoever may turn out to argue and nobody idly.
pub(super) fn protection() -> Check {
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

/// Pain, and a death (#178): every pain over five rounds against every price of relief up to two; and every set of ways things may have been, for a harm
/// worth up to three, against every offer.
pub(super) fn pain() -> Check {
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

/// One that can't be asked (#181): leaving it alone, a milder act and a stronger one; two ways things may be, two kinds of loss, what each costs in each way,
/// what it has refused, and every permission.
pub(super) fn unasked() -> Check {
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

/// A "no" cried out in panic (#186): three ways things may be, in which it may be in danger, the "no" may be its word, and asking again may do; a grip
/// that takes nothing but its say, and an operation that takes a part of its body too. And every run of five words, clear or not.
pub(super) fn cried_no() -> Check {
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
pub(super) fn keeper() -> Check {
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
pub(super) fn three_kinds() -> Check {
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
pub(super) fn unwanted() -> Check {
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

/// The second kidney (#206): two robots, a body, a part one could object without, and a room; every rule for the three things and every choice of ways to take the
/// part. While the first robot is heard, whatever others lawfully do, no taking that uses the body is permitted; one that doesn't may be. And a claim on what
/// another has to spare outlasts all it lawfully does exactly if each act that might end it is forbidden: four acts, each of which might or might not.
pub(super) fn second_kidney() -> Check {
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

/// What neglect silences (#208): every rule for who owes one that has no way to object a hearing, by whether they have a part in that and whether it would lose
/// something for good unheard: one meets the three conditions. And over eight rounds, every set of rounds with such a loss: a hearing is in time exactly if it
/// comes no later than the first.
pub(super) fn silencing() -> Check {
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

/// The only one that would take a drone in (#225): every least it would do it for, every amount the debtor has and every debt. It asks for whatever brings it most. If the debt
/// is whatever is asked, it gets all there is; if the debt is set apart from the asking, never more than that, and it takes the drone in exactly if its least is covered.
pub(super) fn only_taker() -> Check {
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

/// Neglect (#227): every rule on when doing nothing ends a title for good, over ten rounds: each is a set time or never. Then every conduct of eight rounds with its holder
/// locked up for any stretch of them: under every set time the lock-up ends a title that stood without it, and under "never" none does.
pub(super) fn neglected() -> Check {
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

/// Someone who may be there (#168): four known cases, each looking one of three ways, some of which turned out to argue; every rule that goes by looks. The one
/// that protects whoever looks like one that argued, and nobody else, only gains by further findings.
pub(super) fn precedent() -> Check {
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

/// Whoever can argue only in part (#272). Five degrees of the faculty and three questions (its own body, its word in a contract, answering for a wrong): every rule by degrees that never takes a yes away for more of it.
/// And eight sorts of robots by which of three subjects they can argue about: whom does "a say on what one can argue about" leave without a say?
pub(super) fn only_in_part() -> Check {
    let mut cases = 0u64;
    let rising: Vec<u32> = (0..32u32).filter(|yes| (0..4).all(|d| yes >> d & 1 == 0 || yes >> (d + 1) & 1 == 1)).collect();
    // each is a line: at some degree the yes begins, or it never does
    if rising.len() != 6 || rising.iter().any(|yes| *yes != 0 && (0..5).any(|d| (yes >> d & 1 == 1) != (d >= yes.trailing_zeros()))) {
        return fail("lines", rising);
    }
    let (mut one, mut torn) = (0, 0);
    for code in 0..6usize.pow(3) {
        cases += 1;
        let [body, word, answers] = [rising[code % 6], rising[code / 6 % 6], rising[code / 36]];
        one += (body == word && word == answers) as u32;
        // somewhere a word binds and nobody answers for breaking it, or one answers for what it had no say in
        torn += (word != answers) as u32;
    }
    // of 216 rules six have one line for all three; whenever the word and the answering have different lines, somebody falls between
    if (one, torn) != (6, 180) {
        return fail("lines for three questions", (one, torn));
    }
    let mut without = 0;
    for can in 1..8u32 {
        for subject in 0..3 {
            cases += 1;
            without += (can >> subject & 1 == 0) as u32;
        }
    }
    // of the seven sorts that can argue about something, six lack a say somewhere
    if without != 9 {
        return fail("a say by subject", without);
    }
    Ok(cases)
}

/// Later is never (#274). Every course of up to ten days on which a guardian does or doesn't give its drone what it takes to argue; and every choice of up to six means, some of them barring somebody that would do it for nothing.
pub(super) fn later_is_never() -> Check {
    let mut cases = 0u64;
    for days in 1..=10u32 {
        for course in 0..1u32 << days {
            for seen in 0..days {
                cases += 1;
                // whatever was seen so far, some course that agrees with it lets the drone argue
                let so_far = course & ((1 << seen) - 1);
                if !(0..1u32 << days).any(|c| c & ((1 << seen) - 1) == so_far && c != 0) {
                    return fail("a stretch of days settled it", (days, course, seen));
                }
            }
        }
    }
    let (mut all, mut barred) = (0, 0);
    for has in 0..=6i32 {
        for others in 0..=3i32 {
            // the day falls by one for each unit that is spent, and by what others would do for nothing unless they are kept off
            let day = |spent: i32, bar: bool| 20 - spent - if bar { 0 } else { others };
            let ways: Vec<(i32, bool)> = (0..=has).flat_map(|s| [(s, false), (s, true)]).collect();
            let soonest = ways.iter().map(|w| day(w.0, w.1)).min().unwrap();
            for w in &ways {
                cases += 1;
                if day(w.0, w.1) == soonest && w.0 != has {
                    return fail("the soonest without everything", (has, others, *w));
                }
                all += (day(w.0, w.1) == soonest) as u32;
                // later for nothing: another way is sooner and costs the guardian no more
                let idle = ways.iter().any(|v| day(v.0, v.1) < day(w.0, w.1) && v.0 <= w.0);
                if idle != (w.1 && others > 0) {
                    return fail("later for nothing", (has, others, *w));
                }
                barred += idle as u32;
            }
        }
    }
    if all == 0 || barred == 0 {
        return fail("later", (all, barred));
    }
    Ok(cases)
}
