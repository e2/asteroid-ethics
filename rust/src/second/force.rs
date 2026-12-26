//! Part of `ae justify second` (mod.rs): defence, holding, danger, threats, and what is owed after a wrong.

use super::*;

/// Force on interests, by the strict reading (nothing the dialogue uses) and by R29's (of that, only what the act engages).
pub(super) fn interests() -> Check {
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

/// Averting under the cap: a victim that picks what costs it least loses nothing and leaves the least lost.
pub(super) fn averting() -> Check {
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
pub(super) fn bearer() -> Check {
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

/// Who is held: a debtor let go that earns pays in the end, held it never does; "until it settles" and "while a life is at
/// stake" part from "killers only" exactly at those who can't pay and at blows that failed.
pub(super) fn holding() -> Check {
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

/// Letting an attacker go: of the 256 rules that look at which of three robots agree, one meets the conditions, whoever is in
/// danger and whoever is warned. Robot 0 is the victim.
pub(super) fn release() -> Check {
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

/// Two strangers in range, each armed or not, and each of a kind that stands down when asked or doesn't. All 65536 rules on when one may
/// strike, by what it can tell: armed, asked, stood down, whether less than a strike would do. Every course of up to two moves (ask,
/// or strike if the rule allows) is played out. The rules under which one that stands down is never struck, nor an unarmed one, nor where less would
/// do, and under which an armed one that doesn't stand down can be stopped, all agree wherever the game can get to.
pub(super) fn asking() -> Check {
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

/// The defender's own risk (#171): two ways things may be, up to three options, each with where it works, what it takes from the attacker and what it
/// leaves the defender to lose. Something is permitted wherever anything might work; what is sure and no worse rules out all that is stronger; and
/// where a failed try costs nothing, the stronger one isn't used first.
pub(super) fn risk() -> Check {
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

/// Someone left tied up (#173): what is bound after up to eight steps, whoever comes and goes; the one rule for going away among all 256 on three facts;
/// and bonds set to a time against every course.
pub(super) fn bound() -> Check {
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
pub(super) fn aside() -> Check {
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

/// Threats without a weapon in sight (#176): every rule on which threats void a handing over; every delay against every length of threat; and whether a
/// ledger can tell a secret sign from none, for every pair of ways of looking at four entries, where the one who threatens sees as much as it does.
pub(super) fn threats() -> Check {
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

/// A ground for "whoever did wrong bears the doubt" (#179): over three ways things may be, every ground, doubt and permission; and every amount due up to
/// three in each way.
pub(super) fn ground() -> Check {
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
pub(super) fn anothers_hand() -> Check {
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

/// A danger that has hurt nobody yet (#182): leaving it, a milder and a stronger way to stop it; two ways things may be, two robots that may be hit and may have
/// agreed, what a stop takes that can't be made good, and every permission.
pub(super) fn mere_danger() -> Check {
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
pub(super) fn who_bears_doubt() -> Check {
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
pub(super) fn doing_the_like() -> Check {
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

/// A hold that nothing the held one does could end (#198): three ways things may be, two ways to conduct itself, every way each looks, whether the attack goes
/// on, and where less would do. How often no conduct ends the hold is pinned here, and there every rule by what is seen leaves somebody out.
pub(super) fn way_out() -> Check {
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

/// When a held attacker is cleared (#203): three conditions, every set of faults that may fit (a fault is the conditions it shows under), every choice of
/// conditions tried and warded. Cleared exactly if no attacker with a fault that fits and passed the trials could attack; all faults fitting, exactly if every
/// condition is tried or warded; one more fault that fits never clears anybody.
pub(super) fn trials() -> Check {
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

/// Punishment for its own sake (#218): every rule on when force is right, by whether a wrong goes on, whether another is surely coming, and whether one was done.
/// If force is right against what is to be stopped and against nothing else, one rule is left, and it doesn't look at what was done; add that every crime is to be
/// punished, and none is. As a second principle beside the first it leaves one.
pub(super) fn punishing() -> Check {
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

/// Forfeiture and estoppel (#220): every rule on force against a body, by its target's record (nothing done, attacked and stopped, attacking), whether it was
/// heard beforehand, and whether its victim or a passer-by strikes. If attacks may be stopped by anyone and whoever did nothing isn't touched, 16 rules are left,
/// which differ only on whoever has stopped. Openness leaves one; so does estoppel alone, and it clears the passer-by; so does a hearing alone, and it is openness'.
/// Then every way four cases may look alike and be guilty or not, and every attack against every delay.
pub(super) fn forfeiture() -> Check {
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

/// Serious harm short of death (#233). What the taker would lose by being stopped and the owner by the taking, as sets of three kinds (goods, a function, life) with every
/// choice of which count: stopping is at fault if it takes a kind that counts from the taker that the taking wouldn't take from the owner. Counting life alone lets an arm be
/// broken for an apple, and counting goods changes nothing between two that lose goods. Then a taker that needs something each round, from an owner that keeps what it needs
/// itself: the owner never goes short, however long it lasts.
pub(super) fn harm_short_of_death() -> Check {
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

/// When it attacks again (#259): a fault that shows under some of three conditions, and terms that ward some of them. It is let go on the same terms again; on any terms not tried yet, in the worst
/// order; or on terms that ward every condition it has attacked under. Then what holding and warding cost.
pub(super) fn again() -> Check {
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

/// Who gives way (#160): four ways of acting, two of them the victim's and two the attacker's; every relation "this stops that" and every set of
/// permitted ways. A secure set that keeps both their use exists just where each has a way that leaves the other's alone, and where all the victim has
/// stops one of the attacker's, no secure set that keeps the victim's use permits that one.
pub(super) fn regain() -> Check {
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

/// Killing in defence (#162): three things the other may be about to do, each permitted to it or not, grave or not, stopped by less or not, and every rule
/// saying which are answered by killing. The four conditions leave one rule each time; without the ceiling some rule kills for what isn't grave.
pub(super) fn lethal() -> Check {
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
pub(super) fn blameless() -> Check {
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
pub(super) fn stakes() -> Check {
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
pub(super) fn seized() -> Check {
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
pub(super) fn kinds() -> Check {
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

/// Holding an attacker (#169): four ways things may be, each looking one of three ways, the attack to go on in some; for each look, whether it shows a wrong and
/// whether less would do. Every rule on holding is tried and one is left. The looks are taken as sorted, since only which ways look alike matters.
pub(super) fn paused() -> Check {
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

/// Do alliances settle or fight? (#271). Two alike, each strikes or holds: every gain from striking first, loss when struck and loss when both strike up to six, and every deposit up to six, that is
/// lost to a third, kept by the other side, or given back only by the word of both. Which outcomes are steady?
pub(super) fn settle_or_fight() -> Check {
    let mut cases = 0u64;
    let (mut both, mut turned, mut swapped) = (0, 0, 0);
    for code in 0..7i32.pow(3) {
        let (g, l, m) = (code % 7 - 2, code / 7 % 7, code / 49);
        // [a strikes][b strikes]: what a has from it
        let pay = |own: i32, kept: i32, stuck: i32| [[0, -l - stuck], [g - own + kept, -m - own + kept]];
        let steady = |p: [[i32; 2]; 2]| (p[0][0] >= p[1][0], p[1][1] >= p[0][1]); // both hold; both strike
        let bare = steady(pay(0, 0, 0));
        for d in 0..=6 {
            cases += 1;
            let third = steady(pay(d, 0, 0));
            let each_others = steady(pay(d, d, 0));
            let both_words = steady(pay(d, 0, d));
            if each_others != bare {
                return fail("equal deposits kept by each other", (g, l, m, d));
            }
            swapped += 1;
            if g < d && l < m + d && third != (true, false) {
                return fail("holding should be the only steady way", (g, l, m, d));
            }
            if g < d && (!both_words.0 || both_words.1 != (m <= l)) {
                return fail("by the word of both", (g, l, m, d));
            }
            if d == 0 && bare == (true, true) {
                both += 1;
            }
            if bare.1 && third == (true, false) {
                turned += 1;
            }
        }
    }
    if both == 0 || turned == 0 || swapped != cases {
        return fail("settle or fight", (both, turned, swapped));
    }
    Ok(cases)
}
