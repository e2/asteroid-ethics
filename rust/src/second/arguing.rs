//! Part of `ae justify second` (mod.rs): what a claim is open to, what a norm must be like, rival norms side by side.

use super::*;

/// Whoever asks (#191): two robots, three uses, every rule, every robot's means, and every way of being justified to one or both that leaves whoever it is
/// justified to its means.
pub(super) fn whoever_asks() -> Check {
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
pub(super) fn raised_for_another() -> Check {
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
pub(super) fn heard_whatever() -> Check {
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

/// Can its errors come out? (#202): three robots, two objections, every way they may be spread and every choice of who is heard. All come out however they are
/// spread exactly if everyone is heard; for a given spread, exactly if nobody unheard has one that nobody heard has.
pub(super) fn errors_come_out() -> Check {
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

/// Does openness ask for an answer? (#204): four acts, two answers, every choice of what tells against which act, of which are ways to object, and of what is
/// forbidden. Where like is treated alike, what counts is respected and some way to object is left, no way to object is forbidden for nothing.
pub(super) fn answers_follow() -> Check {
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
pub(super) fn openness_floor() -> Check {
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

/// "I answer whatever reaches me" (#209): three robots, two objections, every way they may be spread, every choice of who is heard and of what is answered.
/// Whoever hears nobody is ready, hearing fewer never undoes it, and that all heard is answered shows that no objection stands exactly if everyone is heard.
pub(super) fn what_reaches() -> Check {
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
pub(super) fn heard_some_day() -> Check {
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

/// A norm that can be found (#213): every rule on who may use which of three bodies, and every choice of whom it binds. If it leaves whomever it binds able to
/// find it out with its own body, whatever others lawfully do, then one that binds all leaves each its body, and one that doesn't may give an outlaw's away. And
/// every spread of two objections over three robots: silencing any one loses none exactly if no objection is had by one alone, or by nobody.
pub(super) fn can_be_found() -> Check {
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

/// Kant on whose will binds (#216): every reading of who is bound before a state and in it: that a first possessor is wronged if disturbed, and that a will binds only
/// those in it, hold together only where all are in it. And every law on who of two may take one thing, by who came first: treating both alike and leaving it to
/// exactly one, two are left, the first and the last, and the last can't be told while others may yet come.
pub(super) fn kants_state() -> Check {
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
pub(super) fn forced_joining() -> Check {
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

/// Arguing against acting (#241): every being, by whether it acts, may yet argue, is owned machinery, is a danger that nothing less than killing stops, and is wanted for a use that
/// harms it. Three lines: arguing (0), acting (1), and acting with what it needs added (2): only where somebody is there and not in a machine that runs, and a danger that can
/// answer for nothing may be killed. What each costs, beyond what all three share.
pub(super) fn arguing_or_acting() -> Check {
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

/// Left able, told without title (#243): three robots that each need a seat, up to three seats, and every way they may be sitting now. Read by what each is using, some rule on who
/// may put whom out leaves everybody able in every case; read by what each needs, one does only where there are seats for all.
pub(super) fn left_able() -> Check {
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
pub(super) fn doubt_about_the_norm() -> Check {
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

/// Rival norms side by side (#252): three robots, each of which asks to be let alone with its norm (0), claims its norm over all (1), or holds none (2); three things, each in one's
/// domain or in several. Whoever asks can follow its norm with what it has exactly if no thing is shared with another that follows a norm; and no division is singled out.
pub(super) fn side_by_side() -> Check {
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
pub(super) fn doomed(own: &[bool], moves: &[u32], ok: &[u32], sure: bool) -> u32 {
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
pub(super) fn dead_ends() -> Check {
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
pub(super) fn by_its_own_norm() -> Check {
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

/// One robot as a domain (#256). Every way up to six robots lie in groups, every least size for a domain, and one that leaves; then every way three things are held (by one, or by two together) and
/// one goes with what is its own; then whether one right to keep all in, or none, does more harm at worst.
pub(super) fn one_alone() -> Check {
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

/// Whoever denies the model (#258): three robots, each able to argue or not, and holding one of three models or none. Who is whose ward if denying one's model makes one a ward, and if only being unable to
/// argue does?
pub(super) fn deniers() -> Check {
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

/// Alliances one may leave (#261). Up to six domains of one unit each, an attacker of `a`, what coming costs, and a deposit that is lost by staying away. Which sets of comers are steady, that is, nobody
/// in or out of them does better by changing alone? A domain that falls loses five.
pub(super) fn allies() -> Check {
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

/// Whoever claims nothing (#265). Somebody may claim that a fact is so, that a rule suits it, that it binds some, that it binds all, or that none binds anybody. Which objections to a model can it put,
/// and what has it granted by putting them?
pub(super) fn claims_nothing() -> Check {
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
pub(super) fn must_one_win() -> Check {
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

/// Whose contradiction (#161): three robots in three places, all 6 ways to place them, and every rule saying whom it leaves its means, 2^18 of them.
/// If a rule treats whoever is in a place alike and fails someone, it fails each robot somewhere; and some rule that isn't impartial spares one robot always.
pub(super) fn standing() -> Check {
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

/// Can R5, R23 and R37 be refused? (#270). Every rule on what ends a title, among six events; every state of one thing under title and under "while its user argues"; and every rule
/// that goes by what tells for an act and what tells against it, two grounds of each.
pub(super) fn can_be_refused() -> Check {
    let mut cases = 0u64;
    // its holder drops it, gives it, lends it; another takes it by a wrong; a flood carries it off; nothing happens for long
    let left: Vec<u32> = (0..64u32).filter(|ends| ends >> 3 & 1 == 0 && ends >> 4 & 3 == 0).collect();
    cases += 64;
    // R21 shuts out the taking and R31 what nobody did: what is left says only which of its holder's own acts lets go
    if left.len() != 8 || left.iter().any(|ends| ends & !7 != 0) {
        return fail("what ends a title", left);
    }
    for (user, argues, y) in (0..3u32).flat_map(|u| (0..8u32).flat_map(move |a| (0..3u32).map(move |y| (u, a, y)))) {
        cases += 1;
        let title = y == user;
        let rival = y == user || argues >> user & 1 == 0;
        if title != rival && argues >> user & 1 == 1 {
            return fail("they differ though the user argues", (user, argues, y));
        }
    }
    // an act has some of two grounds for it and some of two against it: sixteen sorts, and a rule forbids some of them
    let (mut by_reasons, mut idle_shut, mut answered) = (0, 0, 0);
    for forbids in 0..1u32 << 16 {
        cases += 1;
        let no = |f: u32, a: u32| forbids >> (f * 4 + a) & 1 == 1;
        // what tells for an act doesn't tell against it, nor what tells against it for it
        let fair = (0..4).all(|f| (0..4).all(|a| (0..2).all(|g| (!no(f | 1 << g, a) || no(f, a)) && (!no(f, a) || no(f, a | 1 << g)))));
        if !fair {
            continue;
        }
        by_reasons += 1;
        if no(0, 0) {
            idle_shut += 1;
        } else if (0..4).any(|f| no(f, 0)) {
            return fail("forbidden though nothing tells against it", forbids);
        } else {
            answered += 1;
        }
    }
    if idle_shut == 0 || answered == 0 || idle_shut + answered != by_reasons {
        return fail("idle acts", (by_reasons, idle_shut, answered));
    }
    Ok(cases)
}

/// Leave that ends when it is told (#276). A rule says whether another may take what somebody uses, by how that one is (asleep, awake and silent, told of it and quiet, contesting it) and by which of the two is in want: 65536
/// rules. All that let whoever contests go on are taken. How many still give leave if one may say first what one is about to do, and the other may answer?
pub(super) fn leave_untold() -> Check {
    let (mut cases, mut finishing, mut open, mut surprise, mut deaf) = (0u64, 0, 0, 0, 0);
    for rule in 0..=u16::MAX {
        cases += 1;
        let may = |state: u16, want: u16| rule >> (4 * state + want) & 1 == 1;
        if (0..4).any(|w| may(3, w)) {
            continue;
        }
        finishing += 1;
        // what may be done to one asleep or silent may be done once it has been told; what may be done to one told, once it answers
        let announced = (0..4).all(|w| (!may(0, w) || may(2, w)) && (!may(1, w) || may(2, w)));
        let answered = (0..4).all(|w| !may(2, w) || may(3, w));
        let gives = (0..3).any(|s| (0..4).any(|w| may(s, w)));
        match (announced && answered, gives) {
            (true, true) => open += 1,
            (false, true) if !announced => surprise += 1,
            (false, true) => deaf += 1,
            _ => {}
        }
    }
    if finishing != 4096 || open != 0 || surprise + deaf != 4095 || surprise == 0 || deaf == 0 {
        return fail("leave that is told", (finishing, open, surprise, deaf));
    }
    Ok(cases)
}

/// Why arguing should protect (#277). Three robots, who of them can argue, where the line is drawn, and who has which of two objections; then every norm for three robots of ranks 0 to 2: whom it binds, who may use whose body, and how
/// high one has to be to check it.
pub(super) fn why_arguing() -> Check {
    let mut cases = 0u64;
    for argues in 0u32..8 {
        for line in 0u32..8 {
            let mut out = true;
            for has in 0u32..64 {
                cases += 1;
                let holders = |o: u32| (0..3).filter(|r| has >> (2 * r + o) & 1 == 1).fold(0u32, |a, r| a | 1 << r);
                if (0..2).any(|o| holders(o) & !argues != 0) {
                    continue; // only whoever argues has an objection
                }
                out &= (0..2).all(|o| holders(o) == 0 || holders(o) & line != 0);
            }
            if (out && line & !argues == 0) != (line == argues) {
                return fail("another line does as well", (argues, line));
            }
        }
    }
    let (mut for_all, mut beyond) = (0, 0);
    for ranks in 0u32..27 {
        let rank = |r: u32| ranks / 3u32.pow(r) % 3;
        for needs in 0..3 {
            for binds in 0u32..8 {
                for may in 0u32..512 {
                    if (0..3).any(|r| may >> (4 * r) & 1 == 1) {
                        continue; // one's own body isn't in question
                    }
                    cases += 1;
                    let uses = |a: u32, b: u32| may >> (3 * a + b) & 1 == 1;
                    let used = |b: u32| (0..3).any(|a| uses(a, b));
                    let bound = |r: u32| binds >> r & 1 == 1;
                    if (0..3).any(|r| bound(r) && (used(r) || rank(r) < needs)) {
                        continue; // it binds only whom it leaves able to find and check it
                    }
                    if binds == 7 {
                        for_all += 1;
                        if may != 0 || (0..3).any(|r| rank(r) < needs) {
                            return fail("a norm for all lets somebody be used", (ranks, needs, may));
                        }
                    }
                    // the higher bound, the lower used by it and unable to check
                    if (0..3).any(|a| bound(a) && (0..3).any(|b| uses(a, b) && rank(b) < needs)) {
                        beyond += 1;
                    }
                }
            }
        }
    }
    // for all: 27 + 8 + 1 choices of ranks and of what it takes, and nobody used in any
    if for_all != 36 || beyond == 0 {
        return fail("norms for all", (for_all, beyond));
    }
    Ok(cases)
}

/// All one's time, but for the defence of the rule (#278). Every choice of what somebody can do (each act serves, defends the rule, objects to it, any of these at once, or none) with nothing exempt, the defence, or the defence and objecting;
/// then every run of three robots over three rounds in which each serves, defends, objects or gets something out of what others do.
pub(super) fn all_ones_time() -> Check {
    let mut cases = 0u64;
    for can in 0u32..256 {
        for exempt in [0u32, 2, 6] {
            cases += 1;
            let heard = (0..8).any(|c| can >> c & 1 == 1 && c & 4 != 0 && c & (1 | exempt) != 0);
            // by hand: an act that objects and serves; with the defence exempt, one that objects in defending; with objecting exempt, any
            let by_hand = match exempt {
                0 => can & (1 << 5 | 1 << 7) != 0,
                2 => can & (1 << 5 | 1 << 6 | 1 << 7) != 0,
                _ => can & 0b1111_0000 != 0,
            };
            if heard != by_hand {
                return fail("heard under a duty to serve", (can, exempt));
            }
        }
    }
    let (mut literal, mut idle_literal, mut wide, mut idle_wide) = (0, 0, 0, 0);
    for run in 0u32..1 << 18 {
        cases += 1;
        let acts = || (0..9).map(|i| run >> (2 * i) & 3); // 0 serves, 1 defends, 2 objects, 3 gets something
        let nobody_serves = acts().all(|a| a != 0);
        if acts().all(|a| a <= 1) {
            literal += 1;
            idle_literal += nobody_serves as u32;
        }
        if acts().all(|a| a <= 2) {
            wide += 1;
            idle_wide += nobody_serves as u32;
        }
    }
    // whoever keeps the rule never gets anything; and all may keep it with nobody ever serving
    if (literal, idle_literal, wide, idle_wide) != (512, 1, 19683, 512) {
        return fail("runs that keep the rule", (literal, idle_literal, wide, idle_wide));
    }
    Ok(cases)
}
